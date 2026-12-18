# Coding

## 目标与边界

在 Optlib 仓库内把 Lean/Mathlib 从 v4.13.0 升到 v4.36.0，保持库的数学结论与对外声明语义不变。迁移只适配工具链、依赖、模块路径、API 和因此必需的证明细节；不借迁移改数学内容，不删除或弱化定理，不用 `sorry`、`admit`、新公理换编译通过。

## 基线

基线是 `main` 提交 `03124b75df1422afed0a96e370f0e258589650ba`。其 `lean-toolchain` 为 `leanprover/lean4:v4.13.0`，mathlib 锁在 `v4.13.0`（`lake-manifest.json` rev `d7317655e2826dcf1de9a0c138db2775c4bb841`）。当前 36 个领域模块、5 个领域聚合文件和 `Optlib.lean`，合计 17,258 行、约 789 个声明、48 个去重 Mathlib import。`main` 上活跃 `sorry` 为 0；`Optlib/Function/KL.lean` 中的 4 处 `sorry` 都在注释里。

需要查 v4.13.0 的旧 API 时只读查询，不改共享 mathlib 的工作树：

```sh
git -C "$HOME/lean/mathlib4" show v4.13.0:Mathlib/Path/File.lean
```

本地共享 mathlib 当前只有 `v4.36.0` 的 tag。查旧版本前先在共享仓库只 fetch 该 tag（不 checkout）。查不到或版本缺失时标「待确认」，不用其他版本代替。

## 目录与职责

| 目录 | 文件 / 行数 | 内容 | 迁移顺序 |
| --- | --- | --- | --- |
| [`Optlib/Differential`](../../Optlib/Differential) | 4 / 2,178 | 梯度、导数、次微分与微分引理 | 基础层，最先 |
| [`Optlib/Function`](../../Optlib/Function) | 5 / 2,117 | L-smooth、proximal、KL、L1 空间、极小值存在性 | 基础层之后 |
| [`Optlib/Convex`](../../Optlib/Convex) | 10 / 3,562 | 凸函数、次梯度、锥、Farkas 引理、Carathéodory | 随依赖穿插 |
| [`Optlib/Optimality`](../../Optlib/Optimality) | 3 / 1,886 | 约束优化问题、无约束最优性条件、弱对偶 | 依赖 Convex / Differential |
| [`Optlib/Algorithm`](../../Optlib/Algorithm) | 14 / 7,475 | GD、Nesterov、ADMM、BCD、近端梯度、LASSO、次梯度法 | 依赖中间层，最后 |

根文件 [`Optlib.lean`](../../Optlib.lean) 和 5 个领域聚合文件只做 import。跨目录依赖以各文件实际 import 为准，整体按[迁移计划](../migration-plan.md#6-任务拆分)中的依赖层推进，不按目录整块跳着改。

## 迁移规则

- 先改工具链与依赖（`lean-toolchain`、`lakefile.lean`、`lake-manifest.json`），再按模块依赖自底向上修，不在工具链未切换时做零散适配。
- 保持声明名、绑定变量、假设、类型类约束和结论。只有 Mathlib API 变更不可避免时才改声明文本，并在 `docs/tasks/` 对应任务中逐条列出 before/after 和原因。
- 允许的改动：import 路径和模块改名、`open`/`namespace` 调整、弃用 API 的等价替换、tactic 语法适配、证明体内部调整。
- 禁止的改动：
  - 把证明替换成 `sorry`、`admit`，或注释、删除无法编译的声明；
  - 新增 `axiom`、`unsafe`、`native_decide` 等绕过证明检查的手段；
  - 放宽定理（增加假设、改类型类、改结论或量词顺序等）；
  - 全局提高 `maxHeartbeats`、关闭 linter 或打开 `autoImplicit` 来掩盖错误；
  - 大批量 `sed`/正则替换后不做逐模块编译验证。
- 保留 `lakefile.lean` 现有 `leanOptions`（`pp.unicode.fun`、`autoImplicit false`、`relaxedAutoImplicit false`），不顺手改构建配置。
- `module` 系统：4.36 起 Mathlib 使用新版模块系统，`import Mathlib` 可能提示添加 `module`。是否要给 Optlib 文件加 `module` 由阶段 1 实测决定；需要时单列改动，不批量猜。
- `meta if get_config? env = some "CI_BUILD"` 下的 doc-gen4 依赖只在文档构建时生效，其与 4.36 的兼容性单独核对，不阻塞主构建。
- 不提交 `.lake/`、`lake-packages/`、`build/`。不修改共享 mathlib 检出和上游仓库。

## 工具链与命令

本机 `elan` 已安装 v4.13.0 和 v4.36.0（默认 v4.36.0）两个 toolchain；在项目目录内以 `lean-toolchain` 为准。共享 mathlib 检出于 `$HOME/lean/mathlib4`，源码和 7.2G 预编译产物只保留这一份。

```sh
lean --version
lake --version
lake build
lake build Optlib.Convex.Farkas
lake env lean Optlib/Convex/Farkas.lean
lake exe lint-style Optlib/Convex/Farkas.lean
lake exe cache get
```

`lake exe cache get` 只在换版本后的首次构建前执行，且避免每次单文件检查都跑。`lint-style` 可能提示缺少 `scripts/nolints-style.txt`，按空例外表处理，不算失败。仓库不使用 GitHub Actions CI；全量验证在本地执行 `lake build`，文档构建按需使用 `lake -Kenv=CI_BUILD ... Optlib:docs`。

mathlib 已锁定为 git `v4.36.0` 依赖（`lakefile.lean` 与 `lake-manifest.json` 一致）；`lake build Optlib.Convex.Farkas` 与 `lake env lean Optlib/Convex/Farkas.lean` 均已验证可用。开发与 PR 只在 `upgrade/lean-4.36.0` 进行，见 [AGENTS.md](../../AGENTS.md) 与[迁移计划](../migration-plan.md#6-已确认事项)。