# Optlib 迁移到 Lean v4.36.0

本计划约束 Optlib 从 Lean v4.13.0（mathlib v4.13.0）升级到 Lean v4.36.0（mathlib v4.36.0）。目标是在不改变 Optlib 既有数学结论和对外声明语义的前提下，让全部模块在新工具链下构建通过。规范见 [Coding](standards/coding.md)、[Git](standards/git.md)、[Testing](standards/testing.md)，任务记录放 [docs/tasks](tasks/README.md)。迁移分支为 `upgrade/lean-4.36.0`。

当前状态：迁移实现与全量构建已在 `upgrade/lean-4.36.0` 完成（36 个领域模块 + 5 个聚合文件 + `Optlib.lean`，`lake build` 5700 jobs / 0 error / 0 warning）；任务 10 已完成 `module` 与弃用 warning 清零，任务 11 已将 doc-gen4 升级到 v4.36.0 并成功生成 `Optlib:docs`；验证记录与声明差异见 [`docs/tasks/09-review-release.md`](tasks/09-review-release.md)、[`docs/tasks/10-warnings.md`](tasks/10-warnings.md)、[`docs/tasks/11-docgen4.md`](tasks/11-docgen4.md) 与 [`docs/declaration-differences.md`](declaration-differences.md)。

## 1. 本轮方案：外部归档 + 按层重建

旧实现已经从迁移分支的视野中移出，放到仓库外部作为只读基线：

| 材料 | 位置 / 用法 |
| --- | --- |
| 旧实现归档（语义基线） | `$HOME/lean/optlib-ref-v4.13.0`，由 `main` 提交 `03124b75df1422afed0a96e370f0e258589650ba` 用 `git archive` 导出。diffs、声明文本和证明结构都以这里为参考。 |
| 基线构建记录 | `$HOME/lean/wt-baseline`（分支 `codex/lean-baseline`），v4.13.0 全量构建日志 `build-baseline.log`，退出码 0。 |
| 目标 mathlib4 | `$HOME/lean/mathlib4`，tag `v4.36.0`，commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`；`.lake` 已缓存约 7.2G 预编译产物，供本地开发期使用。 |
| 目标工具链 | `leanprover/lean4:v4.36.0`（commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）。 |
| 历史 WIP | `origin/upgrade/lean-4.29.1`（`fbc04e5`）仅作 API 改名线索；它在 `306882b` 用 64 处 `sorry` 换编译通过，禁止合并、cherry-pick 或当证据。 |
| 上游仓库 | `origin` 指向个人 fork `roowe/optlib`；上游 `optsuite/optlib` 仅只读参考。 |

迁移分支不保留旧 `Optlib` 源码：`upgrade/lean-4.36.0` 只保留 docs、Lake 配置和工具链，然后对照外部归档按依赖层逐个文件实现与迁移。每层完成并验证后再进入下一层，使提交和 PR 都按可读的层次推进，而不是在旧文件上做大面积散改。

已经确认的边界：

- 最终仓库必须恢复原目录结构和全部声明：36 个领域模块、5 个领域聚合文件、`Optlib.lean`，合计约 17,258 行、789 个声明；不删除、不弱化定理，不新增公理。
- 迁移只改工具链、依赖、import/模块路径、API 调用和因此必需的证明细节。
- 禁止 `sorry`、`admit`、`unsafe`、`native_decide`，不全局放宽 `maxHeartbeats`、关闭 linter 或打开 `autoImplicit`。
- 不使用 GitHub Actions CI；不恢复 `.github/workflows/`。验证全部在本地执行并在任务文档中记录。
- 本地开发期 mathlib 用共享 `../mathlib4` path 或等价本地解析，避免再次拉取约 10G 依赖；最终向 `main` 收口 PR 前恢复 `require mathlib from git` 与正确的 `lake-manifest.json`，这是提交边界而不是数学改动。单层任务 PR 走单任务分支 → `upgrade/lean-4.36.0`。

## 2. 工作流程

1. **冻结基线**：`main` 不动；外面归档 `$HOME/lean/optlib-ref-v4.13.0` 与基线构建日志保留。基线提交为 `03124b7`，旧 toolchain 为 v4.13.0，基线 `lake build` 已通过。
2. **清理迁移分支**：保留已推送的 docs 和历史记录，移除旧 `Optlib` 源码（外部归档仍可随时查阅），切换到 v4.36.0 工具链和 mathlib 依赖，确认依赖可解析。
3. **按层重建**：按第 3 节的依赖层 L0 → L10 逐层添加模块。每个模块先从外部基线读取原声明和证明，再适配 4.36 API、import、命名空间与 tactic；每个文件修改后用 `lake env lean <file>` 编译，整层完成后再跑该层及已有关联模块的构建。
4. **逐层提交**：每层独立提交并说明改动文件、验证命令、结果和未验证项；提交前做 `sorry`/`admit`/`axiom`/`unsafe`/`native_decide` 扫描与声明差异核对。发现问题只回退/修改当前层，不把上一层未验证状态带入下一层。
5. **恢复聚合与全量验证**：领域模块全部通过后补回 5 个聚合文件和 `Optlib.lean`，运行全量 `lake build`，对照基线统计 warning 与声明清单，确认 0 error、0 活跃 `sorry`、声明语义不变。
6. **PR 与复核**：每层从最新 `upgrade/lean-4.36.0` 开 worktree 单任务分支，向 `upgrade/lean-4.36.0` 提 PR；写任务记录、验证命令和声明差异清单；由未参与开发、未继承开发对话的干净 Agent/人复核，不自审自合。全部层完成后，收口 PR 前恢复 git mathlib 依赖、更新 manifest、清理临时 path 配置，再向 `main` 提最终 PR，不直接推 `main`。

## 3. 模块依赖层与实施顺序

按 `Optlib.*` 的实际 import 计算的无依赖层（省略 `Optlib.` 前缀）。同层模块可并行，上层必须等依赖层通过。

| 层 | 模块（省略 `Optlib.` 前缀） |
| --- | --- |
| L0 (5) | `Convex.BanachSubgradient`、`Convex.ConicCaratheodory`、`Differential.Calculation`、`Function.L1Space`、`Function.MinimaClosedFunction` |
| L1 (3) | `Convex.ClosedCone`、`Convex.FiniteDimensionalConvexFunctionsLocallyLipschitz`、`Differential.Lemmas` |
| L2 (2) | `Convex.ConvexFunction`、`Convex.Farkas` |
| L3 (5) | `Convex.QuasiConvexFirstOrder`、`Convex.Subgradient`、`Differential.GradientDiv`、`Optimality.Constrained_Problem`、`Optimality.OptimalityConditionOfUnconstrainedProblem` |
| L4 (3) | `Algorithm.SubgradientMethod`、`Function.Lsmooth`、`Optimality.Weak_Duality` |
| L5 (3) | `Algorithm.GD.GradientDescent`、`Algorithm.Nesterov.NesterovSmooth`、`Convex.StronglyConvex` |
| L6 (2) | `Algorithm.GD.GradientDescentStronglyConvex`、`Function.Proximal` |
| L7 (7) | `Algorithm.ADMM.Inv_bounded`、`Algorithm.ADMM.Scheme`、`Algorithm.Nesterov.NesterovAccelerationFirst`、`Algorithm.Nesterov.NesterovAccelerationSecond`、`Algorithm.ProximalGradient`、`Convex.ImageSubgradientClosed`、`Differential.Subdifferential` |
| L8 (3) | `Algorithm.ADMM.Lemma`、`Algorithm.LASSO`、`Function.KL` |
| L9 (2) | `Algorithm.ADMM.Theroem_converge`、`Algorithm.BCD.Scheme` |
| L10 (1) | `Algorithm.BCD.Convergence` |
| 聚合（最后） | 5 个领域聚合文件（`Algorithm`、`Convex`、`Differential`、`Function`、`Optimality`）与 `Optlib.lean` |

迁移时以文件头实际 import 为准；如果发现层表与 import 不一致，先修正任务文档和层表再继续，不在代码里绕圈。

## 4. 任务拆分

任务文件在开工时按 [`docs/tasks/README.md`](tasks/README.md) 的模板创建，一个任务一个文件；结果、验证命令、未验证项和声明差异随任务提交一并记录。

| 任务 | 阶段 | 范围 | 依赖 |
| --- | --- | --- | --- |
| `00-baseline.md` | 0 | 冻结 v4.13.0 基线归档与构建记录 | — |
| `01-toolchain.md` | 1 | 清理分支旧源码；切到 v4.36.0 工具链与依赖；本地共享 mathlib；依赖解析 | 00 |
| `02-imports.md` | 2 | 目标版本模块路径/import/命名空间基线核对；逐层重建时的公共 API 发现 | 01 |
| `03-differential.md` | 3 | `Optlib/Differential/` 模块按层重建 | 02 |
| `04-function.md` | 3 | `Optlib/Function/` 模块按层重建 | 02 |
| `05-convex.md` | 3 | `Optlib/Convex/` 模块按层重建 | 02 |
| `06-optimality.md` | 3 | `Optlib/Optimality/` 模块按层重建 | 02 |
| `07-algorithm.md` | 3 | `Optlib/Algorithm/` 模块按层重建 | 02 |
| `08-full-build.md` | 4 | 聚合文件、`Optlib.lean`、全量构建、声明差异与扫描 | 03–07 |
| `09-review-release.md` | 5 | doc-gen4 核对、状态更新、恢复 git 依赖与 manifest、独立复核和 PR | 08 |

## 5. 三条最容易出错的地方

### 声明漂移

`4.13 → 4.36` 跨越 23 个 minor 版本，Mathlib 的类型类、命名空间、隐式参数和 simp 集合都有调整。每层完成后对照 `$HOME/lean/optlib-ref-v4.13.0` 检查声明符号和签名；任何声明行变化都记录 before/after 和 API 原因，不允许顺手改结论或增加假设。

### 用 `sorry`、公理或删声明换绿色构建

旧 `upgrade/lean-4.29.1` 正是用 64 处 `sorry` 让整库“编过”。迁移期间任何模块都要确认活跃 `sorry` 为 0、没有新增 `axiom`/`unsafe`/`native_decide`，且没有删掉或注释声明。`lake build` 成功本身不能作为通过标准。分支重建期间旧源码不在工作树，不代表最终可以少文件或少声明；`08-full-build` 必须以声明清单对比通过收口。

### 模块系统与工具链差异

4.36 起 Mathlib 采用新模块系统，`import Mathlib` 的文件会出现建议加 `module` 的 warning（见 `$HOME/lean/README.md`）。阶段 5 曾确认未加 `module` 也可全量构建通过；任务 10 已为 42 个 Lean 文件补齐 `module`/`public import`/`@[expose] public section` 并将 warning 清零。旧 doc-gen4 锁定提交 `c2156be...` 与 Lean v4.36.0 不兼容的问题已由任务 11 解决：升级到 doc-gen4 `v4.36.0`（`b3ed25bf7905565f793c47f2a13737d742d96f14`）并成功生成 `Optlib:docs`；`lakefile.lean` 的 `CI_BUILD` 条件仍是可选本地文档构建入口，不影响默认 `lake build`。

**已知改名线索（来自旧 4.29.1 提交，全部需在 4.36 复核）**：`Mathlib.Analysis.InnerProductSpace.Dual`、`Mathlib.LinearAlgebra.FiniteDimensional`、`Mathlib.Data.Matrix.Rank`、`Mathlib.Data.Real.EReal` 等模块改名；`Basis.constrL → Module.Basis.constrL`、`Filter.Tendsto.prod_mk_nhds → prodMk_nhds`、`LinearOrderedRing → [Ring] [LinearOrder] [IsStrictOrderedRing]`、`not_le_of_lt → not_le_of_gt`、`∑ i in → ∑ i ∈`；`sInf_le_sInf_of_forall_exists_le` 需重写。后续版本可能又改过，只能作起点。

**已在 4.36 的本地实验中确认的差异（供各层参考，仍需逐文件复验）**：

- `Basis.*` 大量定理移到 `Module.Basis.*`；`PiLp` 通过 `WithLp.toLp/ofLp`、`WithLp.linearEquiv`、`WithLp.ofLp_sum` 处理。
- `HasFDerivAtFilter` / `HasDerivAtFilter` 改为 `Filter (E × E)` / `Filter (𝕜 × 𝕜)` 的形状；`HasFDerivAtFilter.comp_hasFDerivAtFilter` 需显式 `Tendsto` 参数（可用 `hL.prodMap (by simp)`）；`HasGradientAtFilter` 仍用 `L ×ˢ pure x`。
- `norm_pos_iff'` 在 4.36 是 multiplicative 版本（`a ≠ 1`）；加法群用 `norm_pos_iff`。
- `mul_le_mul_left` 现在是普通不等式构造；正数消去用 `mul_le_mul_iff_left₀` 等。
- `continuous_finset_sum` 改名 `continuous_finsetSum`；`IsClosedEmbedding` 在 `Topology` 命名空间，`IsClosedMap` 门面为 `Topology.IsClosedEmbedding.isClosedMap`。
- `Set.mem_setOf_eq → Set.mem_ofPred_eq`、`push_neg → push Not`、`dif_pos → dite_eq_left` 等弃用名先记 warning，收尾再清理。

## 6. 待确认事项

- **本地 mathlib 来源（已收口）**：开发期使用共享 `$HOME/lean/mathlib4`；阶段 5 已恢复 `require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"` 与 git 型 `lake-manifest.json`（rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），`lake build` 通过；最终 diff 不含 path 依赖。
- **`module` 关键字（已清理）**：42 个 Lean 文件已全部改为 `module` + `public import` + `@[expose] public section`；v4.36.0 全量构建通过，module-system 建议与弃用 warning 已清零，详见 `docs/tasks/10-warnings.md`。
- **doc-gen4 兼容性（已解决）**：锁定提交已升级为 doc-gen4 `v4.36.0` 对应提交 `b3ed25bf7905565f793c47f2a13737d742d96f14`；`lake -Kenv=CI_BUILD --reconfigure build Optlib:docs` 生成 `.lake/build/doc/index.html` 与完整 42 个 Optlib 模块页面，默认 `lake build` 5700 jobs / 0 error / 0 warning；详见 `docs/tasks/11-docgen4.md`。
- **单模块构建目标名（已验证）**：各领域任务的 `lake env lean` / `lake build Optlib.<Module>` 目标已验证，详见 `docs/tasks/02-08`。

## 7. 验证与不改变结论的证据

本地验证入口（不使用 GitHub CI）：

```sh
lake env lean Optlib/Path/File.lean       # 单模块
lake build Optlib.<Module>                # 单目标（若目标名可用）
lake build                                # 全量
grep -rnE '(^|[^A-Za-z_])(sorry|admit)([^A-Za-z_]|$)' Optlib --include='*.lean'
grep -rnE '^\s*(axiom|unsafe)\b|native_decide' Optlib --include='*.lean'
git diff --unified=0 main -- Optlib \
  | grep -E '^[+-].*(theorem|lemma|def|structure|class|instance|abbrev|axiom)\b'
```

`lake exe cache get` 只在依赖切换后首次需要时执行；`lake exe lint-style` 缺 `scripts/nolints-style.txt` 时按空例外表处理。最终验收必须同时满足：

1. 外部归档 `$HOME/lean/optlib-ref-v4.13.0` 与 `main` 保持不动；全部 36 个领域模块、5 个聚合文件和 `Optlib.lean` 已回到迁移分支且可解析。
2. 每个任务有 `lake env lean` / `lake build` 实际结果；全量 `lake build` 0 error，warning 变化有说明。
3. 活跃 `sorry` 为 0，无 `admit`、新增 `axiom`、`unsafe`、`native_decide`；构建日志无 `declaration uses 'sorry'`。
4. 声明差异逐条对照 `main`（或归档）记录，签名变化有 before/after 和 API 原因，未放宽定理。
5. `lakefile.lean` 与 `lake-manifest.json` 已恢复成可复现的 git mathlib v4.36.0 依赖；不提交 `.lake/`、临时 path 配置或 `.github/workflows/`。
6. PR 由未参与开发、未继承开发对话的 Agent 或人复核；不直接推 `main`，不自审自合。
