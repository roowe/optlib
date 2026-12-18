# Testing

## 裁决原则

- 语义基线是 `main` 提交 `03124b7` 的声明与证明；目标环境是 `lean-toolchain` v4.36.0 与 mathlib `v4.36.0`。行为与 API 以目标版本实际编译结果为准，不能凭印象批量替换。
- 只有 Lean 编译通过才算通过。活跃 `sorry`、`admit`、新增 `axiom`、`unsafe`、`native_decide` 都不能计为通过；用注释或删除声明换来的成功同样不算。
- 缺样本、模块没跑到、待确认的 API 记为未验证，不记为通过。
- `origin/upgrade/lean-4.29.1` 的构建记录和改名结果只作线索，每项都要在 4.36 重新验证，不能当证据。

## 基线构建与冻结

阶段 0 在独立 worktree 中复验 `main`（v4.13.0）能否完整构建，并保存对照数据。optlib 主目录没有 `.lake`，先按[迁移计划](../migration-plan.md#7-待确认事项)确定缓存来源。在基线 worktree 根目录执行：

```sh
lean --version
lake --version
lake exe cache get
lake build
grep -rnE '(^|[^A-Za-z_])sorry([^A-Za-z_]|$)' Optlib --include='*.lean'
git diff --stat main -- Optlib
```

记录 toolchain 与 mathlib 版本、总耗时、warnings/errors 数、逐模块结果、`sorry` 扫描结果和声明清单快照。基线不绿时先保留失败记录并停下确认，不能把基线问题混进迁移。

## 单模块检查

改完一个模块先单查，再跑依赖它的上层模块：

```sh
lake env lean Optlib/Convex/Farkas.lean
lake build Optlib.Convex.Farkas
```

单文件通过只证明该文件；阶段任务的通过条件以对应模块及依赖它的模块都通过为准。`lake build` 整库或 `lake build Optlib.Convex` 可用于阶段收尾。

## 全量构建与 CI

在工作树根目录执行，与 `.github/workflows/ci.yaml` 保持一致：

```sh
lake exe cache get && lake build
```

全量构建必须 0 error。warning 数及新增类别与基线对照记录；新增 warning 逐项解释，不能整体忽略。需要查最终声明层的绑定与类型时，优先用 `lake env lean` 打开文件并用 `#check`/`#print axioms` 印证，不靠肉眼猜。

## 禁止替代证明扫描

每个涉及证明的任务提交前，对 `Optlib/` 全量扫描并与基线对比：

```sh
grep -rnE '(^|[^A-Za-z_])(sorry|admit)([^A-Za-z_]|$)' Optlib --include='*.lean'
grep -rnE '^\s*(axiom|unsafe)\b|native_decide' Optlib --include='*.lean'
```

基线中 `sorry` 仅出现在 `Optlib/Function/KL.lean` 的注释行，活跃数 0；新增命中必须为 0（命中注释也要在任务文档中说明）。构建日志里出现 `declaration uses 'sorry'` 即失败。

## 声明差异核对

迁移不能悄悄改定理。每次提交前用 diff 找出声明行的变化：

```sh
git diff --unified=0 main -- Optlib \
  | grep -E '^[+-].*(theorem|lemma|def|structure|class|instance|abbrev|axiom)\b'
```

每条变化在任务文档里列出 before/after 与原因。只有 Mathlib API 变化不可避免时才允许改声明文本，且不得放宽结论或增加假设；纯证明体改动不改变声明行。

## 按类型保留证据

| 类型 | 需要保留的证据 |
| --- | --- |
| 基线冻结 | `main` 提交、Lean/mathlib 版本、构建命令与退出码、warning 数、逐模块状态、`sorry` 与声明扫描结果。 |
| 工具链与依赖切换 | `lean-toolchain`、`lakefile.lean`、`lake-manifest.json` 差异；`lean --version`、`lake --version`；依赖解析结果；全模块初始错误清单（文件、错误类别、数量）。 |
| 导入与声明层适配 | 改动模块的 `lake env lean` 结果；错误类别从「未知模块/常量/声明」收敛到「仅证明体错误」的证据；未删除声明的 diff 确认。 |
| 证明重写 | 逐模块的 `lake env lean` 通过记录，`#print axioms` 或扫描确认无新公理/无 `sorry`；before/after 证明要点与声明签名差异清单。 |
| 全量回归与 CI | `lake build` 全量日志摘要、warning 对比、零活跃 `sorry`、声明差异清单、CI 运行结论、可选的 `lake exe lint-style` 与 `Optlib:docs` 构建结果。 |

确定性比较逐值核对。错误信息、warning 变化也要记录类别与数量，不能只写“能编过”。

## 测试入口

| 用途 | 入口 |
| --- | --- |
| 单模块检查 | `lake env lean path/to/File.lean`、`lake build Optlib.<Module>` |
| 全量构建 | `lake build`；CI 为 `lake exe cache get && lake build` |
| 风格检查 | `lake exe lint-style path/to/File.lean`（缺 `scripts/nolints-style.txt` 按空例外） |
| 伪造证明扫描 | 上文 `sorry`/`admit`/`axiom`/`unsafe`/`native_decide` 命令 |
| 声明差异 | `git diff --unified=0 main -- Optlib` + 声明行过滤 |
| 文档构建 | `lake -Kenv=CI_BUILD clean && lake -Kenv=CI_BUILD build Optlib:docs`（仅在文档 CI 任务中验证） |

## 阶段通过条件（摘要）

| 阶段 | 通过条件要点 |
| --- | --- |
| 0 冻结基线 | `main` 在 v4.13.0 下的构建状态、warning、`sorry` 和声明清单有记录；基线不绿已记录并确认。 |
| 1 工具链与依赖 | `lean --version` 为 4.36.0；`lakefile.lean` 与 manifest 指向 mathlib v4.36.0；依赖可解析；全 36 模块初始错误清单完整。 |
| 2 导入与声明层 | 全部模块 import 可解析，无未知模块/未知常量导致的声明层错误；剩余错误仅证明体；未删声明、未加 `sorry`。 |
| 3 分模块证明迁移 | 按依赖层推进，每批模块及其上层 `lake env lean` 通过；活跃 `sorry` 为 0；声明差异逐条记录。 |
| 4 全量回归与 CI | `lake build` 0 error；warning 与基线差异有说明；声明差异复核完成；CI 通过。 |
| 5 文档与复核 | doc-gen4 兼容性有结论；README/计划状态更新；独立复核意见处理完毕，PR 可合并。 |

## 交付前检查

- [ ] 逐任务列出改动模块、验证命令、实际结果和未验证项
- [ ] 无新增活跃 `sorry`、`admit`、`axiom`、`unsafe`、`native_decide`
- [ ] 声明签名差异逐条列出并经复核；没有放宽定理
- [ ] 全量 `lake build` 0 error，warning 变化有记录
- [ ] 没有把旧 `upgrade/lean-4.29.1` 的构建或 `sorry` 结果计作证据
- [ ] 没有提交 `.lake/`、`lake-packages/`、`build/`