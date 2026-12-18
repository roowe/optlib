# Optlib 迁移到 Lean v4.36.0

本计划约束 Optlib 从 Lean v4.13.0（mathlib v4.13.0）升级到 Lean v4.36.0（mathlib v4.36.0）。目标是在不改变 Optlib 既有数学结论和对外声明语义的前提下，让全部模块在新工具链下构建通过。规范见 [Coding](standards/coding.md)、[Git](standards/git.md)、[Testing](standards/testing.md)，任务记录放 [docs/tasks](tasks/README.md)。迁移分支为 `upgrade/lean-4.36.0`。

## 1. 以哪一版为准

| 材料 | 用法 |
| --- | --- |
| 基线 `main` 提交 `03124b75df1422afed0a96e370f0e258589650ba` | 语义基线。`lean-toolchain` 为 `leanprover/lean4:v4.13.0`，mathlib 锁 `v4.13.0`（rev `d7317655e2826dcf1de9a0c138db2775c4bb841`）。定理陈述、假设和现有证明以此为准。 |
| 目标 mathlib4 `v4.36.0`（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`） | 迁移目标。本机共享检出 `$HOME/lean/mathlib4`，`.lake` 已缓存 7.2G 预编译产物；API 以该 checkout 为准。 |
| [`$HOME/lean/README.md`](../../README.md) | 工作区版本决策：生态锁定 4.36（4.37 于 2026-12-14 发布，mathlib 只有 rc2，正式 tag 未出）；共享一份 mathlib，避免每项目各自 `require mathlib from git`。 |
| `origin/upgrade/lean-4.29.1`（`fbc04e5`，2026-06-03） | 历史 WIP，仅作 API 改名线索。它在 `306882b` 把 10 个文件的证明换成 **64 处 `sorry`**（`Lemmas` 21、`ConvexFunction` 15、`Farkas` 9 等）才编译通过。禁止合并或 cherry-pick，也不能把其中结果当证据。 |
| 上游 `optsuite/optlib` | 只读参考；`origin` 指向个人 fork `roowe/optlib`。 |

**基线规模**　36 个领域模块 + 5 个领域聚合文件 + `Optlib.lean`，合计 17,258 行、约 789 个声明、48 个去重 Mathlib import。`main` 上活跃 `sorry` 为 0，`Optlib/Function/KL.lean` 的 4 处 `sorry` 全在注释中。optlib 目录没有 `.lake`，`main` 的 v4.13.0 本机构建尚未复验，列为阶段 0。

## 2. 迁移边界与目录

只改工具链、依赖、导入/模块路径、API 调用及因此必需的证明细节；不改定义和定理的数学内容，不新增公理，不用 `sorry`/`admit` 过关，不删除或注释失败声明。完整规则见 [Coding 规范](standards/coding.md#迁移规则)。

| 目录 | 文件 / 行数 | 内容 |
| --- | --- | --- |
| `Optlib/Differential` | 4 / 2,178 | 梯度、导数、次微分与微分引理 |
| `Optlib/Function` | 5 / 2,117 | L-smooth、proximal、KL、L1Space、极小值存在性 |
| `Optlib/Convex` | 10 / 3,562 | 凸函数、次梯度、锥、Farkas 引理、Carathéodory |
| `Optlib/Optimality` | 3 / 1,886 | 约束优化问题、无约束最优性条件、弱对偶 |
| `Optlib/Algorithm` | 14 / 7,475 | GD、Nesterov、ADMM、BCD、近端梯度、LASSO、次梯度法 |

根文件 `Optlib.lean` 与 5 个领域聚合文件只负责 import。跨目录依赖交错，修复顺序按第 5 节的模块依赖层，不按目录整块推进。

## 3. 三条最容易出错的地方

### 声明漂移

`4.13 → 4.36` 跨越 23 个 minor 版本，Mathlib 的类型类、命名空间、隐式参数和 simp 集合都有调整。机械改名或补 `simp` 时容易把定理改成更弱或不同含义的陈述。每条声明行变化都要在任务文档里列出 before/after 和原因，不允许顺手改结论。

### 用 `sorry`、公理或删声明换绿色构建

旧 `upgrade/lean-4.29.1` 正是用 64 处 `sorry` 让整库“编过”。迁移期间任何模块都要确认活跃 `sorry` 为 0、没有新增 `axiom`/`unsafe`/`native_decide`，且没有删掉或注释声明。`lake build` 成功本身不能作为通过标准。

### 模块系统与工具链差异

4.36 起 Mathlib 采用新模块系统，`import Mathlib` 的文件会出现建议加 `module` 的 warning（见 `$HOME/lean/README.md`）。是否必须给 Optlib 文件加 `module` 需实测，可能影响可见性，不能批量盲加。另外 `docs.yaml` 依赖锁定的 doc-gen4 `c2156be...`，其与 4.36 的兼容性未知；`lakefile.lean` 的 `CI_BUILD` 条件路径不能阻塞主构建。

**已知改名线索（来自旧 4.29.1 提交，全部需在 4.36 复核）**：`Mathlib.Analysis.InnerProductSpace.Dual`、`Mathlib.LinearAlgebra.FiniteDimensional`、`Mathlib.Data.Matrix.Rank`、`Mathlib.Data.Real.EReal` 等模块改名；`Basis.constrL → Module.Basis.constrL`、`Filter.Tendsto.prod_mk_nhds → prodMk_nhds`、`LinearOrderedRing → [Ring] [LinearOrder] [IsStrictOrderedRing]`、`not_le_of_lt → not_le_of_gt`、`∑ i in → ∑ i ∈`；`sInf_le_sInf_of_forall_exists_le` 需重写。后续版本可能又改过，只能作起点。

## 4. 分阶段交付

| 阶段 | 交付内容 | 通过条件 | 任务 |
| --- | --- | --- | --- |
| 0 冻结基线 | 在隔离 worktree 用 v4.13.0 构建 `main`，记录 toolchain、mathlib、warning、`sorry` 与声明清单。 | 基线构建状态有记录；不绿项已确认；后续每项可对照。 | `00-baseline.md` |
| 1 工具链与依赖 | 改 `lean-toolchain`、`lakefile.lean`、`lake-manifest.json` 到 v4.36.0；确定本地共享 mathlib 用法；产出全模块初始错误清单。 | `lean --version` 为 4.36.0；依赖解析成功；36 个领域模块错误按文件、类别、数量列全。 | `01-toolchain.md` |
| 2 导入与声明层 | 只处理模块改名、import、命名空间、弃用别名和声明层错误。 | 全部模块可解析，无未知模块/常量的声明层错误，剩余错误仅证明体；无声明删除。 | `02-imports.md` |
| 3 分模块证明迁移 | 按依赖层 L0–L10 逐批修复证明，逐模块用 `lake env lean` 验证。 | 每个领域目录对应任务完成；活跃 `sorry` 为 0；声明差异逐条记录。 | `03-differential.md` 至 `07-algorithm.md` |
| 4 全量回归与 CI | 全量 `lake build`、声明差异复核、伪造证明扫描、warning 对照、CI。 | 0 error；无新增 `sorry`/公理/`unsafe`/`native_decide`；声明差异复核完毕；CI 通过。 | `08-full-build.md` |
| 5 文档与复核 | 核对 doc-gen4/文档 CI；更新 README 或状态；独立复核并整理 PR。 | 独立复核意见处理完；PR 可合并。 | `09-review-release.md` |

每阶段结束更新对应任务文档；不满足通过条件时只报告进度，不跳阶段。

## 5. 模块依赖与修复顺序

按 `Optlib.*` 实际 import 计算的无依赖层。同层模块互相独立，可并行；上层必须等依赖层通过后再动。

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

## 6. 任务拆分

任务文件在开工时按 [`docs/tasks/README.md`](tasks/README.md) 的模板创建，前置依赖完成后再开始。各领域任务内部按第 5 节的层序执行，同一层内允许并行。

| 任务 | 阶段 | 范围 | 依赖 |
| --- | --- | --- | --- |
| `00-baseline.md` | 0 | 冻结 v4.13.0 基线构建、warning、`sorry` 与声明清单 | — |
| `01-toolchain.md` | 1 | 工具链与依赖切换到 v4.36.0；本地共享 mathlib 方案；初始错误清单 | 00 |
| `02-imports.md` | 2 | 全模块 import/模块路径/弃用别名与声明层错误 | 01 |
| `03-differential.md` | 3 | `Optlib/Differential/` 4 个文件 | 02 |
| `04-function.md` | 3 | `Optlib/Function/` 5 个文件 | 02 |
| `05-convex.md` | 3 | `Optlib/Convex/` 10 个文件 | 02 |
| `06-optimality.md` | 3 | `Optlib/Optimality/` 3 个文件 | 02 |
| `07-algorithm.md` | 3 | `Optlib/Algorithm/` 14 个文件 | 02 |
| `08-full-build.md` | 4 | 全量构建、声明差异、伪造证明扫描、CI | 03–07 |
| `09-review-release.md` | 5 | doc-gen4/文档 CI 核对、状态更新、独立复核与 PR | 08 |

## 7. 待确认事项

- **本地 mathlib 来源**：`$HOME/lean/README.md` 要求共享 `$HOME/lean/mathlib4`、不要每项目 `from git`；但仓库 `lakefile.lean` 用 git 依赖。拟在开发期用共享 path 避免再占约 10G，提交 PR 前恢复 git 依赖并更新 `lake-manifest.json`；Lake 的具体覆盖方式待验证。
- **`module` 关键字**：4.36 是否需要给 `Optlib` 文件加 `module`、加后是否改变作用域/导入可见性，待阶段 1 实测，不批量猜。
- **基线 v4.13.0 构建**：本机已装 v4.13.0 toolchain（1.2G），但 mathlib v4.13.0 的源码与预编译缓存尚未拉取；磁盘剩余 143G，时间与可用 cache 待测。
- **doc-gen4 兼容性**：`c2156beadb1a4d049ff3b19fe396c5403025aac5` 能否配合 Lean 4.36 构建 `Optlib:docs`，待阶段 5 实测。
- **上游 PR**：当前 `origin` 是 `roowe/optlib`；是否向 `optsuite/optlib` 提升级 PR 待用户确认。
- **单模块构建目标名**：`lake build Optlib.Convex.Farkas` 等目标名以阶段 1 实测为准。

## 8. 如何证明迁移没有改变结论

1. 保留基线证据：`00-baseline.md` 记录的 v4.13.0 构建结果、warning、0 活跃 `sorry` 和声明清单。
2. 每个任务提供目标版本下对应模块的 `lake env lean`/`lake build` 结果；阶段 4 提供整库 `lake build` 0 error 的输出摘要。
3. 用[Testing 规范](standards/testing.md#声明差异核对)的 diff 过滤逐一核对声明行；任何声明变化都要有 before/after 与 API 原因，且不得放宽定理。
4. 全量扫描确认没有新增活跃 `sorry`、`admit`、`axiom`、`unsafe`、`native_decide`，构建日志没有 `declaration uses 'sorry'`。
5. CI `lake exe cache get && lake build` 通过，warning 差异有说明；文档构建单列结论。
6. `main` 分支和旧 toolchain 保持不动。迁移只在 `upgrade/lean-4.36.0` 及任务分支进行；未通过复核前不合并，随时可放弃分支回退。

不把旧 `upgrade/lean-4.29.1` 的结果计作证据；不把 `sorry` 编译通过计作通过；未验证项在任务文档里列明。