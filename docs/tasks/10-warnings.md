# 阶段 6 · 清理 v4.36 模块系统与弃用 warning

## 范围与依赖

依赖 `09-review-release.md`，从最新 `origin/upgrade/lean-4.36.0` 切出 `codex/lean-4.36-warnings` worktree。范围：清理 Lean v4.36.0 全量 `lake build` 中 Optlib 源文件的模块系统建议（`module`）与弃用 API warning；不改变任何既有定理陈述、证明结论或公理集合，不全局关闭 linter/放宽 `maxHeartbeats`/打开 `autoImplicit`。不向 `optsuite/optlib` 提上游 PR。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-warnings"
lake build > /tmp/warnings-build.log 2>&1
grep -c "warning:" /tmp/warnings-build.log
grep -c "error" /tmp/warnings-build.log
grep -rnE '(^|[^A-Za-z0-9_])(sorry|admit)([^A-Za-z0-9_]|$)|^[[:space:]]*(axiom|unsafe)\b|native_decide' Optlib Optlib.lean --include='*.lean'
```

通过条件：`lake build` 退出码 0、0 error；Optlib 源文件不再产生 module-system 建议和弃用 warning（构建日志 warning 计数为 0，或仅剩经说明的非 Optlib/工具链固有提示）；活跃禁用词为 0；声明名与当前 `main` 一致（仅允许已记录的 `proj_toEuclideanLin_apply` 与 `instIsBoundedLinearMapL2equiv`）。

## 实现与观察

- **模块系统**：42 个 Lean 文件（36 个领域模块 + 5 个聚合文件 + `Optlib.lean`）全部加入 `module`；所有导入改为 `public import`；含声明的文件在导入后加入 `@[expose] public section`，纯聚合/根文件无 section。`lake build` 报 3 个因私有传递导入缺失常量的文件后，补 `public import`：`Optlib/Convex/ImageSubgradientClosed.lean` 补 `Mathlib.Algebra.Order.Group.Pointwise.Bounds`，`Optlib/Function/KL.lean` 补 `Mathlib.Analysis.Calculus.ContDiff.Operations`，`Optlib/Algorithm/LASSO.lean` 补 `Mathlib.Basic.Real.Basic` 并在 `linear_gradient` 证明补 `rw [abs_zero]`。
- **弃用 API**：`Set.mem_setOf_eq/mem_setOf_eq → mem_ofPred_eq`、`Set.mem_setOf/mem_setOf → mem_ofPred`、`push_neg → push Not`、`ContinuousLinearMap.coe_sub' → FunLike.coe_sub`、`ContinuousLinearMap.coe_comp' → ContinuousLinearMap.coe_comp`、`Fin.coe_castSucc → Fin.val_castSucc`、`not_lt_zero' → not_lt_zero`、`IsMinOn.localize → IsMinOn.isLocalMinOn`、`dif_pos → dite_eq_left`、`if_neg → ite_eq_right`、结构体 `:=` 改 `where`；`PNat.one_le` 场景改用 `n.pos`。
- **linter/unused 清理**：逐文件移除未使用的 simp 参数、`unfold`、`try rfl` 及重复的 `Setting` 类型类参数；将两处 `contrapose!` 改为直接反证；`Constrained_Problem.lean` 的 `LICQ_strictfderiv_Ax_elem` 收尾改用 `all_goals simp only [...]` 后补 `rfl`；`BCD/Convergence.lean` 的 `simpa [BCD.z] using ...` 改为 `simp [BCD.z]`。
- **未使用 section 变量**：按 linter 提示在 6 个声明前加 `omit ... in`：`LocallyLipschitz_of_LocallyUpperBounded`（`[FiniteDimensional ℝ α]`）、`Quasiconvex_first_order_condition_right`（`[CompleteSpace E]`）、`IsMinOn.of_isCompact_preimage` 与 `IsCompact_isMinOn_of_isCompact_preimage`（`[DenselyOrdered F]`）、`prox_set_compact_of_lowersemi` 与 `prox_well_define`（`[InnerProductSpace ℝ E] [CompleteSpace E]`）。
- **验证结果**：`/tmp/warnings-build.log` 为 `Build completed successfully (5700 jobs)`，退出码 0，`warning:` 计数 0，`error:` 计数 0；构建日志仅余 `HasFDerivAtFilter.isLittleO` 与 `rwa` 的 info 级建议，不是 warning。禁词扫描命中 4 处均在 `Optlib/Function/KL.lean` 原有注释块（583/585/589/590 行），活跃禁用词为 0。声明名对照 `main`：归档/主线 811，当前 812；唯一新增为 `Optlib/Optimality/Constrained_Problem.lean :: proj_toEuclideanLin_apply`，无删除、无改名。
- **上游 PR**：已从 `docs/migration-plan.md` 待确认事项与 `docs/tasks/09-review-release.md` 记录中删除“向 `optsuite/optlib` 提上游 PR（待确认）”。

## 未验证项与差异

- 6 个 `omit ... in` 声明移除了未使用的类型类参数（如上），命题语义与证明结论不变，但这些声明的参数列表相对 `main` 变短；已逐项记录，无新增公理、无 `sorry`。
- doc-gen4 升级与 `Optlib:docs` 生成尚未在本任务处理，留给独立任务 `11-docgen4.md`。
- 未向 `optsuite/optlib` 提上游 PR（用户已确认不需要）。
