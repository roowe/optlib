# 阶段 4 · 聚合文件、全量构建与声明扫描

## 范围与依赖

依赖 `03-differential.md`–`07-algorithm.md`。恢复 5 个领域聚合文件（`Optlib/Algorithm.lean`、`Convex.lean`、`Differential.lean`、`Function.lean`、`Optimality.lean`）和根 `Optlib.lean`，执行全量 `lake build`、文件/声明差异核对与禁词扫描。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-aggregates"
lake build > /tmp/full-build.log 2>&1
grep -c "error" /tmp/full-build.log
grep -rnE '(^|[^A-Za-z0-9_])(sorry|admit)([^A-Za-z0-9_]|$)|^[[:space:]]*(axiom|unsafe)\b|native_decide' Optlib Optlib.lean --include='*.lean'
```

通过条件：全量构建退出码 0、日志无 `error`；6 个聚合/根文件与归档逐字节一致；42 个 Lean 文件齐全；活跃禁用词为 0；声明名称差异逐项有说明。

## 实现与观察

- 在从最新 `origin/upgrade/lean-4.36.0`（`95dd7ae`）切出的 `codex/lean-4.36-aggregates` worktree 中恢复 6 个文件，均与 `$HOME/lean/optlib-ref-v4.13.0` 归档 `cmp` 一致。
- `/tmp/full-build.log`：`Build completed successfully (5700 jobs)`，退出码 0，日志中 `error` 计数为 0；warning 主要为 mathlib module-system 建议和弃用名提示（如 `push_neg`、`Set.mem_setOf`、unused simp args）。
- 文件核对：`Optlib` 下 36 个领域模块 + 5 个聚合文件 + 根 `Optlib.lean` 共 42 个 Lean 文件全部存在；`Optlib/Convex.lean` 保持归档原样（归档本身未 import `FiniteDimensionalConvexFunctionsLocallyLipschitz`）。
- 禁词扫描：唯一命中为 `Optlib/Function/KL.lean` 第 579–586 行注释块中的 4 个旧 `sorry` 文本，属非活跃注释；活跃禁用词为 0。
- 声明名核对：使用与 `09-review-release.md` 相同的顶层声明提取正则（覆盖属性、`private`、`instance` 等）为归档 811、当前 812；唯一差异为 `Optlib/Optimality/Constrained_Problem.lean` 在 L3 已加入的辅助引理 `proj_toEuclideanLin_apply`，无缺失、无改名；详细声明头对照见 [`docs/declaration-differences.md`](../declaration-differences.md)。

## 未验证项与差异

- 声明差异：`proj_toEuclideanLin_apply` 为新增辅助引理，用于适配 v4.36 `Matrix.toEuclideanLin`/`EuclideanSpace.proj` 的应用引理；不改变既有定理陈述。
- doc-gen4、最终 git mathlib 依赖/manifest 恢复已由后续任务 09–11 完成；按任务 12 规则只保证 `upgrade/lean-4.36.0` 可用，不向 `main` 收口。
