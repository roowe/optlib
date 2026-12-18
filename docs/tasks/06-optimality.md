# 阶段 3 · Optimality 领域模块重建

## 范围与依赖

依赖 `02-imports.md`。重建 `Optlib/Optimality/` 下 3 个模块：`Weak_Duality.lean`（L4）、`Constrained_Problem.lean`、`OptimalityConditionOfUnconstrainedProblem.lean`（L3）。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-<layer>"
lake env lean Optlib/Optimality/Weak_Duality.lean
lake env lean Optlib/Optimality/Constrained_Problem.lean
lake env lean Optlib/Optimality/OptimalityConditionOfUnconstrainedProblem.lean
lake build Optlib.Optimality.Weak_Duality Optlib.Optimality.Constrained_Problem Optlib.Optimality.OptimalityConditionOfUnconstrainedProblem
```

通过条件：3 个模块构建通过；活跃禁用词为 0；声明集合相对归档的差异必须记录并说明原因。

## 实现与观察

- 3 个模块按 L3/L4 重建并合入主线；日志见 `/tmp/Constrained_Problem*.log`、`/tmp/L3-build.log`、`/tmp/L4-WD*.log`、`/tmp/L4-build.log`。
- `Constrained_Problem.lean` 增加了一个适配辅助引理 `proj_toEuclideanLin_apply`，用于重写 `EuclideanSpace.proj` 与 `Matrix.toEuclideanLin` 在 v4.36 的投影/应用表达式；原归档证明直接依赖旧 `Matrix.toEuclideanLin_apply` 简化。
- 其他声明名与归档一致；无删除、无改名、无新增公理；活跃禁用词为 0。

## 未验证项与差异

- 声明差异：仅 `Optlib/Optimality/Constrained_Problem.lean` 多出辅助引理 `proj_toEuclideanLin_apply`（实现细节，不改变任何既有定理陈述）。
- 签名级差异留待最终声明清单核对。
