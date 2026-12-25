# 阶段 9 · 修复最优性与 ADMM 定义

## 范围与依赖

基于 `upgrade/lean-4.36.0@02ca161`，使用 Lean / Mathlib v4.36.0。旧版 `main@03124b7` 已有这五处定义。本任务单独修正数学含义，保留迁移阶段的历史对照记录。

- `Optimality/Constrained_Problem` 修正严格局部极小值的比较方向。
- `Algorithm/ADMM/Scheme` 修正子问题唯一性量词及原问题的最小化范围。
- `Optimality/Weak_Duality` 要求拉格朗日函数在驻点有零梯度，实值对偶问题只接收有限的对偶目标。

## 验证命令与通过条件

```sh
lake build
lake env lean Optlib/Optimality/Constrained_Problem.lean
lake env lean Optlib/Algorithm/ADMM/Scheme.lean
lake env lean Optlib/Optimality/Weak_Duality.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Tests/Optimality.lean
rg -n '\b(sorry|admit|axiom|unsafe|native_decide)\b' Optlib Tests -g '*.lean'
git diff --check
```

全库及回归文件应零错误、零警告。五组回归应能区分修复前后的行为。检查 ADMM、KKT 和弱对偶的证明依赖，确认无新增公理或占位证明。

## 实现与观察

| 声明 | 修复前 | 修复后 |
| --- | --- | --- |
| `Strict_Local_Minimum` | `p.objective point > p.objective y` | 对邻域内其他可行点要求 `p.objective point < p.objective y` |
| `OptProblem.nonempty` | 可行点还须在 `univ` 上最优 | 可行点在 `{z \| A₁ z.1 + A₂ z.2 - b = 0}` 上最优 |
| `Admm_sub_Isunique` | `∃ y, IsMinOn f univ y → x = y` | `∀ y, IsMinOn f univ y → x = y` |
| `KKT_point` | `gradient L x = 0` | `HasGradientAt L 0 x`，排除不可微时的默认零梯度 |
| `dual_problem.domain` | 仅排除 `⊥` | 同时排除 `⊥` 和 `⊤`，保证域内目标转为实数再转回时不变 |

- 三个改动模块单查通过。最终 `lake build` 通过，5700 个任务，0 error / 0 warning。ADMM 收敛定理重新编译通过。
- [10 个回归样例](../../Tests/Optimality.lean)在 `02ca161` 上五组均有失败，修复后全部通过。覆盖正负二次函数、唯一与非唯一极小点、约束 `x + y = 1` 下的二次最小化、光滑与不可微 KKT 情形、空域及有限对偶值。回归文件需单独运行。
- 全库扫描只命中 `Optlib/Function/KL.lean` 的四行旧注释。用 `Lean.collectAxioms` 检查 42 个模块，仅依赖 `propext`、`Classical.choice`、`Quot.sound`。另以 `#print axioms` 核对 `ADMM_Converge_Proof.ADMM_convergence`、两个约束资格条件下的一阶必要条件、`weak_duality'` 和 `optimal_multipliers_solution_dual_problem`，结果一致。

## 未验证项与差异

对比 `02ca161`，编译后 1870 个声明名（含自动生成项）一致。已有定理的声明头未改，使用上述定义的命题含义随之改变。调用者构造 `OptProblem`、`ADMM` 和 `KKT_point` 时需按新条件提供证明。若原问题定义域为空，`dual_objective` 仍为 `⊤`，实值对偶问题的定义域为空。

本次只验证 v4.36.0。未重跑 v4.13.0 构建、下游仓库及文档生成。
