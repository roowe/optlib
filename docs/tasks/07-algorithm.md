# 阶段 3 · Algorithm 领域模块重建

## 范围与依赖

依赖 `02-imports.md`。重建 `Optlib/Algorithm/` 下 14 个模块，覆盖 GD、Nesterov、SubgradientMethod、ProximalGradient、LASSO、ADMM（4 个）和 BCD（2 个），按 L4–L10 逐层推进。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-<layer>"
lake env lean Optlib/Algorithm/<Path>.lean
lake build Optlib.Algorithm.ADMM.Inv_bounded Optlib.Algorithm.ADMM.Scheme \
  Optlib.Algorithm.ADMM.Lemma Optlib.Algorithm.ADMM.Theroem_converge \
  Optlib.Algorithm.BCD.Scheme Optlib.Algorithm.BCD.Convergence \
  Optlib.Algorithm.GD.GradientDescent Optlib.Algorithm.GD.GradientDescentStronglyConvex \
  Optlib.Algorithm.LASSO Optlib.Algorithm.Nesterov.NesterovSmooth
```

通过条件：14 个模块全部通过对应层 `lake env lean` / `lake build`；活跃禁用词为 0；声明名与归档一致。

## 实现与观察

- 重建顺序与合入对应 L4–L10：SubgradientMethod（L4）、GD/NesterovSmooth（L5）、GDStronglyConvex/ProximalGradient（L6/L7）、ADMM/Inv_bounded·Scheme·Lemma·Theroem_converge、LASSO、NesterovAccelerationFirst/Second（L7–L9）、BCD/Scheme（L9）、BCD/Convergence（L10）。
- 关键适配包括 `WithLp` 投影与范数 API、`Filter.Tendsto`/`mapClusterPt`、`Metric` 命名空间、`mul_le_mul_iff_of_pos_left`、`WithLp.prod_norm_eq_of_L2`、`MapClusterPt.tendsto_subseq`，以及把旧 `induction'` 改为标准 `induction` 分支。
- 每层完成后均执行过活跃禁用词扫描与声明名对照；L10 声明名与归档完全一致（23 个顶层声明），L9/L8 声明名一致。
- 关键日志见 `/tmp/L4-*.log` 至 `/tmp/L10-*.log`、`/tmp/L7-*.log`、`/tmp/L8-*.log`、`/tmp/L9-*.log`、`/tmp/L10-build.log`。

## 未验证项与差异

- 上述 `lake build` 命令中的目标名以各层实际已执行日志为准；完整全量构建由 `08-full-build.md` 验证。
- 签名级差异留待最终声明清单统一核对。
