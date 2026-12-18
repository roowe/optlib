# 阶段 3 · Convex 领域模块重建

## 范围与依赖

依赖 `02-imports.md`。重建 `Optlib/Convex/` 下 10 个模块：L0 `BanachSubgradient.lean`、`ConicCaratheodory.lean`；L1 `ClosedCone.lean`、`FiniteDimensionalConvexFunctionsLocallyLipschitz.lean`；L2 `ConvexFunction.lean`、`Farkas.lean`；L3 `QuasiConvexFirstOrder.lean`、`Subgradient.lean`；L5 `StronglyConvex.lean`；L7 `ImageSubgradientClosed.lean`。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-<layer>"
lake env lean Optlib/Convex/<Module>.lean
lake build Optlib.Convex.BanachSubgradient Optlib.Convex.ConicCaratheodory Optlib.Convex.ClosedCone \
  Optlib.Convex.FiniteDimensionalConvexFunctionsLocallyLipschitz Optlib.Convex.ConvexFunction \
  Optlib.Convex.Farkas Optlib.Convex.QuasiConvexFirstOrder Optlib.Convex.Subgradient \
  Optlib.Convex.StronglyConvex Optlib.Convex.ImageSubgradientClosed
```

通过条件：10 个模块全部构建通过；活跃禁用词为 0；声明名与归档一致。

## 实现与观察

- 10 个模块按 L0、L1、L2、L3、L5、L7 逐层重建并合入主线；验证日志见 `/tmp/BanachSubgradient.lean.log`、`/tmp/ConicCaratheodory.lean.log`、`/tmp/ClosedCone.lean.log`、`/tmp/FiniteDimensionalConvexFunctionsLocallyLipschitz.lean.log`、`/tmp/farkas.log`、`/tmp/L3-build.log`、`/tmp/L5-build.log`、`/tmp/L7-ImageSubgradientClosed.log`、`/tmp/L7-build.log`。
- 主要适配为 `WithLp` / `Metric` / `Filter` / 有限维连续性 API 在 4.36 的签名差异；未更改数学结论。
- 归档 `Optlib/Convex.lean` 本身未 import `FiniteDimensionalConvexFunctionsLocallyLipschitz`；本任务保持归档聚合文件原样，同时该模块由 `lake build` 的库目标单独构建通过。
- 声明名与归档核对无缺失；活跃禁用词为 0。

## 未验证项与差异

- `FiniteDimensionalConvexFunctionsLocallyLipschitz` 未进入聚合 import 是归档原有结构，未擅自改动。
- 签名级差异统一在 `09-review-release.md` 核对。
