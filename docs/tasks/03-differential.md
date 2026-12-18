# 阶段 3 · Differential 领域模块重建

## 范围与依赖

依赖 `02-imports.md`。重建 `Optlib/Differential/` 下 4 个模块：`Calculation.lean`（L0）、`Lemmas.lean`（L1）、`GradientDiv.lean`（L3）、`Subdifferential.lean`（L7）。语义基线为 `$HOME/lean/optlib-ref-v4.13.0/Optlib/Differential/`。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-<layer>"
lake env lean Optlib/Differential/Calculation.lean
lake env lean Optlib/Differential/Lemmas.lean
lake env lean Optlib/Differential/GradientDiv.lean
lake env lean Optlib/Differential/Subdifferential.lean
lake build Optlib.Differential.Calculation Optlib.Differential.Lemmas Optlib.Differential.GradientDiv Optlib.Differential.Subdifferential
```

通过条件：4 个文件分别通过单文件/层构建；活跃禁用词扫描为空；声明名与 v4.13.0 归档一致，不改数学结论。

## 实现与观察

- `Calculation.lean`、`Lemmas.lean`、`GradientDiv.lean`、`Subdifferential.lean` 均按 L0/L1/L3/L7 顺序重建并合入迁移主线；对应日志见 `/tmp/Calculation.lean.log`、`/tmp/L1-build-for-L2.log`、`/tmp/GradientDiv3.log`、`/tmp/L7-Subdifferential.log`、`/tmp/L7-build.log`。
- 主要适配为 `WithLp` 的 `E × F` 投影/内积/范数 API、旧 `∑ in` 记号和若干 4.36 名称变化；结论和定理陈述保持归档语义。
- 4 个文件声明名核对无缺失、无改名；活跃 `sorry`/`admit`/`axiom`/`unsafe`/`native_decide` 为 0。

## 未验证项与差异

- 签名级 before/after 差异未逐条列入本文件，统一在 `09-review-release.md` 的最终声明差异清单中核对。
- 弃用 warning 暂未清理。
