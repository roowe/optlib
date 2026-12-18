# 阶段 3 · Function 领域模块重建

## 范围与依赖

依赖 `02-imports.md`。重建 `Optlib/Function/` 下 5 个模块：`L1Space.lean`、`MinimaClosedFunction.lean`（L0）、`Lsmooth.lean`（L4）、`Proximal.lean`（L6）、`KL.lean`（L8）。基线为归档 `$HOME/lean/optlib-ref-v4.13.0/Optlib/Function/`。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-<layer>"
lake env lean Optlib/Function/L1Space.lean
lake env lean Optlib/Function/MinimaClosedFunction.lean
lake env lean Optlib/Function/Lsmooth.lean
lake env lean Optlib/Function/Proximal.lean
lake env lean Optlib/Function/KL.lean
lake build Optlib.Function.L1Space Optlib.Function.MinimaClosedFunction Optlib.Function.Lsmooth Optlib.Function.Proximal Optlib.Function.KL
```

通过条件：5 个模块构建通过；活跃禁用词为 0；声明名与归档一致。

## 实现与观察

- 5 个模块按 L0/L4/L6/L8 顺序重建并合入迁移主线；关键日志：`/tmp/L1Space.lean.log`、`/tmp/L4-Ls*.log`、`/tmp/L6-Prox.log`、`/tmp/L8-KL.log`、`/tmp/L8-build.log`。
- 适配点包括 `WithLp` / `Metric` / `Filter` API 改名、`∑ in` → `∑ ∈` 以及局部证明重排；未放宽定理或增加假设。
- `KL.lean` 第 579/581/585/586 行仍有归档原有的 4 处注释内 `sorry`，不属于活跃证明；活跃禁用词扫描为 0。
- 声明名与归档核对一致。

## 未验证项与差异

- 注释中的旧 `sorry` 文本保留，未影响构建；最终扫描按活跃禁用词口径记录。
- 签名级差异留待 `09-review-release.md` 统一核对。
