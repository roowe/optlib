# 阶段 2 · 导入、模块路径与声明层适配

## 范围与依赖

依赖 `01-toolchain.md`。核对 v4.13.0 → v4.36.0 的模块路径、import、命名空间和公共 API 差异，作为 03–07 各领域层重建的共同基线；不单独改动 `Optlib` 源码。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-<layer>"
lake env lean Optlib/<Path>/<File>.lean
grep -rnE '(^|[^A-Za-z0-9_])(sorry|admit)([^A-Za-z0-9_]|$)|^[[:space:]]*(axiom|unsafe)\b|native_decide' Optlib --include='*.lean'
```

通过条件：模块路径和外部声明名能在 v4.36.0 下解析；每个领域模块可用 `lake env lean` 单独验证；不使用禁用词或放宽编译配置。

## 实现与观察

- 保留 v4.13.0 归档的 36 个领域模块路径、5 个领域聚合文件和 `Optlib.lean` 结构；没有恢复 `.github/workflows/`。
- 未给 `Optlib` 文件批量添加 `module` 关键字；v4.36.0 下仅出现 mathlib module-system 的 warning，文件可正常构建，留待收口阶段再评估是否清理。
- 实际逐层确认并复用的 API 适配包括：`∑ i in` → `∑ i ∈`；`EMetric.infEdist*` → `Metric.infEDist*`；`WithLp 2 (E × F)` 改为结构投影/构造（`WithLp.fst`、`WithLp.snd`、`WithLp.toLp`、`WithLp.toLp_sub` 等）；`ContDiff.differentiable` 的 `n ≠ 0` 参数；`Metric.isClosed_closedBall`；`Filter.not_bddBelow_of_tendsto_atBot`；`mul_le_mul_iff_of_pos_left` / `mul_lt_mul_iff_of_pos_left` 等 4.36 名称与签名。
- 后续层实际编译日志按层保存在 `/tmp/L*-*.log`；每个 PR 均记录 `lake build` 或 `lake env lean` 结果。

## 未验证项与差异

- 未批量清理弃用 warning（如 `push_neg`、`Set.mem_setOf`、unused simp args），它们不阻塞构建，留待 `09-review-release.md` 统一评估。
- 未在本任务单独生成完整声明清单；逐文件声明名核对在各领域任务与 `08-full-build.md` 中记录。
