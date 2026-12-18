# 阶段 5 · 文档核对、收口配置与独立复核

## 范围与依赖

依赖 `08-full-build.md`，从最新 `upgrade/lean-4.36.0`（`038c758`）切出 `codex/lean-4.36-release` worktree。范围：核对 doc-gen4 锁定提交与 Lean v4.36.0 的兼容性；更新 README/迁移计划/任务索引状态；核对最终声明差异；在任务 09 已完成 `lakefile.lean` 的 git `v4.36.0` mathlib 依赖与 git 型 `lake-manifest.json` 的恢复及开发期 path 配置清理；执行最终验证并提交独立复核与 PR；按现行规则不再向 `main` 收口。不改动 `Optlib` 数学内容。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-release"
# 文档构建核对（在隔离副本中测试，如失败保留原始错误与结论）
lake -Kenv=CI_BUILD clean
lake -Kenv=CI_BUILD --reconfigure update
lake -Kenv=CI_BUILD --reconfigure build Optlib:docs
# 主构建与静态扫描
lake build > /tmp/release-build.log 2>&1
grep -c "error" /tmp/release-build.log
grep -rnE '(^|[^A-Za-z0-9_])(sorry|admit)([^A-Za-z0-9_]|$)|^[[:space:]]*(axiom|unsafe)\b|native_decide' Optlib Optlib.lean --include='*.lean'
# 收口配置核对
grep -n 'require mathlib\|require «doc-gen4»\|CI_BUILD' lakefile.lean
python3 -c 'import json; m=json.load(open("lake-manifest.json")); print([p for p in m["packages"] if p["name"]=="mathlib"])'
git diff --stat origin/upgrade/lean-4.36.0..HEAD
```

通过条件：doc-gen4 有实测结论（兼容则记录构建结果，不兼容则记录错误且不影响主构建）；`lake build` 退出码 0、0 error；活跃禁用词为 0；`lakefile.lean` 与 `lake-manifest.json` 仅保留 git mathlib v4.36.0 依赖（无 `../mathlib4` path 依赖）；README/计划/任务状态一致；所有代码与文档改动经干净子 Agent 只读复核通过，不直接推送 `main`。

## 实现与观察

- **doc-gen4 核对**：在隔离副本 `/home/roowe/lean/scratch-docgen-test` 中执行 `lake -Kenv=CI_BUILD clean`、`lake -Kenv=CI_BUILD --reconfigure update`；拉取 `c2156beadb1a4d049ff3b19fe396c5403025aac5` 后在解析 doc-gen4 的 `lakefile.lean` 阶段失败（exit 1），错误包括 `Invalid field trimRight`、`Invalid field dropRight`、`Invalid field bindSync`、`Invalid field bindAsync`、`Invalid field facet`、`Unknown identifier BuildJob.mixArray`，最终 `package configuration has errors`。结论：锁定提交不兼容 Lean v4.36.0，`CI_BUILD` 本地文档入口不可用；不修改锁定提交，不影响默认 `lake build`。
- **收口依赖**：`lakefile.lean` 的 mathlib 已恢复为 `require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"`；`lake-manifest.json` 的 mathlib 条目为 git 类型，URL `https://github.com/leanprover-community/mathlib4`、`rev fc4f59e577feb1a4956671bc04ac18aaaf8cd842`、`inputRev v4.36.0`，已移除 `../mathlib4` path 条目。验证时仅在本地 `.lake/packages/mathlib` 指向共享缓存仓库（不提交），`lake --reconfigure env lean Optlib.lean` 退出码 0。
- **最终构建**：`lake build` 在收口 git 配置下通过，日志 `/tmp/release-build.log` 为 `Build completed successfully (5700 jobs)`，退出码 0，`grep -c error` 为 0，`declaration uses 'sorry'` 为 0。
- **静态扫描**：活跃 `sorry`/`admit`/`axiom`/`unsafe`/`native_decide` 为 0；`Optlib/Function/KL.lean` 第 579/581/585/586 行仍为归档原有注释内 `sorry` 文本，非活跃。
- **声明差异**：对照归档 42 个 Lean 文件，归档 811 个顶层声明、当前 812 个；归档声明名全部保留（无删除、无改名）。`Optlib/Differential/Lemmas.lean :: instIsBoundedLinearMapL2equiv` 因 v4.36 中 `IsBoundedLinearMap` 不再是 typeclass，由 `instance` 改为同名 `lemma`；`Optlib/Optimality/Constrained_Problem.lean` 新增唯一辅助引理 `proj_toEuclideanLin_apply`。其余声明头差异为 `inner` 显式 `ℝ` 参数、`WithLp` 乘积包装 API、`Metric.infEDist`、`∑ i ∈`、类声明 `where`、4.36 类型类拆分及显式类型标注适配；逐条 before/after 见 [`docs/declaration-differences.md`](../declaration-differences.md)。
- **状态更新**：README 增加迁移状态；迁移计划第 5/6 节更新 doc-gen4、依赖、module 关键字与构建目标结论；任务索引将 09 标为完成。
- **无 CI 与清理**：未恢复 `.github/workflows/`；未提交 `.lake/`、`lake-packages/`、`build/`；未改动 `Optlib` 数学内容。最终 PR 需由未参与开发的干净子 Agent 只读复核通过后合并。

## 未验证项与差异

- doc-gen4 `c2156be` 不兼容 Lean v4.36.0，未生成 `Optlib:docs`；后续任务 11 已升级到 v4.36.0 并成功生成文档。
- 4.36 的 module-system 建议与弃用 warning 已在后续任务 10 清零；不影响构建与声明语义。
- 按用户确认，无需向 `optsuite/optlib` 提上游 PR。
- 本 PR 已由独立复核通过并合并到 `upgrade/lean-4.36.0`；按用户确认，后续只保证 `upgrade/lean-4.36.0` 可用，不向 `main` 提交收口 PR。
