# 阶段 7 · 升级 doc-gen4 并生成 `Optlib:docs`

## 范围与依赖

依赖 `10-warnings.md`，从最新 `origin/upgrade/lean-4.36.0` 切出 `codex/lean-4.36-docgen4` worktree。范围：核对并升级 `lakefile.lean` 中 `CI_BUILD` 条件引入的 `doc-gen4` 锁定提交，使文档工具兼容 Lean v4.36.0，并成功执行 `Optlib:docs` 生成；不修改 `Optlib` 数学内容，不影响默认 `lake build`，不恢复 `.github/workflows`，不向 `optsuite/optlib` 提上游 PR。已知旧锁定提交 `c2156beadb1a4d049ff3b19fe396c5403025aac5` 在解析 doc-gen4 自身 lakefile 时失败，`Optlib:docs` 未生成。

## 验证命令与通过条件

```sh
cd "$HOME/lean/wt-lean-4.36-docgen4"
lake -Kenv=CI_BUILD --reconfigure update
lake -Kenv=CI_BUILD --reconfigure build Optlib:docs
lake build > /tmp/docgen-default-build.log 2>&1
grep -c "^error:" /tmp/docgen-default-build.log
grep -c "warning:" /tmp/docgen-default-build.log
```

通过条件：`CI_BUILD` 配置下 `doc-gen4` 依赖解析与 `Optlib:docs` 构建退出码 0，生成文档目录及 `index.html`；默认 `lake build` 退出码 0、0 error、0 warning；`lakefile.lean` 的 `doc-gen4` 提交与 `lake-manifest.json` 一致；不修改 `Optlib`；任务记录与迁移计划同步更新并经干净子 Agent 只读复核。

## 实现与观察

- **版本升级**：核对 doc-gen4 远端 tag，`v4.36.0` 对应提交 `b3ed25bf7905565f793c47f2a13737d742d96f14`，其 `lean-toolchain` 为 `leanprover/lean4:v4.36.0`、`lakefile.lean` 使用新 `facet`/`Job.async` API；旧锁定提交 `c2156beadb1a4d049ff3b19fe396c5403025aac5` 不再使用。`lakefile.lean` 的 `CI_BUILD` 条件 `doc-gen4` 依赖改为锁定该提交。
- **manifest 更新**：`lake -Kenv=CI_BUILD --reconfigure update` 退出码 0；`lake-manifest.json` 新增 `«doc-gen4»` 及传递依赖 `leansqlite`、`UnicodeBasic`、`BibtexQuery`、`MD4Lean`；`mathlib` 保持 git `v4.36.0`（rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）；`Cli` rev 保持 `50810f72af7618bee62fe9800dc26e806c188703`，inputRev/scope 随 doc-gen4 的 `main` 依赖记录为 `main`。
- **文档构建**：首次 `lake -Kenv=CI_BUILD --reconfigure build Optlib:docs` 在并行 `docInfo` 与 core 文档并行阶段触发 17 个 `resource exhausted (error code: 12, not enough memory)` 失败（日志 `/tmp/docgen-build.log`），但 core 文档（Init/Std/Lake/Lean）和 `api-docs.db` 已写入；随后增量重试同一命令成功（日志 `/tmp/docgen-build2.log`）：`Build completed successfully (11695 jobs)`，退出码 0，0 error。
- **生成结果**：`.lake/build/doc/index.html` 存在（标题 `Index`），共生成 5404 个 HTML 文件，其中 `Optlib/` 下 42 个模块页面齐全（含 5 个聚合与 `Optlib.html`）。
- **默认构建**：`lake build` 在更新 manifest 后仍退出码 0，`Build completed successfully (5700 jobs)`，`error:` 0、`warning:` 0（日志 `/tmp/docgen-default-build.log`）；未修改任何 `Optlib` 源码。
- **状态更新**：任务索引将 `11-docgen4.md` 标为完成；迁移计划更新 `module`、doc-gen4 兼容性结论与最终状态；README 更新迁移记录链接。

## 未验证项与差异

- `lake -Kenv=CI_BUILD --reconfigure` 加载 doc-gen4 自身 `lakefile.lean:274` 时会出现一条上游依赖的弃用 warning（`Lake.Module.leanArts` 已弃用，建议 `elabArts`/`irArts`），不是 Optlib 源文件 warning；`leansqlite` 编译 `sqlite3.c` 也会在 stderr 打印 2 条上游 C warning。默认 `lake build` 不加载 doc-gen4，warning 为 0。
- 文档构建在干净/高并行环境下可能因同时运行 core 文档与大量 `docInfo` 进程触发 Linux `ENOMEM`；本次已通过保留 core 文档缓存后增量重试完成，未修改 doc-gen4 上游或引入 CI。若需完全干净重建，建议降低并行或增加可用内存。
- 未恢复 `.github/workflows`；未提交 `.lake/`；未向 `optsuite/optlib` 提上游 PR。