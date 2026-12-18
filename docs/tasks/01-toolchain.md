# 阶段 1 · 清理分支并切换到 v4.36.0 工具链

## 范围与依赖

依赖 `00-baseline.md`。清理迁移分支旧 `Optlib` 源码，切换 `lean-toolchain`、`lakefile.lean` 与 `lake-manifest.json` 到 Lean/mathlib v4.36.0，确认本地共享 mathlib 可解析。

## 验证命令与通过条件

```sh
cd "$HOME/lean/optlib"
lake env lean --version
lake update mathlib
```

通过条件：Lean 版本为 4.36.0；依赖解析成功；旧实现只保留在外部归档；共享 mathlib 仍位于 `$HOME/lean/mathlib4`。

## 实现与观察

- 清理提交 `f2e2107 chore: clear pre-migration Lean sources`：从迁移分支移除 `Optlib/` 下 41 个 `.lean` 文件和根 `Optlib.lean`，共 17,258 行；docs、Lake 配置和工具链保留。旧源码参考外部归档 `$HOME/lean/optlib-ref-v4.13.0`。
- `lean-toolchain`：`leanprover/lean4:v4.36.0`；`lake env lean --version` 返回 Lean 4.36.0（commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）。
- 开发期 local 依赖：`lakefile.lean` 临时使用 `require mathlib from "../mathlib4"` 指向共享 checkout（`v4.36.0`，`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）；`lake update mathlib` 退出码 0，显示共享 mathlib 的 9117 个预编译文件已解压。
- `lake-manifest.json` 由 `lake update mathlib` 生成 path 项和 v4.36.0 传递依赖锁定。
- 此时工作树没有 `Optlib` 模块，`lake build` 会因缺少 `Optlib.lean` 报错，这是清理后的预期状态，等 L0 模块加回后恢复单模块验证。

## 未验证项与差异

- PR 前必须把 `lakefile.lean` 恢复为 `require mathlib from git "https://github.com/leanprover-community/mathlib4"@"v4.36.0"` 并替换为对应的 git 型 `lake-manifest.json`；当前 path manifest 仅用于开发期。
- 全量构建尚未恢复（无源码模块）。
