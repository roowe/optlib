# 阶段 0 · 冻结 v4.13.0 基线

## 范围与依赖

冻结 `main` 提交 `03124b75df1422afed0a96e370f0e258589650ba` 的旧实现与构建数据。无前置依赖。

## 验证命令与通过条件

```sh
# 隔离基线 worktree
cd "$HOME/lean/wt-baseline"
lean --version && lake --version
lake exe cache get && lake build
grep -rnE '(^|[^A-Za-z_])(sorry|admit)([^A-Za-z_]|$)' Optlib --include='*.lean'
```

通过条件：基线在 v4.13.0 下完整构建成功，记录退出码、warning/error 数和 `sorry` 扫描结果；归档只读保留。

## 实现与观察

- 旧实现导出到仓库外归档：`$HOME/lean/optlib-ref-v4.13.0`（`git archive main`，50 个文件），作为迁移时的只读语义基线。
- 隔离 worktree：`$HOME/lean/wt-baseline`（分支 `codex/lean-baseline`）。
- 基线构建日志：`$HOME/lean/wt-baseline/build-baseline.log`，末尾 `Build completed successfully.`，`EXIT=0`。
- 规模：36 个领域模块 + 5 个领域聚合文件 + `Optlib.lean`，17,258 行、约 789 个声明；1927 个构建目标通过。
- 日志统计：`error:` 0 条；`warning:` 8 条。
- 活跃 `sorry` 0 个；`Optlib/Function/KL.lean` 的 4 处 `sorry` 均在注释中。

## 未验证项与差异

无。基线 `main` 与旧 toolchain 不随迁移修改；后续声明对比以外部归档和 `main` 为准。
