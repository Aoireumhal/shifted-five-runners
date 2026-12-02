# Verification record · 复验记录

## Release preparation · 发布包核对

- Checked all 1,872 Lean proof modules and 253 files read by `include_str` against the previously verified proof tree. The only changes in those proof modules are three vendor modification notices. Checked that all project-local imports and bundled assets resolve.
- With Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json), re-elaborated the release copies of `Shifted.Complete`, `Shifted.RealComplete` and `Shifted.SharpFive` against previously compiled dependencies. Regenerated the standard-tuple phase certificate byte for byte from its exact rational generator. It has 217 nodes, 109 leaves and depth 12.
- Started `./verify.sh --no-cache` in a fresh project directory using the pinned Mathlib dependency cache. It reached and rebuilt the vendored Minkowski modules and the first parity-certificate blocks. The full clean build is still unconfirmed for this release bundle. The previous proof tree completed a separate `leanchecker --fresh --verbose Shifted.SharpFive` run with exit code 0 on 2026-12-01. That ordinary kernel replay took about two hours and used the previously elaborated native decisions.

逐项核对了 1,872 个 Lean 证明模块与 253 份嵌入证书。除三个第三方修改声明外，证明内容与先前验证的版本逐字节一致。使用现有编译依赖重新编译了整数、实数和锐界三个主模块，并逐字节再生标准速度组的相位证书。使用固定依赖的空项目构建已重编译 Minkowski 模块和部分奇偶证书。这个发布包的完整冷启动尚待完成。先前证明树的完整普通内核重放于 2026 年 12 月 1 日以退出码 0 完成，耗时约两小时。

## Axiom audit · 公理审计

The standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The integers and reals use the same set of native computation assumptions. The sharp theorem adds `canonicalSharpChecked`.

| Lean declaration | Standard axioms | Native computation assumptions |
| --- | ---: | ---: |
| `Shifted.five_unique_exception` | 3 | 1,523 |
| `Shifted.five_all_positive_real_speeds` | 3 | 1,523 |
| `Shifted.five_sharp_universal_clearance` | 3 | 1,524 |

三项标准公理是 `propext`、`Classical.choice` 和 `Quot.sound`。整数与实数分类使用同一组原生计算假设，锐界额外使用 `canonicalSharpChecked`。复验命令由 [Audit.lean](Audit.lean) 输出完整名称。
