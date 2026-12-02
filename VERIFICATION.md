# Verification record · 复验记录

## Release preparation · 发布包核对

- Checked all 1,872 Lean proof modules and 253 files read by `include_str` against the previously verified proof tree. The only changes in those proof modules are three vendor modification notices. Checked that all project-local imports and bundled assets resolve.
- With Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json), re-elaborated the release copies of `Shifted.Complete`, `Shifted.RealComplete` and `Shifted.SharpFive` against previously compiled dependencies. Regenerated the standard-tuple phase certificate byte for byte from its exact rational generator. It has 217 nodes, 109 leaves and depth 12.
- Started `./verify.sh --no-cache` in a fresh project directory using the pinned Mathlib dependency cache. The build recompiled the vendored Minkowski modules. After resuming from the same clean directory, it had independently compiled at least 720 of the 1,133 full five-speed atlas blocks when this release was prepared. The full clean build is still unconfirmed for this release bundle. The previous proof tree completed a separate `leanchecker --fresh --verbose Shifted.SharpFive` run with exit code 0 on 2026-12-01. That ordinary kernel replay took about two hours and used the previously elaborated native decisions.

逐项核对了 1,872 个 Lean 证明模块与 253 份嵌入证书。除三个第三方修改声明外，证明内容与先前验证的版本逐字节一致。使用现有编译依赖重新编译了整数、实数和锐界三个主模块，并逐字节再生标准速度组的相位证书。使用固定依赖的空项目构建已重编译 Minkowski 模块。在同一目录续跑后，截至发布时已重新编译 1,133 个五速度主表证书模块中的至少 720 个。这个发布包的完整冷启动尚待完成。先前证明树的完整普通内核重放于 2026 年 12 月 1 日以退出码 0 完成，耗时约两小时。

## Kernel-checked standard tuple · 标准速度组的内核复验

[KernelSharp.lean](Shifted/KernelSharp.lean) expresses the 217 certificate nodes as Lean constructors and checks them with `decide +kernel`. All 217 rows were reconstructed from the Lean literals and matched to the original certificate. The module compiled with Lean 4.36.0 against the release dependencies and passed `leanchecker -v Shifted.KernelSharp`. The existing theorem names and statements are retained.

[KernelSharp.lean](Shifted/KernelSharp.lean) 把原证书的 217 个节点写成 Lean 构造器，通过 `decide +kernel` 复验。从 Lean 源码还原出的 217 行均与原证书一致。新模块使用 Lean 4.36.0 和发布版依赖编译，并通过单模块内核重放。原声明的名称和命题保持原样。

## Axiom audit · 公理审计

The standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The kernel-checked standard tuple removes the single native decision `canonicalSharpChecked` from the universal result. The updated universal result has the same axiom set as the integer and real classifications.

| Lean declaration | Standard axioms | Native decisions |
| --- | ---: | ---: |
| `Shifted.five_unique_exception` | 3 | 1,523 |
| `Shifted.five_all_positive_real_speeds` | 3 | 1,523 |
| `Shifted.canonicalSharp` | 3 | 1 |
| `Shifted.canonicalSharpKernel` | 3 | 0 |
| `Shifted.five_sharp_universal_clearance` | 3 | 1,524 |
| `Shifted.five_sharp_universal_clearance_kernel_canonical` | 3 | 1,523 |

三项标准公理是 `propext`、`Classical.choice` 和 `Quot.sound`。标准速度组的新版证书消除了全域锐界对 `canonicalSharpChecked` 这一项原生判定的依赖。新版全域锐界与整数、实数分类使用同一组公理。

[verify.sh](verify.sh) builds the new module, runs [Audit.lean](Audit.lean), checks the counts and named axiom sets with [check_axioms.py](scripts/check_axioms.py), and then starts the full import-closure kernel replay from `Shifted.KernelSharp`.

[verify.sh](verify.sh) 编译新模块，运行 [Audit.lean](Audit.lean)，由 [check_axioms.py](scripts/check_axioms.py) 核查数量及公理集合，然后从 `Shifted.KernelSharp` 启动全导入闭包内核重放。
