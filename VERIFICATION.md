# Verification record · 复验记录

## Continuous verification · 持续验证

**Global classification CI status (2 December 2026).** When this note was posted, the global classification had yet to complete a fresh end-to-end CI rebuild. The first full job for commit `9d8a17e` is linked below. Its scope includes rebuilding the project’s atlas from source, auditing all six declarations, and replaying the full import closure. The standard-tuple job passed separately. [Full job and live log](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46916506137/job/143585868497) · [Standard-tuple result](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46916506137/job/143585868998)

**全域分类的 CI 状态（2026 年 12 月 2 日）。** 截至本条记录发布时，全域分类尚未经 CI 从干净检出完整重建。提交 `9d8a17e` 的首次全量任务需要从源码重建图集、审计六项声明，并完成全部导入模块的内核重放。同次运行的标准速度组已单独通过。[全量任务及日志](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46916506137/job/143585868497) · [标准组结果](https://github.com/Aoireumhal/shifted-five-runners/actions/runs/46916506137/job/143585868998)

[Lean verification](.github/workflows/lean.yml) rebuilds the standard-tuple proof on every push and pull request using Lean 4.36.0. It checks the all-phase lower bound at `15/94`, the matching upper-bound witness, and failure at `1/6`. Each declaration uses `propext`, `Classical.choice` and `Quot.sound`, with zero native decisions. The job also reproduces the published 217-node rational certificate byte for byte.

每次推送和拉取请求会使用 Lean 4.36.0 重编译标准速度组的证明，审计任意初相位的 `15/94` 下界、达到相同上界的反例相位，以及 `1/6` 间距的失败。三项声明各只使用上述三个 Lean 标准公理，原生判定数为零。工作流还会逐字节再生发布的 217 节点有理数证书。

```sh
lake exe cache get $(sed -nE 's/^public import (Mathlib\..*)$/\1/p' Shifted.lean Shifted/PhaseCover/Core.lean)
lake build +Shifted.CanonicalSharpKernel
lake env lean -DwarningAsError=true AuditCanonical.lean > canonical-axioms.log
python3 scripts/check_axioms.py canonical-axioms.log --canonical-only
lake env leanchecker -v Shifted.CanonicalSharpKernel
python3 -B scripts/rebuild_sharp_certificate.py
```

The integer and real classifications and the universal sharp lower bound depend on the complete finite atlas. To rebuild from source and run the full audit and import-closure kernel replay, run `./verify.sh` locally or select `full` when manually starting the Lean verification workflow. The hosted full job has a six-hour limit. The local script can continue beyond that limit.

整数分类、实数分类和全域锐下界依赖完整的有限图集。使用 `./verify.sh` 在本地重建并运行完整公理审计和导入闭包内核重放，也可以手动启动 Lean verification 工作流并选中 `full`。GitHub 托管的完整任务限时六小时，本地脚本可以继续运行。

## Release preparation · 发布包核对

- Checked all 1,872 Lean proof modules and 253 files read by `include_str` against the previously verified proof tree. The only changes in those proof modules are three vendor modification notices. Checked that all project-local imports and bundled assets resolve.
- With Lean 4.36.0 and the Mathlib revision in [lake-manifest.json](lake-manifest.json), re-elaborated the release copies of `Shifted.Complete`, `Shifted.RealComplete` and `Shifted.SharpFive` against previously compiled dependencies. Regenerated the standard-tuple phase certificate byte for byte from its exact rational generator. It has 217 nodes, 109 leaves and depth 12.
- Started `./verify.sh --no-cache` in a fresh project directory using the pinned Mathlib dependency cache. The build recompiled the vendored Minkowski modules. After resuming from the same clean directory, it had independently compiled at least 720 of the 1,133 full five-speed atlas blocks when this release was prepared. The full clean build is still unconfirmed for this release bundle. The previous proof tree completed a separate `leanchecker --fresh --verbose Shifted.SharpFive` run with exit code 0 on 2026-12-01. That ordinary kernel replay took about two hours and used the previously elaborated native decisions.

逐项核对了 1,872 个 Lean 证明模块与 253 份嵌入证书。除三个第三方修改声明外，证明内容与先前验证的版本逐字节一致。使用现有编译依赖重新编译了整数、实数和锐界三个主模块，并逐字节再生标准速度组的相位证书。使用固定依赖的空项目构建已重编译 Minkowski 模块。在同一目录续跑后，截至发布时已重新编译 1,133 个五速度主表证书模块中的至少 720 个。这个发布包的完整冷启动尚待完成。先前证明树的完整普通内核重放于 2026 年 12 月 1 日以退出码 0 完成，耗时约两小时。

## Kernel-checked standard tuple · 标准速度组的内核复验

[CanonicalSharpKernel.lean](Shifted/CanonicalSharpKernel.lean) expresses the 217 certificate nodes as Lean constructors and checks them with `decide +kernel`. All 217 rows were reconstructed from the Lean literals and matched to the original certificate. The stand-alone module compiled with Lean 4.36.0 against the pinned Mathlib dependencies and passed `leanchecker -v Shifted.CanonicalSharpKernel`. The existing theorem names and statements are retained.

[CanonicalSharpKernel.lean](Shifted/CanonicalSharpKernel.lean) 把原证书的 217 个节点写成 Lean 构造器，通过 `decide +kernel` 复验。从 Lean 源码还原出的 217 行均与原证书一致。独立模块使用 Lean 4.36.0 和固定的 Mathlib 依赖编译，并通过单模块内核重放。原声明的名称和命题保持原样。

After extracting the stand-alone module, the release sources of `Shifted.RealGap` and `Shifted.KernelSharp` were re-elaborated using previously compiled atlas dependencies. All six declarations in `Audit.lean` passed the axiom check.

拆出独立模块后，使用先前编译的图集依赖重编译了发布版的 `Shifted.RealGap` 和 `Shifted.KernelSharp`，`Audit.lean` 中的六项声明均通过公理审计。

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
