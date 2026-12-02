# 五速度错位孤独跑者问题

[中文证明 PDF](paper/proof.zh-CN.pdf)

[English](README.md) · [中文证明](paper/proof.zh-CN.md) · [English proof](paper/proof.en.md) · [复验记录](VERIFICATION.md)

给定五个两两不同的正实速度，对任意初相位都能找到一个时刻，使五人到最近整数的距离同时至少为 $1/6$，唯一例外是排序后的速度为 $(1,2,3,4,5)$ 的正数倍。若对所有速度与初相位要求同一个保证值，则最优值为 $15/94$。

Blanco、Criado 和 Santos 已在命题 5.11 算出标准速度组的准确值，并给出达到该值的最坏相位。本项目提供全局唯一性的计算机辅助证明，在 Lean 中独立核验标准速度组，并证明正实速度的分类。[原论文](https://doi.org/10.1007/s13163-026-00609-0)

## 复验

安装 [Elan](https://github.com/leanprover/elan)，准备 Python 3、Git 与 C 编译工具，然后运行：

```sh
./verify.sh
```

首次运行会取得固定版本的 Mathlib 依赖及编译缓存。脚本随后重新执行有限计算，由 [Audit.lean](Audit.lean) 输出主定理的公理依赖，并对整个导入闭包作普通内核重放。完整运行请预留数 GB 工作空间和数小时。可以用 `LEAN_NUM_THREADS=1 ./verify.sh` 降低并行度，或传入 `--no-cache` 跳过下载 Mathlib 编译缓存并从源代码构建。单独再生标准五元组的相位覆盖证书可运行 `python3 scripts/rebuild_sharp_certificate.py`。

整数分类与实速度分类各依赖三项标准 Lean 公理和 1,523 项由 `native_decide` 生成的局部假设。锐界定理另有一项同类假设。有限验算依赖 Lean 的原生求值机制与编译器。这份计算机辅助证明可供独立审阅。

## 来源

项目固定使用 Lean 4.36.0 和 Mathlib v4.36.0。Ralf Stephan 编写的三个数的几何模块在适配后以 Apache 2.0 许可随项目提供。[上游来源与修改说明](Shifted/Vendor/Minkowski/SOURCE.md) · [许可证](Shifted/Vendor/Minkowski/LICENSE)

本项目使用 AI 辅助推导和写作。复验记录列出机器检查的范围，本仓库发布研究稿。
