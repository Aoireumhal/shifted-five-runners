"""Audit the published Lean theorems for unexpected axioms."""

from pathlib import Path
import re
import sys


STANDARD = {"propext", "Classical.choice", "Quot.sound"}
CANONICAL_NATIVE = "Shifted.canonicalSharpChecked._native.native_decide.ax_1_1"
REPORT = re.compile(r"'(Shifted\.[^']+)' depends on axioms: \[(.*?)\]", re.DOTALL)
PRIVATE_PREFIX = re.compile(r"^_private\..*?\.\d+\.")


def normalize(name):
    return PRIVATE_PREFIX.sub("", name.strip().rstrip("✝"))


def check(report, canonical_only=False):
    axioms = {}
    for name, raw in REPORT.findall(report):
        short_name = name[len("Shifted."):]
        if short_name in axioms:
            raise ValueError(f"Duplicate axiom report for {name}")
        axioms[short_name] = {normalize(axiom) for axiom in raw.split(",")}

    counts = {
        "five_unique_exception": 1523,
        "five_all_positive_real_speeds": 1523,
        "canonicalSharp": 1,
        "canonicalSharpKernel": 0,
        "five_sharp_universal_clearance": 1524,
        "five_sharp_universal_clearance_kernel_canonical": 1523,
    }
    if canonical_only:
        counts = {"canonicalSharpKernel": 0, "canonical_upper": 0, "canonical_is_bad": 0}

    for name, expected in counts.items():
        if name not in axioms:
            raise ValueError(f"Missing axiom report for Shifted.{name}")
        native = axioms[name] - STANDARD
        if not STANDARD <= axioms[name] or any("._native.native_decide.ax_" not in axiom for axiom in native):
            raise ValueError(f"Unexpected axioms for Shifted.{name}")
        if len(native) != expected:
            raise ValueError(f"Expected {expected} native decisions for Shifted.{name}, got {len(native)}")

    if not canonical_only:
        classification = axioms["five_all_positive_real_speeds"]
        if axioms["five_unique_exception"] != classification:
            raise ValueError("Integer and real classification have different axiom sets")
        if axioms["canonicalSharp"] != STANDARD | {CANONICAL_NATIVE}:
            raise ValueError("Original standard-tuple bound has unexpected axioms")
        if axioms["five_sharp_universal_clearance_kernel_canonical"] != classification:
            raise ValueError("Kernel-certified sharp theorem differs from the classification's axiom set")
        if axioms["five_sharp_universal_clearance"] != classification | {CANONICAL_NATIVE}:
            raise ValueError("Original sharp theorem has unexpected axioms")

    for name, native_count in counts.items():
        print(f"Shifted.{name}: {len(STANDARD)} standard axioms, {native_count} native decisions")


if __name__ == "__main__":
    if len(sys.argv) != 2 and (len(sys.argv) != 3 or sys.argv[2] != "--canonical-only"):
        raise SystemExit("Usage: check_axioms.py <Lean audit log> [--canonical-only]")
    try:
        check(Path(sys.argv[1]).read_text(encoding="utf-8"), canonical_only=len(sys.argv) == 3)
    except ValueError as error:
        raise SystemExit(str(error)) from error
