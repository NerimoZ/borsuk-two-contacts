"""Rebuild and audit the Two-contact Borsuk proof in an existing Lean/Mathlib environment.

Run with lake env python -I -B verify.py after fetching the pinned dependencies.
This script needs Python 3.10+ and the standard library. It never fetches packages.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
LEAN_REV = "6caaee842e9495688c1567e78c0e68dbb96942aa"
MATHLIB_REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CORE = {
    "four_bounds", "b5_le_11", "b6_le_19", "b7_le_35", "uniform5", "uniform6", "uniform7",
    "borsuk4", "borsuk5", "borsuk6", "borsuk7", "borsuk8",
    "contact46", "uniform47", "b8_le_47", "b8_via_N", "b_works", "N_works",
    "b_le_N_add_three", "contact_N_add_two", "RayCheck.all_labels",
    "RayCheck.actual", "GridCheck.squared_slack", "quartic_pos", "avoid_all",
}
EXCLUDED = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|axioms|unsafe|opaque|partial|native_decide|"
    r"implemented_by|extern|run_tac|run_elab|elab|syntax|macro|macro_rules|"
    r"initialize|builtin_initialize|set_option\s+(?!maxHeartbeats\b|autoImplicit\b))\b"
)
AXIOM_REPORT = re.compile(r"'Borsuk47\.([^']+)' depends on axioms:\s*\[([^\]]*)\]")


def require(test, why):
    if not test:
        raise RuntimeError(why)


def read(name: str) -> str:
    return (ROOT / name).read_text(encoding="utf-8")


def digest(name: str) -> str:
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()


def lint_proof(src: str):
    # A supplementary check. Kernel replay and axiom collection are decisive.
    match = EXCLUDED.search(src)
    if match:
        raise ValueError(f"Unexpected proof token {match.group()!r}")
    imports = re.findall(r"(?m)^import\s+(\S+)", src)
    require(imports and all(s.startswith("Mathlib.") for s in imports),
            "The proof should import only Mathlib modules")
    require("set_option autoImplicit false" in src, "Implicit parameter guard missing")
    require("set_option autoImplicit true" not in src, "Implicit parameter guard weakened")
    return len(imports)


def inspect_reports(output: str, expected: set[str]):
    found = {}
    for name, raw in AXIOM_REPORT.findall(output):
        used = {x.strip() for x in raw.split(",") if x.strip()}
        require(name not in found, f"Duplicate dependency report for {name}")
        require(used <= ALLOWED, f"Unexpected dependencies for {name}: {used-ALLOWED}")
        if name in CORE:
            require(used == ALLOWED, f"Unexpected dependency set for {name}: {used}")
        found[name] = used
    require(found.keys() == expected, f"Report names differ: {expected ^ found.keys()}")
    require(CORE <= expected, "Missing public theorem checks")
    return len(found)


def run(cmd, env: dict[str, str]) -> str:
    result = subprocess.run(cmd, cwd=ROOT, env=env, text=True, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.stdout:
        print(result.stdout.rstrip(), flush=True)
    require(result.returncode == 0, f"Command failed with exit code {result.returncode}")
    return result.stdout


def main():
    require(sys.version_info >= (3, 10), "Python 3.10 or newer is required")
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    env = os.environ.copy()
    print("Two-contact Borsuk source verification", flush=True)
    print("Python", sys.version.split()[0], flush=True)
    version = run(["lean", "--version"], env)
    require("version 4.19.0," in version, "Expected Lean 4.19.0")
    require(run(["lean", "--githash"], env).strip() == LEAN_REV, "Wrong Lean revision")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.19.0", "Toolchain mismatch")
    pins = json.loads(read("lake-manifest.json"))["packages"]
    require([p["rev"] for p in pins if p["name"] == "mathlib"] == [MATHLIB_REV],
            "Mathlib pin mismatch")
    require(MATHLIB_REV in read("lakefile.lean"), "Lake file pin mismatch")
    print("Mathlib manifest revision", MATHLIB_REV, flush=True)
    inputs = ["Borsuk47.lean", "Audit.lean", "Replay.lean", "lakefile.lean",
              "lake-manifest.json", "lean-toolchain", "verify.py",
              "verify_contacts.py", "verify_audit47.py"]
    hashes = {f: digest(f) for f in inputs}
    for name, value in hashes.items():
        print(value, name)
    count = lint_proof(read("Borsuk47.lean"))
    expected = set(re.findall(r"(?m)^#print axioms Borsuk47\.([^\s]+)$", read("Audit.lean")))
    require(len(expected) == 54 and CORE <= expected, "Unexpected set of audit commands")
    print(f"Source checks passed with {count} Mathlib imports.", flush=True)

    # Put the newly compiled module first, even if a prior Lake build exists.
    # No cached proof object is supplied by the review package.
    with TemporaryDirectory(prefix="borsuk47-") as folder:
        obj = Path(folder) / "Borsuk47.olean"
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (folder, env.get("LEAN_PATH"))))
        lean = ["lean", "-j3", "-t0", "-DwarningAsError=true", "-DautoImplicit=false"]
        print("1/4 Compiling Borsuk47.lean at trust level zero.", flush=True)
        run(lean + ["-o", str(obj), "Borsuk47.lean"], env)
        require(obj.is_file() and obj.stat().st_size > 0, "No fresh module")
        print("2/4 Replaying all declarations in Lean's kernel.", flush=True)
        report = run(["lean", "-j3", "-DwarningAsError=true", "--run",
                      "Replay.lean", str(obj)], env)
        require("Kernel replay and module-wide axiom check passed." in report,
                "Missing replay confirmation")
        require(report.count("local declarations on the path from") == 5,
                "Missing proof-path checks")
        print("3/4 Type-checking explicit statements and printing dependencies.", flush=True)
        audit = run(lean + ["Audit.lean"], env)
        print(f"Checked {inspect_reports(audit, expected)} named dependency reports.", flush=True)

    print("4/4 Running two supplementary exact arithmetic checks.", flush=True)
    for script in ["verify_contacts.py", "verify_audit47.py"]:
        run([sys.executable, "-I", "-B", "-O", script], env)
    require(hashes == {f: digest(f) for f in inputs}, "Sources changed during the check")
    print("PASS. Rebuild, replay, interface checks and supplementary checks completed.")


if __name__ == "__main__":
    main()
