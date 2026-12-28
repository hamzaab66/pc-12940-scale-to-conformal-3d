#!/usr/bin/env python3
"""
Automated Lean 4 audit script for PC-12940:
  1. Scans all .lean files under PC12940/ and PC12940.lean for forbidden tokens
     (sorry, admit, axiom, unsafe, implemented_by, extern).
  2. Runs `lake build PC12940` and checks exit code 0.
  3. Verifies `#print axioms PC12940.pc12940_main_theorem` reports ONLY
     Lean's three standard axioms: propext, Classical.choice, Quot.sound.
"""
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def scan_sources():
    lean_files = [ROOT / "PC12940.lean"] + sorted((ROOT / "PC12940").glob("*.lean"))
    forbidden = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("axiom decl", re.compile(r"^\s*axiom\b", re.MULTILINE)),
        ("unsafe", re.compile(r"^\s*unsafe\b", re.MULTILINE)),
        ("implemented_by", re.compile(r"implemented_by")),
        ("extern", re.compile(r"@\[extern")),
    ]
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        # Strip block comments /- ... -/ and line comments -- ...
        cleaned = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        cleaned = re.sub(r"--[^\n]*", "", cleaned)
        for label, rx in forbidden:
            if rx.search(cleaned):
                print(f"FAIL: found forbidden '{label}' in {path}")
                sys.exit(1)
    print(f"[1/3] Source scan PASSED across {len(lean_files)} Lean files (zero sorry/admit/custom axioms).")

def run_build_and_audit():
    env = dict(os.environ)
    env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
    # Clean build check of PC12940 root module to capture #print axioms output
    proc = subprocess.run(
        ["lake", "build", "PC12940"],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        print("FAIL: lake build PC12940 failed:")
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(1)
    print("[2/3] `lake build PC12940` PASSED with exit code 0.")

    # Explicitly run `lake env lean` on a tiny check snippet to guarantee #print axioms output
    check_code = "import PC12940\n#print axioms PC12940.pc12940_main_theorem\n"
    proc2 = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=ROOT,
        env=env,
        input=check_code,
        capture_output=True,
        text=True,
    )
    if proc2.returncode != 0:
        print("FAIL: axiom audit failed:")
        print(proc2.stdout)
        print(proc2.stderr)
        sys.exit(1)
    out = proc2.stdout.strip()
    print(f"      {out}")
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", out)
    if not m:
        print("FAIL: could not parse axiom list from output.")
        sys.exit(1)
    axioms = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
    extra = axioms - ALLOWED_AXIOMS
    if extra:
        print(f"FAIL: unexpected non-standard axioms detected: {sorted(extra)}")
        sys.exit(1)
    print(f"[3/3] Axiom audit PASSED: {sorted(axioms)} <= {sorted(ALLOWED_AXIOMS)}.")

if __name__ == "__main__":
    scan_sources()
    run_build_and_audit()
    print("ALL LEAN 4 VERIFICATION CHECKS PASSED!")
