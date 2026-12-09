#!/usr/bin/env python3
"""Standard-library verification gate for conference-noise-metastability.

Checks:
  1. All three exact JSON certificates (`evidence/ten_mode_metastability.json`,
     `evidence/six_mode_dodecahedron.json`, `evidence/paley25_binary_states.json`)
     via their independent stdlib-only replay modules.
  2. Byte counts and SHA-256 digests of every pinned verification file
     against `verification/evidence_manifest.json`.
  3. Absence of internal workflow identifiers or host-specific paths in all
     publication-facing verification files.

Usage:
  python3 verification/verify.py          # write/refresh evidence_manifest.json
  python3 verification/verify.py --check  # verify without mutating the worktree
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PAPER_ROOT = Path(__file__).resolve().parent.parent
VERIF_DIR = PAPER_ROOT / "verification"
EVIDENCE_DIR = VERIF_DIR / "evidence"
MANIFEST_PATH = VERIF_DIR / "evidence_manifest.json"

PINNED_FILES = [
    "verification/EVIDENCE.md",
    "verification/README.md",
    "verification/evidence/numerical_diagnostics.py",
    "verification/evidence/paley25_binary_states.json",
    "verification/evidence/paley25_binary_states.py",
    "verification/evidence/paley25_binary_states_replay.py",
    "verification/evidence/simulation/Cargo.lock",
    "verification/evidence/simulation/Cargo.toml",
    "verification/evidence/simulation/README.md",
    "verification/evidence/simulation/SHA256SUMS",
    "verification/evidence/simulation/data/eps-0.000625.json",
    "verification/evidence/simulation/data/eps-0.0003125.json",
    "verification/evidence/simulation/data/eps-0.00125.json",
    "verification/evidence/simulation/data/eps-0.0025.json",
    "verification/evidence/simulation/data/eps-0.005.json",
    "verification/evidence/simulation/data/eps-0.01.json",
    "verification/evidence/simulation/data/step-check/eps-0.0025-h0.0025.json",
    "verification/evidence/simulation/data/step-check/eps-0.0025-h0.005.json",
    "verification/evidence/simulation/data/step-check/eps-0.01-h0.0025.json",
    "verification/evidence/simulation/data/step-check/eps-0.01-h0.005.json",
    "verification/evidence/simulation/data/trace/eps-0.0025-replica0.tsv",
    "verification/evidence/simulation/figure.py",
    "verification/evidence/simulation/run.sh",
    "verification/evidence/simulation/src/main.rs",
    "verification/evidence/simulation/summary.json",
    "verification/evidence/six_mode_dodecahedron.json",
    "verification/evidence/six_mode_dodecahedron.py",
    "verification/evidence/six_mode_dodecahedron_replay.py",
    "verification/evidence/ten_mode_metastability.json",
    "verification/evidence/ten_mode_metastability.py",
    "verification/evidence/ten_mode_metastability_replay.py",
    "verification/verify.py",
]

REPLAY_SCRIPTS = [
    EVIDENCE_DIR / "ten_mode_metastability_replay.py",
    EVIDENCE_DIR / "six_mode_dodecahedron_replay.py",
    EVIDENCE_DIR / "paley25_binary_states_replay.py",
]

FORBIDDEN_PATTERNS = [
    re.compile(r"\bC13\d{2}\b"),
    re.compile(r"/home/[A-Za-z0-9._-]+/"),
    re.compile(r"~/Downloads/"),
    re.compile(r"\bPacket [IVX]+\b"),
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_hygiene() -> None:
    for rel in PINNED_FILES:
        if rel == "verification/verify.py":
            continue
        text = (PAPER_ROOT / rel).read_text(encoding="utf-8")
        for pat in FORBIDDEN_PATTERNS:
            if pat.search(text):
                raise AssertionError(f"Forbidden workflow/host token {pat.pattern!r} found in {rel}")


def run_replays() -> None:
    for script in REPLAY_SCRIPTS:
        subprocess.run([sys.executable, str(script)], check=True)


def build_manifest() -> bytes:
    files = {}
    for rel in sorted(PINNED_FILES):
        p = PAPER_ROOT / rel
        if not p.exists():
            raise FileNotFoundError(f"Missing pinned file: {rel}")
        files[rel] = {"bytes": p.stat().st_size, "sha256": sha256_file(p)}
    manifest = {
        "files": files,
        "paper": "conference-noise-metastability",
        "schema_version": 1,
    }
    return (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode("utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify conference-noise-metastability evidence package.")
    parser.add_argument("--check", action="store_true", help="Check manifest and replays without mutating files.")
    args = parser.parse_args()

    check_hygiene()
    run_replays()
    payload = build_manifest()

    if args.check:
        with tempfile.TemporaryDirectory(prefix="cnm-manifest-") as tmpdir:
            tmp = Path(tmpdir) / MANIFEST_PATH.name
            tmp.write_bytes(payload)
            if not MANIFEST_PATH.exists():
                print(f"FAIL: missing {MANIFEST_PATH}", file=sys.stderr)
                return 1
            if MANIFEST_PATH.read_bytes() != tmp.read_bytes():
                print("FAIL: verification/evidence_manifest.json differs from current files", file=sys.stderr)
                return 1
        print(f"PASS: hygiene, {len(REPLAY_SCRIPTS)} stdlib replays, and evidence_manifest.json verified.")
        return 0

    MANIFEST_PATH.write_bytes(payload)
    print(f"Wrote {MANIFEST_PATH.relative_to(PAPER_ROOT)} ({len(payload)} bytes).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
