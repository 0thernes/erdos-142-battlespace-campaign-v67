# Clean-Room Replication Instructions — Campaign v67.0

## Prerequisites
- `elan` with pinned Lean toolchain `leanprover/lean4:v4.36.0` (automatically selected via `lean-toolchain`; **zero Mathlib download required**).
- Python 3.9+ (standard library only; zero third-party packages).
- Optional for rebuilding the PDF monograph: `tectonic` (Tectonic XeTeX engine).

## Step-by-Step Replay
```bash
# 1. Build the complete zero-Mathlib Lean 4.36.0 library, Palomar Solution, and VerifyAxioms
lake build

# 2. Verify all 48 crown theorems depend strictly on [propext, Classical.choice, Quot.sound]
lake env lean -DwarningAsError=true VerifyAxioms.lean

# 3. Independent fresh kernel replay via leanchecker --fresh
lake env leanchecker --fresh CampaignV67
lake env leanchecker --fresh Solution

# 4. Run zero-float / zero-ast.Div independent Python oracle + 12 negative controls + live sorry-tamper test
python3 scripts/verify_v67.py --with-lean

# 5. Verify SHA-256 checksums of all frozen release artifacts
sha256sum -c CHECKSUMS.sha256
```

Expected exit code for every command: `0`.
