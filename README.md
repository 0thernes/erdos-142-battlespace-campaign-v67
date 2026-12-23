# Erdős Problem #142 — Battlespace Campaign v67.0 (`0thernes/erdos-142-battlespace-campaign-v67`)

**Seventeen-Metric Sovereign Zero-Mathlib Lean 4.36.0 Formalization & Independent Exact-Rational Verification Suite**

- **Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)
- **ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Web / Contact:** [`0thernes.art`](https://0thernes.art) · `0_0@0thernes.art`
- **Version:** `v1.0.0` (December 22, 2026) · **Status:** Independent preprint with machine-checked Lean 4.36.0 proofs; **not peer reviewed**.
- **License:** Dual open license — Code (`*.lean`, `CampaignV67/`, `scripts/`, `.github/`): `Apache-2.0`; Manuscripts & documentation (`paper/`, `dist/`, `*.md`): `CC-BY-4.0`.
- **Epistemic Boundary:** **Erdős Problem #142 (\$10,000), unconditional asymptotic $r_3/r_4/r_k$ bounds, improving Rankin's exponent $1/\lceil\log_2 k\rceil$, asymptotic Erdős #160, and Singularities S1–S5 remain explicitly OPEN worldwide.**

---

## 1. Headline Machine-Checked Results (10 Lean Files · 5,290 Lines · 132 Theorems · 48 Audited Crowns)

Campaign v67.0 targets **all 17 remaining split or contested quantitative metrics** (`M01, M03, M04, M07, M14, M17, M18, M19, M24, M25, M26, M27, M29, M30, M31, M38, M40`) in a single standalone, zero-Mathlib Lean `v4.36.0` codebase (`autoImplicit = false`, `warningAsError = true`, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, Palomar `Challenge.lean`/`Solution.lean` isolated, fresh `lake env leanchecker --fresh` replayed, and cross-verified by a strictly zero-float, zero-`ast.Div` Python 3 oracle with 12 adversarial negative controls and live tamper rejection):

| Module | Metrics | Key Machine-Checked Theorems |
|---|---|---|
| `CampaignV67/RankinM14AndTier7M40.lean` | `M14, M40` | **7 new all-time Tier-5 Rankin WRs `k = 26..32`** (`C_26 < 9.603735` … `C_32 < 8.908207`, cutting Lewis by `-0.190185`); **10 sharpened Tier-6 `k = 52..61`** (`C_61 < 16.059882`); **64 pure-kernel Tier-7 `k = 65..128`** (`C_k < 29.599875 < 56.0`, `C_128 < 26.809986`, `-47.1%`); unconditional all-tier O'Bryant baseline identity; unconditional all-degree ($p \ge 2$) $dM^2$ Behrend curvature lock. |
| `CampaignV67/GowersCharPAndRothM01M03M04M07.lean` | `M01, M03, M04, M07` | Kelley–Meka Stage-1 log-loss accounting (`M01`); char-$p$ quadratic rank regularization ($\le 2dR$) & spreadness termination + exact $\mathbb{F}_5^3$ Green #13 4-AP deficit (`|A|=40/125`, `80 < 0.5×` random, `M03`); Killer-A/B double-log collapse traps, $2^{d_3}$ cubic cascade vs. single-atom rank, exact 3-step nilpotency of $\mathrm{UT}_4(\mathbb{Z})$, **universal all-$d$ $\mathbb{F}_2^d$ $U^{d+1}=1$** via pure-$\mathbb{N}$ Gaussian elimination, strict $U^2 < U^3 < U^4 < U^5 = 1$ on $\mathbb{F}_2^4$ (`2416, 25216, 403456, 16^6`), exact $\mathbb{F}_7^2$ cubic 5-AP skew (`|A|=25/49`, `151 > 1.80×` random, `M04`); universal telescoping-pinch ghost windows across all 5 2026 exponent regimes `[3,16]..[3,4096]` (`M07`). |
| `CampaignV67/NonAbelianM18AndAG3qM17.lean` | `M18, M17` | Proved-sound pure-kernel bitmask B&B engine determining **both** $(r_3^{\mathrm{prog}}(G), r_3^{\mathrm{eq}}(G))$ (true $x\cdot z = y^2$) for **10 new non-abelian groups** of orders 12–21: $D_{12}(8,8)$, $\mathrm{Dic}_3(4,6)$, $D_{14}(6,8)$, $D_{16}(8,10)$, $Q_{16}(6,10)$, $QD_{16}(6,6)$, $M_{16}(8,8)$, $D_{18}(8,10)$, $F_{20}(6,8)$, and **$F_{21} = \mathbb{Z}_7 \rtimes \mathbb{Z}_3 (7,7)$** (smallest odd-order non-abelian group); unconditional all-$q$ Bose plane-pencil $\mathrm{AG}(3,q)$ cap bound $|C| \le q^2+1$ & exact $r_4(\mathbb{F}_5)=3$, $r_4(\mathbb{F}_7)=4$. |
| `CampaignV67/SaturationM24GamesM25ContainersM26ILPM27.lean` | `M24, M25, M26, M27, M38` | **New unconditional all-$N$ mod-4 parity 3-AP saturation bound** `800·N ≤ 1003·|A|² + 800` ($s_3(N) \ge \sqrt{800/1003}\sqrt{N-1} \approx 0.8931\sqrt{N-1}$, `+9.38%` sharper than $\sqrt{2/3}\sqrt{N}$ for EVERY $N \in \mathbb{N}$) + witnesses $s_3(16..26), s_4(14..16)$; unconditional biased $(1:b)$ Erdős–Selfridge round invariant + exact `AE3` $N=4..8$ & `MB4` $[11]$; deterministic 3-uniform hypergraph container soundness + Shearer–Scott–Sokal bound; **formal refutation of binary optimality for the natural 4-AP ILP** ($n=5,12$) + all-$n$ support-gap law $5(j-i) \ge n$; universal coprime CRT & sharp half-base ($2x < b$) carry-free digital lifts. |
| `CampaignV67/PaleyM19M30Erdos160M29ShannonM31.lean` | `M31, M19, M30, M29` | **Universal all-$b$, all-$r$ binary-syndrome cyclic quotient Shannon capacity engine** certifying **10 new pure-kernel odd-cycle records** ($C_{17}, C_{21}, C_{25} > 12.351780$ beating MathWorld, $C_{27}, C_{31}, C_{35} > 17.196566, C_{39} > 19.065443, C_{41} > 20.361390, C_{43} > 21.181998, C_{45} > 22.053265$, including first-ever $b=3, D=12$ records); **affine QR-transitivity + GMP-only Tomita-MCQ solver** certifying **all 13 consecutive Paley–Sárközy primes `269..401`** (`269→8, 277→8, 281→7, 293→8, 313→8, 317→9, 337→9, 349→9, 353→9, 373→8, 389→9, 397→9, 401→9`, extending unbroken coverage to **all 38 consecutive primes $\le 401$**); **unconditional all-$t$ constructive Erdős #160 bound** $h(23^t) \le 7^t$ ($0.620 < \log_{23} 7 < 0.621$). |

---

## 2. Independent Reproduction & Verification

```bash
# 1. Build all zero-Mathlib Lean 4.36.0 targets (autoImplicit=false, warningAsError=true)
lake build

# 2. Audit all 48 crown theorems & Palomar discharges strictly within standard axioms
lake env lean -DwarningAsError=true VerifyAxioms.lean

# 3. Fresh independent kernel replay (zero cached .olean trust)
lake env leanchecker --fresh CampaignV67
lake env leanchecker --fresh Solution

# 4. Zero-float, zero-division Python 3 oracle + 12 negative controls + live sorry/false tamper test
python scripts/verify_v67.py --with-lean
```

See [CLAIMS.md](CLAIMS.md), [LIMITATIONS.md](LIMITATIONS.md), [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md), [REPLICATION.md](REPLICATION.md), and the 7-page AMS-LaTeX monograph [paper/main.pdf](paper/main.pdf) (`dist/Donahue_2026_erdos142_battlespace_campaign_v67.pdf` and `dist/arxiv_submission.tar.gz`).

---

## 3. Verbatim `VerifyAxioms.lean` Audit Output (`Lean v4.36.0`)

Every single one of the 48 audited crown declarations depends strictly on subsets of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms; committed verbatim in [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt)):

```text
'CampaignV67.RankinM14Tier7.tier5_k26_to_32_seven_new_all_time_world_records' depends on axioms: [propext, Quot.sound]
'CampaignV67.RankinM14Tier7.tier6_k52_to_61_composed_records' depends on axioms: [propext, Quot.sound]
'CampaignV67.RankinM14Tier7.tier7_k65_to_128_first_certified_records' depends on axioms: [propext, Quot.sound]
'CampaignV67.RankinM14Tier7.obryant_all_tier_baseline_identity' depends on axioms: [propext, Quot.sound]
'CampaignV67.RankinM14Tier7.pow_convexity_gap_all_p' depends on axioms: [propext, Quot.sound]
'CampaignV67.RankinM14Tier7.behrend_dM2_curvature_lock_all_p' depends on axioms: [propext, Quot.sound]
'CampaignV67.GowersCharPAndRoth.kelley_meka_log_loss_accounting' depends on axioms: [propext]
'CampaignV67.GowersCharPAndRoth.char_p_quad_rank_reg_no_blowup' depends on axioms: [propext, Quot.sound]
'CampaignV67.GowersCharPAndRoth.quad_spreadness_multiplicative_termination' depends on axioms: [propext, Quot.sound]
'CampaignV67.GowersCharPAndRoth.f5_3_green13_quadratic_4ap_deficit' does not depend on any axioms
'CampaignV67.GowersCharPAndRoth.killer_A_and_killer_B_double_log_collapse' depends on axioms: [propext, Quot.sound]
'CampaignV67.GowersCharPAndRoth.degree3_exp_blowup_vs_conditioned_poly' depends on axioms: [propext, Quot.sound]
'CampaignV67.GowersCharPAndRoth.UT4.ut4_int_exact_3step_nilpotent' depends on axioms: [propext, Quot.sound]
'CampaignV67.GowersCharPAndRoth.gowers_u_succ_dim_eq_one_all_f2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CampaignV67.GowersCharPAndRoth.quartic_phase_strict_u2_lt_u3_lt_u4_lt_u5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CampaignV67.GowersCharPAndRoth.f7_2_cubic_blindspot_5ap_skew' does not depend on any axioms
'CampaignV67.GowersCharPAndRoth.ghost_window_parametric_len' depends on axioms: [propext, Classical.choice, Quot.sound]
'CampaignV67.GowersCharPAndRoth.ghost_windows_all_five_2026_exponents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CampaignV67.NonAbelianAndAG3q.bbCheck_all_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CampaignV67.NonAbelianAndAG3q.exact_order12_D12_and_Dic3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CampaignV67.NonAbelianAndAG3q.exact_order14_and_order16_nonabelian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CampaignV67.NonAbelianAndAG3q.exact_order18_20_21_D18_F20_F21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CampaignV67.NonAbelianAndAG3q.bose_plane_pencil_cap_upper_all_q' depends on axioms: [propext, Quot.sound]
'CampaignV67.NonAbelianAndAG3q.exact_r4_F5_and_F7' depends on axioms: [propext]
'CampaignV67.SatGamesContainersILP.mod4_parity_saturation_all_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CampaignV67.SatGamesContainersILP.exact_saturation_witnesses_up_to_26' does not depend on any axioms
'CampaignV67.SatGamesContainersILP.biased_erdos_selfridge_round_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CampaignV67.SatGamesContainersILP.exact_AE3_thresholds_and_MB4_N11' depends on axioms: [propext]
'CampaignV67.SatGamesContainersILP.hypergraph_container_soundness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CampaignV67.SatGamesContainersILP.shearer_scott_sokal_radius_bound' depends on axioms: [propext, Quot.sound]
'CampaignV67.SatGamesContainersILP.goutam_pal_4ap_ilp_refutation_and_gap_law' depends on axioms: [propext, Quot.sound]
'CampaignV67.SatGamesContainersILP.crt_periodic_lift_composition' depends on axioms: [propext, Quot.sound]
'CampaignV67.SatGamesContainersILP.carry_free_base_b_digital_lift' depends on axioms: [propext, Quot.sound]
'CampaignV67.PaleyErdos160Shannon.binary_syndrome_shannon_capacity_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CampaignV67.PaleyErdos160Shannon.shannon_ten_new_odd_cycle_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'CampaignV67.PaleyErdos160Shannon.mcqCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CampaignV67.PaleyErdos160Shannon.paley_exact_of_verify' depends on axioms: [propext, Classical.choice, Quot.sound]
'CampaignV67.PaleyErdos160Shannon.paley_sarkozy_269_to_317' depends on axioms: [propext, Classical.choice, Quot.sound]
'CampaignV67.PaleyErdos160Shannon.paley_sarkozy_337_to_373' depends on axioms: [propext, Classical.choice, Quot.sound]
'CampaignV67.PaleyErdos160Shannon.paley_sarkozy_389_to_401' depends on axioms: [propext, Classical.choice, Quot.sound]
'CampaignV67.PaleyErdos160Shannon.erdos160_product_upper_all_t' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Solution.solve_M14_M40' depends on axioms: [propext, Quot.sound]
'Solution.solve_M01_M03_M04_M07' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_M18_M17' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_M24_M25_M26_M27_M38' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_M31_M19_M30_M29' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.non_vacuity_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.adversarial_negative_controls' does not depend on any axioms
```

---

## 4. Transparent AI-Assistance Disclosure

Lean 4 proof engineering, computational witness discovery, exact-rational oracle scripting, and AMS-LaTeX typesetting were assisted by AI tooling under the sole direction, audit, and responsibility of Alexander Stephen Donahue. Every mathematical claim rests on machine-checked Lean 4.36.0 kernel verification (`leanchecker --fresh`) and independent exact-rational replay, not on unverified LLM prose.
