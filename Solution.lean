/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION — CAMPAIGN v67.0
Zero-sorry discharges of every target in `Challenge.lean` across all 17 Split/Behind
ISR-IPB battlespace metrics, plus `NonVacuity` and `AdversarialTests`.
-/

import Challenge

namespace Solution

open CampaignV67
open CampaignV67.RankinM14Tier7
open CampaignV67.GowersCharPAndRoth
open CampaignV67.NonAbelianAndAG3q
open CampaignV67.SatGamesContainersILP
open CampaignV67.PaleyErdos160Shannon

theorem solve_M14_M40 : Challenge.Target_M14_M40 :=
  ⟨fun n hn => obryant_all_tier_baseline_identity n hn,
   fun p x h hp hhx => pow_convexity_gap_all_p p x h hp hhx,
   fun p d M c1 k hp => behrend_dM2_curvature_lock_all_p p d M c1 k hp⟩

theorem solve_M01_M03_M04_M07 : Challenge.Target_M01_M03_M04_M07 :=
  ⟨fun d f hpm x hs hlen hbd => gowers_u_succ_dim_eq_one_all_f2 d f hpm x hs hlen hbd,
   UT4.ut4_int_exact_3step_nilpotent.1,
   f7_2_cubic_blindspot_5ap_skew,
   fun r a len P Q hsep => ghost_window_parametric_len r a len P Q hsep⟩

theorem solve_M18_M17 : Challenge.Target_M18_M17 := by
  have h := exact_order18_20_21_D18_F20_F21
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2,
         fun q hq pO hp hc => bose_plane_pencil_cap_upper_all_q q hq pO hp hc⟩

theorem solve_M24_M25_M26_M27_M38 : Challenge.Target_M24_M25_M26_M27_M38 :=
  ⟨fun N A hmax => mod4_parity_saturation_all_N N A hmax,
   fun b k v F vs hval hdrop => biased_erdos_selfridge_round_invariant b k v F vs hval hdrop,
   fun E U I F hi hiu hfi => hypergraph_container_soundness E U I F hi hiu hfi,
   goutam_pal_4ap_ilp_refutation_and_gap_law.2.2,
   fun M1 M2 k A1 A2 hc h1 h2 => crt_periodic_lift_composition M1 M2 k A1 A2 hc h1 h2⟩

theorem solve_M31_M19_M30_M29 : Challenge.Target_M31_M19_M30_M29 := by
  have hs := shannon_ten_new_odd_cycle_records
  have hp := paley_sarkozy_389_to_401
  have he := erdos160_product_upper_all_t
  exact ⟨hs.2.2.1, hs.2.2.2.2.2.2.2.2.2, hp.2.2, he.1⟩

/-- Explicit non-vacuity witnesses confirming hypothesis bundles are satisfiable. -/
theorem non_vacuity_witnesses :
    (∃ A : List Nat, IsMaximal3APFree 16 A ∧ A.length = 4) ∧
    (∃ x : Nat → Nat, Is4APILPFeasible 5 x ∧ sumArr 5 x = 6) ∧
    (IsPaleyIndep 281 [0, 3, 278, 240, 189, 107, 237]) ∧
    (IsValidErdos160 23 7 (prodCol23 1)) := by
  refine ⟨?_, ?_, paley_sarkozy_269_to_317.2.2.1.1, erdos160_product_upper_all_t.1 1⟩
  · refine ⟨[5, 6, 9, 10], ?_, rfl⟩
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro a ha b hb c hc hab hbc heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;> omega
    · intro x hx hnot
      have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 7 ∨ x = 8 ∨
                    x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnot; omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨5, by decide, 10, by decide, by decide, by decide⟩
      · exact Or.inr ⟨5, by decide, 9, by decide, by decide, by decide⟩
      · exact Or.inr ⟨6, by decide, 10, by decide, by decide, by decide⟩
      · exact Or.inr ⟨6, by decide, 9, by decide, by decide, by decide⟩
      · exact Or.inr ⟨5, by decide, 6, by decide, by decide, by decide⟩
      · exact Or.inl ⟨5, by decide, 9, by decide, by decide, by decide⟩
      · exact Or.inl ⟨6, by decide, 10, by decide, by decide, by decide⟩
      · exact Or.inr ⟨10, by decide, 9, by decide, by decide, by decide⟩
      · exact Or.inr ⟨9, by decide, 6, by decide, by decide, by decide⟩
      · exact Or.inr ⟨9, by decide, 5, by decide, by decide, by decide⟩
      · exact Or.inr ⟨10, by decide, 6, by decide, by decide, by decide⟩
      · exact Or.inr ⟨10, by decide, 5, by decide, by decide, by decide⟩
  · exact ⟨fun i => if i == 0 || i == 4 then 3 else 0,
           goutam_pal_4ap_ilp_refutation_and_gap_law.1.1,
           goutam_pal_4ap_ilp_refutation_and_gap_law.1.2.1⟩

/-- Explicit adversarial negative controls proving checkers reject invalid inputs. -/
theorem adversarial_negative_controls :
    checkBinarySyndrome 25 2 1388 [1, 6, 37, 224] = false ∧
    checkPaleyWitness 269 [0, 1] = false ∧
    isMaximal3APFreeBool 16 [5, 6, 9] = false ∧
    has3Distinct 1 2 1 2 = false := by
  decide +kernel

end Solution
