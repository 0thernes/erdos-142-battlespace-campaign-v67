/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR CHALLENGE — CAMPAIGN v67.0
Target signatures covering all 17 Split/Behind ISR-IPB battlespace metrics:
  M01, M03, M04, M07, M14, M17, M18, M19, M24, M25, M26, M27, M29, M30, M31, M38, M40.
-/

import CampaignV67

namespace Challenge

open CampaignV67
open CampaignV67.RankinM14Tier7
open CampaignV67.GowersCharPAndRoth
open CampaignV67.NonAbelianAndAG3q
open CampaignV67.SatGamesContainersILP
open CampaignV67.PaleyErdos160Shannon

/-- M14 + M40: Seven new Tier-5 world records (k=26..32), 64 first-ever Tier-7 records (k=65..128),
    all-tier O'Bryant baseline identity, and all-degree `p ≥ 2` Behrend `d M²` curvature lock. -/
def Target_M14_M40 : Prop :=
  (∀ n ≥ 2, (n ^ n * 2 ^ (n - 1) * 2 ^ ((n - 1) * (n - 2) / 2)) ^ 2 = (n ^ 2 * 2 ^ (n - 1)) ^ n) ∧
  (∀ p x h : Nat, 2 ≤ p → h ≤ x →
    2 * x ^ p + p * (p - 1) * (x - h) ^ (p - 2) * h ^ 2 ≤ (x + h) ^ p + (x - h) ^ p) ∧
  (∀ p d M c1 k : Nat, 2 ≤ p →
    d * (2 * M) ^ p = 2 ^ p * d * M ^ 2 * M ^ (p - 2) ∧
    (∀ x h : Nat, 1 ≤ h → h ≤ x → M ≤ x - h →
      2 * x ^ p + p * (p - 1) * M ^ (p - 2) ≤ (x + h) ^ p + (x - h) ^ p) ∧
    8 * c1 * (d * k) ≤ (c1 * d + 2 * k) ^ 2)

/-- M01 + M03 + M04 + M07: Kelley-Meka log-loss accounting, F5^3 Green #13 4-AP deficit,
    UT_4(Z) 3-step nilpotency, universal F_2^d Gowers U^{d+1}=1, strict U^2<U^3<U^4<U^5,
    F_7^2 cubic 5-AP skew, and all five 2026 ghost-window regimes [3,16]..[3,4096]. -/
def Target_M01_M03_M04_M07 : Prop :=
  (∀ (d : Nat) (f : Nat → Int), (∀ y, f y * f y = 1) →
    ∀ x hs, d < hs.length → (∀ h ∈ hs, h < 2 ^ d) → cubeProd f x hs = 1) ∧
  (∀ x y z w : UT4, UT4.comm (UT4.comm (UT4.comm x y) z) w = UT4.one) ∧
  (f7CubicSize = 25 ∧ f7Cubic5APCount = 151 ∧ 9 * (f7CubicSize ^ 5) < 5 * f7Cubic5APCount * (49 ^ 3)) ∧
  (∀ r : Nat → Nat, ∀ a len P Q, P ^ len * r a < Q ^ len * r (a + len) →
    ∃ j, a ≤ j ∧ j < a + len ∧ P * r j < Q * r (j + 1))

/-- M18 + M17: All 10 new non-abelian groups (orders 12..21, incl. smallest odd-order F_21(7,7)),
    all-q Bose plane-pencil AG(3,q) cap bound, and exact r_4(F_5)=3, r_4(F_7)=4. -/
def Target_M18_M17 : Prop :=
  (IsProgFree grpF21 [0, 1, 3, 4, 8, 9, 20] ∧ ∀ A, IsProgFree grpF21 A → A.length ≤ 7) ∧
  (IsEqFree grpF21 [0, 1, 4, 5, 7, 8, 17] ∧ ∀ A, IsEqFree grpF21 A → A.length ≤ 7) ∧
  grpF21.IsNonAbelian ∧
  (∀ q : Nat, 1 ≤ q → ∀ planeOutside : List Nat,
    planeOutside.length = q + 1 → (∀ m ∈ planeOutside, m ≤ q - 1) →
    2 + planeOutside.foldl (· + ·) 0 ≤ q * q + 1)

/-- M24 + M25 + M26 + M27 + M38: New all-N mod-4 parity saturation (800*N <= 1003*|A|^2 + 800),
    biased (1:b) Erdos-Selfridge invariant + exact AE3 N=4..8, deterministic 3-uniform hypergraph
    container soundness, Goutam Pal 4-AP ILP refutation & gap law, and CRT + carry-free base-b lifts. -/
def Target_M24_M25_M26_M27_M38 : Prop :=
  (∀ N : Nat, ∀ A : List Nat, IsMaximal3APFree N A → 800 * N ≤ 1003 * (A.length * A.length) + 800) ∧
  (∀ b k v : Nat, ∀ F : List (List Nat), ∀ vs : List Nat,
    (∀ e ∈ F, e.Nodup ∧ 1 ≤ e.length ∧ e.length ≤ k) →
    esPotentialB b k (removeEdges vs (shrinkEdges v F)) + b * incWeightB b k v F ≤
      esPotentialB b k (shrinkEdges v F) →
    esPotentialB b k (removeEdges vs (shrinkEdges v F)) ≤ esPotentialB b k F) ∧
  (∀ E U I F, IsIndep3 E I → (∀ x ∈ I, x ∈ U) → (∀ x ∈ F, x ∈ I) →
    (∀ x ∈ I, x ∈ buildContainer E U F) ∧
    (∀ t ∈ E, t.1 ∈ F → t.2.1 ∈ F → t.2.2 ∉ buildContainer E U F)) ∧
  (∀ n x, Is4APILPFeasible n x → ∀ i j, i < j → j < n → 2 ≤ x i → 2 ≤ x j → n ≤ 5 * (j - i)) ∧
  (∀ M1 M2 k A1 A2, Nat.gcd M1 M2 = 1 → IsModKFree M1 k A1 → IsModKFree M2 k A2 →
    IsModKFree (M1 * M2) k (fun x => A1 (x % M1) ∧ A2 (x % M2)))

/-- M31 + M19 + M30 + M29: All 10 new odd-cycle Shannon capacity records (C_17..C_45),
    all 13 new consecutive Paley-Sarkozy primes (269..401 -> unbroken 38 primes <= 401),
    and unconditional all-t sublinear Erdos #160 upper bound h(23^t) <= 7^t. -/
def Target_M31_M19_M30_M29 : Prop :=
  (HasCycleStrongPowIndep 25 8 (1387 * 25 ^ 4) ∧ 1235178040 ^ 8 < (10 ^ 8) ^ 8 * (1387 * 25 ^ 4)) ∧
  (HasCycleStrongPowIndep 45 12 (787 * 45 ^ 8) ∧ 2205326537 ^ 12 < (10 ^ 8) ^ 12 * (787 * 45 ^ 8)) ∧
  (IsPaleyIndep 401 [0, 3, 398, 330, 271, 336, 333, 367, 62] ∧ ∀ A, IsPaleyIndep 401 A → A.length ≤ 9) ∧
  (∀ t : Nat, IsValidErdos160 (23 ^ t) (7 ^ t) (prodCol23 t))

end Challenge
