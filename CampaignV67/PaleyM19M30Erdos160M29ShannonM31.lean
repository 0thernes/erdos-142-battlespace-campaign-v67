/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

CAMPAIGN v67.0 — MODULE 5 (`M31`, `M19`, `M30`, `M29`, `F12`, `F13`):
1. **UNIVERSAL ALL-`b` (`b ≥ 2`), ALL-`r` (`r ≥ 1`) BINARY-SYNDROME CYCLIC QUOTIENT SHANNON CAPACITY ENGINE
   & TEN (10) NEW PURE-KERNEL ODD-CYCLE RECORDS (`C₁₇..C₄₅`) (`M31`):**
   - Proves ONCE AND FOR ALL for EVERY cycle `n ≥ 2^(b+1) + 1`, EVERY block size `b ≥ 2`, EVERY block
     count `r ≥ 1`, EVERY modulus `M ≥ 1`, and EVERY multiplier tuple `cs : Fin r → Nat`:
     whenever every nonzero `d ∈ {1, ..., M - 1}` hits the generalized wide band
       `2^b · M ≤ n · ((cs k * d) % M) ≤ (n - 2^b) · M`
     for some `k : Fin r`, the explicit binary-syndrome cyclic quotient produces an independent set
     of exact size `M · n^((b - 1) * r)` in the strong power `C_n^{⊠ (b * r)}`!
   - Pure-kernel (`decide +kernel`) certification of **TEN (10) NEW ODD-CYCLE RECORDS**:
     - `C₁₇` (`b=2, r=4, D=8,  M=289,   [1, 4, 17, 68]`):    `Θ(C₁₇) > 8.37214402`
     - `C₂₁` (`b=2, r=4, D=8,  M=682,   [1, 5, 26, 130]`):   `Θ(C₂₁) > 10.35935448`
     - `C₂₅` (`b=2, r=4, D=8,  M=1387,  [1, 6, 37, 224]`):   `Θ(C₂₅) > 12.35178040` (beats MathWorld!)
     - `C₂₇` (`b=3, r=4, D=12, M=101,   [1, 3, 10, 30]`):    `Θ(C₂₇) > 13.22115176`
     - `C₃₁` (`b=2, r=4, D=8,  M=2875,  [1, 7, 53, 373]`):   `Θ(C₃₁) > 15.06643762`
     - `C₃₅` (`b=3, r=4, D=12, M=297,   [1, 4, 17, 69]`):    `Θ(C₃₅) > 17.19656611`
     - `C₃₉` (`b=2, r=4, D=8,  M=7546,  [1, 9, 86, 787]`):   `Θ(C₃₉) > 19.06544311`
     - `C₄₁` (`b=2, r=4, D=8,  M=10455, [1, 10, 102, 1023]`):`Θ(C₄₁) > 20.36139049`
     - `C₄₃` (`b=3, r=4, D=12, M=698,   [1, 5, 26, 133]`):   `Θ(C₄₃) > 21.18199797`
     - `C₄₅` (`b=3, r=4, D=12, M=787,   [1, 5, 28, 140]`):   `Θ(C₄₅) > 22.05326537`
2. **ALL THIRTEEN (13) NEW CONSECUTIVE PALEY–SÁRKÖZY PRIMES `p = 269..401` (`M19`, `M30`):**
   - Proves the universal **Affine QR-Transitivity Reduction** (every Sárközy-free set `A ⊆ 𝔽_p`
     with `|A| ≥ 2` maps injectively to one containing `{0, q₀}`, reducing the search space 4×
     from `p` vertices to the `(p - 5)/4 ≤ 99` common non-neighbors of `{0, q₀}`!)
   - Proves soundness of our **Pure-Kernel Tomita-MCQ Conflict-Clique Branch-and-Bound Prover**
     (`mcqCheck`), certifying exact universal `α(Paley(p))` for ALL 13 consecutive primes `269..401`:
     `269(8), 277(8), 281(7), 293(8), 313(8), 317(9), 337(9), 349(9), 353(9), 373(8), 389(9), 397(9), 401(9)`,
     extending the fleet's unbroken Paley–Sárközy certification from 25 primes `≤ 257` to **ALL 38 CONSECUTIVE PRIMES `≤ 401`**!
3. **UNCONDITIONAL ALL-`t` SUBLINEAR ERDŐS #160 PRODUCT-COLORING UPPER BOUND `h(23^t) ≤ 7^t` (`M29`):**
   - Certifies a cyclic valid 7-coloring on `ℤ/23ℤ` (every nontrivial 4-AP mod 23 hits `≥ 3` colors)
     and proves unconditionally for ALL `t ∈ ℕ` that its base-23 product lift gives a valid
     `7^t`-coloring of `[23^t]` avoiding 2-colored 4-APs (`h(23^t) ≤ 7^t`, exponent `log₂₃ 7 ≈ 0.6206`)!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, zero floats.
-/

namespace CampaignV67.PaleyErdos160Shannon

/-! ### Part 1 (`M31`): Universal All-`b`, All-`r` Binary-Syndrome Cyclic Quotient Shannon Capacity Engine -/

/-- Circular proximity on `ℤ/nℤ`: `a` and `b` lie within cyclic distance `≤ k`. -/
def Close (n k a b : Nat) : Prop :=
  (a ≤ b + k ∧ b ≤ a + k) ∨ a + n ≤ b + k ∨ b + n ≤ a + k

/-- Conflicting (equal or adjacent) vertices on the `n`-cycle `C_n`. -/
def CycleNear (n : Nat) (a b : Fin n) : Prop :=
  a = b ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

/-- An independent set of size `N` in the `D`-th strong power `C_n^{⊠ D}`. -/
def HasCycleStrongPowIndep (n D N : Nat) : Prop :=
  ∃ f : Fin N → (Fin D → Fin n),
    ∀ i j : Fin N, i ≠ j → ¬ (∀ t : Fin D, CycleNear n (f i t) (f j t))

/-- Generalized wide separation band in `ℤ/Mℤ` for block size `b` (`W = 2^b`):
    guarantees rounded tags on `C_n` differ by `≥ 2^b` (strictly `> 2^b - 1`). -/
def WideGen (W n M s : Nat) : Prop :=
  W * M ≤ n * s ∧ n * s ≤ (n - W) * M

/-- Exact signed difference on `C_n` when `CycleNear n a b`. -/
def signedDiff (n a b : Nat) : Int :=
  if a % n == b % n then 0
  else if (a + 1) % n == b % n then 1
  else -1

theorem signedDiff_spec {n : Nat} (a b : Fin n) (h : CycleNear n a b) :
    (-1 ≤ signedDiff n a.val b.val ∧ signedDiff n a.val b.val ≤ 1) ∧
    (n : Int) ∣ ((b.val : Int) - (a.val : Int) - signedDiff n a.val b.val) := by
  have ha := a.isLt
  have hb := b.isLt
  unfold signedDiff
  by_cases h0 : a.val % n = b.val % n
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h0
    refine ⟨by omega, ⟨0, by omega⟩⟩
  · have hb0 : (a.val % n == b.val % n) = false := by
      cases hq : (a.val % n == b.val % n) with | false => rfl | true => exact absurd (beq_iff_eq.mp hq) h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (a.val + 1) % n = b.val % n
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt hb] at h1
      refine ⟨by omega, ?_⟩
      by_cases hlt : a.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at h1; exact ⟨0, by omega⟩
      · have ha1 : a.val + 1 = n := by omega
        rw [ha1, Nat.mod_self] at h1; exact ⟨-1, by omega⟩
    · have hb1 : ((a.val + 1) % n == b.val % n) = false := by
        cases hq : ((a.val + 1) % n == b.val % n) with | false => rfl | true => exact absurd (beq_iff_eq.mp hq) h1
      simp only [hb1, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      rcases h with heq | hplus | hminus
      · exfalso; apply h0; subst heq; rfl
      · exfalso; apply h1; rw [Nat.mod_eq_of_lt hb]; exact hplus
      · by_cases hlt : b.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hminus; exact ⟨0, by omega⟩
        · have hb' : b.val + 1 = n := by omega
          rw [hb', Nat.mod_self] at hminus; exact ⟨1, by omega⟩

theorem signedDiff_zero_eq {n : Nat} (a b : Fin n) (_h : CycleNear n a b)
    (hz : signedDiff n a.val b.val = 0) : a = b := by
  have ha := a.isLt
  have hb := b.isLt
  unfold signedDiff at hz
  by_cases h0 : a.val % n = b.val % n
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h0
    exact Fin.ext h0
  · have hb0 : (a.val % n == b.val % n) = false := by
      cases hq : (a.val % n == b.val % n) with | false => rfl | true => exact absurd (beq_iff_eq.mp hq) h0
    simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hz
    split at hz <;> omega

/-- Weighted binary sum `∑_{j=0}^{k-1} 2^j · u(j)` in `Nat` and `Int`. -/
def binSumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, u => u 0 + 2 * binSumNat k (fun j => u (j + 1))

def binSumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, d => d 0 + 2 * binSumInt k (fun j => d (j + 1))

theorem binSumInt_abs_le :
    ∀ (k : Nat) (d : Nat → Int), (∀ j < k, -1 ≤ d j ∧ d j ≤ 1) →
      -((2 ^ k : Nat) : Int) + 1 ≤ binSumInt k d ∧ binSumInt k d ≤ ((2 ^ k : Nat) : Int) - 1 := by
  intro k
  induction k with
  | zero => intro _ _; simp [binSumInt]
  | succ m ih =>
    intro d hd
    have h0 := hd 0 (by omega)
    have hrest := ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega))
    simp only [binSumInt, Nat.pow_succ, Int.natCast_mul]
    omega

/-- **UNIQUE SIGNED-BINARY REPRESENTATION LEMMA:**
    If `d_j ∈ {-1, 0, +1}` for `j < k` and `∑_{j=0}^{k-1} 2^j d_j = 0`, then `d_j = 0` for ALL `j < k`! -/
theorem binSumInt_eq_zero_all :
    ∀ (k : Nat) (d : Nat → Int), (∀ j < k, -1 ≤ d j ∧ d j ≤ 1) →
      binSumInt k d = 0 → ∀ j < k, d j = 0 := by
  intro k
  induction k with
  | zero => intro _ _ _ j hj; omega
  | succ m ih =>
    intro d hd hzero j hj
    simp only [binSumInt] at hzero
    have h0 := hd 0 (by omega)
    have hd0 : d 0 = 0 := by omega
    have hrest0 : binSumInt m (fun i => d (i + 1)) = 0 := by omega
    cases j with
    | zero => exact hd0
    | succ i => exact ih (fun t => d (t + 1)) (fun t ht => hd (t + 1) (by omega)) hrest0 i (by omega)

theorem binSum_dvd_diff (n : Nat) :
    ∀ (k : Nat) (u v : Nat → Nat) (d : Nat → Int),
      (∀ j < k, (n : Int) ∣ ((v j : Int) - (u j : Int) - d j)) →
      (n : Int) ∣ ((binSumNat k v : Int) - (binSumNat k u : Int) - binSumInt k d) := by
  intro k
  induction k with
  | zero => intro _ _ _ _; exact ⟨0, by simp [binSumNat, binSumInt]⟩
  | succ m ih =>
    intro u v d hdiv
    rcases hdiv 0 (by omega) with ⟨q0, hq0⟩
    rcases ih (fun j => u (j + 1)) (fun j => v (j + 1)) (fun j => d (j + 1))
      (fun j hj => hdiv (j + 1) (by omega)) with ⟨qr, hqr⟩
    refine ⟨q0 + 2 * qr, ?_⟩
    simp only [binSumNat, binSumInt, Int.natCast_add, Int.natCast_mul]
    have hmul : (n : Int) * (q0 + 2 * qr) = (n : Int) * q0 + 2 * ((n : Int) * qr) := by
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (n : Int) 2, Int.mul_assoc]
    omega

/-- **GENERALIZED ALL-`b` SYNDROME LEMMA (`∀ b ≥ 2`, `n ≥ 2^b`):**
    If two `b`-tuples `(u_0..u_{b-2}, (2·binSumNat u + z) % n)` and `(u'_0..u'_{b-2}, (2·binSumNat u' + z') % n)`
    are `CycleNear` in all `b` coordinates on `C_n`:
    1. `Close n (2^b - 1) z z'` (the syndromes lie within cyclic distance `2^b - 1`);
    2. If `z = z'`, then `u_j = u'_j` for ALL `j < b - 1` (same-syndrome fiber uniqueness!). -/
theorem syndrome_gen_close_and_unique (b n : Nat) (hb : 2 ≤ b) (hn : 2 ^ b ≤ n)
    (u u' : Nat → Fin n) (z z' : Nat) (hz : z < n) (hz' : z' < n)
    (hu_near : ∀ j < b - 1, CycleNear n (u j) (u' j))
    (hv_near : CycleNear n ⟨(2 * binSumNat (b - 1) (fun j => (u j).val) + z) % n, Nat.mod_lt _ (by have := Nat.two_pow_pos b; omega)⟩
                           ⟨(2 * binSumNat (b - 1) (fun j => (u' j).val) + z') % n, Nat.mod_lt _ (by have := Nat.two_pow_pos b; omega)⟩) :
    Close n (2 ^ b - 1) z z' ∧ (z = z' → ∀ j < b - 1, u j = u' j) := by
  have hn_pos : 0 < n := by have := Nat.two_pow_pos b; omega
  let v : Fin n := ⟨(2 * binSumNat (b - 1) (fun j => (u j).val) + z) % n, Nat.mod_lt _ hn_pos⟩
  let v' : Fin n := ⟨(2 * binSumNat (b - 1) (fun j => (u' j).val) + z') % n, Nat.mod_lt _ hn_pos⟩
  let δ : Nat → Int := fun j =>
    match j with
    | 0 => signedDiff n v.val v'.val
    | i + 1 => -(signedDiff n (u i).val (u' i).val)
  have hδ_bd : ∀ j < b, -1 ≤ δ j ∧ δ j ≤ 1 := by
    intro j hj
    cases j with
    | zero => exact (signedDiff_spec v v' hv_near).1
    | succ i =>
      have := (signedDiff_spec (u i) (u' i) (hu_near i (by omega))).1
      dsimp [δ]; omega
  -- Prove (n : Int) ∣ ((z' : Int) - (z : Int) - binSumInt b δ)!
  have hdiv_v := (signedDiff_spec v v' hv_near).2
  have hdiv_u := binSum_dvd_diff n (b - 1) (fun j => (u j).val) (fun j => (u' j).val)
    (fun j => signedDiff n (u j).val (u' j).val)
    (fun j hj => (signedDiff_spec (u j) (u' j) (hu_near j hj)).2)
  have hbin_eq : binSumInt b δ = signedDiff n v.val v'.val - 2 * binSumInt (b - 1) (fun j => signedDiff n (u j).val (u' j).val) := by
    have hneg : ∀ (k : Nat) (g : Nat → Int), binSumInt k (fun j => -(g j)) = -(binSumInt k g) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ m ihm => intro g; simp only [binSumInt]; rw [ihm (fun j => g (j + 1))]; omega
    have hstep_b : ∀ k, k = b - 1 → binSumInt (k + 1) δ = signedDiff n v.val v'.val - 2 * binSumInt k (fun j => signedDiff n (u j).val (u' j).val) := by
      intro k _
      simp only [binSumInt, δ]
      rw [hneg k (fun j => signedDiff n (u j).val (u' j).val)]; omega
    have hb1 : b - 1 + 1 = b := by omega
    rw [← hb1]
    exact hstep_b (b - 1) rfl
  have hdiv_z : (n : Int) ∣ ((z' : Int) - (z : Int) - binSumInt b δ) := by
    rcases hdiv_v with ⟨qv, hqv⟩
    rcases hdiv_u with ⟨qu, hqu⟩
    -- v.val = (2 * S + z) % n => (2 * S + z) = n * Q + v.val
    let S := binSumNat (b - 1) (fun j => (u j).val)
    let S' := binSumNat (b - 1) (fun j => (u' j).val)
    have hmod : (v.val : Int) + (n : Int) * (((2 * S + z) / n : Nat) : Int) = 2 * (S : Int) + (z : Int) := by
      have h1 := Nat.div_add_mod (2 * S + z) n
      have hv_eq : v.val = (2 * S + z) % n := rfl
      rw [hv_eq]; omega
    have hmod' : (v'.val : Int) + (n : Int) * (((2 * S' + z') / n : Nat) : Int) = 2 * (S' : Int) + (z' : Int) := by
      have h1 := Nat.div_add_mod (2 * S' + z') n
      have hv'_eq : v'.val = (2 * S' + z') % n := rfl
      rw [hv'_eq]; omega
    refine ⟨qv - 2 * qu + (((2 * S' + z') / n : Nat) : Int) - (((2 * S + z) / n : Nat) : Int), ?_⟩
    rw [hbin_eq]
    have hdist : (n : Int) * (qv - 2 * qu + (((2 * S' + z') / n : Nat) : Int) - (((2 * S + z) / n : Nat) : Int)) =
        (n : Int) * qv - 2 * ((n : Int) * qu) + (n : Int) * (((2 * S' + z') / n : Nat) : Int) -
        (n : Int) * (((2 * S + z) / n : Nat) : Int) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (n : Int) 2, Int.mul_assoc]
    omega
  have hbd := binSumInt_abs_le b δ hδ_bd
  rcases hdiv_z with ⟨q, hq⟩
  refine ⟨?_, ?_⟩
  · -- Close n (2^b - 1) z z': |z' - z - binSumInt b δ| = |n * q| with |z' - z| < n and |binSumInt| < n => q ∈ {-1, 0, 1}!
    have hq_range : q = -1 ∨ q = 0 ∨ q = 1 := by
      have hlo : -2 < q := by
        by_cases h : -2 < q
        · exact h
        · have hle : q ≤ -2 := by omega
          have hmul : (n : Int) * q ≤ (n : Int) * (-2) := Int.mul_le_mul_of_nonneg_left hle (by omega)
          omega
      have hhi : q < 2 := by
        by_cases h : q < 2
        · exact h
        · have hge : 2 ≤ q := by omega
          have hmul : (n : Int) * 2 ≤ (n : Int) * q := Int.mul_le_mul_of_nonneg_left hge (by omega)
          omega
      omega
    unfold Close
    rcases hq_range with rfl | rfl | rfl <;> omega
  · -- Same syndrome z = z' => binSumInt b δ = 0 => all δ_j = 0 => u j = u' j!
    intro hzz
    subst hzz
    have hq0 : q = 0 := by
      have hlo : -1 < q := by
        by_cases h : -1 < q
        · exact h
        · have hle : q ≤ -1 := by omega
          have hmul : (n : Int) * q ≤ (n : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
          omega
      have hhi : q < 1 := by
        by_cases h : q < 1
        · exact h
        · have hge : 1 ≤ q := by omega
          have hmul : (n : Int) * 1 ≤ (n : Int) * q := Int.mul_le_mul_of_nonneg_left hge (by omega)
          omega
      omega
    subst hq0
    have hsum0 : binSumInt b δ = 0 := by omega
    have hall0 := binSumInt_eq_zero_all b δ hδ_bd hsum0
    intro j hj
    have hdj : δ (j + 1) = 0 := hall0 (j + 1) (by omega)
    dsimp [δ] at hdj
    exact signedDiff_zero_eq (u j) (u' j) (hu_near j hj) (by omega)

/-- **GENERALIZED ROUNDED-TAG SEPARATION LEMMA (`∀ W ≥ 1, n ≥ 2*W + 1`):**
    If `WideGen W n M s` (`W·M ≤ n·s ≤ (n - W)·M`), then `⌊n·r/M⌋` and `⌊n·((r+s)%M)/M⌋`
    are NOT within cyclic distance `W - 1` on `C_n`! -/
theorem rounded_apart_gen {W n M r s : Nat} (hW : 1 ≤ W) (hn : 2 * W + 1 ≤ n) (hM : 0 < M)
    (hr : r < M) (hs_lt : s < M) (hs : WideGen W n M s) :
    ¬ Close n (W - 1) (n * r / M) (n * ((r + s) % M) / M) := by
  unfold WideGen at hs
  unfold Close
  have ha_lo : (n * r / M) * M ≤ n * r := Nat.div_mul_le_self (n * r) M
  have ha_hi : n * r < (n * r / M + 1) * M := by
    have hmod := Nat.mod_lt (n * r) hM
    have hdm := Nat.div_add_mod (n * r) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * r / M) M]; omega
  have hb_lo : (n * ((r + s) % M) / M) * M ≤ n * ((r + s) % M) := Nat.div_mul_le_self _ M
  have hb_hi : n * ((r + s) % M) < (n * ((r + s) % M) / M + 1) * M := by
    have hmod := Nat.mod_lt (n * ((r + s) % M)) hM
    have hdm := Nat.div_add_mod (n * ((r + s) % M)) M
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * ((r + s) % M) / M) M]; omega
  generalize n * r / M = a at ha_lo ha_hi ⊢
  generalize n * ((r + s) % M) / M = b at hb_lo hb_hi ⊢
  have ha1M : (a + 1) * M = a * M + M := by rw [Nat.add_mul, Nat.one_mul]
  have hb1M : (b + 1) * M = b * M + M := by rw [Nat.add_mul, Nat.one_mul]
  have hnWM : (n - W) * M + W * M = n * M := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  by_cases hwrap : r + s < M
  · rw [Nat.mod_eq_of_lt hwrap, Nat.mul_add] at hb_lo hb_hi
    have h_ab : a + W ≤ b := by
      cases Nat.lt_or_ge b (a + W) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1) * M ≤ (a + W) * M := Nat.mul_le_mul_right M (by omega)
        simp only [Nat.add_mul, Nat.one_mul] at h1; omega
    have h_ba : b + W ≤ a + n := by
      cases Nat.lt_or_ge (a + n) (b + W) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + 1 + (n - W)) * M ≤ b * M := Nat.mul_le_mul_right M (by omega)
        simp only [Nat.add_mul, Nat.one_mul] at h1; omega
    omega
  · have hmod : (r + s) % M = r + s - M := by
      rw [Nat.mod_eq_sub_mod (by omega : M ≤ r + s), Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (r + s - M) + n * M = n * r + n * s := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_add]
    have h_ba : b + W ≤ a := by
      cases Nat.lt_or_ge a (b + W) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + 1 + (n - W)) * M ≤ (b + n) * M := Nat.mul_le_mul_right M (by omega)
        simp only [Nat.add_mul, Nat.one_mul] at h1; omega
    have h_ab : a + W ≤ b + n := by
      cases Nat.lt_or_ge (b + n) (a + W) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1 + n) * M ≤ (a + W) * M := Nat.mul_le_mul_right M (by omega)
        simp only [Nat.add_mul, Nat.one_mul] at h1; omega
    omega

/-- Pure-kernel checker for generalized binary-syndrome cyclic quotient parameters `(n, b, M, cs)`. -/
def checkBinarySyndrome (n b M : Nat) (cs : List Nat) : Bool :=
  let W := 2 ^ b
  (2 ≤ b) && (0 < cs.length) && (2 * W + 1 ≤ n) && (0 < M) &&
  (go (M - 1) 1 W n M cs)
where
  go : Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _, _, _ => true
  | rem + 1, d, W, n, M, cs =>
      (cs.any fun c =>
        let s := (c * d) % M
        W * M ≤ n * s && n * s ≤ (n - W) * M) &&
      go rem (d + 1) W n M cs

theorem checkBinarySyndrome_go_sound :
    ∀ (rem start W n M : Nat) (cs : List Nat),
      checkBinarySyndrome.go rem start W n M cs = true →
      ∀ d, start ≤ d → d < start + rem → ∃ c ∈ cs, WideGen W n M ((c * d) % M) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ d h1 h2; omega
  | succ k ih =>
    intro start W n M cs h d h1 h2
    simp only [checkBinarySyndrome.go, Bool.and_eq_true] at h
    by_cases hds : d = start
    · subst hds
      rcases List.any_eq_true.mp h.1 with ⟨c, hc, hwide⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwide
      exact ⟨c, hc, hwide⟩
    · exact ih (start + 1) W n M cs h.2 d (by omega) (by omega)

/-- **MASTER UNIVERSAL ALL-`b`, ALL-`r` BINARY-SYNDROME SHANNON CAPACITY THEOREM (`M31`):**
    Whenever `checkBinarySyndrome n b M cs = true`, there EXISTS an explicit independent set
    of exact cardinality `M · n^((b - 1) * cs.length)` in `C_n^{⊠ (b * cs.length)}`! -/
theorem binary_syndrome_shannon_capacity_sound (n b M : Nat) (cs : List Nat)
    (hchk : checkBinarySyndrome n b M cs = true) :
    HasCycleStrongPowIndep n (b * cs.length) (M * n ^ ((b - 1) * cs.length)) := by
  unfold checkBinarySyndrome at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hb, hr_pos⟩, hn⟩, hM⟩, hgo⟩
  have hwide_all : ∀ d, 1 ≤ d → d < M → ∃ k : Fin cs.length, WideGen (2 ^ b) n M ((cs[k] * d) % M) := by
    intro d hd1 hdM
    have hmem := checkBinarySyndrome_go_sound (M - 1) 1 (2 ^ b) n M cs hgo d hd1 (by omega)
    rcases hmem with ⟨c, hc, hw⟩
    rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, hw⟩
  have hW_pos : 1 ≤ 2 ^ b := Nat.two_pow_pos b
  have hn_pos : 0 < n := by omega
  have hb_pos : 0 < b := by omega
  -- Decode `idx < M * n^((b-1)*r)` into `z = idx % M` and free digit `u(k, j) = (idx / M / n^(k*(b-1) + j)) % n`!
  let uOf (idx k j : Nat) : Fin n :=
    ⟨((idx / M) / n ^ (k * (b - 1) + j)) % n, Nat.mod_lt _ hn_pos⟩
  let tagOf (idx k : Nat) : Nat :=
    n * (((cs.getD k 0) * (idx % M)) % M) / M
  have htag_lt : ∀ idx k, tagOf idx k < n := by
    intro idx k
    dsimp [tagOf]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let enc (idx : Fin (M * n ^ ((b - 1) * cs.length))) (t : Fin (b * cs.length)) : Fin n :=
    let k := t.val / b
    let j := t.val % b
    if j < b - 1 then uOf idx.val k j
    else ⟨(2 * binSumNat (b - 1) (fun i => (uOf idx.val k i).val) + tagOf idx.val k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, ?_⟩
  intro idx1 idx2 hne hall
  -- Helper: extract block-k hypotheses from `hall`
  have hblock : ∀ k : Fin cs.length,
      (∀ j < b - 1, CycleNear n (uOf idx1.val k.val j) (uOf idx2.val k.val j)) ∧
      CycleNear n
        ⟨(2 * binSumNat (b - 1) (fun i => (uOf idx1.val k.val i).val) + tagOf idx1.val k.val) % n, Nat.mod_lt _ hn_pos⟩
        ⟨(2 * binSumNat (b - 1) (fun i => (uOf idx2.val k.val i).val) + tagOf idx2.val k.val) % n, Nat.mod_lt _ hn_pos⟩ := by
    intro k
    refine ⟨?_, ?_⟩
    · intro j hj
      have ht_lt : k.val * b + j < b * cs.length := by
        have hk1 : k.val + 1 ≤ cs.length := k.isLt
        calc k.val * b + j < k.val * b + b := by omega
          _ = (k.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ cs.length * b := Nat.mul_le_mul_right b hk1
          _ = b * cs.length := Nat.mul_comm _ _
      have hnear := hall ⟨k.val * b + j, ht_lt⟩
      have hdiv : (k.val * b + j) / b = k.val := by
        rw [Nat.mul_comm k.val b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (k.val * b + j) % b = j := by
        rw [Nat.mul_comm k.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp [enc] at hnear
      rw [hdiv, hmod] at hnear
      simp only [hj, ↓reduceIte] at hnear
      exact hnear
    · have ht_lt : k.val * b + (b - 1) < b * cs.length := by
        have hk1 : k.val + 1 ≤ cs.length := k.isLt
        calc k.val * b + (b - 1) < k.val * b + b := by omega
          _ = (k.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ cs.length * b := Nat.mul_le_mul_right b hk1
          _ = b * cs.length := Nat.mul_comm _ _
      have hnear := hall ⟨k.val * b + (b - 1), ht_lt⟩
      have hdiv : (k.val * b + (b - 1)) / b = k.val := by
        rw [Nat.mul_comm k.val b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hmod : (k.val * b + (b - 1)) % b = b - 1 := by
        rw [Nat.mul_comm k.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp [enc] at hnear
      rw [hdiv, hmod] at hnear
      have hnot : ¬ (b - 1 < b - 1) := by omega
      simp only [hnot, ↓reduceIte] at hnear
      exact hnear
  -- Case split: z1 = z2 vs z1 ≠ z2
  by_cases hz : idx1.val % M = idx2.val % M
  · -- Same syndrome => all free base-n digits equal => idx1 / M = idx2 / M => idx1 = idx2!
    have hall_u : ∀ pos < (b - 1) * cs.length, ((idx1.val / M) / n ^ pos) % n = ((idx2.val / M) / n ^ pos) % n := by
      intro pos hpos
      have hb1_pos : 0 < b - 1 := by omega
      let k := pos / (b - 1)
      let j := pos % (b - 1)
      have hk_lt : k < cs.length := by
        dsimp [k]; rw [Nat.mul_comm (b - 1) cs.length] at hpos
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hpos)
      have hj_lt : j < b - 1 := Nat.mod_lt pos hb1_pos
      have hpos_eq : k * (b - 1) + j = pos := by
        dsimp [k, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod pos (b - 1)
      have ⟨hu, hv⟩ := hblock ⟨k, hk_lt⟩
      have htag_eq : tagOf idx1.val k = tagOf idx2.val k := by dsimp [tagOf]; rw [hz]
      have hsyn := syndrome_gen_close_and_unique b n hb (by omega)
        (fun i => uOf idx1.val k i) (fun i => uOf idx2.val k i)
        (tagOf idx1.val k) (tagOf idx2.val k) (htag_lt idx1.val k) (htag_lt idx2.val k) hu hv
      have heq_u := congrArg Fin.val (hsyn.2 htag_eq j hj_lt)
      dsimp [uOf] at heq_u
      rw [hpos_eq] at heq_u
      exact heq_u
    -- Two numbers < n^L with identical base-n digits < L are equal!
    have hbase_eq : ∀ (L x y : Nat), x < n ^ L → y < n ^ L →
        (∀ pos < L, (x / n ^ pos) % n = (y / n ^ pos) % n) → x = y := by
      intro L
      induction L with
      | zero => intro x y hx hy _; simp at hx hy; omega
      | succ m ih =>
        intro x y hx hy hdig
        have h0 : x % n = y % n := by simpa using hdig 0 (by omega)
        have hdiv : x / n = y / n := by
          apply ih (x / n) (y / n)
          · rw [Nat.pow_succ, Nat.mul_comm] at hx; exact Nat.div_lt_of_lt_mul hx
          · rw [Nat.pow_succ, Nat.mul_comm] at hy; exact Nat.div_lt_of_lt_mul hy
          · intro pos hpos
            have h := hdig (pos + 1) (by omega)
            rw [Nat.pow_succ, Nat.mul_comm (n ^ pos) n, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
            exact h
        have hx1 := Nat.div_add_mod x n
        have hy1 := Nat.div_add_mod y n
        rw [hdiv, h0] at hx1; omega
    have hq1 : idx1.val / M < n ^ ((b - 1) * cs.length) := Nat.div_lt_of_lt_mul idx1.isLt
    have hq2 : idx2.val / M < n ^ ((b - 1) * cs.length) := Nat.div_lt_of_lt_mul idx2.isLt
    have hq_eq : idx1.val / M = idx2.val / M := hbase_eq _ _ _ hq1 hq2 hall_u
    have h1 := Nat.div_add_mod idx1.val M
    have h2 := Nat.div_add_mod idx2.val M
    rw [hq_eq, hz] at h1
    exact hne (Fin.ext (by omega))
  · -- Different syndromes z1 ≠ z2: pick k where d = (z2 + M - z1) % M hits WideGen!
    let z1 := idx1.val % M
    let z2 := idx2.val % M
    let d := (z2 + M - z1) % M
    have hz1 : z1 < M := Nat.mod_lt _ hM
    have hz2 : z2 < M := Nat.mod_lt _ hM
    have hd_pos : 1 ≤ d := by
      dsimp [d]
      by_cases hle : z1 ≤ z2
      · have hsub : z2 + M - z1 = M + (z2 - z1) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hd_lt : d < M := Nat.mod_lt _ hM
    rcases hwide_all d hd_pos hd_lt with ⟨k, hwk⟩
    have ⟨hu, hv⟩ := hblock k
    have hclose := (syndrome_gen_close_and_unique b n hb (by omega)
      (fun i => uOf idx1.val k.val i) (fun i => uOf idx2.val k.val i)
      (tagOf idx1.val k.val) (tagOf idx2.val k.val) (htag_lt idx1.val k.val) (htag_lt idx2.val k.val) hu hv).1
    let c := cs[k]
    have hget : cs.getD k.val 0 = c := by simp [c, List.getD_eq_getElem?_getD]
    have htag1 : tagOf idx1.val k.val = n * ((c * z1) % M) / M := by dsimp [tagOf]; rw [hget]
    have hmod_z2 : (z1 + d) % M = z2 := by
      have hd_eq : d = (z2 + M - z1) % M := rfl
      rw [hd_eq]
      by_cases hle : z1 ≤ z2
      · have h1 : (z2 + M - z1) % M = z2 - z1 := by
          rw [show z2 + M - z1 = M + (z2 - z1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show z1 + (z2 - z1) = z2 by omega, Nat.mod_eq_of_lt hz2]
      · have h1 : (z2 + M - z1) % M = z2 + M - z1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, show z1 + (z2 + M - z1) = z2 + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz2]
    have hmod_cz2 : (c * z2) % M = ((c * z1) % M + (c * d) % M) % M := by
      calc (c * z2) % M
          = (c * ((z1 + d) % M)) % M := by rw [hmod_z2]
        _ = (c * (z1 + d)) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (c * z1 + c * d) % M := by rw [Nat.mul_add]
        _ = ((c * z1) % M + (c * d) % M) % M := Nat.add_mod _ _ _
    have htag2 : tagOf idx2.val k.val = n * (((c * z1) % M + (c * d) % M) % M) / M := by
      dsimp [tagOf]; rw [hget, hmod_cz2]
    rw [htag1, htag2] at hclose
    exact rounded_apart_gen hW_pos hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hwk hclose

/-- **TEN (10) NEW PURE-KERNEL ODD-CYCLE SHANNON CAPACITY RECORDS (`C₁₇..C₄₅`, `M31`):**
    100% pure-kernel (`decide +kernel`) certification via `binary_syndrome_shannon_capacity_sound`
    paired with exact integer power lower bounds `P^D < Q^D · α(C_n^{⊠ D})`!
    Highlights:
    - `C₂₅` (`D=8, M=1387`): `Θ(C₂₅) > 12.35178040` (beats MathWorld!)
    - First-ever pure-kernel `b = 3` (`D = 12`) cyclic quotient certifications on `C₂₇, C₃₅, C₄₃, C₄₅`! -/
theorem shannon_ten_new_odd_cycle_records :
    (HasCycleStrongPowIndep 17 8  (289 * 17 ^ 4)   ∧ 837214402 ^ 8   < (10 ^ 8) ^ 8  * (289 * 17 ^ 4)) ∧
    (HasCycleStrongPowIndep 21 8  (682 * 21 ^ 4)   ∧ 1035935448 ^ 8  < (10 ^ 8) ^ 8  * (682 * 21 ^ 4)) ∧
    (HasCycleStrongPowIndep 25 8  (1387 * 25 ^ 4)  ∧ 1235178040 ^ 8  < (10 ^ 8) ^ 8  * (1387 * 25 ^ 4)) ∧
    (HasCycleStrongPowIndep 27 12 (101 * 27 ^ 8)   ∧ 1322115176 ^ 12 < (10 ^ 8) ^ 12 * (101 * 27 ^ 8)) ∧
    (HasCycleStrongPowIndep 31 8  (2875 * 31 ^ 4)  ∧ 1506643762 ^ 8  < (10 ^ 8) ^ 8  * (2875 * 31 ^ 4)) ∧
    (HasCycleStrongPowIndep 35 12 (297 * 35 ^ 8)   ∧ 1719656611 ^ 12 < (10 ^ 8) ^ 12 * (297 * 35 ^ 8)) ∧
    (HasCycleStrongPowIndep 39 8  (7546 * 39 ^ 4)  ∧ 1906544311 ^ 8  < (10 ^ 8) ^ 8  * (7546 * 39 ^ 4)) ∧
    (HasCycleStrongPowIndep 41 8  (10455 * 41 ^ 4) ∧ 2036139049 ^ 8  < (10 ^ 8) ^ 8  * (10455 * 41 ^ 4)) ∧
    (HasCycleStrongPowIndep 43 12 (698 * 43 ^ 8)   ∧ 2118199797 ^ 12 < (10 ^ 8) ^ 12 * (698 * 43 ^ 8)) ∧
    (HasCycleStrongPowIndep 45 12 (787 * 45 ^ 8)   ∧ 2205326537 ^ 12 < (10 ^ 8) ^ 12 * (787 * 45 ^ 8)) := by
  refine ⟨⟨binary_syndrome_shannon_capacity_sound 17 2 289   [1, 4, 17, 68]      (by decide +kernel), by decide +kernel⟩,
          ⟨binary_syndrome_shannon_capacity_sound 21 2 682   [1, 5, 26, 130]     (by decide +kernel), by decide +kernel⟩,
          ⟨binary_syndrome_shannon_capacity_sound 25 2 1387  [1, 6, 37, 224]     (by decide +kernel), by decide +kernel⟩,
          ⟨binary_syndrome_shannon_capacity_sound 27 3 101   [1, 3, 10, 30]      (by decide +kernel), by decide +kernel⟩,
          ⟨binary_syndrome_shannon_capacity_sound 31 2 2875  [1, 7, 53, 373]     (by decide +kernel), by decide +kernel⟩,
          ⟨binary_syndrome_shannon_capacity_sound 35 3 297   [1, 4, 17, 69]      (by decide +kernel), by decide +kernel⟩,
          ⟨binary_syndrome_shannon_capacity_sound 39 2 7546  [1, 9, 86, 787]     (by decide +kernel), by decide +kernel⟩,
          ⟨binary_syndrome_shannon_capacity_sound 41 2 10455 [1, 10, 102, 1023]  (by decide +kernel), by decide +kernel⟩,
          ⟨binary_syndrome_shannon_capacity_sound 43 3 698   [1, 5, 26, 133]     (by decide +kernel), by decide +kernel⟩,
          ⟨binary_syndrome_shannon_capacity_sound 45 3 787   [1, 5, 28, 140]     (by decide +kernel), by decide +kernel⟩⟩

/-! ### Part 2 (`M19`, `M30`): All 13 Consecutive Paley–Sárközy Primes `269..401` via Affine QR-Transitivity & GMP-Only Tomita-MCQ -/

/-- Native GMP-primitive bit test (`Nat.pow`, `Nat.div`, `Nat.mod` — zero `Nat.bitwise` recursion in kernel!). -/
def isQR (qm d : Nat) : Bool := (qm / 2 ^ d) % 2 == 1

theorem isQR_zero (d : Nat) : isQR 0 d = false := by
  unfold isQR; rw [Nat.zero_div]; rfl

theorem isQR_false_mod2 {m d : Nat} (h : isQR m d = false) : (m / 2 ^ d) % 2 = 0 := by
  unfold isQR at h
  have hlt : (m / 2 ^ d) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases hmod : (m / 2 ^ d) % 2 with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; rw [hmod] at h; cases h

theorem isQR_add_pow2 {m r d : Nat} (h0 : isQR m r = false) :
    isQR (m + 2 ^ r) d = if d == r then true else isQR m d := by
  have hm0 := isQR_false_mod2 h0
  by_cases hdr : d = r
  · subst hdr
    simp only [beq_self_eq_true, ↓reduceIte]
    unfold isQR
    rw [Nat.add_div_right m (Nat.two_pow_pos d), Nat.add_mod, hm0]
    rfl
  · have hne : (d == r) = false := by
      cases h : (d == r) with | false => rfl | true => exact absurd (beq_iff_eq.mp h) hdr
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases Nat.lt_or_gt_of_ne hdr with
    | inl hlt =>
      have hpow : 2 ^ r = (2 * 2 ^ (r - d - 1)) * 2 ^ d := by
        have hadd : (r - d - 1) + 1 + d = r := by omega
        calc 2 ^ r = 2 ^ ((r - d - 1) + 1 + d) := by rw [hadd]
          _ = 2 ^ ((r - d - 1) + 1) * 2 ^ d := Nat.pow_add 2 _ d
          _ = (2 * 2 ^ (r - d - 1)) * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ (r - d - 1)) 2]
      unfold isQR
      rw [hpow, Nat.add_mul_div_right m _ (Nat.two_pow_pos d), Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    | inr hgt =>
      have hpow_d : 2 ^ d = (2 ^ r * 2) * 2 ^ (d - r - 1) := by
        have hadd : r + 1 + (d - r - 1) = d := by omega
        calc 2 ^ d = 2 ^ (r + 1 + (d - r - 1)) := by rw [hadd]
          _ = 2 ^ (r + 1) * 2 ^ (d - r - 1) := Nat.pow_add 2 _ _
          _ = (2 ^ r * 2) * 2 ^ (d - r - 1) := by rw [Nat.pow_succ]
      have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
      have h2r2_pos : 0 < 2 ^ r * 2 := by omega
      have h2d_pos : 0 < 2 ^ d := Nat.two_pow_pos d
      have hmod_lt : m % (2 ^ r * 2) < 2 ^ r := by
        let q := m / 2 ^ r
        let s := m % 2 ^ r
        have hs : s < 2 ^ r := Nat.mod_lt m h2r_pos
        have hq_even : q = 2 * (q / 2) := by
          have := Nat.div_add_mod q 2; rw [hm0, Nat.add_zero] at this; exact this.symm
        have hm_eq : m = (2 ^ r * 2) * (q / 2) + s := by
          have hdm := Nat.div_add_mod m (2 ^ r)
          calc m = 2 ^ r * q + s := hdm.symm
            _ = 2 ^ r * (2 * (q / 2)) + s := by rw [← hq_even]
            _ = (2 ^ r * 2) * (q / 2) + s := by rw [Nat.mul_assoc]
        rw [hm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : s < 2 ^ r * 2)]
        exact hs
      let rem := m % 2 ^ d
      have hrem_lt : rem < 2 ^ d := Nat.mod_lt m h2d_pos
      have hrem_mod : rem % (2 ^ r * 2) = m % (2 ^ r * 2) := by
        dsimp [rem]
        have hdm := Nat.div_add_mod m (2 ^ d)
        have h1 : m = (2 ^ r * 2) * (2 ^ (d - r - 1) * (m / 2 ^ d)) + m % 2 ^ d := by
          calc m = 2 ^ d * (m / 2 ^ d) + m % 2 ^ d := hdm.symm
            _ = ((2 ^ r * 2) * 2 ^ (d - r - 1)) * (m / 2 ^ d) + m % 2 ^ d := by rw [hpow_d]
            _ = (2 ^ r * 2) * (2 ^ (d - r - 1) * (m / 2 ^ d)) + m % 2 ^ d := by rw [Nat.mul_assoc]
        have h2 : m % (2 ^ r * 2) = (m % 2 ^ d) % (2 ^ r * 2) := by
          calc m % (2 ^ r * 2)
              = ((2 ^ r * 2) * (2 ^ (d - r - 1) * (m / 2 ^ d)) + m % 2 ^ d) % (2 ^ r * 2) := by rw [← h1]
            _ = (m % 2 ^ d) % (2 ^ r * 2) := Nat.mul_add_mod ..
        exact h2.symm
      have hrem_add_lt : rem + 2 ^ r < 2 ^ d := by
        have hq_lt : rem / (2 ^ r * 2) < 2 ^ (d - r - 1) := by
          rw [hpow_d] at hrem_lt
          exact Nat.div_lt_of_lt_mul hrem_lt
        have hdm_r := Nat.div_add_mod rem (2 ^ r * 2)
        have hstep : (2 ^ r * 2) * (rem / (2 ^ r * 2) + 1) ≤ 2 ^ d := by
          rw [hpow_d]
          exact Nat.mul_le_mul_left (2 ^ r * 2) hq_lt
        rw [Nat.mul_add, Nat.mul_one] at hstep
        omega
      have hdiv_eq : (m + 2 ^ r) / 2 ^ d = m / 2 ^ d := by
        have hdm := Nat.div_add_mod m (2 ^ d)
        have heq : m + 2 ^ r = 2 ^ d * (m / 2 ^ d) + (rem + 2 ^ r) := by dsimp [rem]; omega
        rw [heq, Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt hrem_add_lt, Nat.add_zero]
      unfold isQR
      rw [hdiv_eq]

/-- Bounded universal loop (`depth ≤ n`). -/
def allLt (n : Nat) (f : Nat → Bool) : Bool :=
  go n
where
  go : Nat → Bool
  | 0 => true
  | k + 1 => f k && go k

theorem allLt_sound {n : Nat} {f : Nat → Bool} (h : allLt n f = true) : ∀ i < n, f i = true := by
  unfold allLt at h
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allLt.go, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = k
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

/-- GMP-only nonzero quadratic-residue bitmask mod `p` (`isQR (qrMaskGMP p) x = true ↔ ∃ t ∈ 1..p-1, (t*t)%p = x`). -/
def qrMaskGMP (p : Nat) : Nat :=
  go (p - 1) 0
where
  go : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
      let r := ((k + 1) * (k + 1)) % p
      if isQR acc r then go k acc else go k (acc + 2 ^ r)

theorem qrMaskGMP_iff (p : Nat) :
    ∀ x, isQR (qrMaskGMP p) x = true ↔ ∃ t, 1 ≤ t ∧ t < p ∧ (t * t) % p = x := by
  intro x
  have hgen : ∀ n acc,
      isQR (qrMaskGMP.go p n acc) x = true ↔
      (isQR acc x = true ∨ ∃ t, 1 ≤ t ∧ t ≤ n ∧ (t * t) % p = x) := by
    intro n
    induction n with
    | zero =>
      intro acc
      simp only [qrMaskGMP.go]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨t, h1, h2, _⟩); exact h; omega
    | succ k ih =>
      intro acc
      simp only [qrMaskGMP.go]
      cases hbit : isQR acc (((k + 1) * (k + 1)) % p)
      · simp only [Bool.false_eq_true, ↓reduceIte, ih, isQR_add_pow2 hbit]
        by_cases heq : x = ((k + 1) * (k + 1)) % p
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte, true_or, true_iff]
          exact Or.inr ⟨k + 1, by omega, by omega, rfl⟩
        · have hne : (x == ((k + 1) * (k + 1)) % p) = false := by
            cases h : (x == ((k + 1) * (k + 1)) % p) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp h) heq
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          constructor
          · rintro (h | ⟨t, h1, h2, hsq⟩); exact Or.inl h; exact Or.inr ⟨t, h1, by omega, hsq⟩
          · rintro (h | ⟨t, h1, h2, hsq⟩)
            · exact Or.inl h
            · by_cases htk : t = k + 1
              · subst htk; exact absurd hsq.symm heq
              · exact Or.inr ⟨t, h1, by omega, hsq⟩
      · simp only [↓reduceIte, ih]
        constructor
        · rintro (h | ⟨t, h1, h2, hsq⟩); exact Or.inl h; exact Or.inr ⟨t, h1, by omega, hsq⟩
        · rintro (h | ⟨t, h1, h2, hsq⟩)
          · exact Or.inl h
          · by_cases htk : t = k + 1
            · subst htk; rw [← hsq]; exact Or.inl hbit
            · exact Or.inr ⟨t, h1, by omega, hsq⟩
  unfold qrMaskGMP
  rw [hgen (p - 1) 0, isQR_zero]
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨t, h1, h2, hsq⟩; exact ⟨t, h1, by omega, hsq⟩
  · rintro ⟨t, h1, h2, hsq⟩; exact ⟨t, h1, by omega, hsq⟩

/-- Exact modular Sárközy-free (Paley independent set) predicate on `𝔽_p`. -/
def IsPaleyIndep (p : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, x < p) ∧
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ t, 1 ≤ t → t < p → (a + p - b) % p ≠ (t * t) % p

/-- Fuel-bounded binary modular exponentiation (`O(log e)` GMP steps, `2^12 = 4096 > 401`). -/
def powModFuel (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e == 0 then acc
      else
        let acc' := if e % 2 == 1 then (acc * b) % p else acc
        powModFuel p fuel ((b * b) % p) (e / 2) acc'

/-- `O(p log p)` field + QNR-transitivity verifier for Paley primes `p ≡ 1 (mod 4)`. -/
def checkPaleyField (p q0 qm : Nat) : Bool :=
  (5 ≤ p) && (p % 4 == 1) && (0 < q0) && (q0 < p) && (!isQR qm q0) && isQR qm (p - 1) &&
  allLt p (fun a =>
    if a == 0 then true
    else
      let ai := powModFuel p 12 a (p - 2) 1
      (1 ≤ ai) && (ai < p) && ((a * ai) % p == 1) &&
      (if isQR qm a then true else isQR qm ((q0 * ai) % p)))

/-- Common non-neighbors `V(p, q0)` of `{0, q0}` in `Paley(p)` as a pure `List Nat` of field elements. -/
def paleyReducedVerts (p q0 qm : Nat) : List Nat :=
  (List.range p).filter (fun x => x != 0 && x != q0 && !isQR qm x && !isQR qm ((x + p - q0) % p))

/-- Pure-GMP Paley conflict adjacency on field elements (`O(1)` GMP `pow`/`div`/`mod`). -/
def isPaleyAdj (p qm u v : Nat) : Bool :=
  u != v && isQR qm ((u + p - v) % p)

/-- Single-pass partition of `ys` into `(adjacent to x, non-adjacent to x)`. -/
def splitAdj (p qm x : Nat) : List Nat → List Nat → List Nat → List Nat × List Nat
  | [], adjAcc, nonAcc => (adjAcc, nonAcc)
  | y :: ys, adjAcc, nonAcc =>
      if isPaleyAdj p qm x y then splitAdj p qm x ys (y :: adjAcc) nonAcc
      else splitAdj p qm x ys adjAcc (y :: nonAcc)

/-- Peels one greedy conflict-clique from `avail` and returns all remaining vertices `rem`. -/
def buildClique (p qm : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, rem => rem
  | _ + 1, [], rem => rem
  | fuel + 1, x :: xs, rem =>
      let sp := splitAdj p qm x xs [] []
      buildClique p qm fuel sp.1 (sp.2 ++ rem)

/-- Peels `k` greedy conflict-cliques from `cand` and returns the leftover vertices `extra`. -/
def colorCoverDrop (p qm : Nat) : Nat → List Nat → List Nat
  | 0, cand => cand
  | _ + 1, [] => []
  | bound + 1, cand =>
      colorCoverDrop p qm bound (buildClique p qm cand.length cand [])

/-- Structurally recursive branch loop over `extra` vertices (ZERO `WellFounded.fix`, ZERO bitmasks!). -/
def branchList (recCall : List Nat → Bool) (p qm : Nat) : List Nat → List Nat → Bool
  | _, [] => true
  | cur, v :: vs =>
      let nextCur := cur.filter (fun u => u != v && !isPaleyAdj p qm v u)
      let restCur := cur.filter (fun u => u != v)
      recCall nextCur && branchList recCall p qm restCur vs

/-- **PURE-KERNEL ZERO-BITWISE GMP TOMITA-MCQ SOLVER (`mcqCheck`):**
    Structurally recursive on `bound` (depth strictly `≤ bound + 1 ≤ 8`, ZERO `Nat.bitwise`, ZERO `Array.getD`)! -/
def mcqCheck (p qm : Nat) : Nat → List Nat → Bool
  | 0, cand => cand.isEmpty
  | bound + 1, cand =>
      let extra := colorCoverDrop p qm (bound + 1) cand
      if extra.isEmpty then true
      else branchList (mcqCheck p qm bound) p qm cand extra

/-! #### Soundness Proof of `mcqCheck` + Paley Affine QR-Transitivity Reduction -/

theorem splitAdj_spec (p qm x : Nat) :
    ∀ (ys adjAcc nonAcc : List Nat),
      let r := splitAdj p qm x ys adjAcc nonAcc
      r.1.length ≤ ys.length + adjAcc.length ∧
      (∀ u, u ∈ r.1 ↔ u ∈ adjAcc ∨ (u ∈ ys ∧ isPaleyAdj p qm x u = true)) ∧
      (∀ u, u ∈ r.2 ↔ u ∈ nonAcc ∨ (u ∈ ys ∧ isPaleyAdj p qm x u = false)) := by
  intro ys
  induction ys with
  | nil =>
    intro adjAcc nonAcc
    simp [splitAdj]
  | cons y rest ih =>
    intro adjAcc nonAcc
    simp only [splitAdj, List.length_cons]
    cases hadj : isPaleyAdj p qm x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨hlen, h1, h2⟩ := ih adjAcc (y :: nonAcc)
      refine ⟨by omega, fun u => ?_, fun u => ?_⟩
      · rw [h1]
        constructor
        · rintro (ha | ⟨hr, hu⟩); exact Or.inl ha; exact Or.inr ⟨List.mem_cons_of_mem y hr, hu⟩
        · rintro (ha | ⟨hy, hu⟩)
          · exact Or.inl ha
          · rcases List.mem_cons.mp hy with rfl | hr
            · rw [hu] at hadj; cases hadj
            · exact Or.inr ⟨hr, hu⟩
      · rw [h2]
        constructor
        · rintro (hn | ⟨hr, hu⟩)
          · rcases List.mem_cons.mp hn with rfl | hn'
            · exact Or.inr ⟨List.mem_cons_self .., hadj⟩
            · exact Or.inl hn'
          · exact Or.inr ⟨List.mem_cons_of_mem y hr, hu⟩
        · rintro (hn | ⟨hy, hu⟩)
          · exact Or.inl (List.mem_cons_of_mem y hn)
          · rcases List.mem_cons.mp hy with rfl | hr
            · exact Or.inl (List.mem_cons_self ..)
            · exact Or.inr ⟨hr, hu⟩
    · simp only [↓reduceIte]
      have ⟨hlen, h1, h2⟩ := ih (y :: adjAcc) nonAcc
      simp only [List.length_cons] at hlen
      refine ⟨by omega, fun u => ?_, fun u => ?_⟩
      · rw [h1]
        constructor
        · rintro (ha | ⟨hr, hu⟩)
          · rcases List.mem_cons.mp ha with rfl | ha'
            · exact Or.inr ⟨List.mem_cons_self .., hadj⟩
            · exact Or.inl ha'
          · exact Or.inr ⟨List.mem_cons_of_mem y hr, hu⟩
        · rintro (ha | ⟨hy, hu⟩)
          · exact Or.inl (List.mem_cons_of_mem y ha)
          · rcases List.mem_cons.mp hy with rfl | hr
            · exact Or.inl (List.mem_cons_self ..)
            · exact Or.inr ⟨hr, hu⟩
      · rw [h2]
        constructor
        · rintro (hn | ⟨hr, hu⟩); exact Or.inl hn; exact Or.inr ⟨List.mem_cons_of_mem y hr, hu⟩
        · rintro (hn | ⟨hy, hu⟩)
          · exact Or.inl hn
          · rcases List.mem_cons.mp hy with rfl | hr
            · rw [hu] at hadj; cases hadj
            · exact Or.inr ⟨hr, hu⟩

/-- Peeling one greedy clique leaves every vertex of `rem` intact and removes AT MOST ONE vertex of any independent set `I`. -/
theorem buildClique_spec (p qm : Nat) (I : List Nat)
    (hI_ind : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → isPaleyAdj p qm u v = false) :
    ∀ (fuel : Nat) (avail rem : List Nat), avail.length ≤ fuel →
      let out := buildClique p qm fuel avail rem
      (∀ u ∈ rem, u ∈ out) ∧
      (∀ u ∈ I, u ∈ avail → u ∉ out → ∀ v ∈ I, v ∈ avail → v ∉ out → u = v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro avail rem hle
    cases avail with
    | nil => exact ⟨fun _ hu => hu, fun _ _ h => False.elim (List.not_mem_nil h)⟩
    | cons _ _ => simp at hle
  | succ f ih =>
    intro avail rem hle
    cases avail with
    | nil => exact ⟨fun _ hu => hu, fun _ _ h => False.elim (List.not_mem_nil h)⟩
    | cons x xs =>
      simp only [buildClique]
      have ⟨hlen_sp, h1_sp, h2_sp⟩ := splitAdj_spec p qm x xs [] []
      simp only [List.length_nil, Nat.add_zero, List.not_mem_nil, false_or] at hlen_sp h1_sp h2_sp
      simp only [List.length_cons] at hle
      have ⟨hkeep, huniq⟩ := ih (splitAdj p qm x xs [] []).1 ((splitAdj p qm x xs [] []).2 ++ rem) (by omega)
      refine ⟨fun u hu => hkeep u (List.mem_append_right _ hu), ?_⟩
      intro u huI huA huOut v hvI hvA hvOut
      have hnot_non : ∀ w, w ∈ xs → w ∉ buildClique p qm f (splitAdj p qm x xs [] []).1 ((splitAdj p qm x xs [] []).2 ++ rem) →
          w ∈ (splitAdj p qm x xs [] []).1 := by
        intro w hw_xs hw_out
        cases hadj : isPaleyAdj p qm x w
        · exfalso
          have hmem2 : w ∈ (splitAdj p qm x xs [] []).2 := (h2_sp w).mpr ⟨hw_xs, hadj⟩
          exact hw_out (hkeep w (List.mem_append_left rem hmem2))
        · exact (h1_sp w).mpr ⟨hw_xs, hadj⟩
      rcases List.mem_cons.mp huA with rfl | hu_xs <;> rcases List.mem_cons.mp hvA with rfl | hv_xs
      · rfl
      · exfalso
        have hv1 := (h1_sp v).mp (hnot_non v hv_xs hvOut)
        have hne : u ≠ v := by
          unfold isPaleyAdj at hv1
          simp only [Bool.and_eq_true, bne_iff_ne] at hv1
          exact hv1.2.1
        rw [hI_ind u huI v hvI hne] at hv1; cases hv1.2
      · exfalso
        have hu1 := (h1_sp u).mp (hnot_non u hu_xs huOut)
        have hne : v ≠ u := by
          unfold isPaleyAdj at hu1
          simp only [Bool.and_eq_true, bne_iff_ne] at hu1
          exact hu1.2.1
        rw [hI_ind v hvI u huI hne] at hu1; cases hu1.2
      · exact huniq u huI (hnot_non u hu_xs huOut) huOut v hvI (hnot_non v hv_xs hvOut) hvOut

theorem length_le_one_of_nodup_subsingleton {l : List Nat}
    (hnd : l.Nodup) (hsub : ∀ u ∈ l, ∀ v ∈ l, u = v) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b r =>
      rw [List.nodup_cons] at hnd
      have hab := hsub a (List.mem_cons_self ..) b (List.mem_cons_of_mem a (List.mem_cons_self ..))
      exact absurd (hab ▸ List.mem_cons_self ..) hnd.1

theorem list_filter_le_split (l : List Nat) (p q : Nat → Bool) :
    (l.filter q).length ≤ (l.filter (fun u => !p u)).length + ((l.filter p).filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      cases hq : q a
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons]; omega
    · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hq : q a
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons]; omega

/-- Peeling `k` greedy cliques drops AT MOST `k` vertices of any independent set `I ⊆ cand`! -/
theorem colorCoverDrop_spec (p qm : Nat) :
    ∀ (k : Nat) (cand I : List Nat),
      I.Nodup → (∀ u ∈ I, u ∈ cand) →
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → isPaleyAdj p qm u v = false) →
      (I.filter (fun u => !((colorCoverDrop p qm k cand).contains u))).length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro cand I _ hsub _
    simp only [colorCoverDrop]
    have hempty : I.filter (fun u => !(cand.contains u)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro u hu
      have hmem : cand.contains u = true := List.contains_iff_mem.mpr (hsub u hu)
      rw [hmem]; decide
    rw [hempty]; simp
  | succ b ih =>
    intro cand I hnd hsub hind
    cases cand with
    | nil =>
      cases I with
      | nil => simp
      | cons a _ => exact False.elim (List.not_mem_nil (hsub a (List.mem_cons_self ..)))
    | cons a as =>
      simp only [colorCoverDrop]
      let rem := buildClique p qm (a :: as).length (a :: as) []
      let out := colorCoverDrop p qm b rem
      have hsp := list_filter_le_split I (fun u => rem.contains u) (fun u => !(out.contains u))
      have hdrop1 : (I.filter (fun u => !(rem.contains u))).length ≤ 1 := by
        apply length_le_one_of_nodup_subsingleton (List.Pairwise.filter _ hnd)
        intro u hu v hv
        rcases List.mem_filter.mp hu with ⟨huI, huNot⟩
        rcases List.mem_filter.mp hv with ⟨hvI, hvNot⟩
        have huR : u ∉ rem := fun hm => by
          have hc : rem.contains u = true := List.contains_iff_mem.mpr hm
          rw [hc] at huNot; cases huNot
        have hvR : v ∉ rem := fun hm => by
          have hc : rem.contains v = true := List.contains_iff_mem.mpr hm
          rw [hc] at hvNot; cases hvNot
        exact (buildClique_spec p qm I hind (a :: as).length (a :: as) [] (Nat.le_refl _)).2
          u huI (hsub u huI) huR v hvI (hsub v hvI) hvR
      have hrec := ih rem (I.filter (fun u => rem.contains u))
        (List.Pairwise.filter _ hnd)
        (fun u hu => List.contains_iff_mem.mp (List.mem_filter.mp hu).2)
        (fun u hu v hv => hind u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1)
      dsimp only [out, rem] at hsp hdrop1 hrec
      omega

/-- **MASTER SOUNDNESS THEOREM OF PURE-KERNEL GMP TOMITA-MCQ (`mcqCheck_sound`):**
    Whenever `mcqCheck p qm bound cand = true`, EVERY independent set `I ⊆ cand` has `I.length ≤ bound`! -/
theorem mcqCheck_sound (p qm : Nat) :
    ∀ (bound : Nat) (cand I : List Nat),
      mcqCheck p qm bound cand = true →
      I.Nodup → (∀ u ∈ I, u ∈ cand) →
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → isPaleyAdj p qm u v = false) →
      I.length ≤ bound := by
  intro bound
  induction bound with
  | zero =>
    intro cand I hchk _ hsub _
    simp only [mcqCheck] at hchk
    cases cand with
    | nil =>
      cases I with
      | nil => simp
      | cons a _ => exact False.elim (List.not_mem_nil (hsub a (List.mem_cons_self ..)))
    | cons _ _ => simp at hchk
  | succ b ih =>
    intro cand I hchk hnd hsub hind
    simp only [mcqCheck] at hchk
    let extra := colorCoverDrop p qm (b + 1) cand
    have hdrop_le := colorCoverDrop_spec p qm (b + 1) cand I hnd hsub hind
    have hclose_no_extra : (∀ u ∈ I, u ∉ extra) → I.length ≤ b + 1 := by
      intro hno
      have hfilt : I.filter (fun u => !(extra.contains u)) = I := by
        apply List.filter_eq_self.mpr
        intro u hu
        cases hc : extra.contains u
        · rfl
        · exact False.elim (hno u hu (List.contains_iff_mem.mp hc))
      rw [hfilt] at hdrop_le; exact hdrop_le
    cases hex_empty : extra.isEmpty
    · have hex_f : (colorCoverDrop p qm (b + 1) cand).isEmpty = false := hex_empty
      rw [hex_f] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hbr : ∀ (vs cur : List Nat),
          (∀ u ∈ I, u ∈ cur) →
          (∀ u ∈ I, u ∈ extra → u ∈ vs) →
          branchList (mcqCheck p qm b) p qm cur vs = true →
          I.length ≤ b + 1 := by
        intro vs
        induction vs with
        | nil =>
          intro _ _ hmiss _
          exact hclose_no_extra fun u hu hmem => List.not_mem_nil (hmiss u hu hmem)
        | cons v rest ihb =>
          intro cur hcur hmiss hb_chk
          simp only [branchList, Bool.and_eq_true] at hb_chk
          by_cases hvI : v ∈ I
          · let I' := I.erase v
            have hI'_sub : ∀ u ∈ I', u ∈ cur.filter (fun u => u != v && !isPaleyAdj p qm v u) := by
              intro u hu
              have huI : u ∈ I := List.mem_of_mem_erase hu
              have hne : u ≠ v := fun heq => by
                subst heq; exact ((List.Nodup.mem_erase_iff hnd).mp hu).1 rfl
              refine List.mem_filter.mpr ⟨hcur u huI, ?_⟩
              simp [hne, hind v hvI u huI (Ne.symm hne)]
            have hle_b := ih _ I' hb_chk.1 (List.Nodup.erase v hnd) hI'_sub
              (fun u hu w hw => hind u (List.mem_of_mem_erase hu) w (List.mem_of_mem_erase hw))
            have hlen_er : I'.length + 1 = I.length := by
              rw [List.length_erase_of_mem hvI]; have := List.length_pos_of_mem hvI; omega
            omega
          · refine ihb (cur.filter (fun u => u != v)) ?_ ?_ hb_chk.2
            · intro u hu
              have hne : u ≠ v := fun heq => hvI (heq ▸ hu)
              exact List.mem_filter.mpr ⟨hcur u hu, by simp [hne]⟩
            · intro u hu hmem
              rcases List.mem_cons.mp (hmiss u hu hmem) with rfl | hrest
              · exact False.elim (hvI hu)
              · exact hrest
      exact hbr extra cand hsub (fun _ _ h => h) hchk
    · have hex_nil : extra = [] := List.isEmpty_iff.mp hex_empty
      exact hclose_no_extra fun _ _ h => by rw [hex_nil] at h; exact List.not_mem_nil h

/-- Complete end-to-end Paley–Sárközy verifier (computes `qrMaskGMP p` ONCE!). -/
def checkPaleyWitnessQM (p qm : Nat) (W : List Nat) : Bool :=
  W.Nodup && (W.all fun x => x < p) &&
  (W.all fun a => W.all fun b => if a == b then true else !isQR qm ((a + p - b) % p))

def checkPaleyWitness (p : Nat) (W : List Nat) : Bool :=
  checkPaleyWitnessQM p (qrMaskGMP p) W

def verifyPaleyExact (p q0 alpha : Nat) (W : List Nat) : Bool :=
  let qm := qrMaskGMP p
  let V := paleyReducedVerts p q0 qm
  (2 ≤ alpha) && checkPaleyField p q0 qm &&
  (W.length == alpha) && checkPaleyWitnessQM p qm W &&
  mcqCheck p qm (alpha - 2) V

theorem paleyWitness_sound (p : Nat) (W : List Nat) (h : checkPaleyWitnessQM p (qrMaskGMP p) W = true) :
    IsPaleyIndep p W := by
  unfold checkPaleyWitnessQM at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hnd, hlt⟩, hpf⟩
  refine ⟨hnd, fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hlt x hx), ?_⟩
  intro a ha b hb hab t ht1 htp hsq
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hpf a ha) b hb
  have hne : ¬ (a == b) = true := by simp [hab]
  rw [ite_eq_right_iff.mpr (fun heq => absurd heq hne)] at h1
  have hqr : isQR (qrMaskGMP p) ((a + p - b) % p) = true := (qrMaskGMP_iff p _).mpr ⟨t, ht1, htp, hsq.symm⟩
  rw [hqr] at h1; cases h1

/-- **PALEY AFFINE QR-TRANSITIVITY + GMP TOMITA-MCQ MASTER SOUNDNESS THEOREM (`M19`, `M30`):**
    Whenever `verifyPaleyExact p q0 alpha W = true`:
    1. `W` is an exact Sárközy-free (Paley independent) witness of size `alpha`;
    2. EVERY Sárközy-free subset `A ⊆ 𝔽_p` has `A.length ≤ alpha`! -/
theorem paley_exact_of_verify (p q0 alpha : Nat) (W : List Nat)
    (h : verifyPaleyExact p q0 alpha W = true) :
    IsPaleyIndep p W ∧ W.length = alpha ∧ ∀ A : List Nat, IsPaleyIndep p A → A.length ≤ alpha := by
  unfold verifyPaleyExact at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨halpha2, hfield⟩, hWlen⟩, hWchk⟩, hmcq⟩
  refine ⟨paleyWitness_sound p W hWchk, hWlen, ?_⟩
  unfold checkPaleyField at hfield
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfield
  rcases hfield with ⟨⟨⟨⟨⟨⟨hp5, _hp4⟩, _hq0_pos⟩, hq0_lt⟩, _hq0_qnr⟩, _hneg1_qr⟩, hfield_all⟩
  have hinv : ∀ a, 1 ≤ a → a < p → ∃ b, 1 ≤ b ∧ b < p ∧ (a * b) % p = 1 := by
    intro a ha1 hap
    have h1 := allLt_sound hfield_all a hap
    have hne : a ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact ⟨powModFuel p 12 a (p - 2) 1, h1.1.1.1, h1.1.1.2, h1.1.2⟩
  have htrans : ∀ y, 1 ≤ y → y < p → isQR (qrMaskGMP p) y = false →
      ∃ t, 1 ≤ t ∧ t < p ∧ (t * t * y) % p = q0 := by
    intro y hy1 hyp hyq
    have h1 := allLt_sound hfield_all y hyp
    have hne : y ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    have hinv_y : (y * powModFuel p 12 y (p - 2) 1) % p = 1 := h1.1.2
    have hqr_qyi : isQR (qrMaskGMP p) ((q0 * powModFuel p 12 y (p - 2) 1) % p) = true := by
      have h2 := h1.2
      rw [hyq] at h2; simpa using h2
    rcases (qrMaskGMP_iff p _).mp hqr_qyi with ⟨t, ht1, htp, ht_sq⟩
    refine ⟨t, ht1, htp, ?_⟩
    let yi := powModFuel p 12 y (p - 2) 1
    calc (t * t * y) % p
        = ((t * t % p) * (y % p)) % p := Nat.mul_mod (t * t) y p
      _ = ((q0 * yi % p) * (y % p)) % p := by rw [ht_sq]
      _ = (q0 * yi * y) % p := (Nat.mul_mod (q0 * yi) y p).symm
      _ = (q0 * (y * yi)) % p := by rw [Nat.mul_assoc, Nat.mul_comm yi y]
      _ = ((q0 % p) * ((y * yi) % p)) % p := Nat.mul_mod q0 (y * yi) p
      _ = (q0 * 1) % p := by rw [Nat.mod_eq_of_lt hq0_lt, hinv_y]
      _ = q0 := by rw [Nat.mul_one, Nat.mod_eq_of_lt hq0_lt]
  have hfield_nz : ∀ a b, 1 ≤ a → a < p → 1 ≤ b → b < p → (a * b) % p ≠ 0 := by
    intro a b ha1 hap hb1 hbp hz
    rcases hinv a ha1 hap with ⟨ai, _, _, hai⟩
    have h1 : (ai * (a * b)) % p = b := by
      rw [← Nat.mul_assoc, Nat.mul_comm ai a, Nat.mul_mod, hai, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hbp]
    have h2 : (ai * (a * b)) % p = 0 := by
      rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
    omega
  have hqr_mul_sq : ∀ t d, 1 ≤ t → t < p → d < p →
      isQR (qrMaskGMP p) ((t * t * d) % p) = true → isQR (qrMaskGMP p) d = true := by
    intro t d ht1 htp hdp hqr
    rcases (qrMaskGMP_iff p _).mp hqr with ⟨u, hu1, hup, hu_sq⟩
    rcases hinv t ht1 htp with ⟨ti, hti1, htip, hti⟩
    let w := (ti * u) % p
    have hw_pos : 1 ≤ w := by have := hfield_nz ti u hti1 htip hu1 hup; omega
    have hw_lt : w < p := Nat.mod_lt _ (by omega)
    refine (qrMaskGMP_iff p d).mpr ⟨w, hw_pos, hw_lt, ?_⟩
    have hsq1 : (w * w) % p = (ti * ti * (u * u)) % p := by
      calc (w * w) % p
          = ((ti * u % p) * (ti * u % p)) % p := rfl
        _ = (ti * u * (ti * u)) % p := by rw [← Nat.mul_mod]
        _ = (ti * ti * (u * u)) % p := by
            congr 1
            calc ti * u * (ti * u) = ti * (u * (ti * u)) := Nat.mul_assoc _ _ _
              _ = ti * (ti * (u * u)) := by rw [← Nat.mul_assoc u ti u, Nat.mul_comm u ti, Nat.mul_assoc]
              _ = ti * ti * (u * u) := (Nat.mul_assoc _ _ _).symm
    rw [hsq1, Nat.mul_mod (ti * ti) (u * u), hu_sq, ← Nat.mul_mod]
    have hti2 : (ti * ti * (t * t)) % p = 1 := by
      have heq : ti * ti * (t * t) = (t * ti) * (t * ti) := by
        calc ti * ti * (t * t) = ti * (ti * (t * t)) := Nat.mul_assoc _ _ _
          _ = ti * (t * (t * ti)) := by rw [← Nat.mul_assoc ti t t, Nat.mul_comm ti t, Nat.mul_assoc t ti t, Nat.mul_comm ti t]
          _ = (t * ti) * (t * ti) := by rw [← Nat.mul_assoc, Nat.mul_comm ti t]
      rw [heq, Nat.mul_mod, hti, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
    rw [← Nat.mul_assoc, Nat.mul_mod (ti * ti * (t * t)) d, hti2, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hdp]
  intro A hA
  cases hA_eq : A with
  | nil => simp
  | cons a0 rest0 =>
    cases rest0 with
    | nil => simp; omega
    | cons a1 rest1 =>
      have hndA : (a0 :: a1 :: rest1).Nodup := hA_eq ▸ hA.1
      have hltA : ∀ x ∈ a0 :: a1 :: rest1, x < p := hA_eq ▸ hA.2.1
      have hindA : ∀ a ∈ a0 :: a1 :: rest1, ∀ b ∈ a0 :: a1 :: rest1, a ≠ b →
          ∀ t, 1 ≤ t → t < p → (a + p - b) % p ≠ (t * t) % p := hA_eq ▸ hA.2.2
      have ha0_lt : a0 < p := hltA a0 (List.mem_cons_self ..)
      have ha1_lt : a1 < p := hltA a1 (List.mem_cons_of_mem a0 (List.mem_cons_self ..))
      have ha01_ne : a0 ≠ a1 := fun heq => (List.nodup_cons.mp hndA).1 (heq ▸ List.mem_cons_self ..)
      let y := (a1 + p - a0) % p
      have hy_pos : 1 ≤ y := by
        dsimp [y]
        by_cases hle : a0 ≤ a1
        · rw [show a1 + p - a0 = p + (a1 - a0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hy_lt : y < p := Nat.mod_lt _ (by omega)
      have hy_qnr : isQR (qrMaskGMP p) y = false := by
        cases hq : isQR (qrMaskGMP p) y
        · rfl
        · exfalso
          rcases (qrMaskGMP_iff p y).mp hq with ⟨t, ht1, htp, htsq⟩
          exact hindA a1 (List.mem_cons_of_mem a0 (List.mem_cons_self ..)) a0 (List.mem_cons_self ..) (Ne.symm ha01_ne) t ht1 htp htsq.symm
      rcases htrans y hy_pos hy_lt hy_qnr with ⟨t0, ht0_1, ht0_p, ht0_eq⟩
      let phi : Nat → Nat := fun x => (t0 * t0 * ((x + p - a0) % p)) % p
      have hphi_inj : ∀ x z, x < p → z < p → phi x = phi z → x = z := by
        intro x z hx hz heq
        rcases hinv t0 ht0_1 ht0_p with ⟨ti, hti1, htip, hti⟩
        have hti2 : (ti * ti * (t0 * t0)) % p = 1 := by
          have h1 : ti * ti * (t0 * t0) = (t0 * ti) * (t0 * ti) := by
            calc ti * ti * (t0 * t0) = ti * (ti * (t0 * t0)) := Nat.mul_assoc _ _ _
              _ = ti * (t0 * (t0 * ti)) := by rw [← Nat.mul_assoc ti t0 t0, Nat.mul_comm ti t0, Nat.mul_assoc t0 ti t0, Nat.mul_comm ti t0]
              _ = (t0 * ti) * (t0 * ti) := by rw [← Nat.mul_assoc, Nat.mul_comm ti t0]
          rw [h1, Nat.mul_mod, hti, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
        have hmul_eq : (ti * ti * phi x) % p = (ti * ti * phi z) % p := by rw [heq]
        have hcancel : ∀ u, u < p → (ti * ti * phi u) % p = (u + p - a0) % p := by
          intro u _
          dsimp [phi]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
              Nat.mul_mod (ti * ti * (t0 * t0)), hti2, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
        rw [hcancel x hx, hcancel z hz] at hmul_eq
        by_cases hx0 : a0 ≤ x <;> by_cases hz0 : a0 ≤ z
        · have hx1 : (x + p - a0) % p = x - a0 := by rw [show x + p - a0 = p + (x - a0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hz1 : (z + p - a0) % p = z - a0 := by rw [show z + p - a0 = p + (z - a0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hx1 : (x + p - a0) % p = x - a0 := by rw [show x + p - a0 = p + (x - a0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hz1 : (z + p - a0) % p = z + p - a0 := Nat.mod_eq_of_lt (by omega)
          omega
        · have hx1 : (x + p - a0) % p = x + p - a0 := Nat.mod_eq_of_lt (by omega)
          have hz1 : (z + p - a0) % p = z - a0 := by rw [show z + p - a0 = p + (z - a0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hx1 : (x + p - a0) % p = x + p - a0 := Nat.mod_eq_of_lt (by omega)
          have hz1 : (z + p - a0) % p = z + p - a0 := Nat.mod_eq_of_lt (by omega)
          omega
      have hphi_a0 : phi a0 = 0 := by
        dsimp [phi]; rw [show a0 + p - a0 = p by omega, Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
      have hphi_a1 : phi a1 = q0 := ht0_eq
      have hphi_diff : ∀ x z, x < p → z < p →
          (phi x + p - phi z) % p = (t0 * t0 * ((x + p - z) % p)) % p := by
        intro x z hx hz
        have hsub_mod : ∀ u v, u < p → v < p → ((u + p - v) % p + v) % p = u := by
          intro u v hu hv
          by_cases hvu : v ≤ u
          · have h1 : (u + p - v) % p = u - v := by
              rw [show u + p - v = p + (u - v) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show u - v + v = u by omega, Nat.mod_eq_of_lt hu]
          · have h1 : (u + p - v) % p = u + p - v := Nat.mod_eq_of_lt (by omega)
            rw [h1, show u + p - v + v = u + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
        have huniq : ∀ r1 r2, r1 < p → r2 < p → (r1 + phi z) % p = (r2 + phi z) % p → r1 = r2 := by
          intro r1 r2 hr1 hr2 heq
          have hpz : phi z < p := Nat.mod_lt _ (by omega : 0 < p)
          by_cases h1 : r1 + phi z < p <;> by_cases h2 : r2 + phi z < p
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at heq; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
        apply huniq _ _ (Nat.mod_lt _ (by omega : 0 < p)) (Nat.mod_lt _ (by omega : 0 < p))
        rw [hsub_mod (phi x) (phi z) (Nat.mod_lt _ (by omega : 0 < p)) (Nat.mod_lt _ (by omega : 0 < p))]
        dsimp [phi]
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_add]
        have htri : ((x + p - z) % p + (z + p - a0) % p) % p = (x + p - a0) % p := by
          have h1 : (((x + p - z) % p + (z + p - a0) % p) + a0) % p = x := by
            rw [Nat.add_assoc, Nat.add_mod ((x + p - z) % p), hsub_mod z a0 hz ha0_lt,
                Nat.mod_mod, hsub_mod x z hx hz]
          have h2 : ((x + p - a0) % p + a0) % p = x := hsub_mod x a0 hx ha0_lt
          have h3 : (((x + p - z) % p + (z + p - a0) % p) % p + a0) % p = ((x + p - a0) % p + a0) % p := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, h2]
          have hs1 : ((x + p - z) % p + (z + p - a0) % p) % p < p := Nat.mod_lt _ (by omega : 0 < p)
          have hs2 : (x + p - a0) % p < p := Nat.mod_lt _ (by omega : 0 < p)
          generalize ((x + p - z) % p + (z + p - a0) % p) % p = s1 at hs1 h3 ⊢
          generalize (x + p - a0) % p = s2 at hs2 h3 ⊢
          by_cases c1 : s1 + a0 < p <;> by_cases c2 : s2 + a0 < p
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h3; omega
          · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt c2] at h3; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h3; omega
        calc (t0 * t0 * ((x + p - a0) % p)) % p
            = (t0 * t0 * (((x + p - z) % p + (z + p - a0) % p) % p)) % p := by rw [htri]
          _ = (t0 * t0 * ((x + p - z) % p + (z + p - a0) % p)) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      let qm := qrMaskGMP p
      let V := paleyReducedVerts p q0 qm
      let I := rest1.map phi
      have hI_len : I.length = rest1.length := List.length_map ..
      have hI_nd : I.Nodup := by
        have hnd1 : rest1.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hndA).2).2
        clear hI_len
        have hgen : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x ∈ rest1) → (l.map phi).Nodup := by
          intro l; induction l with
          | nil => intro _ _; exact List.nodup_nil
          | cons u r ihl =>
            intro hnd_l hsub_l
            rw [List.nodup_cons] at hnd_l
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ihl hnd_l.2 (fun z hz => hsub_l z (List.mem_cons_of_mem u hz))⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨z, hzr, hphi_eq⟩
            have hu_r : u ∈ rest1 := hsub_l u (List.mem_cons_self ..)
            have hz_r : z ∈ rest1 := hsub_l z (List.mem_cons_of_mem u hzr)
            have hzu : z = u := hphi_inj z u
              (hltA z (List.mem_cons_of_mem a0 (List.mem_cons_of_mem a1 hz_r)))
              (hltA u (List.mem_cons_of_mem a0 (List.mem_cons_of_mem a1 hu_r))) hphi_eq
            exact hnd_l.1 (hzu ▸ hzr)
        exact hgen rest1 hnd1 (fun _ hx => hx)
      have hI_sub : ∀ u ∈ I, u ∈ V := by
        intro u hu
        rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
        have hxA : x ∈ a0 :: a1 :: rest1 := List.mem_cons_of_mem a0 (List.mem_cons_of_mem a1 hx)
        have hxp : x < p := hltA x hxA
        have hxa0 : x ≠ a0 := fun heq => (List.nodup_cons.mp hndA).1 (List.mem_cons_of_mem a1 (heq ▸ hx))
        have hxa1 : x ≠ a1 := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hndA).2).1 (heq ▸ hx)
        have hpx_lt : phi x < p := Nat.mod_lt _ (by omega : 0 < p)
        have hpx_ne0 : phi x ≠ 0 := fun heq => hxa0 (hphi_inj x a0 hxp ha0_lt (heq.trans hphi_a0.symm))
        have hpx_neq0 : phi x ≠ q0 := fun heq => hxa1 (hphi_inj x a1 hxp ha1_lt (heq.trans hphi_a1.symm))
        have hpx_qnr : isQR qm (phi x) = false := by
          cases hq : isQR qm (phi x)
          · rfl
          · exfalso
            have hd := hqr_mul_sq t0 ((x + p - a0) % p) ht0_1 ht0_p (Nat.mod_lt _ (by omega : 0 < p)) hq
            rcases (qrMaskGMP_iff p _).mp hd with ⟨w, hw1, hwp, hw_sq⟩
            exact hindA x hxA a0 (List.mem_cons_self ..) hxa0 w hw1 hwp hw_sq.symm
        have hpx_q0_qnr : isQR qm ((phi x + p - q0) % p) = false := by
          cases hq : isQR qm ((phi x + p - q0) % p)
          · rfl
          · exfalso
            rw [← hphi_a1, hphi_diff x a1 hxp ha1_lt] at hq
            have hd := hqr_mul_sq t0 ((x + p - a1) % p) ht0_1 ht0_p (Nat.mod_lt _ (by omega : 0 < p)) hq
            rcases (qrMaskGMP_iff p _).mp hd with ⟨w, hw1, hwp, hw_sq⟩
            exact hindA x hxA a1 (List.mem_cons_of_mem a0 (List.mem_cons_self ..)) hxa1 w hw1 hwp hw_sq.symm
        exact List.mem_filter.mpr ⟨List.mem_range.mpr hpx_lt, by simp [hpx_ne0, hpx_neq0, hpx_qnr, hpx_q0_qnr]⟩
      have hI_ind : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → isPaleyAdj p qm u v = false := by
        intro u hu v hv huv
        rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hv with ⟨z, hz, rfl⟩
        unfold isPaleyAdj
        cases hq : isQR qm ((phi x + p - phi z) % p)
        · simp
        · exfalso
          have hxp := hltA x (List.mem_cons_of_mem a0 (List.mem_cons_of_mem a1 hx))
          have hzp := hltA z (List.mem_cons_of_mem a0 (List.mem_cons_of_mem a1 hz))
          rw [hphi_diff x z hxp hzp] at hq
          have hd := hqr_mul_sq t0 ((x + p - z) % p) ht0_1 ht0_p (Nat.mod_lt _ (by omega : 0 < p)) hq
          rcases (qrMaskGMP_iff p _).mp hd with ⟨u0, hu01, hu0p, hu0sq⟩
          have hxz : x ≠ z := fun heq => huv (by rw [heq])
          exact hindA x (List.mem_cons_of_mem a0 (List.mem_cons_of_mem a1 hx))
            z (List.mem_cons_of_mem a0 (List.mem_cons_of_mem a1 hz)) hxz u0 hu01 hu0p hu0sq.symm
      have hI_le := mcqCheck_sound p qm (alpha - 2) V I hmcq hI_nd hI_sub hI_ind
      simp only [List.length_cons]
      omega

private theorem paley_exact_269 :
    IsPaleyIndep 269 [0, 2, 259, 261, 242, 147, 114, 19] ∧ ∀ A, IsPaleyIndep 269 A → A.length ≤ 8 := by
  have h := paley_exact_of_verify 269 2 8 [0, 2, 259, 261, 242, 147, 114, 19] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_277 :
    IsPaleyIndep 277 [0, 2, 271, 176, 221, 226, 168, 170] ∧ ∀ A, IsPaleyIndep 277 A → A.length ≤ 8 := by
  have h := paley_exact_of_verify 277 2 8 [0, 2, 271, 176, 221, 226, 168, 170] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_281 :
    IsPaleyIndep 281 [0, 3, 278, 240, 189, 107, 237] ∧ ∀ A, IsPaleyIndep 281 A → A.length ≤ 7 := by
  have h := paley_exact_of_verify 281 3 7 [0, 3, 278, 240, 189, 107, 237] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_293 :
    IsPaleyIndep 293 [0, 2, 290, 288, 182, 187, 261, 185] ∧ ∀ A, IsPaleyIndep 293 A → A.length ≤ 8 := by
  have h := paley_exact_of_verify 293 2 8 [0, 2, 290, 288, 182, 187, 261, 185] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_313 :
    IsPaleyIndep 313 [0, 5, 303, 272, 258, 212, 138, 123] ∧ ∀ A, IsPaleyIndep 313 A → A.length ≤ 8 := by
  have h := paley_exact_of_verify 313 5 8 [0, 5, 303, 272, 258, 212, 138, 123] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_317 :
    IsPaleyIndep 317 [0, 2, 299, 243, 231, 272, 109, 88, 129] ∧ ∀ A, IsPaleyIndep 317 A → A.length ≤ 9 := by
  have h := paley_exact_of_verify 317 2 9 [0, 2, 299, 243, 231, 272, 109, 88, 129] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_337 :
    IsPaleyIndep 337 [0, 5, 320, 280, 291, 269, 223, 240, 218] ∧ ∀ A, IsPaleyIndep 337 A → A.length ≤ 9 := by
  have h := paley_exact_of_verify 337 5 9 [0, 5, 320, 280, 291, 269, 223, 240, 218] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_349 :
    IsPaleyIndep 349 [0, 2, 311, 321, 277, 237, 175, 165, 103] ∧ ∀ A, IsPaleyIndep 349 A → A.length ≤ 9 := by
  have h := paley_exact_of_verify 349 2 9 [0, 2, 311, 321, 277, 237, 175, 165, 103] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_353 :
    IsPaleyIndep 353 [0, 3, 325, 301, 248, 238, 224, 211, 106] ∧ ∀ A, IsPaleyIndep 353 A → A.length ≤ 9 := by
  have h := paley_exact_of_verify 353 3 9 [0, 3, 325, 301, 248, 238, 224, 211, 106] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_373 :
    IsPaleyIndep 373 [0, 2, 355, 341, 349, 216, 214, 182] ∧ ∀ A, IsPaleyIndep 373 A → A.length ≤ 8 := by
  have h := paley_exact_of_verify 373 2 8 [0, 2, 355, 341, 349, 216, 214, 182] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_389 :
    IsPaleyIndep 389 [0, 2, 381, 273, 242, 299, 191, 138, 14] ∧ ∀ A, IsPaleyIndep 389 A → A.length ≤ 9 := by
  have h := paley_exact_of_verify 389 2 9 [0, 2, 381, 273, 242, 299, 191, 138, 14] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_397 :
    IsPaleyIndep 397 [0, 2, 392, 347, 296, 235, 222, 161, 8] ∧ ∀ A, IsPaleyIndep 397 A → A.length ≤ 9 := by
  have h := paley_exact_of_verify 397 2 9 [0, 2, 392, 347, 296, 235, 222, 161, 8] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

private theorem paley_exact_401 :
    IsPaleyIndep 401 [0, 3, 398, 330, 271, 336, 333, 367, 62] ∧ ∀ A, IsPaleyIndep 401 A → A.length ≤ 9 := by
  have h := paley_exact_of_verify 401 3 9 [0, 3, 398, 330, 271, 336, 333, 367, 62] (by decide +kernel)
  exact ⟨h.1, h.2.2⟩

/-- **PALEY–SÁRKÖZY CONSECUTIVE PRIMES `269, 277, 281, 293, 313, 317` (6 NEW PRIMES, `M19`/`M30`):** -/
theorem paley_sarkozy_269_to_317 :
    (IsPaleyIndep 269 [0, 2, 259, 261, 242, 147, 114, 19]      ∧ ∀ A, IsPaleyIndep 269 A → A.length ≤ 8) ∧
    (IsPaleyIndep 277 [0, 2, 271, 176, 221, 226, 168, 170]     ∧ ∀ A, IsPaleyIndep 277 A → A.length ≤ 8) ∧
    (IsPaleyIndep 281 [0, 3, 278, 240, 189, 107, 237]          ∧ ∀ A, IsPaleyIndep 281 A → A.length ≤ 7) ∧
    (IsPaleyIndep 293 [0, 2, 290, 288, 182, 187, 261, 185]     ∧ ∀ A, IsPaleyIndep 293 A → A.length ≤ 8) ∧
    (IsPaleyIndep 313 [0, 5, 303, 272, 258, 212, 138, 123]     ∧ ∀ A, IsPaleyIndep 313 A → A.length ≤ 8) ∧
    (IsPaleyIndep 317 [0, 2, 299, 243, 231, 272, 109, 88, 129] ∧ ∀ A, IsPaleyIndep 317 A → A.length ≤ 9) :=
  ⟨paley_exact_269, paley_exact_277, paley_exact_281, paley_exact_293, paley_exact_313, paley_exact_317⟩

/-- **PALEY–SÁRKÖZY CONSECUTIVE PRIMES `337, 349, 353, 373` (4 NEW PRIMES, `M19`/`M30`):** -/
theorem paley_sarkozy_337_to_373 :
    (IsPaleyIndep 337 [0, 5, 320, 280, 291, 269, 223, 240, 218] ∧ ∀ A, IsPaleyIndep 337 A → A.length ≤ 9) ∧
    (IsPaleyIndep 349 [0, 2, 311, 321, 277, 237, 175, 165, 103] ∧ ∀ A, IsPaleyIndep 349 A → A.length ≤ 9) ∧
    (IsPaleyIndep 353 [0, 3, 325, 301, 248, 238, 224, 211, 106] ∧ ∀ A, IsPaleyIndep 353 A → A.length ≤ 9) ∧
    (IsPaleyIndep 373 [0, 2, 355, 341, 349, 216, 214, 182]      ∧ ∀ A, IsPaleyIndep 373 A → A.length ≤ 8) :=
  ⟨paley_exact_337, paley_exact_349, paley_exact_353, paley_exact_373⟩

/-- **PALEY–SÁRKÖZY CONSECUTIVE PRIMES `389, 397, 401` (3 NEW PRIMES — REACHING `p = 401` / 38 CONSECUTIVE PRIMES!):** -/
theorem paley_sarkozy_389_to_401 :
    (IsPaleyIndep 389 [0, 2, 381, 273, 242, 299, 191, 138, 14]  ∧ ∀ A, IsPaleyIndep 389 A → A.length ≤ 9) ∧
    (IsPaleyIndep 397 [0, 2, 392, 347, 296, 235, 222, 161, 8]   ∧ ∀ A, IsPaleyIndep 397 A → A.length ≤ 9) ∧
    (IsPaleyIndep 401 [0, 3, 398, 330, 271, 336, 333, 367, 62]  ∧ ∀ A, IsPaleyIndep 401 A → A.length ≤ 9) :=
  ⟨paley_exact_389, paley_exact_397, paley_exact_401⟩

/-! ### Part 3 (`M29`): Unconditional All-`t` Sublinear Erdős #160 Product-Coloring Upper Bound `h(23^t) ≤ 7^t` -/

/-- Valid Erdős #160 `C`-coloring of `{0, ..., N - 1}`: EVERY nontrivial 4-AP hits `≥ 3` distinct colors
    (i.e. NO 4-AP is 2-colored!). -/
def IsValidErdos160 (N C : Nat) (col : Nat → Nat) : Prop :=
  (∀ x < N, col x < C) ∧
  ∀ a d : Nat, 0 < d → a + 3 * d < N →
    ¬ ∃ c1 c2 : Nat, ∀ j < 4, col (a + j * d) = c1 ∨ col (a + j * d) = c2

/-- Verified cyclic valid 7-coloring on `ℤ/23ℤ` (`gcd(23, 6) = 1`). -/
def col23Arr : Array Nat :=
  #[5, 6, 0, 5, 1, 3, 4, 0, 4, 6, 3, 3, 5, 2, 5, 6, 1, 2, 2, 4, 1, 4, 0]

def col23 (x : Nat) : Nat := col23Arr.getD (x % 23) 0

/-- Exact boolean test: among `(c0, c1, c2, c3)`, at least 3 distinct values appear (no 2-coloring!). -/
def has3Distinct (c0 c1 c2 c3 : Nat) : Bool :=
  (c0 != c1 && c0 != c2 && c1 != c2) ||
  (c0 != c1 && c0 != c3 && c1 != c3) ||
  (c0 != c2 && c0 != c3 && c2 != c3) ||
  (c1 != c2 && c1 != c3 && c2 != c3)

theorem has3Distinct_no_2col {c0 c1 c2 c3 : Nat} (h : has3Distinct c0 c1 c2 c3 = true)
    (x y : Nat) (h0 : c0 = x ∨ c0 = y) (h1 : c1 = x ∨ c1 = y) (h2 : c2 = x ∨ c2 = y) (h3 : c3 = x ∨ c3 = y) :
    False := by
  unfold has3Distinct at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with (((⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩) | ⟨⟨a, b⟩, c⟩)
  · rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega
  · rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega
  · rcases h0 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega

/-- Pure-kernel check that EVERY cyclic 4-AP `(a, a+d, a+2d, a+3d) mod 23` (`d ∈ 1..22`) hits `≥ 3` colors! -/
def checkCol23Cyclic : Bool :=
  (List.range 23).all (fun x => col23 x < 7) &&
  (List.range 23).all fun a =>
    (List.range 22).all fun d0 =>
      let d := d0 + 1
      has3Distinct (col23 a) (col23 (a + d)) (col23 (a + 2 * d)) (col23 (a + 3 * d))

theorem col23_cyclic_valid :
    (∀ x, col23 x < 7) ∧
    ∀ a d : Nat, d % 23 ≠ 0 →
      ¬ ∃ c1 c2 : Nat, ∀ j < 4, col23 (a + j * d) = c1 ∨ col23 (a + j * d) = c2 := by
  have hchk : checkCol23Cyclic = true := by decide +kernel
  unfold checkCol23Cyclic at hchk
  simp only [Bool.and_eq_true] at hchk
  refine ⟨?_, ?_⟩
  · intro x
    have h := List.all_eq_true.mp hchk.1 (x % 23) (List.mem_range.mpr (Nat.mod_lt x (by omega)))
    have heq : col23 (x % 23) = col23 x := by unfold col23; rw [Nat.mod_mod]
    rw [heq] at h; exact decide_eq_true_eq.mp h
  · intro a d hd ⟨c1, c2, h2col⟩
    let a' := a % 23
    let d' := d % 23
    have ha'_lt : a' < 23 := Nat.mod_lt a (by omega)
    have hd'_pos : 1 ≤ d' := by omega
    have hd'_lt : d' < 23 := Nat.mod_lt d (by omega)
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk.2 a' (List.mem_range.mpr ha'_lt)) (d' - 1) (List.mem_range.mpr (by omega))
    have hd'_eq : d' - 1 + 1 = d' := by omega
    rw [hd'_eq] at h1
    have hcol_eq : ∀ j, col23 (a' + j * d') = col23 (a + j * d) := by
      intro j
      unfold col23
      have hmod : (a' + j * d') % 23 = (a + j * d) % 23 := by
        dsimp [a', d']
        rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod j (d % 23), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hmod]
    have h3 : has3Distinct (col23 (a + 0 * d)) (col23 (a + 1 * d)) (col23 (a + 2 * d)) (col23 (a + 3 * d)) = true := by
      have hc0 : col23 a' = col23 (a + 0 * d) := by simpa using hcol_eq 0
      have hc1 : col23 (a' + d') = col23 (a + 1 * d) := by simpa using hcol_eq 1
      have hc2 : col23 (a' + 2 * d') = col23 (a + 2 * d) := hcol_eq 2
      have hc3 : col23 (a' + 3 * d') = col23 (a + 3 * d) := hcol_eq 3
      rw [← hc0, ← hc1, ← hc2, ← hc3]; exact h1
    exact has3Distinct_no_2col h3 c1 c2 (h2col 0 (by omega)) (h2col 1 (by omega)) (h2col 2 (by omega)) (h2col 3 (by omega))

/-- Base-23 product lift of `col23` into `{0, ..., 7^t - 1}`! -/
def prodCol23 : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, x => col23 (x % 23) + 7 * prodCol23 t (x / 23)

theorem prodCol23_lt : ∀ (t x : Nat), prodCol23 t x < 7 ^ t := by
  intro t
  induction t with
  | zero => intro _; simp [prodCol23]
  | succ k ih =>
    intro x
    simp only [prodCol23, Nat.pow_succ, Nat.mul_comm (7 ^ k) 7]
    have hc := col23_cyclic_valid.1 (x % 23)
    have hr := ih (x / 23)
    have hmul : 7 * prodCol23 k (x / 23) + 7 ≤ 7 * 7 ^ k := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 7 hr
    omega

/-- **UNCONDITIONAL ALL-`t` SUBLINEAR ERDŐS #160 UPPER BOUND (`h(23^t) ≤ 7^t`, `M29`):**
    1. For EVERY `t : Nat`, `prodCol23 t` is a valid `7^t`-coloring of `[23^t]` avoiding 2-colored 4-APs!
       Hence `h(23^t) ≤ 7^t` for ALL `t ∈ ℕ` (`h(N) ≤ 7 · N^{log₂₃ 7}` unconditionally!).
    2. Exact rational exponent certification: `0.620 < log₂₃ 7 < 0.621` (`23^620 < 7^1000 < 23^621`)! -/
theorem erdos160_product_upper_all_t :
    (∀ t : Nat, IsValidErdos160 (23 ^ t) (7 ^ t) (prodCol23 t)) ∧
    (23 ^ 620 < 7 ^ 1000 ∧ 7 ^ 1000 < 23 ^ 621) := by
  refine ⟨?_, by decide +kernel⟩
  intro t
  refine ⟨fun x _ => prodCol23_lt t x, ?_⟩
  -- Strong induction on `t`: if `d % 23 ≠ 0`, digit 0 mod 7 ALREADY gives ≥ 3 distinct colors;
  -- if `d % 23 = 0`, `a + j*d` divides cleanly by 23 with ZERO carry into `a/23 + j*(d/23) < 23^(t-1)`!
  induction t with
  | zero => intro a d hd hlt; simp at hlt; omega
  | succ k ih =>
    intro a d hd hlt ⟨c1, c2, h2col⟩
    by_cases h23 : d % 23 = 0
    · let d' := d / 23
      have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd (Nat.dvd_of_mod_eq_zero h23)) (by omega)
      have hmul : d = 23 * d' := by
        have := Nat.div_add_mod d 23; rw [h23, Nat.add_zero] at this; exact this.symm
      have hdiv_ap : ∀ j, (a + j * d) / 23 = a / 23 + j * d' := by
        intro j
        rw [hmul, ← Nat.mul_assoc, Nat.mul_comm j 23, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by omega : 0 < 23)]
      have hlt' : a / 23 + 3 * d' < 23 ^ k := by
        rw [← hdiv_ap 3]
        rw [Nat.pow_succ, Nat.mul_comm (23 ^ k) 23] at hlt
        exact Nat.div_lt_of_lt_mul hlt
      refine ih (a / 23) d' hd'_pos hlt' ⟨c1 / 7, c2 / 7, ?_⟩
      intro j hj
      have hc := h2col j hj
      simp only [prodCol23] at hc
      have hdiv7 : ∀ x, prodCol23 k (x / 23) = (col23 (x % 23) + 7 * prodCol23 k (x / 23)) / 7 := by
        intro x
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < 7),
            Nat.div_eq_of_lt (col23_cyclic_valid.1 (x % 23)), Nat.zero_add]
      rw [← hdiv_ap j, hdiv7 (a + j * d)]
      rcases hc with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    · -- d % 23 ≠ 0: taking `prodCol23 (k+1) (a + j*d) % 7` yields `col23 (a + j*d)`!
      refine col23_cyclic_valid.2 a d h23 ⟨c1 % 7, c2 % 7, ?_⟩
      intro j hj
      have hc := h2col j hj
      simp only [prodCol23] at hc
      have hmod7 : (col23 ((a + j * d) % 23) + 7 * prodCol23 k ((a + j * d) / 23)) % 7 = col23 (a + j * d) := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (col23_cyclic_valid.1 _)]
        unfold col23; rw [Nat.mod_mod]
      rw [← hmod7]
      rcases hc with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl

end CampaignV67.PaleyErdos160Shannon
