/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Tactic

/-!
# Core Definitions and Concrete Witnesses for Erdős's Ternary-Digit Reduction

This module establishes the standing definitions, basic identities, and small exact
witnesses for Tyler B. Hughes, *A Conditional Fourier Reduction for Erdős's Ternary-Digit
Problem* (`papers/erdos-ternary-reduction/draft1/`):

1. Base-3 digits `ternaryDigit m x`, 2-free predicates `IsTwoFreeUpTo t x` and `IsTwoFree x`,
   and the exceptional counting function `E X = #{0 ≤ n < X : 2^n is 2-free in base 3}`.
2. Standing constants `alpha = log 2 / log 3`, `L = log 3 / log 2`, period `u t = 2 * 3^(t-1)`,
   2-free units `F t`, tail sets `R t`, additive character `e x = exp(2πi x)`, and
   distance to the nearest integer `distToInt x = |x - round x|`.
3. Cross-end Weyl sums `W t h`, tail-set character sums `S t j`, primitive maxima `psi k`,
   open hypotheses `HypW`, `HypW2`, `HypPsi`, irrationality measure `IrrationalityMeasure`,
   and conditional thresholds `deltaStar c κ`, `betaStar c κ`.
4. Autocorrelation counts `nu t d`, Cantor-intersection counts `kappa t d`, Fejér kernel
   `fejerKernel H x`, and head-set arcs `I_head t2`, measure `q_measure t2`, threshold `n0 t2`,
   and joint tail-head count `N_count t t2`.
5. Concrete pure-kernel verifications of `2^0, 2^2, 2^8, 2^9, 2^10`, the complete
   classification `{n ≤ 1000 : IsTwoFree (2^n)} = {0, 2, 8}`, and explicit tail sets
   `R 1, R 2, R 3, R 4`.
-/

@[expose] public section

namespace ErdosTernaryReduction

open Finset Complex Real

/-! ## Section 1: Base-3 Digits, 2-Free Predicates, and Counting Function `E(X)` -/

/-- The `m`-th ternary digit of `x` from the right (1-indexed: `m = 1` is the units digit
`x % 3`). Matches `d_m(x) := ⌊x / 3^(m-1)⌋ mod 3` in Section 2 of the paper. -/
def ternaryDigit (m x : ℕ) : ℕ := (x / 3 ^ (m - 1)) % 3

/-- The lowest `t` ternary digits of `x` (positions `0, ..., t - 1`) all lie in `{0, 1}`. -/
def IsTwoFreeUpTo (t x : ℕ) : Prop :=
  ∀ j < t, (x / 3 ^ j) % 3 ≠ 2

instance (t x : ℕ) : Decidable (IsTwoFreeUpTo t x) :=
  Nat.decidableBallLT t (fun j _ => (x / 3 ^ j) % 3 ≠ 2)

/-- Fuel-bounded structurally recursive check for whether all base-3 digits of `x` lie in
`{0, 1}`. Reduces natively in the Lean kernel (no well-founded recursion overhead). -/
def isTwoFreeFuel : ℕ → ℕ → Bool
  | 0, x => x == 0
  | fuel + 1, x =>
    if x == 0 then true
    else if x % 3 == 2 then false
    else isTwoFreeFuel fuel (x / 3)

/-- All ternary digits of `x` lie in `{0, 1}` (no digit `2` in base 3). -/
def IsTwoFree (x : ℕ) : Prop :=
  ∀ j : ℕ, (x / 3 ^ j) % 3 ≠ 2

theorem isTwoFreeFuel_eq_true_iff {fuel x : ℕ} (hx : x < 3 ^ fuel) :
    isTwoFreeFuel fuel x = true ↔ IsTwoFree x := by
  induction fuel generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0
    simp [isTwoFreeFuel, IsTwoFree]
  | succ m ih =>
    unfold isTwoFreeFuel
    by_cases hx0 : x = 0
    · subst hx0
      simp [IsTwoFree]
    · have hbeq0 : (x == 0) = false := beq_false_of_ne hx0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      by_cases hmod : x % 3 = 2
      · simp only [hmod, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro h
        exact h 0 (by simpa using hmod)
      · have hbeq2 : (x % 3 == 2) = false := beq_false_of_ne hmod
        simp only [hbeq2, Bool.false_eq_true, ↓reduceIte]
        have hdiv_lt : x / 3 < 3 ^ m := by
          rw [pow_succ'] at hx
          exact Nat.div_lt_of_lt_mul hx
        rw [ih hdiv_lt]
        constructor
        · intro h j
          cases j with
          | zero => simpa using hmod
          | succ k =>
            have hdiv : x / 3 ^ (k + 1) = (x / 3) / 3 ^ k := by
              rw [pow_succ', Nat.div_div_eq_div_mul]
            rw [hdiv]
            exact h k
        · intro h k
          have hdiv : (x / 3) / 3 ^ k = x / 3 ^ (k + 1) := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          rw [hdiv]
          exact h (k + 1)

theorem lt_three_pow_succ (x : ℕ) : x < 3 ^ (x + 1) := by
  induction x with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ']
    omega

instance : DecidablePred IsTwoFree :=
  fun x => decidable_of_iff (isTwoFreeFuel (x + 1) x = true)
    (isTwoFreeFuel_eq_true_iff (lt_three_pow_succ x))

theorem isTwoFree_imp_upTo {x : ℕ} (hx : IsTwoFree x) (t : ℕ) : IsTwoFreeUpTo t x :=
  fun j _ => hx j

theorem isTwoFreeUpTo_mod_three_pow {t x : ℕ} :
    IsTwoFreeUpTo t (x % 3 ^ t) ↔ IsTwoFreeUpTo t x := by
  constructor <;> intro h j hj
  · have hdiv : (x % 3 ^ t) / 3 ^ j % 3 = (x / 3 ^ j) % 3 := by
      have h1 : 3 ^ j * 3 ^ (t - j) = 3 ^ t := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
      have hpos : 0 < 3 ^ j := by positivity
      have hq : (x % 3 ^ t) / 3 ^ j = (x / 3 ^ j) % 3 ^ (t - j) := by
        rw [← h1, Nat.mod_mul_right_div_self]
      rw [hq]
      have h3dvd : 3 ∣ 3 ^ (t - j) := dvd_pow_self 3 (by omega)
      exact Nat.mod_mod_of_dvd _ h3dvd
    rw [← hdiv]
    exact h j hj
  · have hdiv : (x % 3 ^ t) / 3 ^ j % 3 = (x / 3 ^ j) % 3 := by
      have h1 : 3 ^ j * 3 ^ (t - j) = 3 ^ t := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
      have hq : (x % 3 ^ t) / 3 ^ j = (x / 3 ^ j) % 3 ^ (t - j) := by
        rw [← h1, Nat.mod_mul_right_div_self]
      rw [hq]
      have h3dvd : 3 ∣ 3 ^ (t - j) := dvd_pow_self 3 (by omega)
      exact Nat.mod_mod_of_dvd _ h3dvd
    rw [hdiv]
    exact h j hj

theorem isTwoFree_of_lt_three_pow {t x : ℕ} (hx : x < 3 ^ t) (hf : IsTwoFreeUpTo t x) :
    IsTwoFree x := by
  intro j
  by_cases hj : j < t
  · exact hf j hj
  · have hle : 3 ^ t ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hdiv : x / 3 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)
    simp [hdiv]

/-- Integer-threshold exceptional count `#{0 ≤ n < N : 2^n has no digit 2 in base 3}`. -/
def E_nat (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => IsTwoFree (2 ^ n))).card

/-- Real-threshold exceptional counting function `E(X) = #{0 ≤ n < X : 2^n is 2-free}`. -/
noncomputable def E (X : ℝ) : ℕ :=
  E_nat (Nat.ceil X)

theorem E_natCast (N : ℕ) : E (N : ℝ) = E_nat N := by
  simp [E]

theorem E_mono {X Y : ℝ} (hXY : X ≤ Y) : E X ≤ E Y := by
  unfold E E_nat
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.range_mono (Nat.ceil_mono hXY)

/-! ## Section 2: Standing Constants, Period `u_t`, Unit Set `F_t`, and Tail Set `R_t` -/

/-- `α = log_3 2 = log 2 / log 3 ≈ 0.63092975...`. -/
noncomputable def alpha : ℝ := Real.log 2 / Real.log 3

/-- `L = log_2 3 = log 3 / log 2 = 1 / α ≈ 1.58496250...`. -/
noncomputable def L : ℝ := Real.log 3 / Real.log 2

theorem log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

theorem log_three_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)

theorem alpha_pos : 0 < alpha := div_pos log_two_pos log_three_pos

theorem alpha_lt_one : alpha < 1 := by
  unfold alpha
  rw [div_lt_one log_three_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem L_pos : 0 < L := div_pos log_three_pos log_two_pos

theorem one_lt_L : 1 < L := by
  unfold L
  rw [one_lt_div log_two_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem alpha_mul_L : alpha * L = 1 := by
  unfold alpha L
  have h2 : Real.log 2 ≠ 0 := ne_of_gt log_two_pos
  have h3 : Real.log 3 ≠ 0 := ne_of_gt log_three_pos
  field_simp

theorem L_eq_inv_alpha : L = alpha⁻¹ := by
  exact eq_inv_of_mul_eq_one_right alpha_mul_L

theorem three_rpow_alpha : (3 : ℝ) ^ alpha = 2 := by
  unfold alpha
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h3 : Real.log 3 ≠ 0 := ne_of_gt log_three_pos
  rw [mul_div_cancel₀ _ h3, Real.exp_log (by norm_num)]

theorem two_rpow_L : (2 : ℝ) ^ L = 3 := by
  unfold L
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : Real.log 2 ≠ 0 := ne_of_gt log_two_pos
  rw [mul_div_cancel₀ _ h2, Real.exp_log (by norm_num)]

/-- The multiplicative period of `2^n mod 3^t`: `u_t = 2 * 3^(t - 1)`. -/
def u (t : ℕ) : ℕ := 2 * 3 ^ (t - 1)

theorem u_pos (t : ℕ) : 0 < u t := by
  unfold u; positivity

theorem u_one : u 1 = 2 := by decide

theorem u_succ {k : ℕ} (hk : 1 ≤ k) : u (k + 1) = 3 * u k := by
  unfold u
  have h1 : k + 1 - 1 = (k - 1) + 1 := by omega
  rw [h1, pow_succ]
  ring

theorem u_mul_three_pow {k t : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) :
    u t = 3 ^ (t - k) * u k := by
  unfold u
  have h1 : (t - k) + (k - 1) = t - 1 := by omega
  calc 2 * 3 ^ (t - 1) = 2 * 3 ^ ((t - k) + (k - 1)) := by rw [h1]
    _ = 2 * (3 ^ (t - k) * 3 ^ (k - 1)) := by rw [pow_add]
    _ = 3 ^ (t - k) * (2 * 3 ^ (k - 1)) := by ring

theorem u_lt_three_pow {k : ℕ} (hk : 1 ≤ k) : u k < 3 ^ k := by
  unfold u
  have h : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  rw [h]
  have hp : 0 < 3 ^ (k - 1) := by positivity
  omega

/-- The set `F_t` of 2-free units modulo `3^t`: integers `1 ≤ x < 3^t` with `x ≡ 1 (mod 3)`
and all lowest `t` ternary digits in `{0, 1}`. -/
def F (t : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (3 ^ t)).filter (fun x => x % 3 = 1 ∧ IsTwoFreeUpTo t x)

/-- The tail set `R_t = {0 ≤ r < u_t : 2^r mod 3^t ∈ F_t}`. -/
def R (t : ℕ) : Finset ℕ :=
  (Finset.range (u t)).filter (fun r => (2 ^ r) % (3 ^ t) ∈ F t)

theorem mem_F_iff {t x : ℕ} :
    x ∈ F t ↔ 1 ≤ x ∧ x < 3 ^ t ∧ x % 3 = 1 ∧ IsTwoFreeUpTo t x := by
  simp [F, Finset.mem_filter, Finset.mem_Ico, and_assoc]

theorem mem_R_iff {t r : ℕ} :
    r ∈ R t ↔ r < u t ∧ (2 ^ r) % (3 ^ t) ∈ F t := by
  simp [R, Finset.mem_filter, Finset.mem_range]

theorem two_pow_mod_three_ne_zero (r : ℕ) : (2 ^ r) % 3 ≠ 0 := by
  intro h
  have hdvd : 3 ∣ 2 ^ r := Nat.dvd_of_mod_eq_zero h
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) hdvd
  omega

/-- Equivalence of the §1 and §2 definitions of `R_t`: for `t ≥ 1`, `r ∈ R_t` iff `r < u_t`
and the last `t` ternary digits of `2^r` lie in `{0, 1}`. -/
theorem mem_R_iff_isTwoFreeUpTo {t r : ℕ} (ht : 1 ≤ t) :
    r ∈ R t ↔ r < u t ∧ IsTwoFreeUpTo t (2 ^ r) := by
  rw [mem_R_iff, mem_F_iff]
  constructor
  · rintro ⟨hr, _, _, _, hf⟩
    exact ⟨hr, isTwoFreeUpTo_mod_three_pow.mp hf⟩
  · rintro ⟨hr, hf⟩
    refine ⟨hr, ?_, Nat.mod_lt _ (by positivity), ?_, isTwoFreeUpTo_mod_three_pow.mpr hf⟩
    · have h3dvd : 3 ∣ 3 ^ t := dvd_pow_self 3 (by omega)
      have hne0 : (2 ^ r % 3 ^ t) % 3 ≠ 0 := by
        rw [Nat.mod_mod_of_dvd _ h3dvd]
        exact two_pow_mod_three_ne_zero r
      omega
    · have h3dvd : 3 ∣ 3 ^ t := dvd_pow_self 3 (by omega)
      rw [Nat.mod_mod_of_dvd _ h3dvd]
      have h0 : (2 ^ r) % 3 ≠ 2 := by simpa using hf 0 (by omega)
      have hne0 := two_pow_mod_three_ne_zero r
      omega

theorem mem_R_of_isTwoFree {t n : ℕ} (ht : 1 ≤ t) (hn : IsTwoFree (2 ^ n)) (hlt : n < u t) :
    n ∈ R t :=
  (mem_R_iff_isTwoFreeUpTo ht).mpr ⟨hlt, isTwoFree_imp_upTo hn t⟩

/-! ## Section 3: Additive Character `e(x)` and Nearest-Integer Distance `‖x‖` -/

/-- The additive character `e(x) = exp(2π i x)`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

theorem e_zero : e 0 = 1 := by simp [e]

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_int (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem e_add_int (x : ℝ) (m : ℤ) : e (x + (m : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

theorem e_periodic_nat (x : ℝ) (m : ℕ) : e (x + (m : ℝ)) = e x := by
  simpa using e_add_int x (m : ℤ)

theorem e_re (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  unfold e
  exact Complex.exp_ofReal_mul_I_re _

theorem e_im (x : ℝ) : (e x).im = Real.sin (2 * Real.pi * x) := by
  unfold e
  exact Complex.exp_ofReal_mul_I_im _

theorem e_add_e_neg (x : ℝ) : e x + e (-x) = ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, e_re, mul_neg, Real.cos_neg]; ring
  · simp only [Complex.add_im, Complex.ofReal_im, e_im, mul_neg, Real.sin_neg]; ring

theorem e_sub_e_neg (x : ℝ) :
    e x - e (-x) = ((2 * Real.sin (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
               Complex.I_re, Complex.I_im, e_re, mul_neg, Real.cos_neg]; ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
               Complex.I_re, Complex.I_im, e_im, mul_neg, Real.sin_neg]; ring

theorem norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : e x - 1 = e (x / 2) * (e (x / 2) - e (-(x / 2))) := by
    rw [mul_sub, ← e_add, ← e_add]
    have h2 : x / 2 + x / 2 = x := by ring
    have h3 : x / 2 + -(x / 2) = 0 := by ring
    rw [h2, h3, e_zero]
  rw [h1, norm_mul, norm_e, one_mul, e_sub_e_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  have h4 : 2 * Real.pi * (x / 2) = Real.pi * x := by ring
  rw [h4, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Distance to the nearest integer: `‖x‖ = min_{m ∈ ℤ} |x - m| = |x - round x|`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  abs (x - (round x : ℝ))

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 :=
  abs_sub_round x

theorem distToInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distToInt x ≤ |x - (m : ℝ)| := by
  unfold distToInt
  by_cases h : round x = m
  · rw [h]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (m : ℝ)| := by
      have hi : (1 : ℤ) ≤ |round x - m| := Int.one_le_abs (sub_ne_zero.mpr h)
      exact_mod_cast hi
    have htri : |(round x : ℝ) - (m : ℝ)| ≤ |x - (m : ℝ)| + |x - (round x : ℝ)| := by
      have heq : (round x : ℝ) - (m : ℝ) = (x - (m : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [heq]
      exact abs_sub _ _
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    linarith

theorem distToInt_add_int (x : ℝ) (m : ℤ) : distToInt (x + (m : ℝ)) = distToInt x := by
  unfold distToInt
  rw [round_add_intCast]
  push_cast
  ring_nf

theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub_int (-x) (-(round x))
    push_cast at h
    have h2 : |-x - -(round x : ℝ)| = |x - (round x : ℝ)| := by
      rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]
    rwa [h2] at h
  · have h := distToInt_le_abs_sub_int x (-(round (-x)))
    push_cast at h
    have h2 : |x - -(round (-x) : ℝ)| = |-x - (round (-x) : ℝ)| := by
      rw [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg]
    rwa [h2] at h

theorem distToInt_eq_zero_iff (x : ℝ) : distToInt x = 0 ↔ ∃ m : ℤ, x = (m : ℝ) := by
  unfold distToInt
  constructor
  · intro h
    refine ⟨round x, ?_⟩
    linarith [abs_eq_zero.mp h]
  · rintro ⟨m, rfl⟩
    simp

theorem distToInt_pos_of_not_int {x : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ)) : 0 < distToInt x := by
  rcases lt_or_eq_of_le (distToInt_nonneg x) with hpos | heq
  · exact hpos
  · exfalso
    obtain ⟨m, hm⟩ := (distToInt_eq_zero_iff x).mp heq.symm
    exact hx m hm

/-! ## Section 4: Exponential Sums, Hypotheses, Autocorrelations, and Head Sets -/

/-- Cross-end Weyl sum `W_t(h) = ∑_{r ∈ R_t} e(h r α)`. -/
noncomputable def W (t : ℕ) (h : ℤ) : ℂ :=
  ∑ r ∈ R t, e ((h : ℝ) * (r : ℝ) * alpha)

/-- Tail-set character sum `S_t(j) = ∑_{r ∈ R_t} e(j r / u_t)`. -/
noncomputable def S (t : ℕ) (j : ℤ) : ℂ :=
  ∑ r ∈ R t, e ((j : ℝ) * (r : ℝ) / (u t : ℝ))

theorem W_zero (t : ℕ) : W t 0 = ((R t).card : ℂ) := by
  simp [W, e_zero]

theorem W_neg (t : ℕ) (h : ℤ) : W t (-h) = starRingEnd ℂ (W t h) := by
  unfold W
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← e_neg]
  congr 1
  push_cast
  ring

theorem norm_W_neg (t : ℕ) (h : ℤ) : ‖W t (-h)‖ = ‖W t h‖ := by
  rw [W_neg, Complex.norm_conj]

theorem S_zero (t : ℕ) : S t 0 = ((R t).card : ℂ) := by
  simp [S, e_zero]

theorem S_neg (t : ℕ) (j : ℤ) : S t (-j) = starRingEnd ℂ (S t j) := by
  unfold S
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← e_neg]
  congr 1
  push_cast
  ring

theorem S_periodic (t : ℕ) (j : ℤ) (m : ℤ) : S t (j + m * (u t : ℤ)) = S t j := by
  unfold S
  refine Finset.sum_congr rfl fun r _ => ?_
  have hu : (u t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (u_pos t))
  have harg : ((j + m * (u t : ℤ) : ℤ) : ℝ) * (r : ℝ) / (u t : ℝ) =
      (j : ℝ) * (r : ℝ) / (u t : ℝ) + ((m * (r : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [harg, e_add_int]

/-- Primitive frequencies modulo `u_k`: `{0 ≤ j < u_k : 3 ∤ j}`. -/
def primFreqs (k : ℕ) : Finset ℕ :=
  (Finset.range (u k)).filter (fun j => ¬ (3 ∣ j))

theorem primFreqs_nonempty {k : ℕ} (_hk : 1 ≤ k) : (primFreqs k).Nonempty := by
  refine ⟨1, ?_⟩
  simp only [primFreqs, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, by omega⟩
  unfold u
  have hp : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Normalized primitive character-sum maximum `ψ(k) = max_{0 ≤ j < u_k, 3 ∤ j} |S_k(j)| / |R_k|`. -/
noncomputable def psi (k : ℕ) : ℝ :=
  if h : (primFreqs k).Nonempty then
    (primFreqs k).sup' h (fun j => ‖S k (j : ℤ)‖ / ((R k).card : ℝ))
  else 0

theorem psi_nonneg (k : ℕ) : 0 ≤ psi k := by
  unfold psi
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have hge := Finset.le_sup' (f := fun j : ℕ => ‖S k (j : ℤ)‖ / ((R k).card : ℝ)) hj
    exact le_trans (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) hge
  · exact le_rfl

theorem norm_S_le_card_R (k : ℕ) (j : ℤ) : ‖S k j‖ ≤ ((R k).card : ℝ) := by
  calc ‖S k j‖ = ‖∑ r ∈ R k, e ((j : ℝ) * (r : ℝ) / (u k : ℝ))‖ := rfl
    _ ≤ ∑ r ∈ R k, ‖e ((j : ℝ) * (r : ℝ) / (u k : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _r ∈ R k, (1 : ℝ) := Finset.sum_congr rfl fun r _ => norm_e _
    _ = ((R k).card : ℝ) := by simp

theorem psi_le_one {k : ℕ} (hk : 1 ≤ k) : psi k ≤ 1 := by
  unfold psi
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    intro j _
    by_cases hcard : (R k).card = 0
    · simp [hcard]
    · have hpos : (0 : ℝ) < ((R k).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
      rw [div_le_one hpos]
      exact norm_S_le_card_R k (j : ℤ)
  · exact absurd (primFreqs_nonempty hk) h

/-- Hypothesis `W(δ)` (unproved): pointwise power saving on cross-end Weyl sums. -/
def HypW (δ : ℝ) : Prop :=
  ∃ C > 0, ∀ t : ℕ, 1 ≤ t → ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (2 : ℝ) ^ (δ * (t : ℝ)) →
    ‖W t (h : ℤ)‖ ≤ C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))

/-- Hypothesis `W_2(δ)` (unproved): mean-square power saving on cross-end Weyl sums. -/
def HypW2 (δ : ℝ) : Prop :=
  ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
    ∑ h ∈ Finset.Icc 1 (Nat.floor ((2 : ℝ) ^ (δ * (t : ℝ)))), ‖W t (h : ℤ)‖ ^ 2 ≤
      C * (((R t).card : ℝ) ^ 2) * (2 : ℝ) ^ (-(2 * δ * (t : ℝ)))

/-- Hypothesis `Ψ(c)` (unproved): power saving on primitive tail-set character sums. -/
def HypPsi (c : ℝ) : Prop :=
  ∃ C > 0, ∀ k : ℕ, 1 ≤ k → psi k ≤ C * (2 : ℝ) ^ (-c * (k : ℝ))

/-- Effective irrationality measure `‖q α‖ ≥ c_0 q^{-κ}` for all integers `q ≥ 1`. -/
def IrrationalityMeasure (κ c₀ : ℝ) : Prop :=
  0 < κ ∧ 0 < c₀ ∧ ∀ q : ℕ, 1 ≤ q → c₀ * ((q : ℝ) ^ (-κ)) ≤ distToInt ((q : ℝ) * alpha)

/-- Conditional exponent threshold `δ*(c, κ) = L c / ((κ + 1)(L + c))`. -/
noncomputable def deltaStar (c κ : ℝ) : ℝ :=
  L * c / ((κ + 1) * (L + c))

/-- Conditional exceptional-count exponent `β*(c, κ) = α - α(1 - α) δ*(c, κ)`. -/
noncomputable def betaStar (c κ : ℝ) : ℝ :=
  alpha - alpha * (1 - alpha) * deltaStar c κ

/-- Non-cyclic difference count `ν_t(d) = #{(r, r') ∈ R_t^2 : r - r' = d}`. -/
def nu (t : ℕ) (d : ℤ) : ℕ :=
  ((R t ×ˢ R t).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d)).card

/-- Level-`t` admissible count `κ_t(d) = #{x ∈ F_t : 2^d x mod 3^t ∈ F_t}` of the
3-adic Cantor intersection `C(1, 2^d)`. -/
def kappa (t : ℕ) (d : ℕ) : ℕ :=
  ((F t).filter (fun x => (2 ^ d * x) % (3 ^ t) ∈ F t)).card

/-- The Fejér kernel of degree `H`: `F_H(x) = ∑_{|h| ≤ H} (1 - |h| / (H + 1)) e(h x)`. -/
noncomputable def fejerKernel (H : ℕ) (x : ℝ) : ℂ :=
  ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
    ((1 - (|h| : ℝ) / ((H : ℝ) + 1) : ℝ) : ℂ) * e ((h : ℝ) * x)

/-- Admissible `t_2`-digit leading blocks `d ∈ [3^(t_2 - 1), 2 * 3^(t_2 - 1))` omitting digit `2`. -/
def headDigits (t2 : ℕ) : Finset ℕ :=
  (Finset.Ico (3 ^ (t2 - 1)) (2 * 3 ^ (t2 - 1))).filter (fun d => IsTwoFreeUpTo t2 d)

/-- The `J = 2^(t_2 - 2)` paired arc starts `d ∈ headDigits t2` with `d ≡ 0 (mod 3)`. -/
def headArcStarts (t2 : ℕ) : Finset ℕ :=
  (headDigits t2).filter (fun d => d % 3 = 0)

/-- A single merged head arc `[log_3 d - (t_2 - 1), log_3(d + 2) - (t_2 - 1))`. -/
def headArc (t2 d : ℕ) : Set ℝ :=
  Set.Ico (Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ))
          (Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ))

/-- The head set `I_{t_2} ⊂ [0, 1)` of fractional parts `{n α}` whose leading `t_2` ternary
digits of `2^n` lie in `{0, 1}`. -/
def I_head (t2 : ℕ) : Set ℝ :=
  ⋃ d ∈ headArcStarts t2, headArc t2 d

/-- Total measure `q(t_2) = |I_{t_2}|` as the sum of arc lengths. -/
noncomputable def q_measure (t2 : ℕ) : ℝ :=
  ∑ d ∈ headArcStarts t2,
    (Real.log ((d + 2 : ℕ) : ℝ) - Real.log (d : ℝ)) / Real.log 3

/-- Minimum exponent threshold `n_0(t_2) = ⌈(t_2 - 1) / α⌉`. -/
noncomputable def n0 (t2 : ℕ) : ℕ :=
  Nat.ceil (((t2 - 1 : ℕ) : ℝ) / alpha)

/-- Joint tail-head count `N_t(t_2) = #{r ∈ R_t : {r α} ∈ I_{t_2}}`. -/
noncomputable def N_count (t t2 : ℕ) : ℕ :=
  open Classical in
  ((R t).filter (fun r : ℕ => Int.fract ((r : ℝ) * alpha) ∈ I_head t2)).card

/-! ## Section 5: Concrete Base-3 Witnesses and Small Tail Sets (Pure Kernel) -/

theorem witness_pow0_twoFree : IsTwoFree (2 ^ 0) :=
  (isTwoFreeFuel_eq_true_iff (fuel := 1) (by decide)).mp (by decide)
theorem witness_pow2_twoFree : IsTwoFree (2 ^ 2) :=
  (isTwoFreeFuel_eq_true_iff (fuel := 2) (by decide)).mp (by decide)
theorem witness_pow8_twoFree : IsTwoFree (2 ^ 8) :=
  (isTwoFreeFuel_eq_true_iff (fuel := 6) (by decide)).mp (by decide)
theorem witness_pow9_not_twoFree : ¬ IsTwoFree (2 ^ 9) := fun h => by
  have := (isTwoFreeFuel_eq_true_iff (fuel := 6) (by decide)).mpr h
  revert this; decide
theorem witness_pow10_not_twoFree : ¬ IsTwoFree (2 ^ 10) := fun h => by
  have := (isTwoFreeFuel_eq_true_iff (fuel := 7) (by decide)).mpr h
  revert this; decide

theorem digits_pow0 : Nat.digits 3 (2 ^ 0) = [1] := by decide
theorem digits_pow2 : Nat.digits 3 (2 ^ 2) = [1, 1] := by decide
theorem digits_pow8 : Nat.digits 3 (2 ^ 8) = [1, 1, 1, 0, 0, 1] := by decide
theorem digits_pow9 : Nat.digits 3 (2 ^ 9) = [2, 2, 2, 0, 0, 2] := by decide
theorem digits_pow10 : Nat.digits 3 (2 ^ 10) = [1, 2, 2, 1, 0, 1, 1] := by decide

theorem count_two_digits_pow9 : (Nat.digits 3 (2 ^ 9)).count 2 = 4 := by decide

/-- Tail length of `2^10 = (1101221)_3` is 1: digit 1 is `1 ≠ 2`, digit 2 is `2`. -/
theorem pow10_tail_length :
    ternaryDigit 1 (2 ^ 10) ≠ 2 ∧ ternaryDigit 2 (2 ^ 10) = 2 := by decide

/-- Head length of `2^10 = (1101221)_3` is 4: digits 7, 6, 5, 4 are `1, 1, 0, 1`, digit 3 is `2`. -/
theorem pow10_head_length :
    ternaryDigit 7 (2 ^ 10) = 1 ∧ ternaryDigit 6 (2 ^ 10) = 1 ∧
    ternaryDigit 5 (2 ^ 10) = 0 ∧ ternaryDigit 4 (2 ^ 10) = 1 ∧
    ternaryDigit 3 (2 ^ 10) = 2 := by decide

/-- Structurally recursive running-power block checker verifying `IsTwoFree (2^k) ↔ k ∈ {0, 2, 8}`
on `[n, n + steps)` and returning `some (2^(n + steps))` if all checks pass. -/
private def checkTwoFreePowBlock : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, p => some p
  | steps + 1, n, p =>
    let expected := (n == 0) || (n == 2) || (n == 8)
    if isTwoFreeFuel 640 p == expected then
      checkTwoFreePowBlock steps (n + 1) (2 * p)
    else
      none

private theorem checkTwoFreePowBlock_sound (steps n : ℕ) {q : ℕ}
    (h : checkTwoFreePowBlock steps n (2 ^ n) = some q) :
    q = 2 ^ (n + steps) ∧
    ∀ k, n ≤ k → k < n + steps →
      (isTwoFreeFuel 640 (2 ^ k) = true ↔ k = 0 ∨ k = 2 ∨ k = 8) := by
  induction steps generalizing n with
  | zero =>
    simp only [checkTwoFreePowBlock, Option.some.injEq] at h
    exact ⟨h.symm, fun k h1 h2 => by omega⟩
  | succ m ih =>
    dsimp only [checkTwoFreePowBlock] at h
    split_ifs at h with hcur
    have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ']
    rw [hpow] at h
    obtain ⟨hq, hrest⟩ := ih (n + 1) h
    refine ⟨by rw [hq]; congr 1; omega, fun k hk1 hk2 => ?_⟩
    rcases eq_or_lt_of_le hk1 with rfl | hlt
    · rw [beq_iff_eq] at hcur
      rw [hcur]
      simp [Bool.or_eq_true, beq_iff_eq, or_assoc]
    · exact hrest k (by omega) (by omega)

/-- Chunked driver over `blocks` blocks of `100` exponents each (keeps kernel recursion depth ≤ 120). -/
private def checkTwoFreePowBlocks : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, p => some p
  | blocks + 1, n, p =>
    match checkTwoFreePowBlock 100 n p with
    | none => none
    | some p' => checkTwoFreePowBlocks blocks (n + 100) p'

private theorem checkTwoFreePowBlocks_sound (blocks n : ℕ) {q : ℕ}
    (h : checkTwoFreePowBlocks blocks n (2 ^ n) = some q) :
    q = 2 ^ (n + 100 * blocks) ∧
    ∀ k, n ≤ k → k < n + 100 * blocks →
      (isTwoFreeFuel 640 (2 ^ k) = true ↔ k = 0 ∨ k = 2 ∨ k = 8) := by
  induction blocks generalizing n with
  | zero =>
    simp only [checkTwoFreePowBlocks, Option.some.injEq] at h
    exact ⟨h.symm, fun k h1 h2 => by omega⟩
  | succ b ih =>
    dsimp only [checkTwoFreePowBlocks] at h
    cases hblk : checkTwoFreePowBlock 100 n (2 ^ n) with
    | none => simp [hblk] at h
    | some p' =>
      simp only [hblk] at h
      obtain ⟨hp', hpart⟩ := checkTwoFreePowBlock_sound 100 n hblk
      rw [hp'] at h
      obtain ⟨hq, hrest⟩ := ih (n + 100) h
      refine ⟨by rw [hq]; congr 1; omega, fun k hk1 hk2 => ?_⟩
      by_cases hlt : k < n + 100
      · exact hpart k hk1 hlt
      · exact hrest k (by omega) (by omega)

/-- Exact finite classification on `[0, 1000]`: the sole 2-free powers `2^n` with `n ≤ 1000`
are `n ∈ {0, 2, 8}`. Proved in pure kernel (`0 native_decide`). -/
theorem twoFree_exponents_le_1000 :
    (Finset.range 1001).filter (fun n => IsTwoFree (2 ^ n)) = {0, 2, 8} := by
  have hcheck : (checkTwoFreePowBlocks 10 0 1 >>= fun p =>
      checkTwoFreePowBlock 1 1000 p).isSome = true := by decide
  cases h10 : checkTwoFreePowBlocks 10 0 1 with
  | none => rw [h10] at hcheck; simp at hcheck
  | some p10 =>
    rw [h10] at hcheck
    cases h1 : checkTwoFreePowBlock 1 1000 p10 with
    | none => simp [h1] at hcheck
    | some p11 =>
      have h10' : checkTwoFreePowBlocks 10 0 (2 ^ 0) = some p10 := h10
      obtain ⟨hp10, hsound10⟩ := checkTwoFreePowBlocks_sound 10 0 h10'
      rw [hp10] at h1
      obtain ⟨_, hsound1⟩ := checkTwoFreePowBlock_sound 1 1000 h1
      have h25 : 2 ^ 25 < 3 ^ 16 := by decide
      have hbound : 2 ^ 1000 < 3 ^ 640 := by
        calc 2 ^ 1000 = (2 ^ 25) ^ 40 := by rw [← pow_mul]
          _ < (3 ^ 16) ^ 40 := Nat.pow_lt_pow_left h25 (by decide)
          _ = 3 ^ 640 := by rw [← pow_mul]
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, htf⟩
        have hpow_lt : 2 ^ k < 3 ^ 640 :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hbound
        have hfuel := (isTwoFreeFuel_eq_true_iff hpow_lt).mpr htf
        by_cases hk1000 : k < 1000
        · exact (hsound10 k (Nat.zero_le k) (by omega)).mp hfuel
        · exact (hsound1 k (by omega) (by omega)).mp hfuel
      · rintro (rfl | rfl | rfl)
        · exact ⟨by decide, witness_pow0_twoFree⟩
        · exact ⟨by decide, witness_pow2_twoFree⟩
        · exact ⟨by decide, witness_pow8_twoFree⟩

theorem E_nat_1001 : E_nat 1001 = 3 := by
  unfold E_nat
  rw [twoFree_exponents_le_1000]
  decide

theorem R_one_eq : R 1 = {0} := by decide
theorem R_two_eq : R 2 = {0, 2} := by decide
theorem R_three_eq : R 3 = {0, 2, 6, 8} := by decide
theorem R_four_eq : R 4 = {0, 2, 8, 18, 20, 24, 26, 42} := by decide

end ErdosTernaryReduction
