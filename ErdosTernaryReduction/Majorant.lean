/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosTernaryReduction.BeurlingSelberg
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Tactic

/-!
# Proposition 2 (Prop. 20) & Corollary 3: Cross-End Majorant Reduction and Power Saving

Proves Proposition 2 (`prop:majorant`) unconditionally in pure-kernel Lean 4 using our
self-contained Beurling–Selberg theorem (`BeurlingSelberg.lean`), and proves Corollary 3
(`cor:w-saving`):
1. Head-set arc decomposition `I_{t_2}` into `J = 2^(t_2 - 2)` disjoint half-open arcs in
   `[0, 1)` of total measure `q(t_2) < (1 / log 3) * (2/3)^(t_2 - 1) ≤ 0.92 * (2/3)^(t_2 - 1)`.
2. Counting reduction `E(u_t) ≤ n_0(t_2) + N_t(t_2)` and two-sided discrepancy bound on
   `|N_t(t_2) - |R_t| q(t_2)|` in terms of `W_t(h)`.
3. Necessity `δ < 1` for both `HypW2 δ` and `HypW δ` (via Proposition 4(1)).
4. Conditional power saving `E(X) ≪ X^(α - α(1 - α)δ)` under `HypW2 δ`,
   `E(X) ≪ X^(α - α(1 - α)δ) log X` under `HypW δ`, and quantitative leading–trailing
   independence for `t_2 = max 2 ⌈δ t / L⌉`.
-/

@[expose] public section

namespace ErdosTernaryReduction

open Finset Complex Real

/-! ## Section 1: Head-Set Arc Decomposition and Measure Bound -/

/-- Exact count of admissible `t_2`-digit leading blocks: `|headDigits t_2| = 2^(t_2 - 1)`. -/
theorem card_headDigits {t2 : ℕ} (ht2 : 1 ≤ t2) : (headDigits t2).card = 2 ^ (t2 - 1) := by
  induction t2, ht2 using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsplit : headDigits (m + 1) =
        (headDigits m).image (fun d => 3 * d) ∪ (headDigits m).image (fun d => 3 * d + 1) := by
      ext y
      simp only [headDigits, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union,
                 Finset.mem_image]
      have hm1 : m + 1 - 1 = m := by omega
      have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ']
      rw [hm1]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hf⟩
        have hrem_ne2 : y % 3 ≠ 2 := by simpa using hf 0 (by omega)
        have hrem_lt : y % 3 < 3 := Nat.mod_lt y (by norm_num)
        have hq_lo : 3 ^ (m - 1) ≤ y / 3 := by omega
        have hq_hi : y / 3 < 2 * 3 ^ (m - 1) := by omega
        have hqf : IsTwoFreeUpTo m (y / 3) := by
          intro j hj
          have hdiv : (y / 3) / 3 ^ j = y / 3 ^ (j + 1) := by
            rw [pow_succ', Nat.div_div_eq_div_mul]
          rw [hdiv]
          exact hf (j + 1) (by omega)
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h0 | h1
        · left; exact ⟨y / 3, ⟨⟨hq_lo, hq_hi⟩, hqf⟩, by omega⟩
        · right; exact ⟨y / 3, ⟨⟨hq_lo, hq_hi⟩, hqf⟩, by omega⟩
      · rintro (⟨d, ⟨⟨dlo, dhi⟩, df⟩, rfl⟩ | ⟨d, ⟨⟨dlo, dhi⟩, df⟩, rfl⟩)
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          intro j hj
          cases j with
          | zero => simp
          | succ k =>
            have hdiv : (3 * d) / 3 ^ (k + 1) = d / 3 ^ k := by
              rw [pow_succ', Nat.mul_div_mul_left _ _ (by norm_num)]
            rw [hdiv]
            exact df k (by omega)
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          intro j hj
          cases j with
          | zero => omega
          | succ k =>
            have hdiv : (3 * d + 1) / 3 ^ (k + 1) = d / 3 ^ k := by
              rw [pow_succ', ← Nat.div_div_eq_div_mul]
              have : (3 * d + 1) / 3 = d := by omega
              rw [this]
            rw [hdiv]
            exact df k (by omega)
    have hdisj : Disjoint ((headDigits m).image (fun d => 3 * d))
        ((headDigits m).image (fun d => 3 * d + 1)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨d1, _, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨d2, _, heq⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => by omega),
        Finset.card_image_of_injective _ (fun _ _ h => by omega), ih]
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, pow_succ]
    ring

/-- The arc starts `headArcStarts t_2` are precisely `3 * d'` for `d' ∈ headDigits (t_2 - 1)`. -/
theorem headArcStarts_eq_image {t2 : ℕ} (ht2 : 2 ≤ t2) :
    headArcStarts t2 = (headDigits (t2 - 1)).image (fun d => 3 * d) := by
  ext y
  simp only [headArcStarts, headDigits, Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  have h3t : 3 ^ (t2 - 1) = 3 * 3 ^ (t2 - 1 - 1) := by
    conv_lhs => rw [show t2 - 1 = (t2 - 1 - 1) + 1 by omega]
    rw [pow_succ']
  constructor
  · rintro ⟨⟨⟨hlo, hhi⟩, hf⟩, hmod⟩
    refine ⟨y / 3, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    intro j hj
    have hdiv : (y / 3) / 3 ^ j = y / 3 ^ (j + 1) := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [hdiv]
    exact hf (j + 1) (by omega)
  · rintro ⟨d, ⟨⟨dlo, dhi⟩, df⟩, rfl⟩
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    intro j hj
    cases j with
    | zero => simp
    | succ k =>
      have hdiv : (3 * d) / 3 ^ (k + 1) = d / 3 ^ k := by
        rw [pow_succ', Nat.mul_div_mul_left _ _ (by norm_num)]
      rw [hdiv]
      exact df k (by omega)

/-- Proposition 2 (arc count): `J = |headArcStarts t_2| = 2^(t_2 - 2)` for all `t_2 ≥ 2`. -/
theorem card_headArcStarts {t2 : ℕ} (ht2 : 2 ≤ t2) :
    (headArcStarts t2).card = 2 ^ (t2 - 2) := by
  rw [headArcStarts_eq_image ht2, Finset.card_image_of_injective _ (fun _ _ h => by omega),
      card_headDigits (by omega), Nat.sub_sub]

/-- Every arc `[log_3 d - (t_2 - 1), log_3(d + 2) - (t_2 - 1))` lies strictly inside `[0, 1)`
with positive length `< 1`. -/
theorem headArc_bounds {t2 d : ℕ} (ht2 : 2 ≤ t2) (hd : d ∈ headArcStarts t2) :
    let a := Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)
    let b := Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)
    0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ b - a < 1 := by
  simp only [headArcStarts, headDigits, Finset.mem_filter, Finset.mem_Ico] at hd
  rcases hd with ⟨⟨⟨hlo, hhi⟩, _⟩, hmod⟩
  have h3pos : (0 : ℝ) < (3 ^ (t2 - 1) : ℕ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le h3pos (by exact_mod_cast hlo)
  have h3t_ge3 : 3 ≤ 3 ^ (t2 - 1) := by
    have : 3 ^ 1 ≤ 3 ^ (t2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hd2_lt : d + 2 < 3 ^ t2 := by
    have h3t : 3 ^ t2 = 3 * 3 ^ (t2 - 1) := by
      conv_lhs => rw [show t2 = (t2 - 1) + 1 by omega]
      rw [pow_succ']
    omega
  have ha0 : 0 ≤ Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ) := by
    have hlog_ge : ((t2 - 1 : ℕ) : ℝ) * Real.log 3 ≤ Real.log (d : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hlo)
    have hdiv : ((t2 - 1 : ℕ) : ℝ) ≤ Real.log (d : ℝ) / Real.log 3 :=
      (le_div_iff₀ log_three_pos).mpr hlog_ge
    linarith
  have hab : Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ) <
      Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ) := by
    have hlt : Real.log (d : ℝ) < Real.log ((d + 2 : ℕ) : ℝ) :=
      Real.log_lt_log hd_pos (by push_cast; linarith)
    have := div_lt_div_of_pos_right hlt log_three_pos
    linarith
  have hb_lt1 : Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ) < 1 := by
    have hlog_lt : Real.log ((d + 2 : ℕ) : ℝ) < (t2 : ℝ) * Real.log 3 := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) (by exact_mod_cast hd2_lt)
    have hdiv : Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 < (t2 : ℝ) :=
      (div_lt_iff₀ log_three_pos).mpr hlog_lt
    have hsub : ((t2 - 1 : ℕ) : ℝ) = (t2 : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    linarith
  exact ⟨ha0, hab, le_of_lt hb_lt1, by linarith⟩

/-- Distinct arcs of `I_{t_2}` are pairwise disjoint. -/
theorem headArc_pairwiseDisjoint (t2 : ℕ) :
    (headArcStarts t2 : Set ℕ).PairwiseDisjoint (headArc t2) := by
  intro d1 hd1 d2 hd2 hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_coe, headArcStarts, headDigits, Finset.mem_filter, Finset.mem_Ico] at hd1 hd2
  unfold headArc at hx1 hx2
  simp only [Set.mem_Ico] at hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : d1 + 2 < d2 := by omega
    have hlog : Real.log ((d1 + 2 : ℕ) : ℝ) < Real.log (d2 : ℝ) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hstep)
    have hdiv := div_lt_div_of_pos_right hlog log_three_pos
    linarith
  · have hstep : d2 + 2 < d1 := by omega
    have hlog : Real.log ((d2 + 2 : ℕ) : ℝ) < Real.log (d1 : ℝ) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hstep)
    have hdiv := div_lt_div_of_pos_right hlog log_three_pos
    linarith

/-- Pure-kernel certification of `1 / log 3 < 0.92` (`92 / 100`). -/
theorem inv_log_three_lt : 1 / Real.log 3 < (92 / 100 : ℝ) := by
  rw [div_lt_iff₀ log_three_pos]
  have hexp_lt : Real.exp (100 / 92 : ℝ) < 3 := by
    have hsplit : (100 / 92 : ℝ) = 1 + (2 / 23 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add]
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he2 : Real.exp (2 / 23 : ℝ) ≤ (23 / 21 : ℝ) := by
      have hneg := Real.add_one_le_exp (-(2 / 23 : ℝ))
      have hpos : (0 : ℝ) < 21 / 23 := by norm_num
      have hinv : Real.exp (-(2 / 23 : ℝ)) = (Real.exp (2 / 23 : ℝ))⁻¹ := Real.exp_neg _
      rw [hinv] at hneg
      have hle : (21 / 23 : ℝ) ≤ (Real.exp (2 / 23 : ℝ))⁻¹ := by linarith
      have hrec := (inv_le_inv₀ (inv_pos.mpr (Real.exp_pos (2 / 23 : ℝ))) hpos).mpr hle
      simpa using hrec
    nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (2 / 23 : ℝ)]
  have hlog : (100 / 92 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp (100 / 92 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  linarith

/-- Proposition 2 (measure bound): `q(t_2) ≤ (1 / log 3) * (2/3)^(t_2 - 1) ≤ 0.92 * (2/3)^(t_2 - 1)`. -/
theorem q_measure_le {t2 : ℕ} (ht2 : 2 ≤ t2) :
    q_measure t2 < (1 / Real.log 3) * ((2 / 3 : ℝ) ^ (t2 - 1)) ∧
    q_measure t2 ≤ (92 / 100 : ℝ) * ((2 / 3 : ℝ) ^ (t2 - 1)) := by
  -- Express q_measure t2 as sum over headDigits t2 of (log(d+1) - log d) / log 3
  have hq_eq : q_measure t2 =
      ∑ d ∈ headDigits t2, (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) / Real.log 3 := by
    have hsplit : headDigits t2 = headArcStarts t2 ∪ (headArcStarts t2).image (fun d => d + 1) := by
      ext y
      simp only [headArcStarts, headDigits, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union,
                 Finset.mem_image]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hf⟩
        have hrem_ne2 : y % 3 ≠ 2 := by simpa using hf 0 (by omega)
        have hrem_lt : y % 3 < 3 := Nat.mod_lt y (by norm_num)
        rcases (show y % 3 = 0 ∨ y % 3 = 1 by omega) with h0 | h1
        · left; exact ⟨⟨⟨hlo, hhi⟩, hf⟩, h0⟩
        · right
          refine ⟨y - 1, ?_, by omega⟩
          have hlo' : 3 ^ (t2 - 1) ≤ y - 1 := by
            have h3dvd : 3 ∣ 3 ^ (t2 - 1) := dvd_pow_self 3 (by omega)
            omega
          refine ⟨⟨⟨hlo', by omega⟩, ?_⟩, by omega⟩
          intro j hj
          cases j with
          | zero => omega
          | succ k =>
            have hdiv : (y - 1) / 3 ^ (k + 1) = y / 3 ^ (k + 1) := by
              rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
              have : (y - 1) / 3 = y / 3 := by omega
              rw [this]
            rw [hdiv]
            exact hf (k + 1) hj
      · rintro (⟨h, _⟩ | ⟨d, ⟨⟨⟨dlo, dhi⟩, df⟩, dmod⟩, rfl⟩)
        · exact h
        · have h3dvd : 3 ∣ 3 ^ (t2 - 1) := dvd_pow_self 3 (by omega)
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          intro j hj
          cases j with
          | zero => omega
          | succ k =>
            have hdiv : (d + 1) / 3 ^ (k + 1) = d / 3 ^ (k + 1) := by
              rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
              have : (d + 1) / 3 = d / 3 := by omega
              rw [this]
            rw [hdiv]
            exact df (k + 1) hj
    have hdisj : Disjoint (headArcStarts t2) ((headArcStarts t2).image (fun d => d + 1)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [headArcStarts, Finset.mem_filter] at hy1
      rcases Finset.mem_image.mp hy2 with ⟨d, hd, rfl⟩
      simp only [headArcStarts, Finset.mem_filter] at hd
      omega
    rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => by omega), ← Finset.sum_add_distrib]
    unfold q_measure
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hterm : ∀ d ∈ headDigits t2,
      (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) / Real.log 3 <
      (1 / Real.log 3) * (1 / (3 ^ (t2 - 1) : ℝ)) := by
    intro d hd
    simp only [headDigits, Finset.mem_filter, Finset.mem_Ico] at hd
    have h3pos : (0 : ℝ) < (3 ^ (t2 - 1) : ℕ) := by positivity
    have hd_ge : ((3 ^ (t2 - 1) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1.1
    have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le h3pos hd_ge
    -- log((d+1)/d) < 1/d by Real.log_lt_sub_one_of_pos since (d+1)/d ≠ 1
    have hlog_lt : Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ) < 1 / (d : ℝ) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hd_pos)]
      have hne1 : ((d + 1 : ℕ) : ℝ) / (d : ℝ) ≠ 1 := by
        intro h
        have := (div_eq_one_iff_eq (ne_of_gt hd_pos)).mp h
        push_cast at this; linarith
      have hlt := Real.log_lt_sub_one_of_pos (by positivity) hne1
      have hsub : ((d + 1 : ℕ) : ℝ) / (d : ℝ) - 1 = 1 / (d : ℝ) := by
        push_cast; field_simp; ring
      rwa [hsub] at hlt
    have hinv_le : 1 / (d : ℝ) ≤ 1 / (3 ^ (t2 - 1) : ℝ) := by
      have h3r : ((3 ^ (t2 - 1) : ℕ) : ℝ) = (3 : ℝ) ^ (t2 - 1) := by push_cast; rfl
      rw [← h3r]
      exact one_div_le_one_div_of_le h3pos hd_ge
    have hlt2 : Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ) < 1 / (3 ^ (t2 - 1) : ℝ) :=
      lt_of_lt_of_le hlog_lt hinv_le
    rw [one_div_mul_eq_div]
    exact div_lt_div_of_pos_right hlt2 log_three_pos
  have hne : (headDigits t2).Nonempty := by
    rw [← Finset.card_pos, card_headDigits (by omega)]; positivity
  have hlt_sum : q_measure t2 < (1 / Real.log 3) * ((2 / 3 : ℝ) ^ (t2 - 1)) := by
    rw [hq_eq]
    calc ∑ d ∈ headDigits t2, (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) / Real.log 3
        < ∑ _d ∈ headDigits t2, (1 / Real.log 3) * (1 / (3 ^ (t2 - 1) : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne hterm
      _ = ((headDigits t2).card : ℝ) * ((1 / Real.log 3) * (1 / (3 ^ (t2 - 1) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (1 / Real.log 3) * ((2 / 3 : ℝ) ^ (t2 - 1)) := by
          rw [card_headDigits (by omega), div_pow]
          push_cast; ring
  refine ⟨hlt_sum, le_trans (le_of_lt hlt_sum) ?_⟩
  exact mul_le_mul_of_nonneg_right (le_of_lt inv_log_three_lt) (by positivity)

/-! ## Section 2: Counting Reduction `E(u_t) ≤ n_0(t_2) + N_t(t_2)` and Proposition 2 -/

/-- Any 2-free power `2^n` with `n ≥ n_0(t_2)` has `{n α} ∈ I_{t_2}`. -/
theorem fract_mem_I_head_of_isTwoFree {t2 n : ℕ} (ht2 : 2 ≤ t2) (hn0 : n0 t2 ≤ n)
    (htf : IsTwoFree (2 ^ n)) :
    Int.fract ((n : ℝ) * alpha) ∈ I_head t2 := by
  -- From n ≥ ⌈(t2 - 1) / alpha⌉, we get (t2 - 1) ≤ n * alpha
  have hna_ge : ((t2 - 1 : ℕ) : ℝ) ≤ (n : ℝ) * alpha := by
    have h1 : ((t2 - 1 : ℕ) : ℝ) / alpha ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn0)
    exact (div_le_iff₀ alpha_pos).mp h1
  set M : ℕ := Nat.floor ((n : ℝ) * alpha)
  have hM_ge : t2 - 1 ≤ M := Nat.le_floor hna_ge
  have hM_le : (M : ℝ) ≤ (n : ℝ) * alpha := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (le_of_lt alpha_pos))
  have hM_lt : (n : ℝ) * alpha < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hfloor_eq : ⌊(n : ℝ) * alpha⌋ = (M : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hM_le, by exact_mod_cast hM_lt⟩
  have hfract_eq : Int.fract ((n : ℝ) * alpha) = (n : ℝ) * alpha - (M : ℝ) := by
    unfold Int.fract; rw [hfloor_eq]; rfl
  -- Also 3^M ≤ 2^n < 3^(M + 1)
  have h2n_eq : ((2 ^ n : ℕ) : ℝ) = (3 : ℝ) ^ ((n : ℝ) * alpha) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), three_rpow_alpha, Real.rpow_natCast]
    push_cast; rfl
  have h3M_le : 3 ^ M ≤ 2 ^ n := by
    have hr : ((3 ^ M : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      rw [h2n_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le
    exact_mod_cast hr
  have h2n_lt : 2 ^ n < 3 ^ (M + 1) := by
    have hr : ((2 ^ n : ℕ) : ℝ) < ((3 ^ (M + 1) : ℕ) : ℝ) := by
      rw [h2n_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      push_cast
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hM_lt
    exact_mod_cast hr
  -- Set m = M - (t2 - 1) and d = 2^n / 3^m
  set m : ℕ := M - (t2 - 1)
  set d : ℕ := 2 ^ n / 3 ^ m
  have hM_split : m + (t2 - 1) = M := Nat.sub_add_cancel hM_ge
  have h3m_pos : 0 < 3 ^ m := by positivity
  have hd_lo : 3 ^ (t2 - 1) ≤ d := by
    unfold d
    rw [Nat.le_div_iff_mul_le h3m_pos, mul_comm, ← pow_add, hM_split]
    exact h3M_le
  have hd_lt_3t : d < 3 ^ t2 := by
    unfold d
    rw [Nat.div_lt_iff_lt_mul h3m_pos, mul_comm, ← pow_add]
    have hpow : m + t2 = M + 1 := by omega
    rw [hpow]
    exact h2n_lt
  have hdf : IsTwoFreeUpTo t2 d := by
    intro j _
    have hdiv : d / 3 ^ j = 2 ^ n / 3 ^ (m + j) := by
      unfold d; rw [Nat.div_div_eq_div_mul, ← pow_add]
    rw [hdiv]
    exact htf (m + j)
  -- Leading digit of d is not 2, so d < 2 * 3^(t2 - 1)
  have hd_hi : d < 2 * 3 ^ (t2 - 1) := by
    have hne2 := hdf (t2 - 1) (by omega)
    have h3t : 3 ^ t2 = 3 * 3 ^ (t2 - 1) := by
      conv_lhs => rw [show t2 = (t2 - 1) + 1 by omega]
      rw [pow_succ']
    have hq_lt : d / 3 ^ (t2 - 1) < 3 := Nat.div_lt_of_lt_mul (by omega)
    have hq_ne2 : d / 3 ^ (t2 - 1) ≠ 2 := by rwa [Nat.mod_eq_of_lt hq_lt] at hne2
    have hq_le1 : d / 3 ^ (t2 - 1) ≤ 1 := by omega
    have hdiv := Nat.div_add_mod d (3 ^ (t2 - 1))
    have hmod := Nat.mod_lt d (by positivity : 0 < 3 ^ (t2 - 1))
    nlinarith
  have hd_mem : d ∈ headDigits t2 := by
    simp only [headDigits, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hd_lo, hd_hi⟩, hdf⟩
  -- Bracket 2^n between d * 3^m and (d + 1) * 3^m, take log_3
  have hd_le_2n : d * 3 ^ m ≤ 2 ^ n := Nat.div_mul_le_self (2 ^ n) (3 ^ m)
  have h2n_lt_d1 : 2 ^ n < (d + 1) * 3 ^ m := by
    have h1 := Nat.div_add_mod (2 ^ n) (3 ^ m)
    have h2 := Nat.mod_lt (2 ^ n) h3m_pos
    have hd_def : 2 ^ n / 3 ^ m = d := rfl
    rw [hd_def] at h1
    nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < 3 ^ (t2 - 1) := by positivity
    exact_mod_cast lt_of_lt_of_le this hd_lo
  have hfract_lo : Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ) ≤ Int.fract ((n : ℝ) * alpha) := by
    have hreal : (d : ℝ) * (3 : ℝ) ^ m ≤ (3 : ℝ) ^ ((n : ℝ) * alpha) := by
      rw [← h2n_eq]; exact_mod_cast hd_le_2n
    have hlog := Real.log_le_log (by positivity) hreal
    rw [Real.log_mul (ne_of_gt hd_pos) (by positivity), Real.log_pow,
        Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hlog
    have hdiv : Real.log (d : ℝ) / Real.log 3 + (m : ℝ) ≤ (n : ℝ) * alpha := by
      rw [← div_le_iff₀ log_three_pos] at hlog
      have h3ne : Real.log 3 ≠ 0 := ne_of_gt log_three_pos
      have : (Real.log (d : ℝ) + (m : ℝ) * Real.log 3) / Real.log 3 =
          Real.log (d : ℝ) / Real.log 3 + (m : ℝ) := by field_simp
      linarith
    have hMr : (M : ℝ) = (m : ℝ) + ((t2 - 1 : ℕ) : ℝ) := by exact_mod_cast hM_split.symm
    rw [hfract_eq, hMr]
    linarith
  have hfract_hi : Int.fract ((n : ℝ) * alpha) < Real.log ((d + 1 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ) := by
    have hreal : (3 : ℝ) ^ ((n : ℝ) * alpha) < ((d + 1 : ℕ) : ℝ) * (3 : ℝ) ^ m := by
      rw [← h2n_eq]; exact_mod_cast h2n_lt_d1
    have hlog := Real.log_lt_log (by positivity) hreal
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
        Real.log_rpow (by norm_num : (0 : ℝ) < 3)] at hlog
    have hdiv : (n : ℝ) * alpha < Real.log ((d + 1 : ℕ) : ℝ) / Real.log 3 + (m : ℝ) := by
      rw [← lt_div_iff₀ log_three_pos] at hlog
      have h3ne : Real.log 3 ≠ 0 := ne_of_gt log_three_pos
      have : (Real.log ((d + 1 : ℕ) : ℝ) + (m : ℝ) * Real.log 3) / Real.log 3 =
          Real.log ((d + 1 : ℕ) : ℝ) / Real.log 3 + (m : ℝ) := by field_simp
      linarith
    have hMr : (M : ℝ) = (m : ℝ) + ((t2 - 1 : ℕ) : ℝ) := by exact_mod_cast hM_split.symm
    rw [hfract_eq, hMr]
    linarith
  -- Place in the merged arc of d (if d % 3 = 0) or d - 1 (if d % 3 = 1)
  have hd_mod_ne2 : d % 3 ≠ 2 := by simpa using hdf 0 (by omega)
  have hd_mod_lt : d % 3 < 3 := Nat.mod_lt d (by norm_num)
  unfold I_head
  rw [Set.mem_iUnion₂]
  rcases (show d % 3 = 0 ∨ d % 3 = 1 by omega) with h0 | h1
  · refine ⟨d, ?_, ?_⟩
    · simp [headArcStarts, hd_mem, h0]
    · unfold headArc; simp only [Set.mem_Ico]
      refine ⟨hfract_lo, lt_trans hfract_hi ?_⟩
      have hlog : Real.log ((d + 1 : ℕ) : ℝ) < Real.log ((d + 2 : ℕ) : ℝ) :=
        Real.log_lt_log (by positivity) (by push_cast; linarith)
      have := div_lt_div_of_pos_right hlog log_three_pos
      linarith
  · refine ⟨d - 1, ?_, ?_⟩
    · simp only [headArcStarts, headDigits, Finset.mem_filter, Finset.mem_Ico]
      have h3dvd : 3 ∣ 3 ^ (t2 - 1) := dvd_pow_self 3 (by omega)
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      intro j hj
      cases j with
      | zero => omega
      | succ k =>
        have hdiv : (d - 1) / 3 ^ (k + 1) = d / 3 ^ (k + 1) := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have : (d - 1) / 3 = d / 3 := by omega
          rw [this]
        rw [hdiv]
        exact hdf (k + 1) hj
    · unfold headArc; simp only [Set.mem_Ico]
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
        have h3dvd : 3 ∣ 3 ^ (t2 - 1) := dvd_pow_self 3 (by omega)
        have : 0 < 3 ^ (t2 - 1) := by positivity
        exact_mod_cast (show 0 < d - 1 by omega)
      have hlog_lo : Real.log ((d - 1 : ℕ) : ℝ) < Real.log (d : ℝ) :=
        Real.log_lt_log hd1_pos (by exact_mod_cast (show d - 1 < d by omega))
      have hdiv_lo := div_lt_div_of_pos_right hlog_lo log_three_pos
      have hd2_eq : d - 1 + 2 = d + 1 := by omega
      rw [hd2_eq]
      exact ⟨le_trans (by linarith) hfract_lo, hfract_hi⟩

/-- Proposition 2(a): Counting reduction `E(u_t) ≤ n_0(t_2) + N_t(t_2)`. -/
theorem prop_majorant_count_reduction {t t2 : ℕ} (ht : 1 ≤ t) (ht2 : 2 ≤ t2) :
    E (u t : ℝ) ≤ n0 t2 + N_count t t2 := by
  classical
  rw [E_natCast]
  unfold E_nat N_count
  let A := ((Finset.range (u t)).filter (fun n => IsTwoFree (2 ^ n))).filter (fun n => n < n0 t2)
  let B := ((Finset.range (u t)).filter (fun n => IsTwoFree (2 ^ n))).filter (fun n => n0 t2 ≤ n)
  have hsplit : (Finset.range (u t)).filter (fun n => IsTwoFree (2 ^ n)) = A ∪ B := by
    ext n
    simp only [A, B, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro h
      by_cases hlt : n < n0 t2
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]; intro n _ h1 h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  apply add_le_add
  · calc A.card ≤ (Finset.range (n0 t2)).card := Finset.card_le_card (fun n hn => by
          simp only [A, Finset.mem_filter] at hn
          exact Finset.mem_range.mpr hn.2)
      _ = n0 t2 := Finset.card_range _
  · refine Finset.card_le_card ?_
    intro n hn
    simp only [B, Finset.mem_filter, Finset.mem_range] at hn ⊢
    exact ⟨mem_R_of_isTwoFree ht hn.1.2 hn.1.1,
           fract_mem_I_head_of_isTwoFree ht2 hn.2 hn.1.2⟩

/-- Proposition 2 (`prop:majorant`, full two-sided Beurling–Selberg reduction — 100% unconditional
pure-kernel Lean 4!):
For every `t ≥ 1`, `t_2 ≥ 2`, and `H ≥ 1`,
`|N_t(t_2) - |R_t| q(t_2)| ≤ 2^(t_2 - 2) * (|R_t|/(H+1) + 2 ∑_{h=1}^H (1/(H+1) + 1/(π h)) |W_t(h)|)`. -/
theorem prop_majorant_discrepancy {t t2 H : ℕ} (_ht : 1 ≤ t) (ht2 : 2 ≤ t2) (hH : 1 ≤ H) :
    |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
      (2 ^ (t2 - 2) : ℝ) *
        (((R t).card : ℝ) / ((H : ℝ) + 1) +
          2 * ∑ h ∈ Finset.Icc 1 H,
            (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖) := by
  classical
  -- Decompose N_count t t2 as sum over the pairwise disjoint arcs d ∈ headArcStarts t2
  have hN_sum : (N_count t t2 : ℝ) =
      ∑ d ∈ headArcStarts t2,
        (((R t).filter (fun r : ℕ => Int.fract ((r : ℝ) * alpha) ∈ headArc t2 d)).card : ℝ) := by
    unfold N_count
    rw [← Nat.cast_sum]
    congr 1
    have hbiUnion : (R t).filter (fun r : ℕ => Int.fract ((r : ℝ) * alpha) ∈ I_head t2) =
        (headArcStarts t2).biUnion
          (fun d => (R t).filter (fun r : ℕ => Int.fract ((r : ℝ) * alpha) ∈ headArc t2 d)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_biUnion, I_head, Set.mem_iUnion₂]
      constructor
      · rintro ⟨hr, d, hd, hmem⟩; exact ⟨d, hd, hr, hmem⟩
      · rintro ⟨d, hd, hr, hmem⟩; exact ⟨hr, d, hd, hmem⟩
    rw [hbiUnion, Finset.card_biUnion]
    intro d1 hd1 d2 hd2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr1 hr2
    have hdisj := headArc_pairwiseDisjoint t2 hd1 hd2 hne
    exact Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hr1).2 (Finset.mem_filter.mp hr2).2
  -- Similarly express |R t| * q_measure t2 as sum over d ∈ headArcStarts t2
  have hmain_sum : ((R t).card : ℝ) * q_measure t2 =
      ∑ d ∈ headArcStarts t2, ((R t).card : ℝ) *
        ((Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)) -
         (Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ))) := by
    unfold q_measure
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hN_sum, hmain_sum, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ headArcStarts t2,
          ((((R t).filter (fun r : ℕ => Int.fract ((r : ℝ) * alpha) ∈ headArc t2 d)).card : ℝ) -
            ((R t).card : ℝ) *
              ((Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)) -
               (Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ))))|
      ≤ ∑ d ∈ headArcStarts t2,
          |(((R t).filter (fun r : ℕ => Int.fract ((r : ℝ) * alpha) ∈ headArc t2 d)).card : ℝ) -
            ((R t).card : ℝ) *
              ((Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)) -
               (Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ headArcStarts t2,
          (((R t).card : ℝ) / ((H : ℝ) + 1) +
            2 * ∑ h ∈ Finset.Icc 1 H,
              (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖) := by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨ha0, hab, hb1, hlen⟩ := headArc_bounds ht2 hd
        have hbs := beurling_selberg_arc_discrepancy (t := t) hH ha0 hab hb1 hlen
        have hcard_eq : ((R t).filter (fun r : ℕ => Int.fract ((r : ℝ) * alpha) ∈ headArc t2 d)).card =
            ((R t).filter (fun r : ℕ =>
              (Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)) ≤ Int.fract ((r : ℝ) * alpha) ∧
              Int.fract ((r : ℝ) * alpha) <
                (Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)))).card := by
          congr 1; ext r; simp only [Finset.mem_filter, headArc, Set.mem_Ico]
        rw [hcard_eq]
        exact hbs
    _ = (2 ^ (t2 - 2) : ℝ) *
          (((R t).card : ℝ) / ((H : ℝ) + 1) +
            2 * ∑ h ∈ Finset.Icc 1 H,
              (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_headArcStarts ht2]
        push_cast; rfl

/-- Bundled statement of Proposition 2 (`prop:majorant`), combining arc count, measure bound,
`E(u_t) ≤ n_0(t_2) + N_t(t_2)`, upper bound on `N_t(t_2)`, and two-sided discrepancy. -/
theorem prop_majorant {t t2 H : ℕ} (ht : 1 ≤ t) (ht2 : 2 ≤ t2) (hH : 1 ≤ H) :
    (headArcStarts t2).card = 2 ^ (t2 - 2) ∧
    q_measure t2 ≤ (92 / 100 : ℝ) * ((2 / 3 : ℝ) ^ (t2 - 1)) ∧
    E (u t : ℝ) ≤ n0 t2 + N_count t t2 ∧
    (N_count t t2 : ℝ) ≤ ((R t).card : ℝ) * q_measure t2 +
      (2 ^ (t2 - 2) : ℝ) *
        (((R t).card : ℝ) / ((H : ℝ) + 1) +
          2 * ∑ h ∈ Finset.Icc 1 H,
            (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖) ∧
    |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
      (2 ^ (t2 - 2) : ℝ) *
        (((R t).card : ℝ) / ((H : ℝ) + 1) +
          2 * ∑ h ∈ Finset.Icc 1 H,
            (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖) := by
  have hdisc := prop_majorant_discrepancy ht ht2 hH
  refine ⟨card_headArcStarts ht2, (q_measure_le ht2).2,
          prop_majorant_count_reduction ht ht2, ?_, hdisc⟩
  have hle := (abs_le.mp hdisc).2
  linarith

/-! ## Section 3: Corollary 3 — Necessity `δ < 1` and Power Saving from `W_2(δ)` / `W(δ)` -/

/-- Elementary harmonic sum bound `∑_{h=1}^H 1/h ≤ 1 + log H` for `H ≥ 1`. -/
theorem sum_inv_Icc_le_one_add_log {H : ℕ} (hH : 1 ≤ H) :
    ∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ) ≤ 1 + Real.log (H : ℝ) := by
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    -- 1 / (m + 1) ≤ log((m + 1) / m) = log(m + 1) - log m!
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h1 := Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))
      have hsub : -(1 / ((m + 1 : ℕ) : ℝ)) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [hsub] at h1
      have hlog := Real.log_le_log (by positivity) h1
      rw [Real.log_exp, Real.log_div (ne_of_gt hm_pos) (by positivity)] at hlog
      linarith
    linarith

/-- Elementary telescoping bound `∑_{h=1}^H 1/h^2 ≤ 7/4` for all `H ≥ 1`. -/
private theorem sum_inv_sq_le_seven_fourths (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / ((h : ℝ) ^ 2) ≤ 7 / 4 := by
  cases H with
  | zero => simp; norm_num
  | succ n =>
    cases n with
    | zero => simp; norm_num
    | succ m =>
      -- H = m + 2 ≥ 2: bound 1/h^2 ≤ 1/((h-1)h) = 1/(h-1) - 1/h for h ≥ 3
      have htail : ∀ k : ℕ, 2 ≤ k →
          ∑ h ∈ Finset.Icc 1 k, (1 : ℝ) / ((h : ℝ) ^ 2) ≤ 7 / 4 - 1 / (k : ℝ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base =>
          have hI : Finset.Icc 1 2 = {1, 2} := by decide
          rw [hI]; norm_num
        | succ j hj ih =>
          have hI : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
          have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          have hdiff : (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤
              1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
            have h1 : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) =
                1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
              push_cast; field_simp; ring
            rw [h1]
            apply one_div_le_one_div_of_le (mul_pos hj_pos hj1_pos)
            push_cast; nlinarith
          linarith
      have h := htail (m + 2) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith

/-- Elementary bound `3 ≤ π` directly from `sin (π / 6) = 1 / 2 ≤ π / 6`. -/
private theorem three_le_pi : (3 : ℝ) ≤ Real.pi := by
  have h := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 6)
  rw [Real.sin_pi_div_six] at h
  linarith

/-- Weight-square sum bound from Corollary 3:
`∑_{h=1}^H (1/(H+1) + 1/(π h))^2 ≤ 1` for all `H ≥ 2`. -/
theorem sum_majorant_weights_sq_le_one {H : ℕ} (hH : 2 ≤ H) :
    ∑ h ∈ Finset.Icc 1 H, (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) ^ 2 ≤ 1 := by
  have hpi : (3 : ℝ) ≤ Real.pi := three_le_pi
  have hsq : ∀ h ∈ Finset.Icc 1 H,
      (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) ^ 2 ≤
      2 * (1 / ((H : ℝ) + 1)) ^ 2 + 2 * (1 / Real.pi ^ 2) * (1 / ((h : ℝ) ^ 2)) := by
    intro h _
    have h1 : (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) ^ 2 ≤
        2 * (1 / ((H : ℝ) + 1)) ^ 2 + 2 * (1 / (Real.pi * (h : ℝ))) ^ 2 := by
      nlinarith [sq_nonneg (1 / ((H : ℝ) + 1) - 1 / (Real.pi * (h : ℝ)))]
    calc (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) ^ 2
        ≤ 2 * (1 / ((H : ℝ) + 1)) ^ 2 + 2 * (1 / (Real.pi * (h : ℝ))) ^ 2 := h1
      _ = 2 * (1 / ((H : ℝ) + 1)) ^ 2 + 2 * (1 / Real.pi ^ 2) * (1 / ((h : ℝ) ^ 2)) := by
          ring
  calc ∑ h ∈ Finset.Icc 1 H, (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) ^ 2
      ≤ ∑ h ∈ Finset.Icc 1 H,
          (2 * (1 / ((H : ℝ) + 1)) ^ 2 + 2 * (1 / Real.pi ^ 2) * (1 / ((h : ℝ) ^ 2))) :=
        Finset.sum_le_sum hsq
    _ = (H : ℝ) * (2 * (1 / ((H : ℝ) + 1)) ^ 2) +
        (2 * (1 / Real.pi ^ 2)) * ∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / ((h : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ 4 / 9 + (2 / (3 : ℝ) ^ 2) * (7 / 4) := by
        apply add_le_add
        · have hH_ge : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
          have hden : (0 : ℝ) < ((H : ℝ) + 1) ^ 2 := by positivity
          have hrew : (H : ℝ) * (2 * (1 / ((H : ℝ) + 1)) ^ 2) = 2 * (H : ℝ) / ((H : ℝ) + 1) ^ 2 := by
            rw [one_div_pow]; ring
          rw [hrew, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 9)]
          nlinarith
        · have hpi2 : (3 : ℝ) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
          have hinv : 1 / Real.pi ^ 2 ≤ 1 / (3 : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (by norm_num) hpi2
          have hsum := sum_inv_sq_le_seven_fourths H
          have hmul : 2 * (1 / Real.pi ^ 2) ≤ 2 / (3 : ℝ) ^ 2 := by linarith
          exact mul_le_mul hmul hsum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ 1 := by norm_num

/-- Fejér lower bound on the mean square of `W_t(h)` whenever `H ≥ 2 * |R_t|`. -/
private theorem sum_W_sq_gt_half_card_sq {t H : ℕ} (ht : 1 ≤ t) (hH : 2 * (R t).card ≤ H) :
    ((R t).card : ℝ) ^ 2 / 2 < ∑ h ∈ Finset.Icc 1 H, ‖W t (h : ℤ)‖ ^ 2 := by
  have hbridge := prop_bridge_fejer_folded t H
  have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(u t : ℤ)) (u t : ℤ) := by
    rw [Finset.mem_Ioo]; have := u_pos t; omega
  have hrhs_ge : (nu t 0 : ℝ) * (fejerKernel H 0).re ≤
      ∑ d ∈ Finset.Ioo (-(u t : ℤ)) (u t : ℤ),
        (nu t d : ℝ) * (fejerKernel H ((d : ℝ) * alpha)).re := by
    have hsingle := Finset.single_le_sum
      (f := fun d : ℤ => (nu t d : ℝ) * (fejerKernel H ((d : ℝ) * alpha)).re)
      (fun d _ => mul_nonneg (Nat.cast_nonneg _) (fejerKernel_re_nonneg H _)) h0mem
    simpa using hsingle
  rw [nu_zero, fejerKernel_zero] at hrhs_ge
  have hwt_le : ∑ h ∈ Finset.Icc 1 H, (1 - (h : ℝ) / ((H : ℝ) + 1)) * ‖W t (h : ℤ)‖ ^ 2 ≤
      ∑ h ∈ Finset.Icc 1 H, ‖W t (h : ℤ)‖ ^ 2 := by
    refine Finset.sum_le_sum fun h _ => ?_
    have hfrac : 0 ≤ (h : ℝ) / ((H : ℝ) + 1) := by positivity
    nlinarith [sq_nonneg ‖W t (h : ℤ)‖]
  have hRpos : (0 : ℝ) < ((R t).card : ℝ) := Nat.cast_pos.mpr (card_R_pos ht)
  have hH_gt : 2 * ((R t).card : ℝ) < (H : ℝ) + 1 := by
    have : 2 * ((R t).card : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hprod_gt : 2 * ((R t).card : ℝ) ^ 2 < ((R t).card : ℝ) * ((H : ℝ) + 1) := by nlinarith
  linarith

/-- Corollary 3 (necessity of `δ < 1` under `W_2(δ)`): any `δ` satisfying `HypW2 δ` has `δ < 1`. -/
theorem delta_lt_one_of_hypW2 {δ : ℝ} (hW2 : HypW2 δ) : δ < 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨C, hC, hbound⟩ := hW2
  -- Choose t ≥ 1 with 2^t > 2 * C + 1
  obtain ⟨t0, ht0⟩ := exists_nat_gt (2 * C)
  let t : ℕ := max 1 t0
  have ht1 : 1 ≤ t := le_max_left _ _
  have h2t_ge : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (δ * (t : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hH_ge : 2 * (R t).card ≤ Nat.floor ((2 : ℝ) ^ (δ * (t : ℝ))) := by
    apply Nat.le_floor
    rw [card_R ht1]
    have hpow : (2 : ℝ) * ((2 ^ (t - 1) : ℕ) : ℝ) = (2 : ℝ) ^ t := by
      push_cast
      conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    calc ((2 * 2 ^ (t - 1) : ℕ) : ℝ) = 2 * ((2 ^ (t - 1) : ℕ) : ℝ) := by push_cast; rfl
      _ = (2 : ℝ) ^ t := hpow
      _ ≤ (2 : ℝ) ^ (δ * (t : ℝ)) := h2t_ge
  have hlow := sum_W_sq_gt_half_card_sq ht1 hH_ge
  have hhi := hbound t ht1
  have hRpos : (0 : ℝ) < ((R t).card : ℝ) ^ 2 := by
    have : (0 : ℝ) < ((R t).card : ℝ) := Nat.cast_pos.mpr (card_R_pos ht1); positivity
  have hlt : 1 / 2 < C * (2 : ℝ) ^ (-(2 * δ * (t : ℝ))) := by
    have hcomb : ((R t).card : ℝ) ^ 2 * (1 / 2) <
        ((R t).card : ℝ) ^ 2 * (C * (2 : ℝ) ^ (-(2 * δ * (t : ℝ)))) := by linarith
    exact lt_of_mul_lt_mul_left hcomb (le_of_lt hRpos)
  have hpow_le : (2 : ℝ) ^ (-(2 * δ * (t : ℝ))) ≤ 1 / (2 : ℝ) ^ t := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h2t_gt_t : (t : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t))
  have h2t_gt : 2 * C < (2 : ℝ) ^ t := lt_trans (lt_of_lt_of_le ht0 (by exact_mod_cast le_max_right 1 t0)) h2t_gt_t
  have hcontra : C * (2 : ℝ) ^ (-(2 * δ * (t : ℝ))) < 1 / 2 := by
    calc C * (2 : ℝ) ^ (-(2 * δ * (t : ℝ)))
        ≤ C * (1 / (2 : ℝ) ^ t) := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC)
      _ = C / (2 : ℝ) ^ t := by ring
      _ < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-- Corollary 3 (necessity of `δ < 1` under `W(δ)`): any `δ` satisfying `HypW δ` has `δ < 1`. -/
theorem delta_lt_one_of_hypW {δ : ℝ} (hW : HypW δ) : δ < 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨C, hC, hbound⟩ := hW
  obtain ⟨t0, ht0⟩ := exists_nat_gt (2 * C ^ 2)
  let t : ℕ := max 1 t0
  have ht1 : 1 ≤ t := le_max_left _ _
  let H : ℕ := Nat.floor ((2 : ℝ) ^ (δ * (t : ℝ)))
  have h2t_ge : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (δ * (t : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hH_ge : 2 * (R t).card ≤ H := by
    apply Nat.le_floor
    rw [card_R ht1]
    have hpow : ((2 * 2 ^ (t - 1) : ℕ) : ℝ) = (2 : ℝ) ^ t := by
      push_cast; conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    linarith
  have hlow := sum_W_sq_gt_half_card_sq ht1 hH_ge
  have hsum_le : ∑ h ∈ Finset.Icc 1 H, ‖W t (h : ℤ)‖ ^ 2 ≤
      C ^ 2 * ((R t).card : ℝ) ^ 2 * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
    have hterm : ∀ h ∈ Finset.Icc 1 H,
        ‖W t (h : ℤ)‖ ^ 2 ≤ (C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) ^ 2 := by
      intro h hh
      rw [Finset.mem_Icc] at hh
      have hhle : (h : ℝ) ≤ (2 : ℝ) ^ (δ * (t : ℝ)) :=
        le_trans (by exact_mod_cast hh.2) (Nat.floor_le (by positivity))
      have hb := hbound t ht1 h hh.1 hhle
      exact sq_le_sq' (by linarith [norm_nonneg (W t (h : ℤ))]) hb
    calc ∑ h ∈ Finset.Icc 1 H, ‖W t (h : ℤ)‖ ^ 2
        ≤ ∑ _h ∈ Finset.Icc 1 H, (C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (H : ℝ) * (C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (δ * (t : ℝ)) * (C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (sq_nonneg _)
      _ = C ^ 2 * ((R t).card : ℝ) ^ 2 * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
          have hpow : (2 : ℝ) ^ (δ * (t : ℝ)) * ((2 : ℝ) ^ (-δ * (t : ℝ))) ^ 2 =
              (2 : ℝ) ^ (-δ * (t : ℝ)) := by
            rw [sq, ← mul_assoc, ← Real.rpow_add (by norm_num)]
            have : δ * (t : ℝ) + -δ * (t : ℝ) = 0 := by ring
            rw [this, Real.rpow_zero, one_mul]
          calc (2 : ℝ) ^ (δ * (t : ℝ)) * (C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) ^ 2
              = C ^ 2 * ((R t).card : ℝ) ^ 2 *
                ((2 : ℝ) ^ (δ * (t : ℝ)) * ((2 : ℝ) ^ (-δ * (t : ℝ))) ^ 2) := by ring
            _ = C ^ 2 * ((R t).card : ℝ) ^ 2 * (2 : ℝ) ^ (-δ * (t : ℝ)) := by rw [hpow]
  have hRpos : (0 : ℝ) < ((R t).card : ℝ) ^ 2 := by
    have : (0 : ℝ) < ((R t).card : ℝ) := Nat.cast_pos.mpr (card_R_pos ht1); positivity
  have hlt : 1 / 2 < C ^ 2 * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
    have hcomb : ((R t).card : ℝ) ^ 2 * (1 / 2) <
        ((R t).card : ℝ) ^ 2 * (C ^ 2 * (2 : ℝ) ^ (-δ * (t : ℝ))) := by linarith
    exact lt_of_mul_lt_mul_left hcomb (le_of_lt hRpos)
  have hpow_le : (2 : ℝ) ^ (-δ * (t : ℝ)) ≤ 1 / (2 : ℝ) ^ t := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h2t_gt_t : (t : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast (Nat.lt_two_pow_self (n := t))
  have h2t_gt : 2 * C ^ 2 < (2 : ℝ) ^ t :=
    lt_trans (lt_of_lt_of_le ht0 (by exact_mod_cast le_max_right 1 t0)) h2t_gt_t
  have hcontra : C ^ 2 * (2 : ℝ) ^ (-δ * (t : ℝ)) < 1 / 2 := by
    calc C ^ 2 * (2 : ℝ) ^ (-δ * (t : ℝ))
        ≤ C ^ 2 * (1 / (2 : ℝ) ^ t) := mul_le_mul_of_nonneg_left hpow_le (sq_nonneg C)
      _ = C ^ 2 / (2 : ℝ) ^ t := by ring
      _ < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-- Helper: `t_2 = max 2 ⌈δ t / L⌉` gives `(2/3)^(t_2 - 1) ≤ (3/2) * 2^(-δ (1 - α) t)` and
`2^(t_2 - 2) * 2^(-δ t) ≤ (3/4) * 2^(-δ (1 - α) t)` whenever `δ t / L > 1`. -/
private theorem head_balance_bounds {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht_large : L / δ < (t : ℝ)) :
    let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
    ((2 / 3 : ℝ) ^ (t2 - 1)) ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) ∧
    ((2 : ℝ) ^ (t2 - 2)) * (2 : ℝ) ^ (-δ * (t : ℝ)) ≤
      (3 / 4 : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
  have hdiv_gt1 : 1 < δ * (t : ℝ) / L := by
    rw [one_lt_div L_pos]
    have := (div_lt_iff₀ hδ).mp ht_large
    linarith
  have hceil_ge2 : 2 ≤ Nat.ceil (δ * (t : ℝ) / L) := by
    by_contra hlt
    push Not at hlt
    have hle1 : (Nat.ceil (δ * (t : ℝ) / L) : ℝ) ≤ 1 := by exact_mod_cast (show Nat.ceil _ ≤ 1 by omega)
    linarith [Nat.le_ceil (δ * (t : ℝ) / L)]
  set t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
  have ht2_eq : t2 = Nat.ceil (δ * (t : ℝ) / L) := max_eq_right hceil_ge2
  have ht2_ge : δ * (t : ℝ) / L ≤ (t2 : ℝ) := by rw [ht2_eq]; exact Nat.le_ceil _
  have ht2_lt : (t2 : ℝ) < δ * (t : ℝ) / L + 1 := by
    rw [ht2_eq]; exact Nat.ceil_lt_add_one (by linarith)
  -- Convert to 2^(δ t) ≤ 3^t2 < 3 * 2^(δ t)
  have h3_lo : (2 : ℝ) ^ (δ * (t : ℝ)) ≤ (3 : ℝ) ^ t2 := by
    have h1 : (2 : ℝ) ^ (δ * (t : ℝ)) = (3 : ℝ) ^ (δ * (t : ℝ) / L) := by
      rw [← two_rpow_L, ← Real.rpow_mul (by norm_num)]
      congr 1; field_simp [ne_of_gt L_pos]
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2_ge
  have h3_hi : (3 : ℝ) ^ t2 ≤ 3 * (2 : ℝ) ^ (δ * (t : ℝ)) := by
    have h1 : 3 * (2 : ℝ) ^ (δ * (t : ℝ)) = (3 : ℝ) ^ (δ * (t : ℝ) / L + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
      congr 1
      rw [← two_rpow_L, ← Real.rpow_mul (by norm_num)]
      congr 1; field_simp [ne_of_gt L_pos]
    rw [h1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt ht2_lt)
  -- Key identity: (2/3)^t2 = (3^t2)^(-(1 - α)) ≤ 2^(-δ (1 - α) t)
  have h23_le : ((2 / 3 : ℝ) ^ t2) ≤ (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
    have hbase : (2 / 3 : ℝ) = (3 : ℝ) ^ (-(1 - alpha)) := by
      rw [neg_sub, Real.rpow_sub (by norm_num), three_rpow_alpha, Real.rpow_one]
    have hpow : (2 / 3 : ℝ) ^ t2 = ((3 : ℝ) ^ t2) ^ (-(1 - alpha)) := by
      rw [hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hpow]
    have hmono : ((3 : ℝ) ^ t2) ^ (-(1 - alpha)) ≤
        ((2 : ℝ) ^ (δ * (t : ℝ))) ^ (-(1 - alpha)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by positivity) h3_lo (by linarith [alpha_lt_one]))
    rw [← Real.rpow_mul (by norm_num)] at hmono
    convert hmono using 2; ring
  have ht2_ge2 : 2 ≤ t2 := le_max_left _ _
  constructor
  · have hrew : (2 / 3 : ℝ) ^ (t2 - 1) = (3 / 2 : ℝ) * (2 / 3 : ℝ) ^ t2 := by
      conv_rhs => rw [show t2 = (t2 - 1) + 1 by omega, pow_succ']
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left h23_le (by norm_num)
  · have hrew : (2 : ℝ) ^ (t2 - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ t2 := by
      conv_rhs => rw [show t2 = (t2 - 2) + 2 by omega, pow_add]
      ring
    rw [hrew]
    have hinv : (2 : ℝ) ^ (-δ * (t : ℝ)) ≤ 3 / (3 : ℝ) ^ t2 := by
      rw [show -δ * (t : ℝ) = -(δ * (t : ℝ)) by ring, Real.rpow_neg (by norm_num),
          le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h3_hi (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (δ * (t : ℝ))))
      have hcan : ((2 : ℝ) ^ (δ * (t : ℝ)))⁻¹ * (3 * (2 : ℝ) ^ (δ * (t : ℝ))) = 3 := by
        field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)]
      linarith
    calc (1 / 4 : ℝ) * (2 : ℝ) ^ t2 * (2 : ℝ) ^ (-δ * (t : ℝ))
        ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ t2 * (3 / (3 : ℝ) ^ t2) := by
          gcongr
      _ = (3 / 4 : ℝ) * ((2 / 3 : ℝ) ^ t2) := by rw [div_pow]; ring
      _ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left h23_le (by norm_num)

/-- Helper: `n ≤ C_r * 2^(r * n)` for any positive rate `r > 0` (exponential beats linear). -/
theorem nat_le_const_mul_two_rpow {r : ℝ} (hr : 0 < r) :
    ∃ K > 0, ∀ n : ℕ, (n : ℝ) ≤ K * (2 : ℝ) ^ (r * (n : ℝ)) := by
  refine ⟨1 / (r * Real.log 2), by positivity, fun n => ?_⟩
  have h1 := Real.add_one_le_exp (r * (n : ℝ) * Real.log 2)
  have hexp : Real.exp (r * (n : ℝ) * Real.log 2) = (2 : ℝ) ^ (r * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [hexp] at h1
  have hpos : 0 < r * Real.log 2 := mul_pos hr log_two_pos
  have h2 : r * Real.log 2 * (n : ℝ) ≤ (2 : ℝ) ^ (r * (n : ℝ)) := by linarith
  calc (n : ℝ) = (1 / (r * Real.log 2)) * (r * Real.log 2 * (n : ℝ)) := by
        field_simp [ne_of_gt hpos]
    _ ≤ (1 / (r * Real.log 2)) * (2 : ℝ) ^ (r * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Corollary 3(a) (`cor:w-saving`, mean-square saving):
Under Hypothesis `W_2(δ)` with `δ > 0`, we have `δ < 1` and
`E(X) ≪ X^(α - α(1 - α)δ)` for all `X ≥ 2`, plus quantitative leading–trailing independence. -/
theorem cor_w2_saving {δ : ℝ} (hδ : 0 < δ) (hW2 : HypW2 δ) :
    δ < 1 ∧
    (∃ K > 0, ∀ X : ℝ, 2 ≤ X → (E X : ℝ) ≤ K * X ^ (alpha - alpha * (1 - alpha) * δ)) ∧
    (∃ K_ind > 0, ∀ t : ℕ, 1 ≤ t →
      let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
        K_ind * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) := by
  have hδ1 : δ < 1 := delta_lt_one_of_hypW2 hW2
  classical
  obtain ⟨C, hC, hW2_bound⟩ := hW2
  -- First establish the uniform bound at large t (where 2^(δ t) ≥ 2 and δ t / L > 1)
  set T0 : ℕ := max 2 (max (Nat.ceil (1 / δ) + 1) (Nat.ceil (L / δ) + 1))
  have hlarge_ind : ∀ t : ℕ, T0 ≤ t →
      let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
        ((3 / 4 : ℝ) * (1 + 2 * Real.sqrt C)) * ((R t).card : ℝ) *
          (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
    intro t ht
    have ht1 : 1 ≤ t := by omega
    have hδt_ge1 : 1 ≤ δ * (t : ℝ) := by
      have h1 : 1 / δ ≤ (t : ℝ) := by
        have : Nat.ceil (1 / δ) ≤ t := le_trans (by omega) ht
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
      have := (div_le_iff₀ hδ).mp h1
      linarith
    have ht_gt_Lδ : L / δ < (t : ℝ) := by
      have h1 : (Nat.ceil (L / δ) : ℝ) < (t : ℝ) := by
        have : Nat.ceil (L / δ) + 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
        exact_mod_cast (show Nat.ceil (L / δ) < t by omega)
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    set H : ℕ := Nat.floor ((2 : ℝ) ^ (δ * (t : ℝ)))
    have h2_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (δ * (t : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hδt_ge1
    have hH2 : 2 ≤ H := Nat.le_floor h2_ge2
    have hH1 : 1 ≤ H := by omega
    have hinvH : 1 / ((H : ℝ) + 1) ≤ (2 : ℝ) ^ (-δ * (t : ℝ)) := by
      rw [show -δ * (t : ℝ) = -(δ * (t : ℝ)) by ring, Real.rpow_neg (by norm_num),
          one_div, inv_le_inv₀ (by positivity) (by positivity)]
      exact le_of_lt (Nat.lt_floor_add_one _)
    -- Cauchy-Schwarz on the W_t sum
    have hcs : ∑ h ∈ Finset.Icc 1 H,
        (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖ ≤
        Real.sqrt C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 H)
        (fun h => 1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ)))
        (fun h => ‖W t (h : ℤ)‖)
      have hwt_sq := sum_majorant_weights_sq_le_one hH2
      have hW_sq := hW2_bound t ht1
      have hprod_le : (∑ h ∈ Finset.Icc 1 H,
            (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖) ^ 2 ≤
          (Real.sqrt C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) ^ 2 := by
        calc (∑ h ∈ Finset.Icc 1 H,
                (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖) ^ 2
            ≤ (∑ h ∈ Finset.Icc 1 H, (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) ^ 2) *
              (∑ h ∈ Finset.Icc 1 H, ‖W t (h : ℤ)‖ ^ 2) := hcs0
          _ ≤ 1 * (C * ((R t).card : ℝ) ^ 2 * (2 : ℝ) ^ (-(2 * δ * (t : ℝ)))) :=
              mul_le_mul hwt_sq hW_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
          _ = (Real.sqrt C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) ^ 2 := by
              have h2p : ((2 : ℝ) ^ (-δ * (t : ℝ))) ^ 2 = (2 : ℝ) ^ (-(2 * δ * (t : ℝ))) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                congr 1; push_cast; ring
              rw [one_mul, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hC), h2p]
      exact le_of_sq_le_sq hprod_le (by positivity)
    set t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
    have ht2_ge2 : 2 ≤ t2 := le_max_left _ _
    have hdisc := prop_majorant_discrepancy ht1 ht2_ge2 hH1
    have hbal := (head_balance_bounds hδ ht_gt_Lδ).2
    calc |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2|
        ≤ (2 ^ (t2 - 2) : ℝ) *
            (((R t).card : ℝ) / ((H : ℝ) + 1) +
              2 * ∑ h ∈ Finset.Icc 1 H,
                (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖) := hdisc
      _ ≤ (2 ^ (t2 - 2) : ℝ) *
            (((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ)) +
              2 * (Real.sqrt C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ)))) := by
          gcongr
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hinvH (Nat.cast_nonneg _)
      _ = (1 + 2 * Real.sqrt C) * ((R t).card : ℝ) *
            (((2 : ℝ) ^ (t2 - 2)) * (2 : ℝ) ^ (-δ * (t : ℝ))) := by ring
      _ ≤ (1 + 2 * Real.sqrt C) * ((R t).card : ℝ) *
            ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) := by
          gcongr
      _ = ((3 / 4 : ℝ) * (1 + 2 * Real.sqrt C)) * ((R t).card : ℝ) *
            (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by ring
  -- Extend independence bound to ALL t ≥ 1 by taking max with finite T0 range
  have hind_all : ∃ K_ind > 0, ∀ t : ℕ, 1 ≤ t →
      let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
        K_ind * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
    let K_base : ℝ := max ((3 / 4 : ℝ) * (1 + 2 * Real.sqrt C))
      (2 * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)))
    refine ⟨K_base, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht1 => ?_⟩
    by_cases htl : T0 ≤ t
    · calc |(N_count t (max 2 (Nat.ceil (δ * (t : ℝ) / L))) : ℝ) -
              ((R t).card : ℝ) * q_measure (max 2 (Nat.ceil (δ * (t : ℝ) / L)))|
          ≤ ((3 / 4 : ℝ) * (1 + 2 * Real.sqrt C)) * ((R t).card : ℝ) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := hlarge_ind t htl
        _ ≤ K_base * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
            gcongr; exact le_max_left _ _
    · push Not at htl
      set t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      have ht2_ge2 : 2 ≤ t2 := le_max_left _ _
      have hN_le : (N_count t t2 : ℝ) ≤ ((R t).card : ℝ) := by
        unfold N_count; exact_mod_cast Finset.card_filter_le _ _
      have hq_le1 : q_measure t2 ≤ 1 := by
        have hq := (q_measure_le ht2_ge2).2
        have hp : ((2 / 3 : ℝ) ^ (t2 - 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hq_nonneg : 0 ≤ q_measure t2 := by
        unfold q_measure
        refine Finset.sum_nonneg fun d hd => ?_
        have hb := headArc_bounds ht2_ge2 hd
        have : (Real.log ((d + 2 : ℕ) : ℝ) - Real.log (d : ℝ)) / Real.log 3 =
            (Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)) -
            (Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)) := by ring
        linarith [hb.2.1]
      have habs_le : |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
          2 * ((R t).card : ℝ) := by
        rw [abs_le]
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (R t).card, Nat.cast_nonneg (α := ℝ) (N_count t t2)]
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) *
          (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
        rw [← Real.rpow_add (by norm_num)]
        apply Real.one_le_rpow (by norm_num)
        have : (t : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast le_of_lt htl
        have hpos : 0 < δ * (1 - alpha) := mul_pos hδ (by linarith [alpha_lt_one])
        nlinarith
      have hK : 2 * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) ≤ K_base := le_max_right _ _
      calc |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2|
          ≤ 2 * ((R t).card : ℝ) := habs_le
        _ = 2 * ((R t).card : ℝ) * 1 := by ring
        _ ≤ 2 * ((R t).card : ℝ) * ((2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
        _ = (2 * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ))) * ((R t).card : ℝ) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by ring
        _ ≤ K_base * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
            gcongr
  -- Now prove E(X) ≪ X^(α - α(1 - α)δ)
  have hE_bound : ∃ K > 0, ∀ X : ℝ, 2 ≤ X →
      (E X : ℝ) ≤ K * X ^ (alpha - alpha * (1 - alpha) * δ) := by
    have hrate_pos : 0 < 1 - δ * (1 - alpha) := by
      have : δ * (1 - alpha) < 1 - alpha := by nlinarith [alpha_lt_one]
      linarith [alpha_pos]
    obtain ⟨Klin, hKlin_pos, hKlin⟩ := nat_le_const_mul_two_rpow hrate_pos
    obtain ⟨K_ind, hKind_pos, hKind⟩ := hind_all
    -- First bound E(u t) ≤ K_u * (3^t)^(α - α(1-α)δ) for all t ≥ 1
    let K_u : ℝ := (2 / alpha + 2 + δ / alpha) * Klin +
      ((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) +
        K_ind)
    have ha_pos : 0 < alpha := alpha_pos
    have hL_pos : 0 < L := L_pos
    have hKu_pos : 0 < K_u := by positivity
    have hEu : ∀ t : ℕ, 1 ≤ t →
        (E (u t : ℝ) : ℝ) ≤ K_u * ((3 : ℝ) ^ t) ^ (alpha - alpha * (1 - alpha) * δ) := by
      intro t ht1
      set t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      have ht2_ge2 : 2 ≤ t2 := le_max_left _ _
      have hred : (E (u t : ℝ) : ℝ) ≤ (n0 t2 : ℝ) + (N_count t t2 : ℝ) := by
        exact_mod_cast prop_majorant_count_reduction ht1 ht2_ge2
      -- Bound n0 t2 ≤ (2/alpha + 2 + δ/alpha) * t
      have hn0_le : (n0 t2 : ℝ) ≤ (2 / alpha + 2 + δ / alpha) * (t : ℝ) := by
        unfold n0
        have hceil1 : (Nat.ceil (((t2 - 1 : ℕ) : ℝ) / alpha) : ℝ) ≤
            ((t2 - 1 : ℕ) : ℝ) / alpha + 1 :=
          le_of_lt (Nat.ceil_lt_add_one (by positivity))
        have ht2_le : (t2 : ℝ) ≤ 2 + δ * (t : ℝ) / L := by
          unfold t2
          rw [Nat.cast_max]
          push_cast
          apply max_le
          · have : 0 ≤ δ * (t : ℝ) / L := by positivity
            linarith
          · have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ δ * (t : ℝ) / L)
            linarith
        have ht2sub : ((t2 - 1 : ℕ) : ℝ) ≤ (t2 : ℝ) := by exact_mod_cast Nat.sub_le t2 1
        have hdiv_le : ((t2 - 1 : ℕ) : ℝ) / alpha ≤ (2 + δ * (t : ℝ) / L) / alpha :=
          div_le_div_of_nonneg_right (le_trans ht2sub ht2_le) (le_of_lt alpha_pos)
        have h1 : (2 + δ * (t : ℝ) / L) / alpha = 2 / alpha + δ * (t : ℝ) := by
          rw [add_div, div_div, L_eq_inv_alpha, inv_mul_cancel₀ (ne_of_gt alpha_pos), div_one]
        have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        have hδ_le : δ ≤ δ / alpha := by
          rw [le_div_iff₀ alpha_pos]; nlinarith [alpha_lt_one]
        have h2a_pos : 0 < 2 / alpha := by positivity
        nlinarith [alpha_pos]
      have hn0_exp : (n0 t2 : ℝ) ≤ (2 / alpha + 2 + δ / alpha) * Klin *
          (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) := by
        calc (n0 t2 : ℝ) ≤ (2 / alpha + 2 + δ / alpha) * (t : ℝ) := hn0_le
          _ ≤ (2 / alpha + 2 + δ / alpha) * (Klin * (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ))) :=
              mul_le_mul_of_nonneg_left (hKlin t) (by positivity)
          _ = (2 / alpha + 2 + δ / alpha) * Klin * (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) := by
              ring
      -- Bound |R t| * q_measure t2
      have hRq : ((R t).card : ℝ) * q_measure t2 ≤
          ((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ))) *
            ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
        have hq := (q_measure_le ht2_ge2).2
        by_cases htl : T0 ≤ t
        · have ht_gt_Lδ : L / δ < (t : ℝ) := by
            have h1 : (Nat.ceil (L / δ) : ℝ) < (t : ℝ) := by
              have : Nat.ceil (L / δ) + 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htl
              exact_mod_cast (show Nat.ceil (L / δ) < t by omega)
            exact lt_of_le_of_lt (Nat.le_ceil _) h1
          have hbal1 := (head_balance_bounds hδ ht_gt_Lδ).1
          have hq2 : q_measure t2 ≤ (92 / 100 : ℝ) * (3 / 2 : ℝ) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
            calc q_measure t2 ≤ (92 / 100 : ℝ) * ((2 / 3 : ℝ) ^ (t2 - 1)) := hq
              _ ≤ (92 / 100 : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hbal1 (by norm_num)
              _ = (92 / 100 : ℝ) * (3 / 2 : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by ring
          have hpos2 : (0 : ℝ) ≤ (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) := by positivity
          have hq3 : q_measure t2 ≤ ((92 / 100 : ℝ) * (3 / 2 : ℝ) +
              (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ))) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) :=
            le_trans hq2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          have hmul := mul_le_mul_of_nonneg_left hq3 (Nat.cast_nonneg (α := ℝ) (R t).card)
          linarith
        · push Not at htl
          have hp1 : ((2 / 3 : ℝ) ^ (t2 - 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have hq1 : q_measure t2 ≤ 92 / 100 := by nlinarith
          have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
            rw [← Real.rpow_add (by norm_num)]
            apply Real.one_le_rpow (by norm_num)
            have : (t : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast le_of_lt htl
            have hpos : 0 < δ * (1 - alpha) := mul_pos hδ (by linarith [alpha_lt_one])
            nlinarith
          have hq2 : q_measure t2 ≤ (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
            calc q_measure t2 ≤ (92 / 100 : ℝ) * 1 := by linarith
              _ ≤ (92 / 100 : ℝ) * ((2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) *
                    (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
              _ = _ := by ring
          have hpos1 : (0 : ℝ) ≤ (92 / 100 : ℝ) * (3 / 2 : ℝ) := by norm_num
          have hq3 : q_measure t2 ≤ ((92 / 100 : ℝ) * (3 / 2 : ℝ) +
              (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ))) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) :=
            le_trans hq2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          have hmul := mul_le_mul_of_nonneg_left hq3 (Nat.cast_nonneg (α := ℝ) (R t).card)
          linarith
      -- Combine |R t| * 2^(-δ (1 - α) t) ≤ 2^((1 - δ (1 - α)) t) = (3^t)^(α - α(1 - α)δ)
      have hR_le : ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) ≤
          (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) := by
        rw [card_R ht1]
        have hRt : ((2 ^ (t - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast Nat.sub_le t 1)
        calc ((2 ^ (t - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))
            ≤ (2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) :=
              mul_le_mul_of_nonneg_right hRt (by positivity)
          _ = (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have h3t_eq : (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) =
          ((3 : ℝ) ^ t) ^ (alpha - alpha * (1 - alpha) * δ) := by
        rw [← Real.rpow_natCast (3 : ℝ) t, ← Real.rpow_mul (by norm_num),
            ← three_rpow_alpha, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hN_le : (N_count t t2 : ℝ) ≤ ((R t).card : ℝ) * q_measure t2 +
          K_ind * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
        have := (abs_le.mp (hKind t ht1)).2
        linarith
      calc (E (u t : ℝ) : ℝ) ≤ (n0 t2 : ℝ) + (N_count t t2 : ℝ) := hred
        _ ≤ (2 / alpha + 2 + δ / alpha) * Klin * (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) +
            (((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) +
              K_ind) * (((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))))) := by
            linarith
        _ ≤ (2 / alpha + 2 + δ / alpha) * Klin * (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) +
            (((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) +
              K_ind) * (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ))) := by
            gcongr
        _ = K_u * ((3 : ℝ) ^ t) ^ (alpha - alpha * (1 - alpha) * δ) := by
            rw [← h3t_eq]; unfold K_u; ring
    -- Pass from u_t to arbitrary real X ≥ 2
    have hexp_pos : 0 < alpha - alpha * (1 - alpha) * δ := by
      have : alpha - alpha * (1 - alpha) * δ = alpha * (1 - δ * (1 - alpha)) := by ring
      rw [this]; exact mul_pos alpha_pos hrate_pos
    refine ⟨K_u * ((9 / 2 : ℝ) ^ (alpha - alpha * (1 - alpha) * δ)), by positivity, fun X hX2 => ?_⟩
    set m : ℕ := Nat.floor (Real.log (X / 2) / Real.log 3)
    set t : ℕ := m + 2
    have hdiv_ge1 : (1 : ℝ) ≤ X / 2 := by linarith
    have hm_le : (m : ℝ) ≤ Real.log (X / 2) / Real.log 3 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hdiv_ge1) (le_of_lt log_three_pos))
    have hlt_msucc : Real.log (X / 2) / Real.log 3 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hX_le_ut : X ≤ (u t : ℝ) := by
      have h1 : Real.log (X / 2) < ((m + 1 : ℕ) : ℝ) * Real.log 3 := by
        rw [div_lt_iff₀ log_three_pos] at hlt_msucc; push_cast; exact hlt_msucc
      have h2 : X / 2 < (3 : ℝ) ^ (m + 1) := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < X / 2), ← Real.rpow_natCast,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
        exact Real.exp_lt_exp.mpr h1
      have hut : (u t : ℝ) = 2 * (3 : ℝ) ^ (m + 1) := by unfold u; dsimp [t]; push_cast; rfl
      linarith
    have h3t_le : (3 : ℝ) ^ t ≤ (9 / 2 : ℝ) * X := by
      have h1 : (m : ℝ) * Real.log 3 ≤ Real.log (X / 2) := (le_div_iff₀ log_three_pos).mp hm_le
      have h3m : (3 : ℝ) ^ m ≤ X / 2 := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < X / 2), ← Real.rpow_natCast,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
        exact Real.exp_le_exp.mpr h1
      have : (3 : ℝ) ^ t = 9 * (3 : ℝ) ^ m := by unfold t; rw [pow_add]; norm_num; ring
      linarith
    calc (E X : ℝ) ≤ (E (u t : ℝ) : ℝ) := by exact_mod_cast E_mono hX_le_ut
      _ ≤ K_u * ((3 : ℝ) ^ t) ^ (alpha - alpha * (1 - alpha) * δ) := hEu t (by omega)
      _ ≤ K_u * ((9 / 2 : ℝ) * X) ^ (alpha - alpha * (1 - alpha) * δ) := by
          gcongr
      _ = (K_u * (9 / 2 : ℝ) ^ (alpha - alpha * (1 - alpha) * δ)) *
            X ^ (alpha - alpha * (1 - alpha) * δ) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
  exact ⟨hδ1, hE_bound, hind_all⟩

/-- Corollary 3(b) (`cor:w-saving`, pointwise saving):
Under Hypothesis `W(δ)` with `δ > 0`, we have `δ < 1`,
`E(X) ≪ X^(α - α(1 - α)δ) * log X` for all `X ≥ 2`, and quantitative leading–trailing
independence with a linear-in-`t` factor. -/
theorem cor_w_pointwise_saving {δ : ℝ} (hδ : 0 < δ) (hW : HypW δ) :
    δ < 1 ∧
    (∃ K > 0, ∀ X : ℝ, 2 ≤ X →
      (E X : ℝ) ≤ K * X ^ (alpha - alpha * (1 - alpha) * δ) * Real.log X) ∧
    (∃ K_ind > 0, ∀ t : ℕ, 1 ≤ t →
      let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
        K_ind * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) := by
  have hδ1 : δ < 1 := delta_lt_one_of_hypW hW
  classical
  obtain ⟨C, hC, hW_bound⟩ := hW
  set T0 : ℕ := max 2 (max (Nat.ceil (1 / δ) + 1) (Nat.ceil (L / δ) + 1))
  -- Harmonic sum weight bound: ∑_{h=1}^H (1/(H+1) + 1/(π h)) ≤ 1 + (1 + log H) / π ≤ (2 + δ log 2) * t
  have hlarge_ind : ∀ t : ℕ, T0 ≤ t →
      let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
        ((3 / 4 : ℝ) * (1 + 2 * C * (2 + δ * Real.log 2))) * (t : ℝ) * ((R t).card : ℝ) *
          (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
    intro t ht
    have ht1 : 1 ≤ t := by omega
    have hδt_ge1 : 1 ≤ δ * (t : ℝ) := by
      have h1 : 1 / δ ≤ (t : ℝ) := by
        have : Nat.ceil (1 / δ) ≤ t := le_trans (by omega) ht
        exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
      have := (div_le_iff₀ hδ).mp h1
      linarith
    have ht_gt_Lδ : L / δ < (t : ℝ) := by
      have h1 : (Nat.ceil (L / δ) : ℝ) < (t : ℝ) := by
        have : Nat.ceil (L / δ) + 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
        exact_mod_cast (show Nat.ceil (L / δ) < t by omega)
      exact lt_of_le_of_lt (Nat.le_ceil _) h1
    set H : ℕ := Nat.floor ((2 : ℝ) ^ (δ * (t : ℝ)))
    have h2_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (δ * (t : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hδt_ge1
    have hH2 : 2 ≤ H := Nat.le_floor h2_ge2
    have hH1 : 1 ≤ H := by omega
    have hinvH : 1 / ((H : ℝ) + 1) ≤ (2 : ℝ) ^ (-δ * (t : ℝ)) := by
      rw [show -δ * (t : ℝ) = -(δ * (t : ℝ)) by ring, Real.rpow_neg (by norm_num),
          one_div, inv_le_inv₀ (by positivity) (by positivity)]
      exact le_of_lt (Nat.lt_floor_add_one _)
    have hharm : ∑ h ∈ Finset.Icc 1 H, (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) ≤
        (2 + δ * Real.log 2) * (t : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hfirst : (H : ℝ) * (1 / ((H : ℝ) + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      have hsec : ∑ h ∈ Finset.Icc 1 H, 1 / (Real.pi * (h : ℝ)) ≤
          (1 + Real.log (H : ℝ)) / Real.pi := by
        have hrew : ∑ h ∈ Finset.Icc 1 H, 1 / (Real.pi * (h : ℝ)) =
            (1 / Real.pi) * ∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
        rw [hrew, one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (sum_inv_Icc_le_one_add_log hH1) (le_of_lt Real.pi_pos)
      have hlogH : Real.log (H : ℝ) ≤ δ * (t : ℝ) * Real.log 2 := by
        have hH_le : (H : ℝ) ≤ (2 : ℝ) ^ (δ * (t : ℝ)) := Nat.floor_le (by positivity)
        calc Real.log (H : ℝ) ≤ Real.log ((2 : ℝ) ^ (δ * (t : ℝ))) :=
              Real.log_le_log (by exact_mod_cast (show 0 < H by omega)) hH_le
          _ = δ * (t : ℝ) * Real.log 2 := Real.log_rpow (by norm_num) _
      have hpi1 : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) three_le_pi
      have hdiv_le : (1 + Real.log (H : ℝ)) / Real.pi ≤ 1 + δ * (t : ℝ) * Real.log 2 := by
        calc (1 + Real.log (H : ℝ)) / Real.pi
            ≤ (1 + δ * (t : ℝ) * Real.log 2) / Real.pi :=
              div_le_div_of_nonneg_right (by linarith) (le_of_lt Real.pi_pos)
          _ ≤ (1 + δ * (t : ℝ) * Real.log 2) / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hpi1
          _ = 1 + δ * (t : ℝ) * Real.log 2 := div_one _
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      nlinarith [log_two_pos]
    have hW_sum : ∑ h ∈ Finset.Icc 1 H,
        (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖ ≤
        C * (2 + δ * Real.log 2) * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
      calc ∑ h ∈ Finset.Icc 1 H, (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖
          ≤ ∑ h ∈ Finset.Icc 1 H,
              (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) *
                (C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) := by
            refine Finset.sum_le_sum fun h hh => ?_
            rw [Finset.mem_Icc] at hh
            have hhle : (h : ℝ) ≤ (2 : ℝ) ^ (δ * (t : ℝ)) :=
              le_trans (by exact_mod_cast hh.2) (Nat.floor_le (by positivity))
            exact mul_le_mul_of_nonneg_left (hW_bound t ht1 h hh.1 hhle) (by positivity)
        _ = (∑ h ∈ Finset.Icc 1 H, (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ)))) *
              (C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) := by rw [← Finset.sum_mul]
        _ ≤ ((2 + δ * Real.log 2) * (t : ℝ)) *
              (C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) :=
            mul_le_mul_of_nonneg_right hharm (by positivity)
        _ = C * (2 + δ * Real.log 2) * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
            ring
    set t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
    have ht2_ge2 : 2 ≤ t2 := le_max_left _ _
    have hdisc := prop_majorant_discrepancy ht1 ht2_ge2 hH1
    have hbal := (head_balance_bounds hδ ht_gt_Lδ).2
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    calc |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2|
        ≤ (2 ^ (t2 - 2) : ℝ) *
            (((R t).card : ℝ) / ((H : ℝ) + 1) +
              2 * ∑ h ∈ Finset.Icc 1 H,
                (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖) := hdisc
      _ ≤ (2 ^ (t2 - 2) : ℝ) *
            ((t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ)) +
              2 * (C * (2 + δ * Real.log 2) * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ)))) := by
          gcongr
          rw [div_eq_mul_one_div]
          calc ((R t).card : ℝ) * (1 / ((H : ℝ) + 1))
              ≤ ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ)) :=
                mul_le_mul_of_nonneg_left hinvH (Nat.cast_nonneg _)
            _ = 1 * (((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) := by ring
            _ ≤ (t : ℝ) * (((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))) :=
                mul_le_mul_of_nonneg_right ht_ge1 (by positivity)
            _ = (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ)) := by ring
      _ = (1 + 2 * C * (2 + δ * Real.log 2)) * (t : ℝ) * ((R t).card : ℝ) *
            (((2 : ℝ) ^ (t2 - 2)) * (2 : ℝ) ^ (-δ * (t : ℝ))) := by ring
      _ ≤ (1 + 2 * C * (2 + δ * Real.log 2)) * (t : ℝ) * ((R t).card : ℝ) *
            ((3 / 4 : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) := by
          gcongr
      _ = ((3 / 4 : ℝ) * (1 + 2 * C * (2 + δ * Real.log 2))) * (t : ℝ) * ((R t).card : ℝ) *
            (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by ring
  have hind_all : ∃ K_ind > 0, ∀ t : ℕ, 1 ≤ t →
      let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
        K_ind * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
    let K_base : ℝ := max ((3 / 4 : ℝ) * (1 + 2 * C * (2 + δ * Real.log 2)))
      (2 * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)))
    refine ⟨K_base, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht1 => ?_⟩
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    by_cases htl : T0 ≤ t
    · calc |(N_count t (max 2 (Nat.ceil (δ * (t : ℝ) / L))) : ℝ) -
              ((R t).card : ℝ) * q_measure (max 2 (Nat.ceil (δ * (t : ℝ) / L)))|
          ≤ ((3 / 4 : ℝ) * (1 + 2 * C * (2 + δ * Real.log 2))) * (t : ℝ) * ((R t).card : ℝ) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := hlarge_ind t htl
        _ ≤ K_base * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
            gcongr; exact le_max_left _ _
    · push Not at htl
      set t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      have ht2_ge2 : 2 ≤ t2 := le_max_left _ _
      have hN_le : (N_count t t2 : ℝ) ≤ ((R t).card : ℝ) := by
        unfold N_count; exact_mod_cast Finset.card_filter_le _ _
      have hq_le1 : q_measure t2 ≤ 1 := by
        have hq := (q_measure_le ht2_ge2).2
        have hp : ((2 / 3 : ℝ) ^ (t2 - 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hq_nonneg : 0 ≤ q_measure t2 := by
        unfold q_measure
        refine Finset.sum_nonneg fun d hd => ?_
        have hb := headArc_bounds ht2_ge2 hd
        have : (Real.log ((d + 2 : ℕ) : ℝ) - Real.log (d : ℝ)) / Real.log 3 =
            (Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)) -
            (Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ)) := by ring
        linarith [hb.2.1]
      have habs_le : |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
          2 * ((R t).card : ℝ) := by
        rw [abs_le]
        constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (R t).card, Nat.cast_nonneg (α := ℝ) (N_count t t2)]
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) *
          (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
        rw [← Real.rpow_add (by norm_num)]
        apply Real.one_le_rpow (by norm_num)
        have : (t : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast le_of_lt htl
        have hpos : 0 < δ * (1 - alpha) := mul_pos hδ (by linarith [alpha_lt_one])
        nlinarith
      have hK : 2 * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) ≤ K_base := le_max_right _ _
      calc |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2|
          ≤ 2 * ((R t).card : ℝ) := habs_le
        _ ≤ 2 * (t : ℝ) * ((R t).card : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 2 * (t : ℝ)) (Nat.cast_nonneg _)
        _ = 2 * (t : ℝ) * ((R t).card : ℝ) * 1 := by ring
        _ ≤ 2 * (t : ℝ) * ((R t).card : ℝ) *
              ((2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) *
                (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
        _ = (2 * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ))) * (t : ℝ) * ((R t).card : ℝ) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by ring
        _ ≤ K_base * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
            gcongr
  -- Now prove E(X) ≪ X^(α - α(1 - α)δ) * log X
  have hE_bound : ∃ K > 0, ∀ X : ℝ, 2 ≤ X →
      (E X : ℝ) ≤ K * X ^ (alpha - alpha * (1 - alpha) * δ) * Real.log X := by
    have hrate_pos : 0 < 1 - δ * (1 - alpha) := by
      have : δ * (1 - alpha) < 1 - alpha := by nlinarith [alpha_lt_one]
      linarith [alpha_pos]
    obtain ⟨Klin, hKlin_pos, hKlin⟩ := nat_le_const_mul_two_rpow hrate_pos
    obtain ⟨K_ind, hKind_pos, hKind⟩ := hind_all
    let K_u : ℝ := (2 / alpha + 2 + δ / alpha) * Klin +
      ((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) +
        K_ind)
    have ha_pos : 0 < alpha := alpha_pos
    have hL_pos : 0 < L := L_pos
    have hKu_pos : 0 < K_u := by positivity
    have hEu : ∀ t : ℕ, 1 ≤ t →
        (E (u t : ℝ) : ℝ) ≤ K_u * (t : ℝ) * ((3 : ℝ) ^ t) ^ (alpha - alpha * (1 - alpha) * δ) := by
      intro t ht1
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      set t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      have ht2_ge2 : 2 ≤ t2 := le_max_left _ _
      have hred : (E (u t : ℝ) : ℝ) ≤ (n0 t2 : ℝ) + (N_count t t2 : ℝ) := by
        exact_mod_cast prop_majorant_count_reduction ht1 ht2_ge2
      have hn0_le : (n0 t2 : ℝ) ≤ (2 / alpha + 2 + δ / alpha) * (t : ℝ) := by
        unfold n0
        have hceil1 : (Nat.ceil (((t2 - 1 : ℕ) : ℝ) / alpha) : ℝ) ≤
            ((t2 - 1 : ℕ) : ℝ) / alpha + 1 :=
          le_of_lt (Nat.ceil_lt_add_one (by positivity))
        have ht2_le : (t2 : ℝ) ≤ 2 + δ * (t : ℝ) / L := by
          unfold t2
          rw [Nat.cast_max]
          push_cast
          apply max_le
          · have : 0 ≤ δ * (t : ℝ) / L := by positivity
            linarith
          · linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ δ * (t : ℝ) / L)]
        have ht2sub : ((t2 - 1 : ℕ) : ℝ) ≤ (t2 : ℝ) := by exact_mod_cast Nat.sub_le t2 1
        have hdiv_le : ((t2 - 1 : ℕ) : ℝ) / alpha ≤ (2 + δ * (t : ℝ) / L) / alpha :=
          div_le_div_of_nonneg_right (le_trans ht2sub ht2_le) (le_of_lt alpha_pos)
        have h1 : (2 + δ * (t : ℝ) / L) / alpha = 2 / alpha + δ * (t : ℝ) := by
          rw [add_div, div_div, L_eq_inv_alpha, inv_mul_cancel₀ (ne_of_gt alpha_pos), div_one]
        have hδ_le : δ ≤ δ / alpha := by
          rw [le_div_iff₀ alpha_pos]; nlinarith [alpha_lt_one]
        have h2a_pos : 0 < 2 / alpha := by positivity
        nlinarith [alpha_pos]
      have hn0_exp : (n0 t2 : ℝ) ≤ (2 / alpha + 2 + δ / alpha) * Klin * (t : ℝ) *
          (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) := by
        have h1 : (n0 t2 : ℝ) ≤ (2 / alpha + 2 + δ / alpha) * Klin *
            (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) := by
          calc (n0 t2 : ℝ) ≤ (2 / alpha + 2 + δ / alpha) * (t : ℝ) := hn0_le
            _ ≤ (2 / alpha + 2 + δ / alpha) * (Klin * (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ))) :=
                mul_le_mul_of_nonneg_left (hKlin t) (by positivity)
            _ = (2 / alpha + 2 + δ / alpha) * Klin * (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) := by
                ring
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((1 - δ * (1 - alpha)) * (t : ℝ))]
      have hRq : ((R t).card : ℝ) * q_measure t2 ≤
          ((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ))) *
            (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
        have hq := (q_measure_le ht2_ge2).2
        have hbase_le : q_measure t2 ≤
            ((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ))) *
              (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
          by_cases htl : T0 ≤ t
          · have ht_gt_Lδ : L / δ < (t : ℝ) := by
              have h1 : (Nat.ceil (L / δ) : ℝ) < (t : ℝ) := by
                have : Nat.ceil (L / δ) + 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htl
                exact_mod_cast (show Nat.ceil (L / δ) < t by omega)
              exact lt_of_le_of_lt (Nat.le_ceil _) h1
            have hbal1 := (head_balance_bounds hδ ht_gt_Lδ).1
            have hpos2 : (0 : ℝ) ≤ (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) := by positivity
            calc q_measure t2 ≤ (92 / 100 : ℝ) * ((2 / 3 : ℝ) ^ (t2 - 1)) := hq
              _ ≤ (92 / 100 : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hbal1 (by norm_num)
              _ ≤ ((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ))) *
                    (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
                  nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(δ * (1 - alpha) * (t : ℝ)))]
          · push Not at htl
            have hp1 : ((2 / 3 : ℝ) ^ (t2 - 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have hq1 : q_measure t2 ≤ 92 / 100 := by nlinarith
            have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) *
                (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
              rw [← Real.rpow_add (by norm_num)]
              apply Real.one_le_rpow (by norm_num)
              have : (t : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast le_of_lt htl
              have hpos : 0 < δ * (1 - alpha) := mul_pos hδ (by linarith [alpha_lt_one])
              nlinarith
            have hq2 : q_measure t2 ≤ (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) *
                (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
              calc q_measure t2 ≤ (92 / 100 : ℝ) * 1 := by linarith
                _ ≤ (92 / 100 : ℝ) * ((2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) *
                      (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) :=
                    mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
                _ = _ := by ring
            have hpos1 : (0 : ℝ) ≤ (92 / 100 : ℝ) * (3 / 2 : ℝ) := by norm_num
            nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(δ * (1 - alpha) * (t : ℝ)))]
        have hmul1 : ((R t).card : ℝ) * q_measure t2 ≤
            ((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ))) *
              ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hbase_le (Nat.cast_nonneg (R t).card)
          linarith
        have hpos_rhs : 0 ≤ ((92 / 100 : ℝ) * (3 / 2 : ℝ) +
            (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ))) *
            ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by positivity
        nlinarith
      have hR_le : ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) ≤
          (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) := by
        rw [card_R ht1]
        have hRt : ((2 ^ (t - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (t : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast Nat.sub_le t 1)
        calc ((2 ^ (t - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))
            ≤ (2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) :=
              mul_le_mul_of_nonneg_right hRt (by positivity)
          _ = (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have h3t_eq : (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) =
          ((3 : ℝ) ^ t) ^ (alpha - alpha * (1 - alpha) * δ) := by
        rw [← Real.rpow_natCast (3 : ℝ) t, ← Real.rpow_mul (by norm_num),
            ← three_rpow_alpha, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hN_le : (N_count t t2 : ℝ) ≤ ((R t).card : ℝ) * q_measure t2 +
          K_ind * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))) := by
        have := (abs_le.mp (hKind t ht1)).2
        linarith
      calc (E (u t : ℝ) : ℝ) ≤ (n0 t2 : ℝ) + (N_count t t2 : ℝ) := hred
        _ ≤ (2 / alpha + 2 + δ / alpha) * Klin * (t : ℝ) * (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) +
            (((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) +
              K_ind) * (t : ℝ) * (((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ))))) := by
            linarith
        _ ≤ (2 / alpha + 2 + δ / alpha) * Klin * (t : ℝ) * (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ)) +
            (((92 / 100 : ℝ) * (3 / 2 : ℝ) + (92 / 100 : ℝ) * (2 : ℝ) ^ (δ * (1 - alpha) * (T0 : ℝ)) +
              K_ind) * (t : ℝ) * (2 : ℝ) ^ ((1 - δ * (1 - alpha)) * (t : ℝ))) := by
            gcongr
        _ = K_u * (t : ℝ) * ((3 : ℝ) ^ t) ^ (alpha - alpha * (1 - alpha) * δ) := by
            rw [← h3t_eq]; unfold K_u; ring
    have hexp_pos : 0 < alpha - alpha * (1 - alpha) * δ := by
      have : alpha - alpha * (1 - alpha) * δ = alpha * (1 - δ * (1 - alpha)) := by ring
      rw [this]; exact mul_pos alpha_pos hrate_pos
    -- For X ≥ 2: t = ⌊log(X/2)/log 3⌋ + 2 ≤ log X / log 3 + 2 ≤ (1/log 3 + 2/log 2) * log X
    refine ⟨K_u * (1 / Real.log 3 + 2 / Real.log 2) *
        ((9 / 2 : ℝ) ^ (alpha - alpha * (1 - alpha) * δ)), by positivity, fun X hX2 => ?_⟩
    set m : ℕ := Nat.floor (Real.log (X / 2) / Real.log 3)
    set t : ℕ := m + 2
    have hdiv_ge1 : (1 : ℝ) ≤ X / 2 := by linarith
    have hm_le : (m : ℝ) ≤ Real.log (X / 2) / Real.log 3 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hdiv_ge1) (le_of_lt log_three_pos))
    have hlt_msucc : Real.log (X / 2) / Real.log 3 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hX_le_ut : X ≤ (u t : ℝ) := by
      have h1 : Real.log (X / 2) < ((m + 1 : ℕ) : ℝ) * Real.log 3 := by
        rw [div_lt_iff₀ log_three_pos] at hlt_msucc; push_cast; exact hlt_msucc
      have h2 : X / 2 < (3 : ℝ) ^ (m + 1) := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < X / 2), ← Real.rpow_natCast,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
        exact Real.exp_lt_exp.mpr h1
      have hut : (u t : ℝ) = 2 * (3 : ℝ) ^ (m + 1) := by unfold u; dsimp [t]; push_cast; rfl
      linarith
    have h3t_le : (3 : ℝ) ^ t ≤ (9 / 2 : ℝ) * X := by
      have h1 : (m : ℝ) * Real.log 3 ≤ Real.log (X / 2) := (le_div_iff₀ log_three_pos).mp hm_le
      have h3m : (3 : ℝ) ^ m ≤ X / 2 := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < X / 2), ← Real.rpow_natCast,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
        exact Real.exp_le_exp.mpr h1
      have : (3 : ℝ) ^ t = 9 * (3 : ℝ) ^ m := by unfold t; rw [pow_add]; norm_num; ring
      linarith
    have hlogX_ge : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
    have ht_le_log : (t : ℝ) ≤ (1 / Real.log 3 + 2 / Real.log 2) * Real.log X := by
      have hlog_half : Real.log (X / 2) ≤ Real.log X := Real.log_le_log (by linarith) (by linarith)
      have hm_le' : (m : ℝ) ≤ Real.log X / Real.log 3 :=
        le_trans hm_le (div_le_div_of_nonneg_right hlog_half (le_of_lt log_three_pos))
      have h2_le : (2 : ℝ) ≤ (2 / Real.log 2) * Real.log X := by
        rw [div_mul_eq_mul_div, le_div_iff₀ log_two_pos]; linarith
      have ht_cast : (t : ℝ) = (m : ℝ) + 2 := by unfold t; push_cast; rfl
      rw [ht_cast, add_mul, one_div_mul_eq_div]
      linarith
    have hlog3_pos : 0 < Real.log 3 := log_three_pos
    have hlog2_pos : 0 < Real.log 2 := log_two_pos
    have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le log_two_pos hlogX_ge
    calc (E X : ℝ) ≤ (E (u t : ℝ) : ℝ) := by exact_mod_cast E_mono hX_le_ut
      _ ≤ K_u * (t : ℝ) * ((3 : ℝ) ^ t) ^ (alpha - alpha * (1 - alpha) * δ) := hEu t (by omega)
      _ ≤ K_u * ((1 / Real.log 3 + 2 / Real.log 2) * Real.log X) *
            ((9 / 2 : ℝ) * X) ^ (alpha - alpha * (1 - alpha) * δ) := by
          gcongr
      _ = (K_u * (1 / Real.log 3 + 2 / Real.log 2) *
            ((9 / 2 : ℝ) ^ (alpha - alpha * (1 - alpha) * δ))) *
            X ^ (alpha - alpha * (1 - alpha) * δ) * Real.log X := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
  exact ⟨hδ1, hE_bound, hind_all⟩

end ErdosTernaryReduction
