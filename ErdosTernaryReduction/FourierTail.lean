/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosTernaryReduction.Majorant

import Mathlib.Tactic

/-!
# Proposition 5 (Prop. 22) & Theorem 1: Cross-End Sums from Tail Character Sums and Conditional Saving

Proves Proposition 5 (`prop:fourier-tail`) and Theorem 1 (`thm:conditional-saving`)
unconditionally in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`), together with
pure-kernel rational certifications of all numerical exponents (`α`, `L`, `α(1 - α)`,
`δ*(c, κ)`, `β*(c, κ)`) and the concrete Lagarias specializations parameterized ONLY by
the single atomic external literature hypothesis `IrrationalityMeasure (133/10) (1/1200)`
(Lagarias 2009, Lemma 2.2(1)).
-/

@[expose] public section

namespace ErdosTernaryReduction

open Finset Complex Real

/-! ## Section 1: Irrationality of `α = log_3 2` and Geometric-Series Bound -/

/-- `h * α - j / q` is never an integer for positive integers `h, q`. -/
theorem alpha_mul_sub_rat_not_int {h q : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q) (j : ℕ) (m : ℤ) :
    (h : ℝ) * alpha - (j : ℝ) / (q : ℝ) ≠ (m : ℝ) := by
  intro heq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hmul : (h : ℝ) * (q : ℝ) * alpha = (j : ℝ) + (m : ℝ) * (q : ℝ) := by
    have := congrArg (fun x => x * (q : ℝ)) heq
    field_simp at this
    linarith
  have hlog : ((h * q : ℕ) : ℝ) * Real.log 2 = (((j : ℤ) + m * (q : ℤ) : ℤ) : ℝ) * Real.log 3 := by
    unfold alpha at hmul
    have h3ne : Real.log 3 ≠ 0 := ne_of_gt log_three_pos
    have h1 : (h : ℝ) * (q : ℝ) * Real.log 2 = ((j : ℝ) + (m : ℝ) * (q : ℝ)) * Real.log 3 := by
      field_simp at hmul
      linarith
    push_cast
    linarith
  have hpos_lhs : (0 : ℝ) < ((h * q : ℕ) : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))) log_two_pos
  have hpos_int : (0 : ℤ) < (j : ℤ) + m * (q : ℤ) := by
    have hpos_r : (0 : ℝ) < (((j : ℤ) + m * (q : ℤ) : ℤ) : ℝ) := by
      nlinarith [log_three_pos]
    exact_mod_cast hpos_r
  set b : ℕ := ((j : ℤ) + m * (q : ℤ)).toNat
  have hb_eq : (b : ℤ) = (j : ℤ) + m * (q : ℤ) := Int.toNat_of_nonneg (le_of_lt hpos_int)
  have hlog_nat : ((h * q : ℕ) : ℝ) * Real.log 2 = (b : ℝ) * Real.log 3 := by
    rw [hlog]; congr 1; exact_mod_cast hb_eq.symm
  have hexp : ((2 ^ (h * q) : ℕ) : ℝ) = ((3 ^ b : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
        ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (h * q)),
        ← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ b),
        Real.log_pow, Real.log_pow, hlog_nat]
  have hnat : 2 ^ (h * q) = 3 ^ b := by exact_mod_cast hexp
  have heven : Even (2 ^ (h * q)) := by
    have hhq : 1 ≤ h * q := Nat.mul_pos (by omega) (by omega)
    rw [show h * q = (h * q - 1) + 1 by omega, pow_succ']
    exact even_two_mul _
  have hodd : Odd (3 ^ b) := Odd.pow (by decide : Odd 3)
  rw [hnat] at heven
  exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- Jordan's inequality on `[0, 1/2]`: `2 * distToInt θ ≤ |sin (π θ)|` for all `θ : ℝ`. -/
theorem two_mul_distToInt_le_abs_sin (θ : ℝ) :
    2 * distToInt θ ≤ |Real.sin (Real.pi * θ)| := by
  set r : ℤ := round θ
  set y : ℝ := θ - (r : ℝ)
  have hsin_eq : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |y|) := by
    have hshift : Real.pi * θ = Real.pi * y + (r : ℤ) * Real.pi := by unfold y; ring
    rw [hshift, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) hy0)
      have hle : y ≤ 1 / 2 := le_trans (le_abs_self y) (abs_sub_round θ)
      nlinarith [Real.pi_pos]
    · rw [abs_of_neg hy0, mul_neg, Real.sin_neg, abs_of_nonpos]
      have hle : -y ≤ 1 / 2 := by
        have := abs_sub_round θ
        rw [abs_of_neg hy0] at this; exact this
      have hpos : 0 ≤ Real.sin (Real.pi * (-y)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (le_of_lt Real.pi_pos) (by linarith))
          (by nlinarith [Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at hpos
      linarith
  rw [hsin_eq]
  have hy_abs : |y| ≤ 1 / 2 := abs_sub_round θ
  have hjordan := Real.mul_le_sin (mul_nonneg (le_of_lt Real.pi_pos) (abs_nonneg y))
    (by nlinarith [Real.pi_pos])
  have hsimp : 2 / Real.pi * (Real.pi * |y|) = 2 * distToInt θ := by
    unfold distToInt y r
    field_simp [Real.pi_ne_zero]
  linarith

/-- Geometric-series bound for exponential sums:
`‖∑_{r=0}^{M-1} e(r θ)‖ ≤ min M (1 / (2 * distToInt θ))` whenever `distToInt θ > 0`. -/
theorem norm_geom_e_sum_le (M : ℕ) {θ : ℝ} (hθ : 0 < distToInt θ) :
    ‖∑ r ∈ Finset.range M, e ((r : ℝ) * θ)‖ ≤ min (M : ℝ) (1 / (2 * distToInt θ)) := by
  apply le_min
  · calc ‖∑ r ∈ Finset.range M, e ((r : ℝ) * θ)‖
        ≤ ∑ r ∈ Finset.range M, ‖e ((r : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _r ∈ Finset.range M, (1 : ℝ) := Finset.sum_congr rfl fun r _ => norm_e _
      _ = (M : ℝ) := by simp
  · have hsin_pos : 0 < |Real.sin (Real.pi * θ)| :=
      lt_of_lt_of_le (by linarith) (two_mul_distToInt_le_abs_sin θ)
    have hne1 : e θ ≠ 1 := by
      intro h1
      have := norm_e_sub_one θ
      rw [h1, sub_self, norm_zero] at this
      linarith
    have hpow : ∀ r : ℕ, e ((r : ℝ) * θ) = (e θ) ^ r := fun r => by
      induction r with
      | zero => simp [e_zero]
      | succ n ih => rw [pow_succ, ← ih, ← e_add]; congr 1; push_cast; ring
    simp_rw [hpow]
    rw [geom_sum_eq hne1, norm_div, norm_e_sub_one, ← hpow M]
    have hnum : ‖e ((M : ℝ) * θ) - 1‖ ≤ 2 := by
      calc ‖e ((M : ℝ) * θ) - 1‖ ≤ ‖e ((M : ℝ) * θ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_e, norm_one]; norm_num
    calc ‖e ((M : ℝ) * θ) - 1‖ / (2 * |Real.sin (Real.pi * θ)|)
        ≤ 2 / (2 * |Real.sin (Real.pi * θ)|) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / |Real.sin (Real.pi * θ)| := by field_simp
      _ ≤ 1 / (2 * distToInt θ) :=
          one_div_le_one_div_of_le (by positivity) (two_mul_distToInt_le_abs_sin θ)

/-! ## Section 2: Discrete Fourier Expansion and Harmonic Grid Sum -/

/-- Discrete Fourier coefficient of `r ↦ e(h r α)` on `{0, ..., u_t - 1}`. -/
noncomputable def dftCoeff (t h j : ℕ) : ℂ :=
  (1 / (u t : ℂ)) * ∑ r ∈ Finset.range (u t),
    e ((r : ℝ) * ((h : ℝ) * alpha - (j : ℝ) / (u t : ℝ)))

/-- Exact discrete Fourier expansion of `W_t(h)` in terms of `S_t(j)`. -/
theorem W_eq_sum_dft (t h : ℕ) :
    W t (h : ℤ) = ∑ j ∈ Finset.range (u t), dftCoeff t h j * S t (j : ℤ) := by
  unfold dftCoeff S W
  simp only [Int.cast_natCast]
  have hswap : ∑ j ∈ Finset.range (u t),
        ((1 / (u t : ℂ)) * ∑ s ∈ Finset.range (u t),
          e ((s : ℝ) * ((h : ℝ) * alpha - (j : ℝ) / (u t : ℝ)))) *
        ∑ r ∈ R t, e ((j : ℝ) * (r : ℝ) / (u t : ℝ)) =
      ∑ r ∈ R t, (1 / (u t : ℂ)) * ∑ s ∈ Finset.range (u t),
        e ((s : ℝ) * (h : ℝ) * alpha) *
        ∑ j ∈ Finset.range (u t), e ((j : ℝ) * (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) / (u t : ℝ)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsplit : e ((s : ℝ) * ((h : ℝ) * alpha - (j : ℝ) / (u t : ℝ))) *
          e ((j : ℝ) * (r : ℝ) / (u t : ℝ)) =
        e ((s : ℝ) * (h : ℝ) * alpha) *
          e ((j : ℝ) * (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) / (u t : ℝ)) := by
      rw [← e_add, ← e_add]; congr 1; push_cast; ring
    calc (1 / (u t : ℂ)) * e ((s : ℝ) * ((h : ℝ) * alpha - (j : ℝ) / (u t : ℝ))) *
          e ((j : ℝ) * (r : ℝ) / (u t : ℝ))
        = (1 / (u t : ℂ)) * (e ((s : ℝ) * ((h : ℝ) * alpha - (j : ℝ) / (u t : ℝ))) *
          e ((j : ℝ) * (r : ℝ) / (u t : ℝ))) := by ring
      _ = (1 / (u t : ℂ)) * (e ((s : ℝ) * (h : ℝ) * alpha) *
          e ((j : ℝ) * (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) / (u t : ℝ))) := by rw [hsplit]
  rw [hswap]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrlt := (mem_R_iff.mp hr).1
  have hu_ne : (u t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (u_pos t))
  have hinner : ∑ s ∈ Finset.range (u t),
        e ((s : ℝ) * (h : ℝ) * alpha) *
          ∑ j ∈ Finset.range (u t), e ((j : ℝ) * (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) / (u t : ℝ)) =
      e ((r : ℝ) * (h : ℝ) * alpha) * (u t : ℂ) := by
    rw [Finset.sum_eq_single r]
    · simp [e_zero]
    · intro s hs hsr
      rw [Finset.mem_range] at hs
      rw [sum_e_div_eq (u_pos t)]
      have hndvd : ¬ ((u t : ℤ) ∣ (r : ℤ) - (s : ℤ)) := by
        rintro ⟨c, hc⟩
        by_cases hc0 : c = 0
        · rw [hc0, mul_zero] at hc; omega
        · have habs : (u t : ℤ) ≤ |(r : ℤ) - (s : ℤ)| := by
            rw [hc, abs_mul, abs_of_pos (by exact_mod_cast u_pos t)]
            have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
            nlinarith
          have hlt : |(r : ℤ) - (s : ℤ)| < (u t : ℤ) := by rw [abs_lt]; omega
          omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hndvd), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hrlt) hnot
  rw [hinner]
  have harg : (h : ℝ) * (r : ℝ) * alpha = (r : ℝ) * (h : ℝ) * alpha := by ring
  rw [harg]
  field_simp

/-- Pointwise bound on `‖dftCoeff t h j‖`. -/
theorem norm_dftCoeff_le {t h : ℕ} (hh : 1 ≤ h) (j : ℕ) :
    ‖dftCoeff t h j‖ ≤
      min 1 (1 / (2 * (u t : ℝ) * distToInt ((h : ℝ) * alpha - (j : ℝ) / (u t : ℝ)))) := by
  unfold dftCoeff
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hu_pos : (0 : ℝ) < (u t : ℝ) := Nat.cast_pos.mpr (u_pos t)
  have hdist_pos : 0 < distToInt ((h : ℝ) * alpha - (j : ℝ) / (u t : ℝ)) :=
    distToInt_pos_of_not_int (alpha_mul_sub_rat_not_int hh (u_pos t) j)
  have hgeom := norm_geom_e_sum_le (u t) hdist_pos
  have h1 : 1 / (u t : ℝ) * ‖∑ r ∈ Finset.range (u t),
      e ((r : ℝ) * ((h : ℝ) * alpha - (j : ℝ) / (u t : ℝ)))‖ ≤
      1 / (u t : ℝ) * min (u t : ℝ) (1 / (2 * distToInt ((h : ℝ) * alpha - (j : ℝ) / (u t : ℝ)))) :=
    mul_le_mul_of_nonneg_left hgeom (by positivity)
  rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / (u t : ℝ))] at h1
  convert h1 using 2
  · field_simp [ne_of_gt hu_pos]
  · field_simp [ne_of_gt hu_pos]

/-- Elementary half-integer harmonic bound:
`∑_{m=1}^M 1 / (m - 1/2) ≤ 2 + log (2 M - 1)` for all `M ≥ 1`. -/
private theorem sum_inv_sub_half_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) - 1 / 2) ≤ 2 + Real.log (2 * (M : ℝ) - 1) := by
  induction M, hM using Nat.le_induction with
  | base => simp; norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    -- 1 / (k + 1/2) ≤ log((2k + 1) / (2k - 1)) = log(2(k+1) - 1) - log(2k - 1)
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have h2k3_pos : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) - 1 / 2) ≤
        Real.log (2 * ((k + 1 : ℕ) : ℝ) - 1) - Real.log (2 * (k : ℝ) - 1) := by
      -- Since 1 - x ≤ -log x for x = (2k - 1) / (2k + 1) > 0:
      -- 1 - (2k - 1)/(2k + 1) = 2/(2k + 1) = 1/(k + 1/2) ≤ log((2k + 1)/(2k - 1))!
      have h1 := Real.add_one_le_exp (-(1 / (((k + 1 : ℕ) : ℝ) - 1 / 2)))
      have hsub : -(1 / (((k + 1 : ℕ) : ℝ) - 1 / 2)) + 1 =
          (2 * (k : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ) - 1) := by
        have hne : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
        have ha : ((k + 1 : ℕ) : ℝ) - 1 / 2 = (2 * (k : ℝ) + 1) / 2 := by push_cast; ring
        have hb : 2 * ((k + 1 : ℕ) : ℝ) - 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
        rw [ha, hb]
        field_simp
        ring
      rw [hsub] at h1
      have hlog := Real.log_le_log (div_pos h2k1_pos h2k3_pos) h1
      rw [Real.log_exp, Real.log_div (ne_of_gt h2k1_pos) (ne_of_gt h2k3_pos)] at hlog
      linarith
    linarith

/-- Uniform grid sum bound at conductor `k` (`1 ≤ k ≤ t`):
`∑_{j' = 0}^{u_k - 1} ‖dftCoeff t h (3^(t - k) * j')‖ ≤ min 1 (1/(2 * 3^(t-k) * ‖u_k h α‖)) + 3^(k - t) * (2 + log u_k)`. -/
private theorem sum_dftCoeff_grid_le {k t h : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) (hh : 1 ≤ h) :
    ∑ j' ∈ Finset.range (u k), ‖dftCoeff t h (3 ^ (t - k) * j')‖ ≤
      min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
      ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)) := by
  set M : ℕ := 3 ^ (k - 1)
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  have huk_eq : u k = 2 * M := rfl
  have huk_pos : (0 : ℝ) < (u k : ℝ) := Nat.cast_pos.mpr (u_pos k)
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (t - k) := by positivity
  -- Simplify each dftCoeff t h (3^(t-k) * j') bound in terms of x = u_k * h * alpha
  set x : ℝ := (u k : ℝ) * (h : ℝ) * alpha
  set r0 : ℤ := round x
  set δ : ℝ := x - (r0 : ℝ)
  have hδ_le : |δ| ≤ 1 / 2 := abs_sub_round x
  have hdist_x : distToInt x = |δ| := rfl
  have hdist_x_pos : 0 < distToInt x := by
    apply distToInt_pos_of_not_int
    intro m hm
    have h1 := alpha_mul_sub_rat_not_int (h := u k * h) (q := 1) (Nat.mul_pos (u_pos k) (by omega))
      le_rfl 0 m
    apply h1
    push_cast
    linarith
  set j0 : ℕ := (r0 % (u k : ℤ)).toNat
  have hj0_lt : j0 < u k := by
    have hmod_nonneg : 0 ≤ r0 % (u k : ℤ) := Int.emod_nonneg r0 (by exact_mod_cast ne_of_gt (u_pos k))
    have hmod_lt : r0 % (u k : ℤ) < (u k : ℤ) := Int.emod_lt_of_pos r0 (by exact_mod_cast u_pos k)
    omega
  have hj0_mem : j0 ∈ Finset.range (u k) := Finset.mem_range.mpr hj0_lt
  have hr0_mod : ∃ q : ℤ, (j0 : ℤ) = r0 + q * (u k : ℤ) := by
    have hmod_nonneg : 0 ≤ r0 % (u k : ℤ) := Int.emod_nonneg r0 (by exact_mod_cast ne_of_gt (u_pos k))
    have hj0_eq : (j0 : ℤ) = r0 % (u k : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    refine ⟨-(r0 / (u k : ℤ)), ?_⟩
    have hdiv := Int.emod_add_mul_ediv r0 (u k : ℤ)
    linarith
  -- Key distance identity: u_k * distToInt (h*alpha - j'/u_k) = distToInt ((x - j') / u_k) * u_k
  have hcoeff_rew : ∀ j' : ℕ,
      ‖dftCoeff t h (3 ^ (t - k) * j')‖ ≤
        min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * ((u k : ℝ) * distToInt ((x - (j' : ℝ)) / (u k : ℝ))))) := by
    intro j'
    have h1 := norm_dftCoeff_le (t := t) hh (3 ^ (t - k) * j')
    have hut : (u t : ℝ) = (3 : ℝ) ^ (t - k) * (u k : ℝ) := by
      exact_mod_cast u_mul_three_pow hk hkt
    have harg : (h : ℝ) * alpha - ((3 ^ (t - k) * j' : ℕ) : ℝ) / (u t : ℝ) =
        (x - (j' : ℝ)) / (u k : ℝ) := by
      rw [hut]; unfold x; push_cast; field_simp [ne_of_gt h3pow_pos, ne_of_gt huk_pos]
    rw [harg, hut] at h1
    convert h1 using 3; ring
  -- Split the sum into j0 and (range (u k)).erase j0
  rw [← Finset.add_sum_erase _ _ hj0_mem]
  apply add_le_add
  · -- Term j' = j0
    have h1 := hcoeff_rew j0
    obtain ⟨q, hq⟩ := hr0_mod
    have hdist_j0 : (u k : ℝ) * distToInt ((x - (j0 : ℝ)) / (u k : ℝ)) = distToInt x := by
      have harg : (x - (j0 : ℝ)) / (u k : ℝ) = δ / (u k : ℝ) + ((-q : ℤ) : ℝ) := by
        have hqr : (j0 : ℝ) = (r0 : ℝ) + (q : ℝ) * (u k : ℝ) := by exact_mod_cast hq
        rw [hqr]; unfold δ; push_cast; field_simp [ne_of_gt huk_pos]; ring
      rw [harg, distToInt_add_int]
      have hsmall : |δ / (u k : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos huk_pos]
        have huk_ge2 : (2 : ℝ) ≤ (u k : ℝ) := by
          unfold u; have : 1 ≤ 3 ^ (k - 1) := hM_pos; exact_mod_cast (show 2 ≤ 2 * 3 ^ (k - 1) by omega)
        calc |δ| / (u k : ℝ) ≤ (1 / 2) / 2 := by
              exact div_le_div₀ (by norm_num) hδ_le (by norm_num) huk_ge2
          _ ≤ 1 / 2 := by norm_num
      have hdist_small : distToInt (δ / (u k : ℝ)) = |δ| / (u k : ℝ) := by
        apply le_antisymm
        · simpa [abs_div, abs_of_pos huk_pos] using distToInt_le_abs_sub_int (δ / (u k : ℝ)) 0
        · -- If round(δ/u_k) = 0, exact equality; if ≠ 0, |δ/u_k - round| ≥ 1 - |δ/u_k| ≥ 1/2 ≥ |δ/u_k|
          unfold distToInt
          by_cases hr : round (δ / (u k : ℝ)) = 0
          · simp [hr, abs_div, abs_of_pos huk_pos]
          · have h1 : (1 : ℝ) ≤ |(round (δ / (u k : ℝ)) : ℝ)| := by
              have : (1 : ℤ) ≤ |round (δ / (u k : ℝ))| := Int.one_le_abs hr
              exact_mod_cast this
            have htri : |(round (δ / (u k : ℝ)) : ℝ)| ≤ |δ / (u k : ℝ)| + |δ / (u k : ℝ) - (round (δ / (u k : ℝ)) : ℝ)| := by
              have heq : (round (δ / (u k : ℝ)) : ℝ) = (δ / (u k : ℝ)) - (δ / (u k : ℝ) - (round (δ / (u k : ℝ)) : ℝ)) := by ring
              calc |(round (δ / (u k : ℝ)) : ℝ)|
                  = |(δ / (u k : ℝ)) - (δ / (u k : ℝ) - (round (δ / (u k : ℝ)) : ℝ))| := congrArg abs heq
                _ ≤ |δ / (u k : ℝ)| + |δ / (u k : ℝ) - (round (δ / (u k : ℝ)) : ℝ)| := abs_sub _ _
            rw [abs_div, abs_of_pos huk_pos] at hsmall htri
            linarith
      rw [hdist_small, mul_div_cancel₀ _ (ne_of_gt huk_pos), hdist_x]
    rwa [hdist_j0] at h1
  · -- Remaining u_k - 1 terms: reindex by s ∈ Icc (-(M : ℤ) + 1) M \ {0}
    let idxSet : Finset ℤ := (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)).erase 0
    have hbij : ∑ j' ∈ (Finset.range (u k)).erase j0, ‖dftCoeff t h (3 ^ (t - k) * j')‖ =
        ∑ s ∈ idxSet, ‖dftCoeff t h (3 ^ (t - k) * ((((j0 : ℤ) + s) % (u k : ℤ)).toNat))‖ := by
      symm
      refine Finset.sum_bij (fun s _ => (((j0 : ℤ) + s) % (u k : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [idxSet, Finset.mem_erase, Finset.mem_Icc] at hs
        have hmod_nn : 0 ≤ ((j0 : ℤ) + s) % (u k : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast ne_of_gt (u_pos k))
        have hmod_lt : ((j0 : ℤ) + s) % (u k : ℤ) < (u k : ℤ) :=
          Int.emod_lt_of_pos _ (by exact_mod_cast u_pos k)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (by omega)⟩
        intro heq
        have hmod_eq : ((j0 : ℤ) + s) % (u k : ℤ) = (j0 : ℤ) := by
          have := Int.toNat_of_nonneg hmod_nn; omega
        have hdvd : (u k : ℤ) ∣ s := by
          have h1 : (j0 : ℤ) + s ≡ (j0 : ℤ) [ZMOD (u k : ℤ)] := by
            rw [Int.ModEq, hmod_eq, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj0_lt)]
          have h2 : (u k : ℤ) ∣ ((j0 : ℤ) + s) - (j0 : ℤ) := Int.modEq_iff_dvd.mp h1.symm
          simpa using h2
        obtain ⟨c, hc⟩ := hdvd
        have : (u k : ℤ) = 2 * (M : ℤ) := by exact_mod_cast huk_eq
        by_cases hc0 : c = 0
        · rw [hc0, mul_zero] at hc; exact hs.1 hc
        · have habs : 2 * (M : ℤ) ≤ |s| := by
            rw [hc, this, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (M : ℤ))]
            have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
            nlinarith
          have hlt : |s| ≤ (M : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
          omega
      · intro s1 hs1 s2 hs2 heq
        simp only [idxSet, Finset.mem_erase, Finset.mem_Icc] at hs1 hs2
        have hnn1 : 0 ≤ ((j0 : ℤ) + s1) % (u k : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast ne_of_gt (u_pos k))
        have hnn2 : 0 ≤ ((j0 : ℤ) + s2) % (u k : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast ne_of_gt (u_pos k))
        have hmod_eq : ((j0 : ℤ) + s1) % (u k : ℤ) = ((j0 : ℤ) + s2) % (u k : ℤ) := by
          have e1 := Int.toNat_of_nonneg hnn1
          have e2 := Int.toNat_of_nonneg hnn2
          omega
        have hdvd : (u k : ℤ) ∣ s1 - s2 := by
          have h1 : (j0 : ℤ) + s1 ≡ (j0 : ℤ) + s2 [ZMOD (u k : ℤ)] := hmod_eq
          have h2 : (u k : ℤ) ∣ ((j0 : ℤ) + s1) - ((j0 : ℤ) + s2) := Int.modEq_iff_dvd.mp h1.symm
          have hsub : ((j0 : ℤ) + s1) - ((j0 : ℤ) + s2) = s1 - s2 := by ring
          rwa [hsub] at h2
        obtain ⟨c, hc⟩ := hdvd
        have : (u k : ℤ) = 2 * (M : ℤ) := by exact_mod_cast huk_eq
        by_cases hc0 : c = 0
        · rw [hc0, mul_zero] at hc; omega
        · have habs : 2 * (M : ℤ) ≤ |s1 - s2| := by
            rw [hc, this, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * (M : ℤ))]
            have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
            nlinarith
          have hlt : |s1 - s2| < 2 * (M : ℤ) := by rw [abs_lt]; omega
          omega
      · intro j' hj'
        rcases Finset.mem_erase.mp hj' with ⟨hne, hlt⟩
        rw [Finset.mem_range] at hlt
        let d0 : ℤ := ((j' : ℤ) - (j0 : ℤ)) % (u k : ℤ)
        have hd0_nn : 0 ≤ d0 := Int.emod_nonneg _ (by exact_mod_cast ne_of_gt (u_pos k))
        have hd0_lt : d0 < (u k : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast u_pos k)
        have hd0_ne0 : d0 ≠ 0 := by
          intro h0
          have hdvd : (u k : ℤ) ∣ (j' : ℤ) - (j0 : ℤ) := Int.dvd_of_emod_eq_zero h0
          obtain ⟨c, hc⟩ := hdvd
          by_cases hc0 : c = 0
          · rw [hc0, mul_zero] at hc; exact hne (by omega)
          · have habs : (u k : ℤ) ≤ |(j' : ℤ) - (j0 : ℤ)| := by
              rw [hc, abs_mul, abs_of_pos (by exact_mod_cast u_pos k)]
              have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
              nlinarith
            have hlt2 : |(j' : ℤ) - (j0 : ℤ)| < (u k : ℤ) := by rw [abs_lt]; omega
            omega
        let s : ℤ := if d0 ≤ (M : ℤ) then d0 else d0 - (u k : ℤ)
        have hs_mem : s ∈ idxSet := by
          simp only [idxSet, Finset.mem_erase, Finset.mem_Icc]
          have : (u k : ℤ) = 2 * (M : ℤ) := by exact_mod_cast huk_eq
          unfold s; split_ifs <;> refine ⟨by omega, by omega, by omega⟩
        refine ⟨s, hs_mem, ?_⟩
        have hs_mod : ((j0 : ℤ) + s) % (u k : ℤ) = (j' : ℤ) := by
          have h1 : (j0 : ℤ) + s ≡ (j0 : ℤ) + d0 [ZMOD (u k : ℤ)] := by
            unfold s; split_ifs
            · rfl
            · rw [Int.modEq_iff_dvd]; refine ⟨1, by ring⟩
          have h2 : (j0 : ℤ) + d0 ≡ (j' : ℤ) [ZMOD (u k : ℤ)] := by
            have h3 : d0 ≡ (j' : ℤ) - (j0 : ℤ) [ZMOD (u k : ℤ)] := Int.mod_modEq _ _
            have h4 := (Int.ModEq.refl (j0 : ℤ)).add h3
            simpa using h4
          have h3 : ((j0 : ℤ) + s) % (u k : ℤ) = (j' : ℤ) % (u k : ℤ) := h1.trans h2
          have hrhs : (j' : ℤ) % (u k : ℤ) = (j' : ℤ) :=
            Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)
          exact h3.trans hrhs
        rw [hs_mod]; omega
      · intro _ _; rfl
    rw [hbij]
    -- For each s ∈ idxSet, bound u_k * distToInt((x - j') / u_k) from below!
    obtain ⟨q0, hq0⟩ := hr0_mod
    have hdist_s : ∀ s ∈ idxSet,
        (u k : ℝ) * distToInt ((x - ((((j0 : ℤ) + s) % (u k : ℤ)).toNat : ℝ)) / (u k : ℝ)) =
        (u k : ℝ) * distToInt ((δ - (s : ℝ)) / (u k : ℝ)) := by
      intro s _
      congr 1
      have hnn : 0 ≤ ((j0 : ℤ) + s) % (u k : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast ne_of_gt (u_pos k))
      have hcast : ((((j0 : ℤ) + s) % (u k : ℤ)).toNat : ℤ) = ((j0 : ℤ) + s) % (u k : ℤ) :=
        Int.toNat_of_nonneg hnn
      have hdiv := Int.emod_add_mul_ediv ((j0 : ℤ) + s) (u k : ℤ)
      set q1 : ℤ := ((j0 : ℤ) + s) / (u k : ℤ)
      have hj'_eq : ((((j0 : ℤ) + s) % (u k : ℤ)).toNat : ℝ) =
          (r0 : ℝ) + (s : ℝ) + ((q0 - q1 : ℤ) : ℝ) * (u k : ℝ) := by
        have hz : ((((j0 : ℤ) + s) % (u k : ℤ)).toNat : ℤ) =
            r0 + s + (q0 - q1) * (u k : ℤ) := by linarith
        exact_mod_cast hz
      have harg : (x - ((((j0 : ℤ) + s) % (u k : ℤ)).toNat : ℝ)) / (u k : ℝ) =
          (δ - (s : ℝ)) / (u k : ℝ) + ((q1 - q0 : ℤ) : ℝ) := by
        rw [hj'_eq]; unfold δ; push_cast; field_simp [ne_of_gt huk_pos]; ring
      rw [harg, distToInt_add_int]
    -- For each s ∈ idxSet: lower bound on u_k * distToInt((δ - s) / u_k)
    have hdist_lower : ∀ s : ℤ, s ∈ idxSet →
        (if s = (M : ℤ) then (M : ℝ) - 1 / 2
         else if 0 < s then (s : ℝ) - δ
         else (-s : ℝ) + δ) ≤
        (u k : ℝ) * distToInt ((δ - (s : ℝ)) / (u k : ℝ)) := by
      intro s hs
      simp only [idxSet, Finset.mem_erase, Finset.mem_Icc] at hs
      have huk2M : (u k : ℝ) = 2 * (M : ℝ) := by exact_mod_cast huk_eq
      -- Helper: if |y| ≤ u_k / 2 then u_k * distToInt(y / u_k) = |y|
      have hsmall_eq : ∀ y : ℝ, |y| ≤ (M : ℝ) → (u k : ℝ) * distToInt (y / (u k : ℝ)) = |y| := by
        intro y hy
        have hy_half : |y / (u k : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos huk_pos, huk2M]
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hdist_eq : distToInt (y / (u k : ℝ)) = |y| / (u k : ℝ) := by
          apply le_antisymm
          · simpa [abs_div, abs_of_pos huk_pos] using distToInt_le_abs_sub_int (y / (u k : ℝ)) 0
          · unfold distToInt
            by_cases hr : round (y / (u k : ℝ)) = 0
            · simp [hr, abs_div, abs_of_pos huk_pos]
            · have h1 : (1 : ℝ) ≤ |(round (y / (u k : ℝ)) : ℝ)| := by
                have : (1 : ℤ) ≤ |round (y / (u k : ℝ))| := Int.one_le_abs hr
                exact_mod_cast this
              have htri : |(round (y / (u k : ℝ)) : ℝ)| ≤
                  |y / (u k : ℝ)| + |y / (u k : ℝ) - (round (y / (u k : ℝ)) : ℝ)| := by
                have heq : (round (y / (u k : ℝ)) : ℝ) =
                    (y / (u k : ℝ)) - (y / (u k : ℝ) - (round (y / (u k : ℝ)) : ℝ)) := by ring
                calc |(round (y / (u k : ℝ)) : ℝ)|
                    = |(y / (u k : ℝ)) - (y / (u k : ℝ) - (round (y / (u k : ℝ)) : ℝ))| := congrArg abs heq
                  _ ≤ |y / (u k : ℝ)| + |y / (u k : ℝ) - (round (y / (u k : ℝ)) : ℝ)| := abs_sub _ _
              rw [abs_div, abs_of_pos huk_pos] at hy_half htri
              linarith
        rw [hdist_eq, mul_div_cancel₀ _ (ne_of_gt huk_pos)]
      split_ifs with hsM hspos
      · subst hsM
        simp only [Int.cast_natCast]
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        rcases le_or_gt 0 δ with hδ0 | hδ0
        · have habs : |δ - (M : ℝ)| ≤ (M : ℝ) := by
            rw [abs_le]; have := abs_le.mp hδ_le; constructor <;> linarith
          rw [hsmall_eq (δ - (M : ℝ)) habs]
          have := abs_le.mp hδ_le
          rw [abs_of_nonpos (by linarith)]; linarith
        · -- δ < 0: shift by +1 (i.e. + u_k = + 2M) so (δ - M + 2M) = M + δ ∈ [M - 1/2, M)
          have hshift : (δ - (M : ℝ)) / (u k : ℝ) + (1 : ℤ) = (δ + (M : ℝ)) / (u k : ℝ) := by
            rw [huk2M]; push_cast; field_simp [ne_of_gt (show (0 : ℝ) < (M : ℝ) by exact_mod_cast hM_pos)]; ring
          rw [← distToInt_add_int _ (1 : ℤ), hshift]
          have habs : |δ + (M : ℝ)| ≤ (M : ℝ) := by
            rw [abs_le]; have := abs_le.mp hδ_le; constructor <;> linarith
          rw [hsmall_eq (δ + (M : ℝ)) habs]
          have := abs_le.mp hδ_le
          rw [abs_of_nonneg (by linarith)]
          linarith
      · -- 1 ≤ s ≤ M - 1
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ s by omega)
        have hs_le : (s : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast (show s ≤ (M : ℤ) - 1 by omega)
        have hδb := abs_le.mp hδ_le
        have habs : |δ - (s : ℝ)| ≤ (M : ℝ) := by rw [abs_le]; constructor <;> linarith
        rw [hsmall_eq _ habs, abs_of_nonpos (by linarith)]
        linarith
      · -- -(M - 1) ≤ s ≤ -1
        have hs_neg : (1 : ℝ) ≤ -(s : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -s by omega)
        have hs_ge : -(s : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast (show -s ≤ (M : ℤ) - 1 by omega)
        have hδb := abs_le.mp hδ_le
        have habs : |δ - (s : ℝ)| ≤ (M : ℝ) := by rw [abs_le]; constructor <;> linarith
        rw [hsmall_eq _ habs, abs_of_nonneg (by linarith)]
        linarith
    -- Split idxSet = {M} ∪ image Nat.cast (Icc 1 (M - 1)) ∪ image (-Nat.cast) (Icc 1 (M - 1))
    let posSet : Finset ℤ := (Finset.Icc 1 (M - 1)).image (fun m : ℕ => (m : ℤ))
    let negSet : Finset ℤ := (Finset.Icc 1 (M - 1)).image (fun m : ℕ => -(m : ℤ))
    have hsplit : idxSet = {(M : ℤ)} ∪ (posSet ∪ negSet) := by
      ext s
      simp only [idxSet, posSet, negSet, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
                 Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨hne, h1, h2⟩
        by_cases hsM : s = (M : ℤ)
        · left; exact hsM
        · right
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · right; refine ⟨(-s).toNat, ⟨by omega, by omega⟩, ?_⟩
            have := Int.toNat_of_nonneg (show 0 ≤ -s by omega); omega
          · left; refine ⟨s.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
      · rintro (rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩)
        · exact ⟨by omega, by omega, le_rfl⟩
        · exact ⟨by omega, by omega, by omega⟩
        · exact ⟨by omega, by omega, by omega⟩
    have hdisj1 : Disjoint ({(M : ℤ)} : Finset ℤ) (posSet ∪ negSet) := by
      rw [Finset.disjoint_singleton_left]
      simp only [posSet, negSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      rintro (⟨m, ⟨_, hm2⟩, heq⟩ | ⟨m, ⟨hm1, _⟩, heq⟩) <;> omega
    have hdisj2 : Disjoint posSet negSet := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [posSet, negSet, Finset.mem_image, Finset.mem_Icc] at hz1 hz2
      rcases hz1 with ⟨m1, ⟨h1, _⟩, rfl⟩
      rcases hz2 with ⟨m2, ⟨h2, _⟩, heq⟩
      omega
    -- Bound each term by 1 / (2 * 3^(t - k) * lower_s)
    have hterm_le : ∀ s ∈ idxSet,
        ‖dftCoeff t h (3 ^ (t - k) * ((((j0 : ℤ) + s) % (u k : ℤ)).toNat))‖ ≤
        1 / (2 * (3 : ℝ) ^ (t - k)) *
          (1 / (if s = (M : ℤ) then (M : ℝ) - 1 / 2
                else if 0 < s then (s : ℝ) - δ
                else (-s : ℝ) + δ)) := by
      intro s hs
      have h1 := le_trans (hcoeff_rew ((((j0 : ℤ) + s) % (u k : ℤ)).toNat)) (min_le_right _ _)
      rw [hdist_s s hs] at h1
      have hlow := hdist_lower s hs
      have hlow_pos : 0 < (if s = (M : ℤ) then (M : ℝ) - 1 / 2
          else if 0 < s then (s : ℝ) - δ
          else (-s : ℝ) + δ) := by
        simp only [idxSet, Finset.mem_erase, Finset.mem_Icc] at hs
        have hδb := abs_le.mp hδ_le
        split_ifs with h1' h2'
        · have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
          linarith
        · have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ s by omega)
          linarith
        · have : (1 : ℝ) ≤ -(s : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -s by omega)
          linarith
      calc ‖dftCoeff t h (3 ^ (t - k) * ((((j0 : ℤ) + s) % (u k : ℤ)).toNat))‖
          ≤ 1 / (2 * (3 : ℝ) ^ (t - k) * ((u k : ℝ) * distToInt ((δ - (s : ℝ)) / (u k : ℝ)))) := h1
        _ ≤ 1 / (2 * (3 : ℝ) ^ (t - k) *
              (if s = (M : ℤ) then (M : ℝ) - 1 / 2
               else if 0 < s then (s : ℝ) - δ
               else (-s : ℝ) + δ)) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlow (by positivity))
        _ = 1 / (2 * (3 : ℝ) ^ (t - k)) *
              (1 / (if s = (M : ℤ) then (M : ℝ) - 1 / 2
                    else if 0 < s then (s : ℝ) - δ
                    else (-s : ℝ) + δ)) := by ring
    -- Pair +m and -m: 1/(m - δ) + 1/(m + δ) ≤ 1/(m - 1/2) + 1/m!
    have hpair_le : ∀ m ∈ Finset.Icc 1 (M - 1),
        1 / ((m : ℝ) - δ) + 1 / ((m : ℝ) + δ) ≤ 1 / ((m : ℝ) - 1 / 2) + 1 / (m : ℝ) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hδb := abs_le.mp hδ_le
      rcases le_or_gt 0 δ with hδ0 | hδ0
      · exact add_le_add (one_div_le_one_div_of_le (by linarith) (by linarith))
          (one_div_le_one_div_of_le (by linarith) (by linarith))
      · rw [add_comm (1 / ((m : ℝ) - δ))]
        exact add_le_add (one_div_le_one_div_of_le (by linarith) (by linarith))
          (one_div_le_one_div_of_le (by linarith) (by linarith))
    have hsum_idx : ∑ s ∈ idxSet,
          (1 / (if s = (M : ℤ) then (M : ℝ) - 1 / 2
                else if 0 < s then (s : ℝ) - δ
                else (-s : ℝ) + δ)) ≤
        (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) - 1 / 2)) +
        (∑ m ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / (m : ℝ)) := by
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
      simp only [↓reduceIte]
      have hpos_simp : ∑ s ∈ posSet,
            (1 / (if s = (M : ℤ) then (M : ℝ) - 1 / 2
                  else if 0 < s then (s : ℝ) - δ
                  else (-s : ℝ) + δ)) =
          ∑ m ∈ Finset.Icc 1 (M - 1), 1 / ((m : ℝ) - δ) := by
        unfold posSet
        rw [Finset.sum_image (g := fun m : ℕ => (m : ℤ)) (fun _ _ _ _ hm => by dsimp only at hm; omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have h1 : (m : ℤ) ≠ (M : ℤ) := by omega
        have h2 : (0 : ℤ) < (m : ℤ) := by omega
        rw [ite_eq_right_iff.mpr (fun heq => absurd heq h1),
            ite_eq_left_iff.mpr (fun hnot => absurd h2 hnot)]
        simp only [Int.cast_natCast]
      have hneg_simp : ∑ s ∈ negSet,
            (1 / (if s = (M : ℤ) then (M : ℝ) - 1 / 2
                  else if 0 < s then (s : ℝ) - δ
                  else (-s : ℝ) + δ)) =
          ∑ m ∈ Finset.Icc 1 (M - 1), 1 / ((m : ℝ) + δ) := by
        unfold negSet
        rw [Finset.sum_image (g := fun m : ℕ => -(m : ℤ)) (fun _ _ _ _ hm => by dsimp only at hm; omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have h1 : -(m : ℤ) ≠ (M : ℤ) := by omega
        have h2 : ¬ ((0 : ℤ) < -(m : ℤ)) := by omega
        rw [ite_eq_right_iff.mpr (fun heq => absurd heq h1),
            ite_eq_right_iff.mpr (fun hpos' => absurd hpos' h2)]
        simp only [Int.cast_neg, Int.cast_natCast, neg_neg]
      rw [hpos_simp, hneg_simp]
      have hM_split : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hM_split, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hle_sum : ∑ m ∈ Finset.Icc 1 (M - 1), (1 / ((m : ℝ) - δ) + 1 / ((m : ℝ) + δ)) ≤
          ∑ m ∈ Finset.Icc 1 (M - 1), (1 / ((m : ℝ) - 1 / 2) + 1 / (m : ℝ)) :=
        Finset.sum_le_sum hpair_le
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hle_sum
      linarith
    -- Bound the two harmonic sums by 3 + 2 * log u_k
    have hharm1 : ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / ((m : ℝ) - 1 / 2) ≤ 2 + Real.log (u k : ℝ) := by
      have h1 := sum_inv_sub_half_le hM_pos
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      have hlog : Real.log (2 * (M : ℝ) - 1) ≤ Real.log (u k : ℝ) := by
        apply Real.log_le_log (by linarith)
        have : (u k : ℝ) = 2 * (M : ℝ) := by exact_mod_cast huk_eq
        linarith
      linarith
    have hharm2 : ∑ m ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (u k : ℝ) := by
      by_cases hM1 : M = 1
      · rw [hM1]
        simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
        have huk_ge1 : (1 : ℝ) ≤ (u k : ℝ) := by exact_mod_cast u_pos k
        linarith [Real.log_nonneg huk_ge1]
      · have h1 := sum_inv_Icc_le_one_add_log (H := M - 1) (by omega)
        have hlog : Real.log ((M - 1 : ℕ) : ℝ) ≤ Real.log (u k : ℝ) := by
          apply Real.log_le_log (Nat.cast_pos.mpr (by omega))
          have : M - 1 ≤ u k := by rw [huk_eq]; omega
          exact_mod_cast this
        linarith
    have h3zpow : 1 / (3 : ℝ) ^ (t - k) = (3 : ℝ) ^ ((k : ℤ) - (t : ℤ)) := by
      rw [show (k : ℤ) - (t : ℤ) = -((t - k : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast, one_div]
    calc ∑ s ∈ idxSet, ‖dftCoeff t h (3 ^ (t - k) * ((((j0 : ℤ) + s) % (u k : ℤ)).toNat))‖
        ≤ ∑ s ∈ idxSet,
            1 / (2 * (3 : ℝ) ^ (t - k)) *
              (1 / (if s = (M : ℤ) then (M : ℝ) - 1 / 2
                    else if 0 < s then (s : ℝ) - δ
                    else (-s : ℝ) + δ)) := Finset.sum_le_sum hterm_le
      _ = 1 / (2 * (3 : ℝ) ^ (t - k)) *
            ∑ s ∈ idxSet,
              (1 / (if s = (M : ℤ) then (M : ℝ) - 1 / 2
                    else if 0 < s then (s : ℝ) - δ
                    else (-s : ℝ) + δ)) := by rw [← Finset.mul_sum]
      _ ≤ 1 / (2 * (3 : ℝ) ^ (t - k)) * ((2 + Real.log (u k : ℝ)) + (1 + Real.log (u k : ℝ))) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 / (3 : ℝ) ^ (t - k)) * (3 / 2 + Real.log (u k : ℝ)) := by ring
      _ ≤ ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)) := by
          rw [h3zpow]
          have hpos : (0 : ℝ) < (3 : ℝ) ^ ((k : ℤ) - (t : ℤ)) := by positivity
          nlinarith

/-! ## Section 3: Proposition 5 (`prop:fourier-tail`) -/

/-- Helper: every positive integer `j < u t` factors uniquely as `3^(t - k) * j'` with
`1 ≤ k ≤ t` and `j' ∈ primFreqs k`. -/
private theorem factor_three_pow_prim {j : ℕ} (hj : 1 ≤ j) :
    ∃ v j' : ℕ, j = 3 ^ v * j' ∧ ¬ (3 ∣ j') := by
  induction j using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : 3 ∣ n
    · obtain ⟨q, rfl⟩ := h3
      have hq1 : 1 ≤ q := by omega
      have hqlt : q < 3 * q := by omega
      obtain ⟨v, j', hqeq, hnd⟩ := ih q hqlt hq1
      refine ⟨v + 1, j', ?_, hnd⟩
      rw [pow_succ', mul_assoc, ← hqeq]
    · exact ⟨0, n, by simp, h3⟩

/-- Proposition 5 (`prop:fourier-tail`, 100% unconditional pure-kernel Lean 4!):
For all integers `t ≥ 1` and `h ≥ 1`,
`|W_t(h)| / |R_t| ≤ min(1, 1 / (2 u_t ‖h α‖)) + ∑_{k=1}^t ψ(k) [min(1, 1/(2 * 3^(t-k) ‖u_k h α‖)) + 3^(k-t)(2 + log u_k)]`. -/
theorem prop_fourier_tail {t h : ℕ} (ht : 1 ≤ t) (hh : 1 ≤ h) :
    ‖W t (h : ℤ)‖ / ((R t).card : ℝ) ≤
      min 1 (1 / (2 * (u t : ℝ) * distToInt ((h : ℝ) * alpha))) +
      ∑ k ∈ Finset.Icc 1 t,
        psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
          ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ))) := by
  have hRpos : (0 : ℝ) < ((R t).card : ℝ) := Nat.cast_pos.mpr (card_R_pos ht)
  rw [div_le_iff₀ hRpos]
  rw [W_eq_sum_dft]
  -- Split range (u t) into {0} and Ico 1 (u t)
  have hrange : Finset.range (u t) = insert 0 (Finset.Ico 1 (u t)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := u_pos t; omega
  rw [hrange, Finset.sum_insert (by simp)]
  -- Triangle inequality: ‖c_0 * S_t(0) + ∑_{j ≥ 1} c_j * S_t(j)‖ ≤ ...
  have htri : ‖dftCoeff t h 0 * S t 0 +
        ∑ j ∈ Finset.Ico 1 (u t), dftCoeff t h j * S t (j : ℤ)‖ ≤
      ‖dftCoeff t h 0‖ * ((R t).card : ℝ) +
        ∑ j ∈ Finset.Ico 1 (u t), ‖dftCoeff t h j‖ * ‖S t (j : ℤ)‖ := by
    calc ‖dftCoeff t h 0 * S t 0 + ∑ j ∈ Finset.Ico 1 (u t), dftCoeff t h j * S t (j : ℤ)‖
        ≤ ‖dftCoeff t h 0 * S t 0‖ + ‖∑ j ∈ Finset.Ico 1 (u t), dftCoeff t h j * S t (j : ℤ)‖ :=
          norm_add_le _ _
      _ ≤ ‖dftCoeff t h 0‖ * ‖S t 0‖ +
            ∑ j ∈ Finset.Ico 1 (u t), ‖dftCoeff t h j * S t (j : ℤ)‖ := by
          rw [norm_mul]; gcongr; exact norm_sum_le _ _
      _ = ‖dftCoeff t h 0‖ * ((R t).card : ℝ) +
            ∑ j ∈ Finset.Ico 1 (u t), ‖dftCoeff t h j‖ * ‖S t (j : ℤ)‖ := by
          rw [S_zero, Complex.norm_natCast]
          congr 1; exact Finset.sum_congr rfl fun j _ => norm_mul _ _
  -- Reindex Ico 1 (u t) by (k, j') ∈ Σ k ∈ Icc 1 t, primFreqs k via j = 3^(t - k) * j'
  have hdecomp : ∑ j ∈ Finset.Ico 1 (u t), ‖dftCoeff t h j‖ * ‖S t (j : ℤ)‖ =
      ∑ k ∈ Finset.Icc 1 t, ∑ j' ∈ primFreqs k,
        ‖dftCoeff t h (3 ^ (t - k) * j')‖ * ‖S t ((3 ^ (t - k) * j' : ℕ) : ℤ)‖ := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ => 3 ^ (t - p.1) * p.2) ?_ ?_ ?_ ?_
    · rintro ⟨k, j'⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, primFreqs, Finset.mem_filter,
                 Finset.mem_range] at hp
      rcases hp with ⟨⟨hk1, hkt⟩, hj'lt, hj'nd⟩
      have hj'1 : 1 ≤ j' := by
        by_contra h0; push Not at h0
        have : j' = 0 := by omega
        subst this; exact hj'nd (dvd_zero 3)
      rw [Finset.mem_Ico]
      refine ⟨Nat.mul_pos (Nat.pow_pos (by norm_num : 0 < 3)) (by omega : 0 < j'), ?_⟩
      rw [u_mul_three_pow hk1 hkt]
      exact Nat.mul_lt_mul_of_pos_left hj'lt (by positivity)
    · rintro ⟨k1, j1⟩ hp1 ⟨k2, j2⟩ hp2 heq
      simp only [Finset.mem_sigma, Finset.mem_Icc, primFreqs, Finset.mem_filter,
                 Finset.mem_range] at hp1 hp2
      have hk_eq : k1 = k2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- t - k2 < t - k1, so 3 ∣ 3^(k2 - k1) * j1 = j2
          have hpow : 3 ^ (t - k1) = 3 ^ (t - k2) * 3 ^ (k2 - k1) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, mul_assoc] at heq
          have hj2_eq : 3 ^ (k2 - k1) * j1 = j2 := Nat.eq_of_mul_eq_mul_left (by positivity) heq
          have h3dvd : 3 ∣ j2 := by
            rw [← hj2_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
          exact hp2.2.2 h3dvd
        · have hpow : 3 ^ (t - k2) = 3 ^ (t - k1) * 3 ^ (k1 - k2) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, mul_assoc] at heq
          have hj1_eq : j1 = 3 ^ (k1 - k2) * j2 := Nat.eq_of_mul_eq_mul_left (by positivity) heq
          have h3dvd : 3 ∣ j1 := by
            rw [hj1_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
          exact hp1.2.2 h3dvd
      subst hk_eq
      have hj_eq : j1 = j2 := Nat.eq_of_mul_eq_mul_left (by positivity) heq
      subst hj_eq; rfl
    · intro j hj
      rw [Finset.mem_Ico] at hj
      obtain ⟨v, j', rfl, hnd⟩ := factor_three_pow_prim hj.1
      have hj'1 : 1 ≤ j' := by
        by_contra h0; push Not at h0
        have : j' = 0 := by omega
        subst this; exact hnd (dvd_zero 3)
      have hv_lt : v < t := by
        by_contra hge; push Not at hge
        have h1 : 3 ^ t ≤ 3 ^ v * j' :=
          le_trans (Nat.pow_le_pow_right (by norm_num) hge) (Nat.le_mul_of_pos_right _ (by omega))
        have h2 := u_lt_three_pow ht
        omega
      let k := t - v
      have hk1 : 1 ≤ k := by omega
      have hkt : k ≤ t := by omega
      have htk : t - k = v := by omega
      have hj'lt : j' < u k := by
        have h2 := hj.2
        rw [u_mul_three_pow hk1 hkt, htk] at h2
        exact Nat.lt_of_mul_lt_mul_left h2
      refine ⟨⟨k, j'⟩, ?_, by rw [htk]⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc, primFreqs, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hk1, hkt⟩, hj'lt, hnd⟩
    · intro _ _; rfl
  -- Bound each conductor k using lift scaling S_t(3^(t-k) j') = 2^(t-k) S_k(j') and enlarging to range (u k)
  have hcond_le : ∀ k ∈ Finset.Icc 1 t,
      ∑ j' ∈ primFreqs k, ‖dftCoeff t h (3 ^ (t - k) * j')‖ * ‖S t ((3 ^ (t - k) * j' : ℕ) : ℤ)‖ ≤
      ((R t).card : ℝ) * (psi k *
        (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
          ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hS_le : ∀ j' ∈ primFreqs k,
        ‖S t ((3 ^ (t - k) * j' : ℕ) : ℤ)‖ ≤ ((R t).card : ℝ) * psi k := by
      intro j' hj'
      have hscale : S t ((3 ^ (t - k) * j' : ℕ) : ℤ) = (2 ^ (t - k) : ℂ) * S k (j' : ℤ) := by
        simpa [Nat.cast_mul] using S_lift_scaling hk.1 hk.2 (j' : ℤ)
      rw [hscale, norm_mul, norm_pow, Complex.norm_ofNat]
      have hpsi_ge : ‖S k (j' : ℤ)‖ / ((R k).card : ℝ) ≤ psi k := by
        unfold psi
        split_ifs with h
        · exact Finset.le_sup' (f := fun j : ℕ => ‖S k (j : ℤ)‖ / ((R k).card : ℝ)) hj'
        · exact absurd (primFreqs_nonempty hk.1) h
      have hRk_pos : (0 : ℝ) < ((R k).card : ℝ) := Nat.cast_pos.mpr (card_R_pos hk.1)
      have hSk_le : ‖S k (j' : ℤ)‖ ≤ ((R k).card : ℝ) * psi k := by
        rw [div_le_iff₀ hRk_pos] at hpsi_ge; linarith
      have hcard_eq : (2 : ℝ) ^ (t - k) * ((R k).card : ℝ) = ((R t).card : ℝ) := by
        rw [card_R hk.1, card_R ht]
        push_cast
        rw [← pow_add]; congr 1; omega
      calc (2 : ℝ) ^ (t - k) * ‖S k (j' : ℤ)‖
          ≤ (2 : ℝ) ^ (t - k) * (((R k).card : ℝ) * psi k) :=
            mul_le_mul_of_nonneg_left hSk_le (by positivity)
        _ = ((R t).card : ℝ) * psi k := by rw [← mul_assoc, hcard_eq]
    calc ∑ j' ∈ primFreqs k, ‖dftCoeff t h (3 ^ (t - k) * j')‖ * ‖S t ((3 ^ (t - k) * j' : ℕ) : ℤ)‖
        ≤ ∑ j' ∈ primFreqs k, ‖dftCoeff t h (3 ^ (t - k) * j')‖ * (((R t).card : ℝ) * psi k) :=
          Finset.sum_le_sum fun j' hj' => mul_le_mul_of_nonneg_left (hS_le j' hj') (norm_nonneg _)
      _ = (((R t).card : ℝ) * psi k) * ∑ j' ∈ primFreqs k, ‖dftCoeff t h (3 ^ (t - k) * j')‖ := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (((R t).card : ℝ) * psi k) * ∑ j' ∈ Finset.range (u k), ‖dftCoeff t h (3 ^ (t - k) * j')‖ := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (psi_nonneg k))
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => norm_nonneg _)
      _ ≤ (((R t).card : ℝ) * psi k) *
            (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
              ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_dftCoeff_grid_le hk.1 hk.2 hh)
            (mul_nonneg (Nat.cast_nonneg _) (psi_nonneg k))
      _ = ((R t).card : ℝ) * (psi k *
            (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
              ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)))) := by ring
  -- Combine j = 0 term and conductor sum
  have hc0 : ‖dftCoeff t h 0‖ ≤ min 1 (1 / (2 * (u t : ℝ) * distToInt ((h : ℝ) * alpha))) := by
    simpa using norm_dftCoeff_le (t := t) hh 0
  have hsum_all := Finset.sum_le_sum hcond_le
  rw [← Finset.mul_sum] at hsum_all
  calc ‖dftCoeff t h 0 * S t 0 + ∑ j ∈ Finset.Ico 1 (u t), dftCoeff t h j * S t (j : ℤ)‖
      ≤ ‖dftCoeff t h 0‖ * ((R t).card : ℝ) +
          ∑ j ∈ Finset.Ico 1 (u t), ‖dftCoeff t h j‖ * ‖S t (j : ℤ)‖ := htri
    _ = ‖dftCoeff t h 0‖ * ((R t).card : ℝ) +
          ∑ k ∈ Finset.Icc 1 t, ∑ j' ∈ primFreqs k,
            ‖dftCoeff t h (3 ^ (t - k) * j')‖ * ‖S t ((3 ^ (t - k) * j' : ℕ) : ℤ)‖ := by rw [hdecomp]
    _ ≤ min 1 (1 / (2 * (u t : ℝ) * distToInt ((h : ℝ) * alpha))) * ((R t).card : ℝ) +
          ((R t).card : ℝ) * ∑ k ∈ Finset.Icc 1 t,
            psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
              ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_right hc0 (le_of_lt hRpos)) hsum_all
    _ = (min 1 (1 / (2 * (u t : ℝ) * distToInt ((h : ℝ) * alpha))) +
          ∑ k ∈ Finset.Icc 1 t,
            psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
              ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)))) * ((R t).card : ℝ) := by
        ring

/-! ## Section 4: Theorem 1 (`thm:conditional-saving`) — General Parametric Reduction -/

theorem deltaStar_pos {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) : 0 < deltaStar c κ := by
  unfold deltaStar
  have := L_pos
  positivity

theorem betaStar_lt_alpha {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) : betaStar c κ < alpha := by
  unfold betaStar
  have h1 : 0 < alpha * (1 - alpha) * deltaStar c κ :=
    mul_pos (mul_pos alpha_pos (by linarith [alpha_lt_one])) (deltaStar_pos hc hκ)
  linarith

/-- Helper: geometric tail bound `∑_{k ∈ Icc a b} r^k ≤ r^a / (1 - r)` for `0 ≤ r < 1`. -/
private theorem sum_pow_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, r ^ k ≤ r ^ a / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  by_cases hle : a ≤ b
  · set len : ℕ := b - a + 1
    have hbij : ∑ k ∈ Finset.Icc a b, r ^ k = r ^ a * ∑ m ∈ Finset.range len, r ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Icc] at hk1 hk2; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨m + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        rw [← pow_add, Nat.add_sub_of_le hk.1]
    rw [hbij, geom_sum_eq (ne_of_lt hr1)]
    have h1 : (r ^ len - 1) / (r - 1) = (1 - r ^ len) / (1 - r) := by
      have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr1)
      have hne2 : 1 - r ≠ 0 := ne_of_gt h1r
      field_simp; ring
    rw [h1]
    have hnum : 1 - r ^ len ≤ 1 := by linarith [pow_nonneg hr0 len]
    calc r ^ a * ((1 - r ^ len) / (1 - r))
        ≤ r ^ a * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (le_of_lt h1r)) (by positivity)
      _ = r ^ a / (1 - r) := by ring
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
    positivity

/-- Helper for Theorem 1: low-conductor sum (`1 ≤ k ≤ ⌊ε t⌋`) bound. -/
private theorem thm_conditional_saving_low_piece {κ c₀ δ ε η₂ K2 : ℝ}
    (hκ : 0 < κ) (hc₀ : 0 < c₀)
    (hmeas : ∀ q : ℕ, 1 ≤ q → c₀ * (q : ℝ) ^ (-κ) ≤ distToInt ((q : ℝ) * alpha))
    (hδ0 : 0 < δ) (hε_pos : 0 < ε)
    (hη₂_def : η₂ = -δ - (L * ((κ + 1) * ε - 1) + κ * δ))
    (_hK2_pos : 0 < K2) (hK2 : ∀ n : ℕ, (n : ℝ) ≤ K2 * (2 : ℝ) ^ ((η₂ / 2) * (n : ℝ)))
    {t h : ℕ} (ht : 1 ≤ t) (hh1 : 1 ≤ h) (hhle : (h : ℝ) ≤ (2 : ℝ) ^ (δ * (t : ℝ))) :
    ∑ k ∈ (Finset.Icc 1 t).filter (fun k => k ≤ Nat.floor (ε * (t : ℝ))),
        psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
          ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ))) ≤
      ((1 / (2 * c₀) + (2 + Real.log 3)) * K2 ^ 2) * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
  have hL_pos : 0 < L := L_pos
  let lowSet := (Finset.Icc 1 t).filter (fun k => k ≤ Nat.floor (ε * (t : ℝ)))
  have hterm : ∀ k ∈ lowSet,
      psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
        ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ))) ≤
      (1 / (2 * c₀) + (2 + Real.log 3)) * (t : ℝ) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) := by
    intro k hk
    simp only [lowSet, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkt⟩, hk_cut⟩
    have hk_le_εt : (k : ℝ) ≤ ε * (t : ℝ) :=
      le_trans (by exact_mod_cast hk_cut) (Nat.floor_le (by positivity))
    have hpsi1 : psi k ≤ 1 := psi_le_one hk1
    have hpos_br : 0 ≤ min 1 (1 / (2 * (3 : ℝ) ^ (t - k) *
          distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
        ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)) := by
      have huk_ge1 : (1 : ℝ) ≤ (u k : ℝ) := by exact_mod_cast u_pos k
      have hlog_nn : 0 ≤ Real.log (u k : ℝ) := Real.log_nonneg huk_ge1
      have hmin_nn : 0 ≤ min 1 (1 / (2 * (3 : ℝ) ^ (t - k) *
          distToInt ((u k : ℝ) * (h : ℝ) * alpha))) := by
        have hdn := distToInt_nonneg ((u k : ℝ) * (h : ℝ) * alpha)
        exact le_min zero_le_one (div_nonneg zero_le_one (by positivity))
      positivity
    refine le_trans (mul_le_mul_of_nonneg_right hpsi1 hpos_br) ?_
    rw [one_mul]
    have hmin_le : min 1 (1 / (2 * (3 : ℝ) ^ (t - k) *
          distToInt ((u k : ℝ) * (h : ℝ) * alpha))) ≤
        (1 / (2 * c₀)) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) := by
      refine le_trans (min_le_right _ _) ?_
      have hq1 : 1 ≤ u k * h := Nat.mul_pos (u_pos k) (by omega)
      have hukh_le : ((u k * h : ℕ) : ℝ) ≤ (3 : ℝ) ^ k * (2 : ℝ) ^ (δ * (t : ℝ)) := by
        push_cast
        exact mul_le_mul (by exact_mod_cast le_of_lt (u_lt_three_pow hk1)) hhle
          (by positivity) (by positivity)
      have hdist_ge : c₀ * ((3 : ℝ) ^ k * (2 : ℝ) ^ (δ * (t : ℝ))) ^ (-κ) ≤
          distToInt ((u k : ℝ) * (h : ℝ) * alpha) := by
        have h1 := hmeas (u k * h) hq1
        have h2 : ((3 : ℝ) ^ k * (2 : ℝ) ^ (δ * (t : ℝ))) ^ (-κ) ≤ ((u k * h : ℕ) : ℝ) ^ (-κ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hukh_le (le_of_lt hκ))
        have hcast : (((u k * h : ℕ) : ℝ) * alpha) = (u k : ℝ) * (h : ℝ) * alpha := by
          push_cast; ring
        rw [← hcast]
        exact le_trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hc₀)) h1
      have h3pow_eq : (3 : ℝ) ^ (t - k) * ((3 : ℝ) ^ k * (2 : ℝ) ^ (δ * (t : ℝ))) ^ (-κ) =
          ((2 : ℝ) ^ (L * ((κ + 1) * (k : ℝ) - (t : ℝ)) + κ * δ * (t : ℝ)))⁻¹ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (3 : ℝ) (t - k),
            ← Real.rpow_natCast (3 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), ← mul_assoc, ← Real.rpow_add (by norm_num),
            ← two_rpow_L, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_neg (by norm_num)]
        congr 1
        have hsub : ((t - k : ℕ) : ℝ) = (t : ℝ) - (k : ℝ) := by rw [Nat.cast_sub hkt]
        rw [hsub]; ring
      have hexp_le : L * ((κ + 1) * (k : ℝ) - (t : ℝ)) + κ * δ * (t : ℝ) ≤
          (-δ - η₂) * (t : ℝ) := by
        rw [hη₂_def]
        have hmul : (κ + 1) * (k : ℝ) ≤ (κ + 1) * (ε * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hk_le_εt (by linarith)
        have hLmul : L * ((κ + 1) * (k : ℝ) - (t : ℝ)) ≤
            L * ((κ + 1) * (ε * (t : ℝ)) - (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hL_pos)
        linarith
      calc 1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))
          ≤ 1 / (2 * (3 : ℝ) ^ (t - k) *
              (c₀ * ((3 : ℝ) ^ k * (2 : ℝ) ^ (δ * (t : ℝ))) ^ (-κ))) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left hdist_ge (by positivity))
        _ = (1 / (2 * c₀)) * (2 : ℝ) ^ (L * ((κ + 1) * (k : ℝ) - (t : ℝ)) + κ * δ * (t : ℝ)) := by
            have hrew : 2 * (3 : ℝ) ^ (t - k) *
                (c₀ * ((3 : ℝ) ^ k * (2 : ℝ) ^ (δ * (t : ℝ))) ^ (-κ)) =
                (2 * c₀) * ((3 : ℝ) ^ (t - k) * ((3 : ℝ) ^ k * (2 : ℝ) ^ (δ * (t : ℝ))) ^ (-κ)) := by
              ring
            rw [hrew, h3pow_eq, one_div, mul_inv, inv_inv, ← one_div]
        _ ≤ (1 / (2 * c₀)) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
              (by positivity)
    have hharm_le : ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)) ≤
        (2 + Real.log 3) * (t : ℝ) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) := by
      have hlog_le : Real.log (u k : ℝ) ≤ (t : ℝ) * Real.log 3 := by
        have hu_lt : (u k : ℝ) ≤ (3 : ℝ) ^ t := by
          have : u k < 3 ^ k := u_lt_three_pow hk1
          have : 3 ^ k ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) hkt
          exact_mod_cast (show u k ≤ 3 ^ t by omega)
        calc Real.log (u k : ℝ) ≤ Real.log ((3 : ℝ) ^ t) :=
              Real.log_le_log (Nat.cast_pos.mpr (u_pos k)) hu_lt
          _ = (t : ℝ) * Real.log 3 := Real.log_pow _ _
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have h2log : 2 + Real.log (u k : ℝ) ≤ (2 + Real.log 3) * (t : ℝ) := by nlinarith
      have h3pow_eq : (3 : ℝ) ^ ((k : ℤ) - (t : ℤ)) = (2 : ℝ) ^ (L * ((k : ℝ) - (t : ℝ))) := by
        rw [← Real.rpow_intCast, ← two_rpow_L, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      have hexp_le : L * ((k : ℝ) - (t : ℝ)) ≤ (-δ - η₂) * (t : ℝ) := by
        rw [hη₂_def]
        have h1 : (k : ℝ) ≤ (κ + 1) * ε * (t : ℝ) := by
          have : ε * (t : ℝ) ≤ (κ + 1) * ε * (t : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
          linarith
        have h2 : L * ((k : ℝ) - (t : ℝ)) ≤ L * ((κ + 1) * ε - 1) * (t : ℝ) := by
          have := mul_le_mul_of_nonneg_left (show (k : ℝ) - (t : ℝ) ≤ ((κ + 1) * ε - 1) * (t : ℝ) by linarith)
            (le_of_lt hL_pos)
          linarith
        have h3 : 0 ≤ κ * δ * (t : ℝ) := by positivity
        linarith
      rw [h3pow_eq]
      calc (2 : ℝ) ^ (L * ((k : ℝ) - (t : ℝ))) * (2 + Real.log (u k : ℝ))
          ≤ (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) * ((2 + Real.log 3) * (t : ℝ)) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
              h2log (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (u k : ℝ) by exact_mod_cast u_pos k)])
              (by positivity)
        _ = (2 + Real.log 3) * (t : ℝ) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) := by ring
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hmin_le' : (1 / (2 * c₀)) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) ≤
        (1 / (2 * c₀)) * (t : ℝ) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) := by
      calc (1 / (2 * c₀)) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ))
          = 1 * ((1 / (2 * c₀)) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ))) := by ring
        _ ≤ (t : ℝ) * ((1 / (2 * c₀)) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ))) :=
            mul_le_mul_of_nonneg_right ht_ge1 (by positivity)
        _ = (1 / (2 * c₀)) * (t : ℝ) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) := by ring
    linarith
  have hcard_low : (lowSet.card : ℝ) ≤ (t : ℝ) := by
    have h1 : lowSet.card ≤ (Finset.Icc 1 t).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast h1
  have ht2_absorb : (t : ℝ) ^ 2 * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) ≤
      K2 ^ 2 * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
    have hkt := hK2 t
    have hsq : (t : ℝ) ^ 2 ≤ K2 ^ 2 * (2 : ℝ) ^ (η₂ * (t : ℝ)) := by
      have h1 : (t : ℝ) ^ 2 ≤ (K2 * (2 : ℝ) ^ (η₂ / 2 * (t : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg t) hkt 2
      have h2pow : ((2 : ℝ) ^ (η₂ / 2 * (t : ℝ))) ^ 2 = (2 : ℝ) ^ (η₂ * (t : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rwa [mul_pow, h2pow] at h1
    calc (t : ℝ) ^ 2 * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ))
        ≤ (K2 ^ 2 * (2 : ℝ) ^ (η₂ * (t : ℝ))) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = K2 ^ 2 * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
  calc ∑ k ∈ lowSet,
          psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
            ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)))
      ≤ ∑ _k ∈ lowSet,
          (1 / (2 * c₀) + (2 + Real.log 3)) * (t : ℝ) * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (lowSet.card : ℝ) * ((1 / (2 * c₀) + (2 + Real.log 3)) * (t : ℝ) *
          (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (t : ℝ) * ((1 / (2 * c₀) + (2 + Real.log 3)) * (t : ℝ) *
          (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_low (by positivity)
    _ = (1 / (2 * c₀) + (2 + Real.log 3)) * ((t : ℝ) ^ 2 * (2 : ℝ) ^ ((-δ - η₂) * (t : ℝ))) := by
        ring
    _ ≤ (1 / (2 * c₀) + (2 + Real.log 3)) * (K2 ^ 2 * (2 : ℝ) ^ (-δ * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left ht2_absorb (by positivity)
    _ = ((1 / (2 * c₀) + (2 + Real.log 3)) * K2 ^ 2) * (2 : ℝ) ^ (-δ * (t : ℝ)) := by ring

/-- Helper for Theorem 1: high-conductor sum (`⌊ε t⌋ < k ≤ t`) bound. -/
private theorem thm_conditional_saving_hi_piece {c Cpsi δ ε η₁ K1 : ℝ}
    (hc : 0 < c) (hCpsi : 0 < Cpsi)
    (hpsi_bound : ∀ k : ℕ, 1 ≤ k → psi k ≤ Cpsi * (2 : ℝ) ^ (-c * (k : ℝ)))
    (hgeom_c : 0 < 1 - (2 : ℝ) ^ (-c))
    (hη₁_def : η₁ = c * ε - δ)
    (_hK1_pos : 0 < K1) (hK1 : ∀ n : ℕ, (n : ℝ) ≤ K1 * (2 : ℝ) ^ (η₁ * (n : ℝ)))
    {t h : ℕ} (ht : 1 ≤ t) :
    ∑ k ∈ (Finset.Icc 1 t).filter (fun k => Nat.floor (ε * (t : ℝ)) < k),
        psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
          ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ))) ≤
      ((Cpsi / (1 - (2 : ℝ) ^ (-c))) * (3 + Real.log 3) * K1) * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
  let kCut : ℕ := Nat.floor (ε * (t : ℝ))
  let hiSet := (Finset.Icc 1 t).filter (fun k => kCut < k)
  have hterm : ∀ k ∈ hiSet,
      psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
        ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ))) ≤
      Cpsi * (3 + Real.log 3) * (t : ℝ) * (2 : ℝ) ^ (-c * (k : ℝ)) := by
    intro k hk
    simp only [hiSet, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkt⟩, _⟩
    have h3le1 : (3 : ℝ) ^ ((k : ℤ) - (t : ℤ)) ≤ 1 := by
      rw [show (k : ℤ) - (t : ℤ) = -((t - k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hlog_le : Real.log (u k : ℝ) ≤ (t : ℝ) * Real.log 3 := by
      have hu_lt : (u k : ℝ) ≤ (3 : ℝ) ^ t := by
        have := u_lt_three_pow hk1
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hkt
        exact_mod_cast (show u k ≤ 3 ^ t by omega)
      calc Real.log (u k : ℝ) ≤ Real.log ((3 : ℝ) ^ t) :=
            Real.log_le_log (Nat.cast_pos.mpr (u_pos k)) hu_lt
        _ = (t : ℝ) * Real.log 3 := Real.log_pow _ _
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hbr_le : min 1 (1 / (2 * (3 : ℝ) ^ (t - k) *
          distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
        ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)) ≤
        (3 + Real.log 3) * (t : ℝ) := by
      have h1 : min 1 (1 / (2 * (3 : ℝ) ^ (t - k) *
          distToInt ((u k : ℝ) * (h : ℝ) * alpha))) ≤ 1 := min_le_left _ _
      have h2 : ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)) ≤
          1 * (2 + (t : ℝ) * Real.log 3) :=
        mul_le_mul h3le1 (by linarith)
          (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (u k : ℝ) by exact_mod_cast u_pos k)])
          zero_le_one
      nlinarith
    calc psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
            ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)))
        ≤ (Cpsi * (2 : ℝ) ^ (-c * (k : ℝ))) * ((3 + Real.log 3) * (t : ℝ)) :=
          mul_le_mul (hpsi_bound k hk1) hbr_le
            (by
              have hdn := distToInt_nonneg ((u k : ℝ) * (h : ℝ) * alpha)
              have hmin_nn : 0 ≤ min 1 (1 / (2 * (3 : ℝ) ^ (t - k) *
                  distToInt ((u k : ℝ) * (h : ℝ) * alpha))) :=
                le_min zero_le_one (div_nonneg zero_le_one (by positivity))
              have hlog_nn : 0 ≤ Real.log (u k : ℝ) :=
                Real.log_nonneg (by exact_mod_cast u_pos k)
              positivity)
            (by positivity)
      _ = Cpsi * (3 + Real.log 3) * (t : ℝ) * (2 : ℝ) ^ (-c * (k : ℝ)) := by ring
  have hgeom_sum : ∑ k ∈ hiSet, (2 : ℝ) ^ (-c * (k : ℝ)) ≤
      (1 / (1 - (2 : ℝ) ^ (-c))) * (2 : ℝ) ^ (-c * (ε * (t : ℝ))) := by
    set r : ℝ := (2 : ℝ) ^ (-c)
    have hr_nn : 0 ≤ r := by positivity
    have hr_lt1 : r < 1 := by linarith
    have hsub : hiSet ⊆ Finset.Icc (kCut + 1) t := by
      intro k hk; simp only [hiSet, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
    have hsum1 : ∑ k ∈ hiSet, (2 : ℝ) ^ (-c * (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc (kCut + 1) t, r ^ k := by
      have hpow : ∀ k : ℕ, (2 : ℝ) ^ (-c * (k : ℝ)) = r ^ k := fun k => by
        unfold r; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      simp_rw [hpow]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hsum2 : ∑ k ∈ Finset.Icc (kCut + 1) t, r ^ k ≤ r ^ (kCut + 1) / (1 - r) :=
      sum_pow_Icc_le hr_nn hr_lt1 (kCut + 1) t
    have hcut_gt : ε * (t : ℝ) < ((kCut + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have hrk_le : r ^ (kCut + 1) ≤ (2 : ℝ) ^ (-c * (ε * (t : ℝ))) := by
      unfold r
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    calc ∑ k ∈ hiSet, (2 : ℝ) ^ (-c * (k : ℝ))
        ≤ r ^ (kCut + 1) / (1 - r) := le_trans hsum1 hsum2
      _ ≤ (2 : ℝ) ^ (-c * (ε * (t : ℝ))) / (1 - r) :=
          div_le_div_of_nonneg_right hrk_le (le_of_lt hgeom_c)
      _ = (1 / (1 - r)) * (2 : ℝ) ^ (-c * (ε * (t : ℝ))) := by ring
  have ht_absorb : (t : ℝ) * (2 : ℝ) ^ (-c * (ε * (t : ℝ))) ≤
      K1 * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
    calc (t : ℝ) * (2 : ℝ) ^ (-c * (ε * (t : ℝ)))
        ≤ (K1 * (2 : ℝ) ^ (η₁ * (t : ℝ))) * (2 : ℝ) ^ (-c * (ε * (t : ℝ))) :=
          mul_le_mul_of_nonneg_right (hK1 t) (by positivity)
      _ = K1 * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]
          congr 2; rw [hη₁_def]; ring
  calc ∑ k ∈ hiSet,
          psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
            ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ)))
      ≤ ∑ k ∈ hiSet, Cpsi * (3 + Real.log 3) * (t : ℝ) * (2 : ℝ) ^ (-c * (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = Cpsi * (3 + Real.log 3) * (t : ℝ) * ∑ k ∈ hiSet, (2 : ℝ) ^ (-c * (k : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ Cpsi * (3 + Real.log 3) * (t : ℝ) *
          ((1 / (1 - (2 : ℝ) ^ (-c))) * (2 : ℝ) ^ (-c * (ε * (t : ℝ)))) :=
        mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
    _ = (Cpsi / (1 - (2 : ℝ) ^ (-c))) * (3 + Real.log 3) *
          ((t : ℝ) * (2 : ℝ) ^ (-c * (ε * (t : ℝ)))) := by ring
    _ ≤ (Cpsi / (1 - (2 : ℝ) ^ (-c))) * (3 + Real.log 3) * (K1 * (2 : ℝ) ^ (-δ * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left ht_absorb (by positivity)
    _ = ((Cpsi / (1 - (2 : ℝ) ^ (-c))) * (3 + Real.log 3) * K1) * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
        ring

/-- Theorem 1(1) (`thm:conditional-saving` part 1, 100% unconditional pure-kernel Lean 4!):
Under `IrrationalityMeasure κ c₀` and `HypPsi c` (`c > 0`), Hypothesis `W(δ)` holds for every
`0 < δ < δ*(c, κ) = L c / ((κ + 1)(L + c))`. -/
theorem thm_conditional_saving_W {κ c₀ c δ : ℝ}
    (hirr : IrrationalityMeasure κ c₀) (hpsi : HypPsi c)
    (hc : 0 < c) (hδ0 : 0 < δ) (hδlt : δ < deltaStar c κ) :
    HypW δ := by
  obtain ⟨hκ, hc₀, hmeas⟩ := hirr
  obtain ⟨Cpsi, hCpsi, hpsi_bound⟩ := hpsi
  have hL_pos : 0 < L := L_pos
  have hsep : δ / c < 1 / (κ + 1) - δ / L := by
    unfold deltaStar at hδlt
    have hden1 : 0 < (κ + 1) * (L + c) := mul_pos (by linarith) (by linarith)
    have h1 : δ * ((κ + 1) * (L + c)) < L * c := (lt_div_iff₀ hden1).mp hδlt
    have hkp : 0 < κ + 1 := by linarith
    rw [lt_sub_iff_add_lt]
    rw [div_add_div _ _ (ne_of_gt hc) (ne_of_gt hL_pos), div_lt_div_iff₀ (mul_pos hc hL_pos) hkp]
    nlinarith
  set ε : ℝ := (δ / c + (1 / (κ + 1) - δ / L)) / 2
  have hε_gt : δ / c < ε := by unfold ε; linarith
  have hε_lt : ε < 1 / (κ + 1) - δ / L := by unfold ε; linarith
  have hε_pos : 0 < ε := lt_trans (div_pos hδ0 hc) hε_gt
  set η₁ : ℝ := c * ε - δ
  set η₂ : ℝ := -δ - (L * ((κ + 1) * ε - 1) + κ * δ)
  have hη₁_pos : 0 < η₁ := by
    unfold η₁; have := (div_lt_iff₀ hc).mp hε_gt; linarith
  have hη₂_pos : 0 < η₂ := by
    unfold η₂
    have h1 : (κ + 1) * (ε + δ / L) < 1 := by
      have : ε + δ / L < 1 / (κ + 1) := by linarith
      exact (lt_div_iff₀' (by linarith)).mp this
    have h2 : L * ((κ + 1) * ε - 1) + (κ + 1) * δ < 0 := by
      have hmul := mul_lt_mul_of_pos_left h1 hL_pos
      have hrew : L * ((κ + 1) * (ε + δ / L)) = L * ((κ + 1) * ε) + (κ + 1) * δ := by
        field_simp [ne_of_gt hL_pos]
      linarith
    linarith
  obtain ⟨K1, hK1_pos, hK1⟩ := nat_le_const_mul_two_rpow hη₁_pos
  obtain ⟨K2, hK2_pos, hK2⟩ := nat_le_const_mul_two_rpow (show 0 < η₂ / 2 by linarith)
  have hgeom_c : 0 < 1 - (2 : ℝ) ^ (-c) := by
    have hlt : (2 : ℝ) ^ (-c) < 1 := by
      rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
      right
      conv_lhs => rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc
    linarith
  let A_low : ℝ := (1 / (2 * c₀) + (2 + Real.log 3)) * (K2 ^ 2)
  let A_hi : ℝ := (Cpsi / (1 - (2 : ℝ) ^ (-c))) * (3 + Real.log 3) * K1
  let C_W : ℝ := 3 / (4 * c₀) + A_low + A_hi
  refine ⟨C_W, by positivity, fun t ht h hh1 hhle => ?_⟩
  have hRpos : (0 : ℝ) < ((R t).card : ℝ) := Nat.cast_pos.mpr (card_R_pos ht)
  have hgoal_div : ‖W t (h : ℤ)‖ / ((R t).card : ℝ) ≤ C_W * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
    refine le_trans (prop_fourier_tail ht hh1) ?_
    let lowSet := (Finset.Icc 1 t).filter (fun k => k ≤ Nat.floor (ε * (t : ℝ)))
    let hiSet := (Finset.Icc 1 t).filter (fun k => Nat.floor (ε * (t : ℝ)) < k)
    have hsplit : Finset.Icc 1 t = lowSet ∪ hiSet := by
      ext k; simp only [lowSet, hiSet, Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hk
        by_cases hle : k ≤ Nat.floor (ε * (t : ℝ))
        · exact Or.inl ⟨hk, hle⟩
        · exact Or.inr ⟨hk, by omega⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hdisj : Disjoint lowSet hiSet := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero_le : min 1 (1 / (2 * (u t : ℝ) * distToInt ((h : ℝ) * alpha))) ≤
        (3 / (4 * c₀)) * (2 : ℝ) ^ (-δ * (t : ℝ)) := by
      refine le_trans (min_le_right _ _) ?_
      have hdist_ge : c₀ * (2 : ℝ) ^ (-(κ * δ * (t : ℝ))) ≤ distToInt ((h : ℝ) * alpha) := by
        have h1 := hmeas h hh1
        have h2 : (2 : ℝ) ^ (-(κ * δ * (t : ℝ))) ≤ (h : ℝ) ^ (-κ) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by positivity)]
          apply inv_anti₀ (by positivity)
          have hpow := Real.rpow_le_rpow (by positivity) hhle (le_of_lt hκ)
          rw [← Real.rpow_mul (by norm_num)] at hpow
          convert hpow using 2; ring
        exact le_trans (mul_le_mul_of_nonneg_left h2 (le_of_lt hc₀)) h1
      have hut_eq : (u t : ℝ) = (2 / 3 : ℝ) * (2 : ℝ) ^ (L * (t : ℝ)) := by
        unfold u
        have h3t : (3 : ℝ) ^ (t - 1) = (1 / 3 : ℝ) * (3 : ℝ) ^ t := by
          conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
          ring
        have h3eq : (3 : ℝ) ^ t = (2 : ℝ) ^ (L * (t : ℝ)) := by
          rw [← Real.rpow_natCast, ← two_rpow_L, ← Real.rpow_mul (by norm_num)]
        push_cast; rw [h3t, h3eq]; ring
      have hden_ge : 2 * ((2 / 3 : ℝ) * (2 : ℝ) ^ (L * (t : ℝ))) *
          (c₀ * (2 : ℝ) ^ (-(κ * δ * (t : ℝ)))) ≤ 2 * (u t : ℝ) * distToInt ((h : ℝ) * alpha) := by
        rw [hut_eq]; gcongr
      have hexp_le : (κ * δ - L) * (t : ℝ) ≤ -δ * (t : ℝ) := by
        have h1 : κ * δ - L < -δ := by
          have : L * ((κ + 1) * ε - 1) + κ * δ < -δ := by linarith [hη₂_pos]
          have : 0 < L * ((κ + 1) * ε) := by positivity
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) t]
      calc 1 / (2 * (u t : ℝ) * distToInt ((h : ℝ) * alpha))
          ≤ 1 / (2 * ((2 / 3 : ℝ) * (2 : ℝ) ^ (L * (t : ℝ))) *
              (c₀ * (2 : ℝ) ^ (-(κ * δ * (t : ℝ))))) :=
            one_div_le_one_div_of_le (by positivity) hden_ge
        _ = (3 / (4 * c₀)) * (2 : ℝ) ^ ((κ * δ - L) * (t : ℝ)) := by
            have hcombine : (2 : ℝ) ^ (L * (t : ℝ)) * (2 : ℝ) ^ (-(κ * δ * (t : ℝ))) =
                ((2 : ℝ) ^ ((κ * δ - L) * (t : ℝ)))⁻¹ := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_neg (by norm_num)]
              congr 1; ring
            have hrew : 2 * ((2 / 3 : ℝ) * (2 : ℝ) ^ (L * (t : ℝ))) *
                (c₀ * (2 : ℝ) ^ (-(κ * δ * (t : ℝ)))) =
                (4 * c₀ / 3) * ((2 : ℝ) ^ (L * (t : ℝ)) * (2 : ℝ) ^ (-(κ * δ * (t : ℝ)))) := by ring
            rw [hrew, hcombine, one_div, mul_inv, inv_inv]
            field_simp [ne_of_gt hc₀]
        _ ≤ (3 / (4 * c₀)) * (2 : ℝ) ^ (-δ * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
              (by positivity)
    have hlow_le := thm_conditional_saving_low_piece hκ hc₀ hmeas hδ0 hε_pos rfl hK2_pos hK2 ht hh1 hhle
    have hhi_le := thm_conditional_saving_hi_piece hc hCpsi hpsi_bound hgeom_c rfl hK1_pos hK1 (h := h) ht
    unfold C_W A_low A_hi
    linarith
  have hmul := (div_le_iff₀ hRpos).mp hgoal_div
  linarith

/-- Helper: `log X ≤ (1 / γ) * X^γ` for any `γ > 0` and `X ≥ 1`. -/
theorem log_le_rpow_div {γ X : ℝ} (hγ : 0 < γ) (hX : 1 ≤ X) :
    Real.log X ≤ (1 / γ) * X ^ γ := by
  have h1 := Real.add_one_le_exp (γ * Real.log X)
  have hexp : Real.exp (γ * Real.log X) = X ^ γ := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < X), mul_comm]
  rw [hexp] at h1
  have h2 : γ * Real.log X ≤ X ^ γ := by linarith
  calc Real.log X = (1 / γ) * (γ * Real.log X) := by field_simp [ne_of_gt hγ]
    _ ≤ (1 / γ) * X ^ γ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Theorem 1(2) (`thm:conditional-saving` part 2, 100% unconditional pure-kernel Lean 4!):
Under `IrrationalityMeasure κ c₀` and `HypPsi c` (`c > 0`), for EVERY `β > β*(c, κ)`,
we have `E(X) ≪_β X^β` for all `X ≥ 2`, AND for every `0 < δ < δ*(c, κ)` we obtain
quantitative power-saving leading–trailing independence. -/
theorem thm_conditional_saving {κ c₀ c : ℝ}
    (hirr : IrrationalityMeasure κ c₀) (hpsi : HypPsi c) (hc : 0 < c) :
    (∀ δ : ℝ, 0 < δ → δ < deltaStar c κ → HypW δ) ∧
    (∀ β : ℝ, betaStar c κ < β →
      ∃ K > 0, ∀ X : ℝ, 2 ≤ X → (E X : ℝ) ≤ K * X ^ β) ∧
    (∀ δ : ℝ, 0 < δ → δ < deltaStar c κ →
      ∃ K_ind > 0, ∀ t : ℕ, 1 ≤ t →
        let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
        |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
          K_ind * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) := by
  have hW_all : ∀ δ : ℝ, 0 < δ → δ < deltaStar c κ → HypW δ :=
    fun δ hδ0 hδlt => thm_conditional_saving_W hirr hpsi hc hδ0 hδlt
  refine ⟨hW_all, ?_, fun δ hδ0 hδlt => (cor_w_pointwise_saving hδ0 (hW_all δ hδ0 hδlt)).2.2⟩
  intro β hβ
  have hd_pos : 0 < deltaStar c κ := deltaStar_pos hc hirr.1
  have ha1a_pos : 0 < alpha * (1 - alpha) := mul_pos alpha_pos (by linarith [alpha_lt_one])
  -- Choose δ strictly between max 0 (δ* - (β - β*) / (2 α (1 - α))) and δ*
  let gap : ℝ := (β - betaStar c κ) / (2 * (alpha * (1 - alpha)))
  have hgap_pos : 0 < gap := div_pos (by linarith) (by positivity)
  let δ : ℝ := max (deltaStar c κ / 2) (deltaStar c κ - gap)
  have hδ0 : 0 < δ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hδlt : δ < deltaStar c κ := max_lt (by linarith) (by linarith)
  set β₁ : ℝ := alpha - alpha * (1 - alpha) * δ
  have hβ₁_lt : β₁ < β := by
    have hδ_ge : deltaStar c κ - gap ≤ δ := le_max_right _ _
    have hmul : alpha * (1 - alpha) * (deltaStar c κ - δ) ≤ alpha * (1 - alpha) * gap :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ha1a_pos)
    have hcancel : alpha * (1 - alpha) * gap = (β - betaStar c κ) / 2 := by
      unfold gap
      have hne : alpha * (1 - alpha) ≠ 0 := ne_of_gt ha1a_pos
      calc alpha * (1 - alpha) * ((β - betaStar c κ) / (2 * (alpha * (1 - alpha))))
          = (alpha * (1 - alpha)) * (((β - betaStar c κ) / (alpha * (1 - alpha))) / 2) := by
              rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
        _ = ((alpha * (1 - alpha)) * ((β - betaStar c κ) / (alpha * (1 - alpha)))) / 2 := by ring
        _ = (β - betaStar c κ) / 2 := by rw [mul_div_cancel₀ _ hne]
    unfold β₁ betaStar at *
    linarith
  have hWδ : HypW δ := hW_all δ hδ0 hδlt
  obtain ⟨K, hK_pos, hE_log⟩ := (cor_w_pointwise_saving hδ0 hWδ).2.1
  set γ : ℝ := β - β₁
  have hγ_pos : 0 < γ := by unfold γ; linarith
  refine ⟨K * (1 / γ), by positivity, fun X hX2 => ?_⟩
  have h1 := hE_log X hX2
  have hlog := log_le_rpow_div hγ_pos (by linarith : (1 : ℝ) ≤ X)
  calc (E X : ℝ) ≤ K * X ^ β₁ * Real.log X := h1
    _ ≤ K * X ^ β₁ * ((1 / γ) * X ^ γ) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = K * (1 / γ) * (X ^ β₁ * X ^ γ) := by ring
    _ = K * (1 / γ) * X ^ β := by
        rw [← Real.rpow_add (by linarith : (0 : ℝ) < X)]
        congr 2; unfold γ; ring

/-! ## Section 5: Pure-Kernel Numerical Certifications and Lagarias Specializations -/

/-- Structurally-recursive binary exponentiation for fast pure-kernel `Nat.pow` reduction
(logarithmic recursion depth `≤ 13`, zero `maxRecDepth` / `exponentiation.threshold` issues). -/
private def fastPowFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, a, n =>
    if n = 0 then 1
    else
      let h := fastPowFuel fuel a (n / 2)
      if n % 2 = 0 then h * h else h * h * a

private theorem fastPowFuel_eq : ∀ fuel a n : ℕ, n < 2 ^ fuel → fastPowFuel fuel a n = a ^ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro a n hn
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | succ f ih =>
    intro a n hn
    unfold fastPowFuel
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hn0)]
      have hhalf_lt : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
      have hrec := ih a (n / 2) hhalf_lt
      dsimp only
      rw [hrec]
      by_cases hev : n % 2 = 0
      · rw [ite_eq_left_iff.mpr (fun h => absurd hev h), ← pow_add]
        congr 1; omega
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hev), ← pow_add, ← pow_succ]
        congr 1; omega

/-- Exact rational bracket on `α = log_3 2` via continued-fraction convergents:
`3631 / 5755 < α < 665 / 1054` (width `< 1.7 × 10^{-7}`, pure kernel via binary exponentiation). -/
theorem alpha_rational_bounds : (3631 / 5755 : ℝ) < alpha ∧ alpha < (665 / 1054 : ℝ) := by
  have hlow_fast : fastPowFuel 13 3 3631 < fastPowFuel 13 2 5755 := by decide
  have hhi_fast : fastPowFuel 13 2 1054 < fastPowFuel 13 3 665 := by decide
  have hlow_nat : 3 ^ 3631 < 2 ^ 5755 := by
    rwa [fastPowFuel_eq 13 3 3631 (by decide), fastPowFuel_eq 13 2 5755 (by decide)] at hlow_fast
  have hhi_nat : 2 ^ 1054 < 3 ^ 665 := by
    rwa [fastPowFuel_eq 13 2 1054 (by decide), fastPowFuel_eq 13 3 665 (by decide)] at hhi_fast
  constructor
  · unfold alpha
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5755) log_three_pos]
    have hlog := Real.log_lt_log (by positivity) (show ((3 ^ 3631 : ℕ) : ℝ) < ((2 ^ 5755 : ℕ) : ℝ) by exact_mod_cast hlow_nat)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · unfold alpha
    rw [div_lt_div_iff₀ log_three_pos (by norm_num : (0 : ℝ) < 1054)]
    have hlog := Real.log_lt_log (by positivity) (show ((2 ^ 1054 : ℕ) : ℝ) < ((3 ^ 665 : ℕ) : ℝ) by exact_mod_cast hhi_nat)
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

theorem alpha_decimal_bounds : (0.630929 : ℝ) < alpha ∧ alpha < (0.630930 : ℝ) := by
  have ⟨h1, h2⟩ := alpha_rational_bounds
  constructor <;> linarith

theorem L_decimal_bounds : (1.584962 : ℝ) < L ∧ L < (1.584963 : ℝ) := by
  have ⟨h1, h2⟩ := alpha_rational_bounds
  rw [L_eq_inv_alpha]
  constructor
  · rw [lt_inv_comm₀ (by norm_num) alpha_pos]; linarith
  · rw [inv_lt_comm₀ alpha_pos (by norm_num)]; linarith

theorem alpha_mul_one_sub_alpha_bounds :
    (0.232857 : ℝ) < alpha * (1 - alpha) ∧ alpha * (1 - alpha) < (0.232858 : ℝ) := by
  have ⟨h1, h2⟩ := alpha_rational_bounds
  constructor <;> nlinarith

/-- Theorem 1 numerical thresholds at `(κ, c) = (13.3, 1/2)`:
`0.026579 < δ*(1/2, 13.3) < 0.026581` and `0.624740 < β*(1/2, 13.3) < 0.624741`
(hence `0.6247 < β*(1/2, 13.3) < 0.6248`, certifying safe exponent `0.6248`). -/
theorem numerical_bounds_lagarias_half :
    (0.026579 : ℝ) < deltaStar (1 / 2) (133 / 10) ∧
    deltaStar (1 / 2) (133 / 10) < (0.026581 : ℝ) ∧
    (0.624740 : ℝ) < betaStar (1 / 2) (133 / 10) ∧
    betaStar (1 / 2) (133 / 10) < (0.624741 : ℝ) := by
  have ⟨ha1, ha2⟩ := alpha_rational_bounds
  have ⟨hL1, hL2⟩ := L_decimal_bounds
  have ⟨hm1, hm2⟩ := alpha_mul_one_sub_alpha_bounds
  have hden_pos : (0 : ℝ) < ((133 / 10 : ℝ) + 1) * (L + 1 / 2) := by linarith
  have hd1 : (0.026579 : ℝ) < deltaStar (1 / 2) (133 / 10) := by
    unfold deltaStar
    rw [lt_div_iff₀ hden_pos]; nlinarith
  have hd2 : deltaStar (1 / 2) (133 / 10) < (0.026581 : ℝ) := by
    unfold deltaStar
    rw [div_lt_iff₀ hden_pos]; nlinarith
  refine ⟨hd1, hd2, ?_, ?_⟩
  · unfold betaStar; nlinarith
  · unfold betaStar; nlinarith

/-- Theorem 1 numerical thresholds at `(κ, c) = (13.3, 0.35)`:
`0.020048 < δ*(0.35, 13.3) < 0.020049` and `0.626261 < β*(0.35, 13.3) < 0.626262`
(certifying safe exponent `0.6263`). -/
theorem numerical_bounds_lagarias_035 :
    (0.020048 : ℝ) < deltaStar (7 / 20) (133 / 10) ∧
    deltaStar (7 / 20) (133 / 10) < (0.020049 : ℝ) ∧
    (0.626261 : ℝ) < betaStar (7 / 20) (133 / 10) ∧
    betaStar (7 / 20) (133 / 10) < (0.626262 : ℝ) := by
  have ⟨ha1, ha2⟩ := alpha_rational_bounds
  have ⟨hL1, hL2⟩ := L_decimal_bounds
  have ⟨hm1, hm2⟩ := alpha_mul_one_sub_alpha_bounds
  have hden_pos : (0 : ℝ) < ((133 / 10 : ℝ) + 1) * (L + 7 / 20) := by linarith
  have hd1 : (0.020048 : ℝ) < deltaStar (7 / 20) (133 / 10) := by
    unfold deltaStar; rw [lt_div_iff₀ hden_pos]; nlinarith
  have hd2 : deltaStar (7 / 20) (133 / 10) < (0.020049 : ℝ) := by
    unfold deltaStar; rw [div_lt_iff₀ hden_pos]; nlinarith
  refine ⟨hd1, hd2, ?_, ?_⟩
  · unfold betaStar; nlinarith
  · unfold betaStar; nlinarith

/-- Theorem 1 benchmark thresholds at optimal irrationality exponent `κ = 1` and `c = 1/2`:
`0.190046 < δ*(1/2, 1) < 0.190047` and `0.586675 < β*(1/2, 1) < 0.586676`
(certifying safe exponent `0.5867` for sufficiently small `κ = 1 + ε`). -/
theorem numerical_bounds_optimal_half :
    (0.190046 : ℝ) < deltaStar (1 / 2) 1 ∧
    deltaStar (1 / 2) 1 < (0.190047 : ℝ) ∧
    (0.586675 : ℝ) < betaStar (1 / 2) 1 ∧
    betaStar (1 / 2) 1 < (0.586676 : ℝ) := by
  have ⟨ha1, ha2⟩ := alpha_rational_bounds
  have ⟨hL1, hL2⟩ := L_decimal_bounds
  have hm1 : (0.2328573 : ℝ) < alpha * (1 - alpha) := by nlinarith
  have hm2 : alpha * (1 - alpha) < (0.2328575 : ℝ) := by nlinarith
  have hden_pos : (0 : ℝ) < ((1 : ℝ) + 1) * (L + 1 / 2) := by linarith
  have hd1' : (0.19004685 : ℝ) < deltaStar (1 / 2) 1 := by
    unfold deltaStar; rw [lt_div_iff₀ hden_pos]; nlinarith
  have hd1 : (0.190046 : ℝ) < deltaStar (1 / 2) 1 := by linarith
  have hd2 : deltaStar (1 / 2) 1 < (0.190047 : ℝ) := by
    unfold deltaStar; rw [div_lt_iff₀ hden_pos]; nlinarith
  refine ⟨hd1, hd2, ?_, ?_⟩
  · unfold betaStar; nlinarith
  · unfold betaStar; nlinarith

/-- Atomic external literature citation (Lagarias 2009, Lemma 2.2(1)):
`‖q α‖ ≥ q^(-13.3) / 1200` for every integer `q ≥ 1`.
This is the SOLE external published theorem needed for the concrete `κ = 13.3` numerical
specialization of Theorem 1; the general parametric Theorem 1 and Propositions 2, 4, 5,
Corollary 3, and Lemma 6 are 100% unconditional. -/
def LagariasIrrationalityMeasure : Prop :=
  IrrationalityMeasure (133 / 10) (1 / 1200)

/-- Concrete specialization of Theorem 1 under Lagarias's Lemma 2.2(1) and `Ψ(1/2)`:
`W(0.0265)` holds and `E(X) ≪ X^(0.6248)`. -/
theorem thm_conditional_saving_lagarias_half
    (hLag : LagariasIrrationalityMeasure) (hpsi : HypPsi (1 / 2)) :
    HypW (0.0265 : ℝ) ∧
    (∃ K > 0, ∀ X : ℝ, 2 ≤ X → (E X : ℝ) ≤ K * X ^ (0.6248 : ℝ)) := by
  have hthm := thm_conditional_saving hLag hpsi (by norm_num)
  have ⟨hd1, _, _, hb2⟩ := numerical_bounds_lagarias_half
  exact ⟨hthm.1 0.0265 (by norm_num) (by linarith), hthm.2.1 0.6248 (by linarith)⟩

/-- Concrete specialization of Theorem 1 under Lagarias's Lemma 2.2(1) and `Ψ(0.35)`:
`W(0.0200)` holds and `E(X) ≪ X^(0.6263)`. -/
theorem thm_conditional_saving_lagarias_035
    (hLag : LagariasIrrationalityMeasure) (hpsi : HypPsi (7 / 20)) :
    HypW (0.0200 : ℝ) ∧
    (∃ K > 0, ∀ X : ℝ, 2 ≤ X → (E X : ℝ) ≤ K * X ^ (0.6263 : ℝ)) := by
  have hthm := thm_conditional_saving hLag hpsi (by norm_num)
  have ⟨hd1, _, _, hb2⟩ := numerical_bounds_lagarias_035
  exact ⟨hthm.1 0.0200 (by norm_num) (by linarith), hthm.2.1 0.6263 (by linarith)⟩

/-- Benchmark specialization of Theorem 1 under hypothetical irrationality exponent `2`
(`∀ ε > 0, ∃ c₀ > 0, IrrationalityMeasure (1 + ε) c₀`) and `Ψ(1/2)`:
`W(0.1900)` holds and `E(X) ≪ X^(0.5867)`. -/
theorem thm_conditional_saving_optimal_kappa
    (hopt : ∀ ε > 0, ∃ c₀ > 0, IrrationalityMeasure (1 + ε) c₀) (hpsi : HypPsi (1 / 2)) :
    HypW (0.1900 : ℝ) ∧
    (∃ K > 0, ∀ X : ℝ, 2 ≤ X → (E X : ℝ) ≤ K * X ^ (0.5867 : ℝ)) := by
  -- Taking ε = 1/10000 suffices since δ*(1/2, 1.0001) > 0.1900 and β*(1/2, 1.0001) < 0.5867!
  obtain ⟨c₀, _, hirr⟩ := hopt (1 / 10000) (by norm_num)
  have hthm := thm_conditional_saving hirr hpsi (by norm_num)
  have ⟨ha1, ha2⟩ := alpha_rational_bounds
  have ⟨hL1, hL2⟩ := L_decimal_bounds
  have ⟨hm1, hm2⟩ := alpha_mul_one_sub_alpha_bounds
  have hden_pos : (0 : ℝ) < ((1 + 1 / 10000 : ℝ) + 1) * (L + 1 / 2) := by linarith
  have hd_gt : (0.1900 : ℝ) < deltaStar (1 / 2) (1 + 1 / 10000) := by
    unfold deltaStar; rw [lt_div_iff₀ hden_pos]; nlinarith
  have hb_lt : betaStar (1 / 2) (1 + 1 / 10000) < (0.5867 : ℝ) := by
    unfold betaStar; nlinarith
  exact ⟨hthm.1 0.1900 (by norm_num) hd_gt, hthm.2.1 0.5867 hb_lt⟩

end ErdosTernaryReduction
