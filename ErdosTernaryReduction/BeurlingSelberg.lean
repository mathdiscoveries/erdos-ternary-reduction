/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosTernaryReduction.Bridge
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Tactic

/-!
# Self-Contained Pure-Kernel Proof of the Beurling–Selberg / Vaaler Extremal Majorant

Proves the Beurling–Selberg extremal trigonometric polynomial approximation (Vaaler 1985;
Montgomery 1994, Chapter 1) completely from scratch in pure-kernel Lean 4 (`0 sorry`,
`0` external hypotheses):

For every degree `H ≥ 1` and every half-open interval `I = [a, b) ⊂ [0, 1)` with
`0 ≤ a < b ≤ 1` and `b - a < 1`, there exist explicit degree-`H` trigonometric polynomials
`S_I^+(x) = ∑_{|h| ≤ H} cPlus(h) e(h x)` and `S_I^-(x) = ∑_{|h| ≤ H} cMinus(h) e(h x)`
such that:
1. `S_I^-(x) ≤ 1_I(x) ≤ S_I^+(x)` for all `x ∈ [0, 1)` (including both endpoints `a` and `b`);
2. `cPlus(0) = (b - a) + 1 / (H + 1)` and `cMinus(0) = (b - a) - 1 / (H + 1)`;
3. `‖cPlus(h)‖ ≤ 1 / (H + 1) + min (b - a) (1 / (π |h|))` and
   `‖cMinus(h)‖ ≤ 1 / (H + 1) + min (b - a) (1 / (π |h|))` for all `1 ≤ |h| ≤ H`.

## Proof Architecture
We construct Vaaler's explicit periodic sawtooth majorant
`vaalerM H t = 1/(2N) + ∑_{h=1}^H [(1/N)(1 - h/N) cos(2πht) - (1/(πh)) J(h/N) sin(2πht)]`
with `N = H + 1` and `J(u) = π u (1 - u) cot(π u) + u ∈ [0, 1]`.
By elementary `h ↦ N - h` symmetry and telescoping trigonometric sums, `g(t) = vaalerM H t - (t - 1/2)`
satisfies `g(0) = 1`, `g(1) = 0`, and `g(k/N) = g'(k/N) = 0` for `k = 1, ..., N - 1`.
Rolle's theorem produces `N - 1` additional zeros `ξ_k ∈ (k/N, (k+1)/N)` of `g'`, giving
`2N - 2 = 2H` distinct zeros of the degree-`H` trigonometric polynomial `g'` on `(0, 1)`.
Converting `g'` to a complex polynomial `Q` of degree `≤ 2H` shows every zero is simple
and no other zero exists in `[0, 1)`, forcing `g'` to alternate sign across consecutive
zeros and hence `g(t) ≥ 0` on all of `[0, 1]`. Combining `vaalerM H (x - b) + vaalerM H (a - x)`
yields both `S_I^+` and `S_I^-` with exact Fourier bounds.
-/

@[expose] public section

namespace ErdosTernaryReduction

open Finset Complex Real Polynomial

/-! ## Section 1: Vaaler's Function `J(u)` and Its `[0, 1]` Bound -/

/-- Vaaler's kernel weight `J(u) = π u (1 - u) cot(π u) + u` for `u ∈ (0, 1)`. -/
noncomputable def vaalerJ (u : ℝ) : ℝ :=
  Real.pi * u * (1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + u

/-- Elementary calculus inequality: `x cos x ≤ sin x` for all `x ∈ [0, π]`. -/
theorem mul_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    x * Real.cos x ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hderiv : ∀ t, HasDerivAt f (t * Real.sin t) t := by
    intro t
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s => s * Real.cos s) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn f (Set.Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      rw [interior_Icc] at ht
      exact mul_nonneg (le_of_lt ht.1) (le_of_lt (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2))
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨hx0, hxpi⟩ hx0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

/-- Vaaler's weight satisfies `0 ≤ J(u) ≤ 1` for every `u ∈ (0, 1)`. -/
theorem vaalerJ_mem_Icc {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 ≤ vaalerJ u ∧ vaalerJ u ≤ 1 := by
  have hpiu0 : 0 < Real.pi * u := mul_pos Real.pi_pos hu0
  have hpiu1 : Real.pi * u < Real.pi := by nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi hpiu0 hpiu1
  unfold vaalerJ
  constructor
  · have hy0 : 0 ≤ Real.pi * (1 - u) := by nlinarith [Real.pi_pos]
    have hypi : Real.pi * (1 - u) ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hle := mul_cos_le_sin hy0 hypi
    have hsin_eq : Real.sin (Real.pi * (1 - u)) = Real.sin (Real.pi * u) := by
      rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.sin_pi_sub]
    have hcos_eq : Real.cos (Real.pi * (1 - u)) = -Real.cos (Real.pi * u) := by
      rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.cos_pi_sub]
    rw [hsin_eq, hcos_eq] at hle
    have hnum : 0 ≤ Real.pi * u * (1 - u) * Real.cos (Real.pi * u) + u * Real.sin (Real.pi * u) := by
      have : Real.pi * u * (1 - u) * Real.cos (Real.pi * u) + u * Real.sin (Real.pi * u) =
          u * (Real.sin (Real.pi * u) - Real.pi * (1 - u) * (-Real.cos (Real.pi * u))) := by ring
      rw [this]
      exact mul_nonneg (le_of_lt hu0) (by linarith)
    have hrew : Real.pi * u * (1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + u =
        (Real.pi * u * (1 - u) * Real.cos (Real.pi * u) + u * Real.sin (Real.pi * u)) /
          Real.sin (Real.pi * u) := by
      field_simp
    rw [hrew]
    exact div_nonneg hnum (le_of_lt hsin_pos)
  · have hle := mul_cos_le_sin (le_of_lt hpiu0) (le_of_lt hpiu1)
    have hnum : Real.pi * u * (1 - u) * Real.cos (Real.pi * u) + u * Real.sin (Real.pi * u) ≤
        Real.sin (Real.pi * u) := by
      have : Real.sin (Real.pi * u) -
            (Real.pi * u * (1 - u) * Real.cos (Real.pi * u) + u * Real.sin (Real.pi * u)) =
          (1 - u) * (Real.sin (Real.pi * u) - Real.pi * u * Real.cos (Real.pi * u)) := by ring
      have hpos : 0 ≤ (1 - u) * (Real.sin (Real.pi * u) - Real.pi * u * Real.cos (Real.pi * u)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hrew : Real.pi * u * (1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + u =
        (Real.pi * u * (1 - u) * Real.cos (Real.pi * u) + u * Real.sin (Real.pi * u)) /
          Real.sin (Real.pi * u) := by
      field_simp
    rw [hrew, div_le_one hsin_pos]
    exact hnum

/-! ## Section 2: Vaaler's Periodic Sawtooth Majorant `vaalerM` and Exact Node Interpolation -/

/-- Vaaler's degree-`H` periodic trigonometric polynomial majorizing the sawtooth function
`t ↦ {t} - 1/2`. -/
noncomputable def vaalerM (H : ℕ) (t : ℝ) : ℝ :=
  let N : ℝ := (H : ℝ) + 1
  1 / (2 * N) +
  ∑ h ∈ Finset.Icc 1 H,
    ((1 / N) * (1 - (h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * t) -
     (1 / (Real.pi * (h : ℝ))) * vaalerJ ((h : ℝ) / N) * Real.sin (2 * Real.pi * (h : ℝ) * t))

/-- Exact derivative of `vaalerM H`. -/
noncomputable def vaalerM_deriv (H : ℕ) (t : ℝ) : ℝ :=
  let N : ℝ := (H : ℝ) + 1
  ∑ h ∈ Finset.Icc 1 H,
    (-(2 * Real.pi * (h : ℝ) / N) * (1 - (h : ℝ) / N) * Real.sin (2 * Real.pi * (h : ℝ) * t) -
     2 * vaalerJ ((h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * t))

theorem hasDerivAt_vaalerM (H : ℕ) (t : ℝ) :
    HasDerivAt (vaalerM H) (vaalerM_deriv H t) t := by
  unfold vaalerM vaalerM_deriv
  set N : ℝ := (H : ℝ) + 1
  have hsum : HasDerivAt
      (fun x => ∑ h ∈ Finset.Icc 1 H,
        ((1 / N) * (1 - (h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * x) -
         (1 / (Real.pi * (h : ℝ))) * vaalerJ ((h : ℝ) / N) * Real.sin (2 * Real.pi * (h : ℝ) * x)))
      (∑ h ∈ Finset.Icc 1 H,
        (-(2 * Real.pi * (h : ℝ) / N) * (1 - (h : ℝ) / N) * Real.sin (2 * Real.pi * (h : ℝ) * t) -
         2 * vaalerJ ((h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * t))) t := by
    refine HasDerivAt.fun_sum fun h hh => ?_
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by rw [Finset.mem_Icc] at hh; omega)
    have hlin : HasDerivAt (fun x => 2 * Real.pi * (h : ℝ) * x) (2 * Real.pi * (h : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (h : ℝ))
    have hcos : HasDerivAt (fun x => Real.cos (2 * Real.pi * (h : ℝ) * x))
        (-Real.sin (2 * Real.pi * (h : ℝ) * t) * (2 * Real.pi * (h : ℝ))) t :=
      (Real.hasDerivAt_cos _).comp t hlin
    have hsin : HasDerivAt (fun x => Real.sin (2 * Real.pi * (h : ℝ) * x))
        (Real.cos (2 * Real.pi * (h : ℝ) * t) * (2 * Real.pi * (h : ℝ))) t :=
      (Real.hasDerivAt_sin _).comp t hlin
    have h1 := hcos.const_mul ((1 / N) * (1 - (h : ℝ) / N))
    have h2 := hsin.const_mul ((1 / (Real.pi * (h : ℝ))) * vaalerJ ((h : ℝ) / N))
    convert h1.sub h2 using 1
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hh_ne : (h : ℝ) ≠ 0 := ne_of_gt hh_pos
    field_simp
  simpa using hsum.const_add (1 / (2 * N))

theorem vaalerM_add_int (H : ℕ) (t : ℝ) (m : ℤ) : vaalerM H (t + (m : ℝ)) = vaalerM H t := by
  unfold vaalerM
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  have harg : 2 * Real.pi * (h : ℝ) * (t + (m : ℝ)) =
      2 * Real.pi * (h : ℝ) * t + ((h : ℤ) * m : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem vaalerM_zero (H : ℕ) : vaalerM H 0 = 1 / 2 := by
  unfold vaalerM
  set N : ℝ := (H : ℝ) + 1
  have hN : N ≠ 0 := by positivity
  simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, sub_zero]
  have hsum : ∑ h ∈ Finset.Icc 1 H, (1 / N) * (1 - (h : ℝ) / N) = (H : ℝ) / (2 * N) := by
    have hsum_h : ∑ h ∈ Finset.Icc 1 H, (h : ℝ) = (H : ℝ) * ((H : ℝ) + 1) / 2 := by
      have hrange : ∑ h ∈ Finset.Icc 1 H, h = ∑ h ∈ Finset.range (H + 1), h := by
        have hs : Finset.range (H + 1) = insert 0 (Finset.Icc 1 H) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hs, Finset.sum_insert (by simp), zero_add]
      have h2 : 2 * ∑ h ∈ Finset.Icc 1 H, h = H * (H + 1) := by
        rw [hrange]
        have := Finset.sum_range_id_mul_two (H + 1)
        simpa [Nat.add_sub_cancel, mul_comm] using this
      have h2r : 2 * ∑ h ∈ Finset.Icc 1 H, (h : ℝ) = (H : ℝ) * ((H : ℝ) + 1) := by
        have hcast := congrArg (Nat.cast (R := ℝ)) h2
        push_cast [Nat.cast_sum] at hcast
        exact hcast
      linarith
    calc ∑ h ∈ Finset.Icc 1 H, (1 / N) * (1 - (h : ℝ) / N)
        = (1 / N) * ∑ h ∈ Finset.Icc 1 H, (1 - (h : ℝ) / N) := by rw [← Finset.mul_sum]
      _ = (1 / N) * ((∑ _h ∈ Finset.Icc 1 H, (1 : ℝ)) - (1 / N) * ∑ h ∈ Finset.Icc 1 H, (h : ℝ)) := by
          congr 1; rw [Finset.sum_sub_distrib]; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
      _ = (1 / N) * ((H : ℝ) - (1 / N) * ((H : ℝ) * N / 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one, hsum_h]
      _ = (H : ℝ) / (2 * N) := by field_simp; ring
  rw [hsum]
  field_simp
  unfold N; ring

/-- Helper: reflection sum over `Icc 1 H` under `h ↦ (H + 1) - h`. -/
private theorem sum_Icc_reflect {α : Type*} [AddCommMonoid α] (H : ℕ) (f : ℕ → α) :
    ∑ h ∈ Finset.Icc 1 H, f (H + 1 - h) = ∑ h ∈ Finset.Icc 1 H, f h := by
  refine Finset.sum_bij (fun h _ => H + 1 - h) ?_ ?_ ?_ ?_
  · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
  · intro h1 hh1 h2 hh2 heq; simp only [Finset.mem_Icc] at hh1 hh2; omega
  · intro h hh
    simp only [Finset.mem_Icc] at hh
    exact ⟨H + 1 - h, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl

/-- Helper: finite cosine orthogonality `∑_{h=1}^H cos(2π h k / (H + 1)) = -1` for `1 ≤ k < H + 1`. -/
private theorem sum_cos_Icc_eq_neg_one (H : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < H + 1) :
    ∑ h ∈ Finset.Icc 1 H, Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))) = -1 := by
  have hsum_e := sum_e_div_eq (M := H + 1) (by omega) (k : ℤ)
  have hndvd : ¬ (((H + 1 : ℕ) : ℤ) ∣ (k : ℤ)) := by
    intro h
    have hd : H + 1 ∣ k := Int.ofNat_dvd.mp h
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hndvd)] at hsum_e
  have hre := congrArg Complex.re hsum_e
  rw [Complex.re_sum, Complex.zero_re] at hre
  have hsplit : Finset.range (H + 1) = insert 0 (Finset.Icc 1 H) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hre
  simp only [Nat.cast_zero, zero_mul, zero_div, e_zero, Complex.one_re, Int.cast_natCast] at hre
  have hcongr : ∑ j ∈ Finset.Icc 1 H, (e ((j : ℝ) * (k : ℝ) / ((H + 1 : ℕ) : ℝ))).re =
      ∑ h ∈ Finset.Icc 1 H, Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [e_re]; congr 1; push_cast; ring
  rw [hcongr] at hre
  linarith

/-- Helper: `∑_{h=1}^H sin(2π h k / (H + 1)) = 0`. -/
private theorem sum_sin_Icc_eq_zero (H k : ℕ) :
    ∑ h ∈ Finset.Icc 1 H, Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))) = 0 := by
  set S := ∑ h ∈ Finset.Icc 1 H, Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / ((H : ℝ) + 1)))
  have href : S = -S := by
    calc S = ∑ h ∈ Finset.Icc 1 H,
            Real.sin (2 * Real.pi * ((H + 1 - h : ℕ) : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))) :=
          (sum_Icc_reflect H _).symm
      _ = ∑ h ∈ Finset.Icc 1 H,
            -Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))) := by
          refine Finset.sum_congr rfl fun h hh => ?_
          rw [Finset.mem_Icc] at hh
          have hsub : ((H + 1 - h : ℕ) : ℝ) = ((H : ℝ) + 1) - (h : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hN : (H : ℝ) + 1 ≠ 0 := by positivity
          have harg : 2 * Real.pi * (((H : ℝ) + 1) - (h : ℝ)) * ((k : ℝ) / ((H : ℝ) + 1)) =
              -(2 * Real.pi * (h : ℝ) * ((k : ℝ) / ((H : ℝ) + 1))) + (k : ℤ) * (2 * Real.pi) := by
            push_cast; field_simp; ring
          rw [hsub, harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
      _ = -S := by rw [Finset.sum_neg_distrib]
  linarith

/-- Helper: `vaalerM_deriv H 0 = -H`. -/
theorem vaalerM_deriv_zero (H : ℕ) : vaalerM_deriv H 0 = -(H : ℝ) := by
  unfold vaalerM_deriv
  set N : ℝ := (H : ℝ) + 1
  have hN : N ≠ 0 := by positivity
  simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_sub]
  -- Split vaalerJ(h/N) = cotPart(h) + h/N; cotPart is odd under h ↦ N - h
  have hcot_zero : ∑ h ∈ Finset.Icc 1 H,
      Real.pi * ((h : ℝ) / N) * (1 - (h : ℝ) / N) *
        (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) = 0 := by
    set S := ∑ h ∈ Finset.Icc 1 H,
      Real.pi * ((h : ℝ) / N) * (1 - (h : ℝ) / N) *
        (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N)))
    have href : S = -S := by
      calc S = ∑ h ∈ Finset.Icc 1 H,
              Real.pi * (((H + 1 - h : ℕ) : ℝ) / N) * (1 - ((H + 1 - h : ℕ) : ℝ) / N) *
                (Real.cos (Real.pi * (((H + 1 - h : ℕ) : ℝ) / N)) /
                  Real.sin (Real.pi * (((H + 1 - h : ℕ) : ℝ) / N))) :=
            (sum_Icc_reflect H _).symm
        _ = ∑ h ∈ Finset.Icc 1 H,
              -(Real.pi * ((h : ℝ) / N) * (1 - (h : ℝ) / N) *
                (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N)))) := by
            refine Finset.sum_congr rfl fun h hh => ?_
            rw [Finset.mem_Icc] at hh
            have hsub : ((H + 1 - h : ℕ) : ℝ) / N = 1 - (h : ℝ) / N := by
              rw [Nat.cast_sub (by omega)]; push_cast; unfold N; field_simp
            rw [hsub]
            have hpi : Real.pi * (1 - (h : ℝ) / N) = Real.pi - Real.pi * ((h : ℝ) / N) := by ring
            rw [hpi, Real.cos_pi_sub, Real.sin_pi_sub]
            ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith
  have hsum_h : ∑ h ∈ Finset.Icc 1 H, (h : ℝ) / N = (H : ℝ) / 2 := by
    have hnat : 2 * ∑ h ∈ Finset.Icc 1 H, h = H * (H + 1) := by
      have hrange : ∑ h ∈ Finset.Icc 1 H, h = ∑ h ∈ Finset.range (H + 1), h := by
        have hs : Finset.range (H + 1) = insert 0 (Finset.Icc 1 H) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hs, Finset.sum_insert (by simp), zero_add]
      rw [hrange]
      simpa [Nat.add_sub_cancel, mul_comm] using Finset.sum_range_id_mul_two (H + 1)
    have hreal : 2 * ∑ h ∈ Finset.Icc 1 H, (h : ℝ) = (H : ℝ) * N := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast [Nat.cast_sum] at hcast
      simpa [N] using hcast
    rw [← Finset.sum_div]
    have h2 : ∑ h ∈ Finset.Icc 1 H, (h : ℝ) = (H : ℝ) * N / 2 := by linarith
    rw [h2]; field_simp
  have hsplit : ∑ h ∈ Finset.Icc 1 H, -(2 * vaalerJ ((h : ℝ) / N)) =
      -2 * (∑ h ∈ Finset.Icc 1 H,
        Real.pi * ((h : ℝ) / N) * (1 - (h : ℝ) / N) *
          (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N)))) -
      2 * (∑ h ∈ Finset.Icc 1 H, (h : ℝ) / N) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    unfold vaalerJ
    rw [Finset.sum_add_distrib]
    ring
  rw [hsplit, hcot_zero, hsum_h]
  ring

/-- Exact derivative interpolation: `vaalerM_deriv H (k / (H + 1)) = 1` for `1 ≤ k < H + 1`. -/
theorem vaalerM_deriv_node (H : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < H + 1) :
    vaalerM_deriv H ((k : ℝ) / ((H : ℝ) + 1)) = 1 := by
  unfold vaalerM_deriv
  set N : ℝ := (H : ℝ) + 1
  have hN : N ≠ 0 := by positivity
  -- Split into three sums: sin-term (= 0), cot-cos-term (= 0), and -2 (h/N) cos-term (= 1)
  have hsin_zero : ∑ h ∈ Finset.Icc 1 H,
      (2 * Real.pi * (h : ℝ) / N) * (1 - (h : ℝ) / N) *
        Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) = 0 := by
    set S := ∑ h ∈ Finset.Icc 1 H,
      (2 * Real.pi * (h : ℝ) / N) * (1 - (h : ℝ) / N) *
        Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))
    have href : S = -S := by
      calc S = ∑ h ∈ Finset.Icc 1 H,
              (2 * Real.pi * ((H + 1 - h : ℕ) : ℝ) / N) * (1 - ((H + 1 - h : ℕ) : ℝ) / N) *
                Real.sin (2 * Real.pi * ((H + 1 - h : ℕ) : ℝ) * ((k : ℝ) / N)) :=
            (sum_Icc_reflect H _).symm
        _ = ∑ h ∈ Finset.Icc 1 H,
              -((2 * Real.pi * (h : ℝ) / N) * (1 - (h : ℝ) / N) *
                Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) := by
            refine Finset.sum_congr rfl fun h hh => ?_
            rw [Finset.mem_Icc] at hh
            have hsub : ((H + 1 - h : ℕ) : ℝ) = N - (h : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; rfl
            rw [hsub]
            have harg : 2 * Real.pi * (N - (h : ℝ)) * ((k : ℝ) / N) =
                -(2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) + (k : ℤ) * (2 * Real.pi) := by
              push_cast; field_simp; ring
            rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
            field_simp; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith
  have hcot_zero : ∑ h ∈ Finset.Icc 1 H,
      Real.pi * ((h : ℝ) / N) * (1 - (h : ℝ) / N) *
        (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
        Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) = 0 := by
    set S := ∑ h ∈ Finset.Icc 1 H,
      Real.pi * ((h : ℝ) / N) * (1 - (h : ℝ) / N) *
        (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
        Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))
    have href : S = -S := by
      calc S = ∑ h ∈ Finset.Icc 1 H,
              Real.pi * (((H + 1 - h : ℕ) : ℝ) / N) * (1 - ((H + 1 - h : ℕ) : ℝ) / N) *
                (Real.cos (Real.pi * (((H + 1 - h : ℕ) : ℝ) / N)) /
                  Real.sin (Real.pi * (((H + 1 - h : ℕ) : ℝ) / N))) *
                Real.cos (2 * Real.pi * ((H + 1 - h : ℕ) : ℝ) * ((k : ℝ) / N)) :=
            (sum_Icc_reflect H _).symm
        _ = ∑ h ∈ Finset.Icc 1 H,
              -(Real.pi * ((h : ℝ) / N) * (1 - (h : ℝ) / N) *
                (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
                Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) := by
            refine Finset.sum_congr rfl fun h hh => ?_
            rw [Finset.mem_Icc] at hh
            have hsub1 : ((H + 1 - h : ℕ) : ℝ) = N - (h : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; rfl
            have hsub2 : ((H + 1 - h : ℕ) : ℝ) / N = 1 - (h : ℝ) / N := by
              rw [hsub1]; field_simp
            rw [hsub2, hsub1]
            have hpi : Real.pi * (1 - (h : ℝ) / N) = Real.pi - Real.pi * ((h : ℝ) / N) := by ring
            have harg : 2 * Real.pi * (N - (h : ℝ)) * ((k : ℝ) / N) =
                -(2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) + (k : ℤ) * (2 * Real.pi) := by
              push_cast; field_simp; ring
            rw [hpi, Real.cos_pi_sub, Real.sin_pi_sub, harg,
                Real.cos_add_int_mul_two_pi, Real.cos_neg]
            ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith
  have hcos_lin : 2 * ∑ h ∈ Finset.Icc 1 H,
      ((h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) = -1 := by
    have href := sum_Icc_reflect H (fun h =>
      ((h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)))
    have hpair : ∑ h ∈ Finset.Icc 1 H,
        (((H + 1 - h : ℕ) : ℝ) / N) * Real.cos (2 * Real.pi * ((H + 1 - h : ℕ) : ℝ) * ((k : ℝ) / N)) =
      ∑ h ∈ Finset.Icc 1 H,
        (1 - (h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) := by
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_Icc] at hh
      have hsub1 : ((H + 1 - h : ℕ) : ℝ) = N - (h : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hsub2 : ((H + 1 - h : ℕ) : ℝ) / N = 1 - (h : ℝ) / N := by
        rw [hsub1]; field_simp
      have harg : 2 * Real.pi * (N - (h : ℝ)) * ((k : ℝ) / N) =
          -(2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) + (k : ℤ) * (2 * Real.pi) := by
        push_cast; field_simp; ring
      rw [hsub2, hsub1, harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have hadd : 2 * ∑ h ∈ Finset.Icc 1 H,
          ((h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) =
        ∑ h ∈ Finset.Icc 1 H, Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) := by
      calc 2 * ∑ h ∈ Finset.Icc 1 H,
              ((h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))
          = (∑ h ∈ Finset.Icc 1 H,
              ((h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) +
            (∑ h ∈ Finset.Icc 1 H,
              (1 - (h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) := by
            rw [← hpair, href]; ring
        _ = ∑ h ∈ Finset.Icc 1 H, Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun h _ => by ring
    rw [hadd, sum_cos_Icc_eq_neg_one H hk1 hkN]
  have hcombine :
      ∑ h ∈ Finset.Icc 1 H,
        (-(2 * Real.pi * (h : ℝ) / N) * (1 - (h : ℝ) / N) *
            Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) -
         2 * vaalerJ ((h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) =
      -(∑ h ∈ Finset.Icc 1 H,
        (2 * Real.pi * (h : ℝ) / N) * (1 - (h : ℝ) / N) *
          Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) -
      2 * (∑ h ∈ Finset.Icc 1 H,
        Real.pi * ((h : ℝ) / N) * (1 - (h : ℝ) / N) *
          (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
          Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) -
      2 * (∑ h ∈ Finset.Icc 1 H,
        ((h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) := by
    unfold vaalerJ
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ => by ring
  rw [hcombine, hsin_zero, hcot_zero, hcos_lin]
  ring

/-- Elementary telescoping trigonometric identity:
`sin θ * (1 + cos(2 k θ) + 2 ∑_{m=1}^{k-1} cos(2 m θ)) = cos θ * sin(2 k θ)`. -/
private theorem sin_mul_cot_sum_identity (θ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Real.sin θ * (1 + Real.cos (2 * (k : ℝ) * θ) +
      2 * ∑ m ∈ Finset.Icc 1 (k - 1), Real.cos (2 * (m : ℝ) * θ)) =
    Real.cos θ * Real.sin (2 * (k : ℝ) * θ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Nat.cast_one, mul_one, Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
               Finset.sum_empty, mul_zero, add_zero]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    ring
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [Nat.add_sub_cancel]
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hdiff : Real.sin θ * (Real.cos (2 * ((m + 1 : ℕ) : ℝ) * θ) + Real.cos (2 * (m : ℝ) * θ)) =
        Real.cos θ * (Real.sin (2 * ((m + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (m : ℝ) * θ)) := by
      have h1 : 2 * ((m + 1 : ℕ) : ℝ) * θ = (2 * (m : ℝ) + 1) * θ + θ := by push_cast; ring
      have h2 : 2 * (m : ℝ) * θ = (2 * (m : ℝ) + 1) * θ - θ := by ring
      rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
      ring
    linarith

/-- Exact value interpolation: `vaalerM H (k / (H + 1)) = k / (H + 1) - 1 / 2` for `1 ≤ k < H + 1`. -/
theorem vaalerM_node (H : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < H + 1) :
    vaalerM H ((k : ℝ) / ((H : ℝ) + 1)) = (k : ℝ) / ((H : ℝ) + 1) - 1 / 2 := by
  unfold vaalerM
  set N : ℝ := (H : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hN : N ≠ 0 := ne_of_gt hN_pos
  -- Part 1: The Fejér part equals (1/(2N)) * (fejerKernel H (k/N)).re = 0!
  have hfejer_zero : 1 / (2 * N) +
      ∑ h ∈ Finset.Icc 1 H, (1 / N) * (1 - (h : ℝ) / N) *
        Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) = 0 := by
    have hfk : (fejerKernel H ((k : ℝ) / N)).re = 0 := by
      rw [fejerKernel_eq_ofReal, Complex.ofReal_re]
      have hsum_dir : ∑ j ∈ Finset.range (H + 1), e ((j : ℝ) * ((k : ℝ) / N)) = 0 := by
        have h := sum_e_div_eq (M := H + 1) (by omega) (k : ℤ)
        have hndvd : ¬ (((H + 1 : ℕ) : ℤ) ∣ (k : ℤ)) := by
          intro hd; have := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hd); omega
        rw [ite_eq_right_iff.mpr (fun hd => absurd hd hndvd)] at h
        convert h using 2 with j
        congr 1; unfold N; push_cast; ring
      rw [hsum_dir, norm_zero, zero_pow two_ne_zero, zero_div]
    -- Relate (fejerKernel H x).re to 1 + 2 ∑_{h=1}^H (1 - h/N) cos(2π h x)
    have hfold : (fejerKernel H ((k : ℝ) / N)).re =
        1 + 2 * ∑ h ∈ Finset.Icc 1 H, (1 - (h : ℝ) / N) *
          Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) := by
      rw [fejerKernel_re_eq_sum]
      let f : ℤ → ℝ := fun h =>
        (1 - (|h| : ℝ) / N) * Real.cos (2 * Real.pi * ((h : ℝ) * ((k : ℝ) / N)))
      have hfeven : ∀ h : ℤ, f (-h) = f h := fun h => by
        simp only [f, abs_neg, Int.cast_neg, neg_mul, mul_neg, Real.cos_neg]
      have hf0 : f 0 = 1 := by simp [f]
      have hsplit : Finset.Icc (-(H : ℤ)) (H : ℤ) =
          {0} ∪ (Finset.Icc (1 : ℤ) (H : ℤ) ∪ (Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h)) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          rcases lt_trichotomy z 0 with hlt | rfl | hgt
          · right; right; exact ⟨-z, ⟨by omega, by omega⟩, by omega⟩
          · left; rfl
          · right; left; exact ⟨by omega, h2⟩
        · rintro (rfl | ⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
      have hdisj1 : Disjoint ({0} : Finset ℤ)
          (Finset.Icc (1 : ℤ) (H : ℤ) ∪ (Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h)) := by
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
        rintro (⟨h1, _⟩ | ⟨y, ⟨h1, _⟩, hy⟩) <;> omega
      have hdisj2 : Disjoint (Finset.Icc (1 : ℤ) (H : ℤ))
          ((Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_Icc] at hz1
        simp only [Finset.mem_image, Finset.mem_Icc] at hz2
        rcases hz2 with ⟨y, ⟨hy1, _⟩, rfl⟩; omega
      have hpos : (Finset.Icc (1 : ℤ) (H : ℤ)) = (Finset.Icc 1 H).map ⟨Nat.cast, Nat.cast_injective⟩ := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨z.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
        · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
      change ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f h = _
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, hf0,
          Finset.sum_image (fun _ _ _ _ heq => neg_injective heq)]
      simp_rw [hfeven]
      rw [hpos, Finset.sum_map]
      have habs_nat : ∀ x : ℕ, |(x : ℝ)| = (x : ℝ) := fun x => abs_of_nonneg (Nat.cast_nonneg x)
      simp only [Function.Embedding.coeFn_mk, f, Int.cast_natCast, mul_assoc]
      simp_rw [habs_nat]
      ring
    have hcalc : 1 / (2 * N) +
        ∑ h ∈ Finset.Icc 1 H, (1 / N) * (1 - (h : ℝ) / N) *
          Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) =
        (1 / (2 * N)) * (fejerKernel H ((k : ℝ) / N)).re := by
      rw [hfold]
      set S0 : ℝ := ∑ h ∈ Finset.Icc 1 H, (1 - (h : ℝ) / N) *
          Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))
      have h1 : (1 / (2 * N)) * (1 + 2 * S0) = 1 / (2 * N) + (1 / N) * S0 := by
        field_simp
      rw [h1]
      unfold S0
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [hcalc, hfk, mul_zero]
  -- Part 2: Evaluate the Vaaler sin sum = (k/N) - 1/2
  have hcot_sin_sum :
      ∑ h ∈ Finset.Icc 1 H,
        (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
          Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) =
      N - 2 * (k : ℝ) := by
    have hterm : ∀ h ∈ Finset.Icc 1 H,
        (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
          Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) =
        1 + Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) +
          2 * ∑ m ∈ Finset.Icc 1 (k - 1),
            Real.cos (2 * Real.pi * (h : ℝ) * ((m : ℝ) / N)) := by
      intro h hh
      rw [Finset.mem_Icc] at hh
      have hθ0 : 0 < Real.pi * ((h : ℝ) / N) := by
        have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
        exact mul_pos Real.pi_pos (div_pos hhpos hN_pos)
      have hθpi : Real.pi * ((h : ℝ) / N) < Real.pi := by
        have hhlt : (h : ℝ) < N := by unfold N; exact_mod_cast (show h < H + 1 by omega)
        have hdiv : (h : ℝ) / N < 1 := (div_lt_one hN_pos).mpr hhlt
        nlinarith [Real.pi_pos]
      have hsin_ne : Real.sin (Real.pi * ((h : ℝ) / N)) ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi)
      have hid := sin_mul_cot_sum_identity (Real.pi * ((h : ℝ) / N)) k hk1
      have harg_k : 2 * (k : ℝ) * (Real.pi * ((h : ℝ) / N)) =
          2 * Real.pi * (h : ℝ) * ((k : ℝ) / N) := by ring
      have harg_m : ∀ m : ℕ, 2 * (m : ℝ) * (Real.pi * ((h : ℝ) / N)) =
          2 * Real.pi * (h : ℝ) * ((m : ℝ) / N) := fun m => by ring
      simp_rw [harg_k, harg_m] at hid
      rw [div_mul_eq_mul_div, div_eq_iff hsin_ne]
      linear_combination -hid
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one, sum_cos_Icc_eq_neg_one H hk1 hkN,
        ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ m ∈ Finset.Icc 1 (k - 1),
        ∑ h ∈ Finset.Icc 1 H, Real.cos (2 * Real.pi * (h : ℝ) * ((m : ℝ) / N)) =
        -((k - 1 : ℕ) : ℝ) := by
      have hcon : ∀ m ∈ Finset.Icc 1 (k - 1),
          ∑ h ∈ Finset.Icc 1 H, Real.cos (2 * Real.pi * (h : ℝ) * ((m : ℝ) / N)) = -1 := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        exact sum_cos_Icc_eq_neg_one H hm.1 (by omega)
      rw [Finset.sum_congr rfl hcon, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul]
      ring
    rw [hinner]
    have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
    rw [hksub]
    unfold N; ring
  -- Pair (1 - h/N) with (1 - (N - h)/N) using even symmetry of cot * sin
  have hweighted : 2 * ∑ h ∈ Finset.Icc 1 H,
      (1 - (h : ℝ) / N) *
        (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
        Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) = N - 2 * (k : ℝ) := by
    have href := sum_Icc_reflect H (fun h =>
      (1 - (h : ℝ) / N) *
        (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
        Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)))
    have hpair : ∑ h ∈ Finset.Icc 1 H,
        (1 - ((H + 1 - h : ℕ) : ℝ) / N) *
          (Real.cos (Real.pi * (((H + 1 - h : ℕ) : ℝ) / N)) /
            Real.sin (Real.pi * (((H + 1 - h : ℕ) : ℝ) / N))) *
          Real.sin (2 * Real.pi * ((H + 1 - h : ℕ) : ℝ) * ((k : ℝ) / N)) =
      ∑ h ∈ Finset.Icc 1 H,
        ((h : ℝ) / N) *
          (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
          Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) := by
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_Icc] at hh
      have hsub1 : ((H + 1 - h : ℕ) : ℝ) = N - (h : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hsub2 : ((H + 1 - h : ℕ) : ℝ) / N = 1 - (h : ℝ) / N := by
        rw [hsub1]; field_simp
      rw [hsub2, hsub1]
      have hpi : Real.pi * (1 - (h : ℝ) / N) = Real.pi - Real.pi * ((h : ℝ) / N) := by ring
      have harg : 2 * Real.pi * (N - (h : ℝ)) * ((k : ℝ) / N) =
          -(2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) + (k : ℤ) * (2 * Real.pi) := by
        push_cast; field_simp; ring
      rw [hpi, Real.cos_pi_sub, Real.sin_pi_sub, harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
      ring
    calc 2 * ∑ h ∈ Finset.Icc 1 H,
            (1 - (h : ℝ) / N) *
              (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
              Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))
        = (∑ h ∈ Finset.Icc 1 H,
            (1 - (h : ℝ) / N) *
              (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
              Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) +
          (∑ h ∈ Finset.Icc 1 H,
            ((h : ℝ) / N) *
              (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
              Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) := by
          rw [← hpair, href]; ring
      _ = ∑ h ∈ Finset.Icc 1 H,
            (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
              Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h _ => by ring
      _ = N - 2 * (k : ℝ) := hcot_sin_sum
  -- Combine Fejér (= 0) + Vaaler sin sum
  have hsplit : 1 / (2 * N) +
      ∑ h ∈ Finset.Icc 1 H,
        ((1 / N) * (1 - (h : ℝ) / N) * Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) -
         (1 / (Real.pi * (h : ℝ))) * vaalerJ ((h : ℝ) / N) *
           Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) =
      (1 / (2 * N) +
        ∑ h ∈ Finset.Icc 1 H, (1 / N) * (1 - (h : ℝ) / N) *
          Real.cos (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N))) -
      (1 / N) * ∑ h ∈ Finset.Icc 1 H,
        (1 - (h : ℝ) / N) *
          (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
          Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) -
      (1 / (Real.pi * N)) * ∑ h ∈ Finset.Icc 1 H,
        Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) := by
    rw [Finset.sum_sub_distrib]
    have hsin_split : ∑ h ∈ Finset.Icc 1 H,
          (1 / (Real.pi * (h : ℝ))) * vaalerJ ((h : ℝ) / N) *
            Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) =
        (1 / N) * ∑ h ∈ Finset.Icc 1 H,
          (1 - (h : ℝ) / N) *
            (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
            Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) +
        (1 / (Real.pi * N)) * ∑ h ∈ Finset.Icc 1 H,
          Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_Icc] at hh
      have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      unfold vaalerJ
      field_simp
    rw [hsin_split]; ring
  rw [hsplit, hfejer_zero, sum_sin_Icc_eq_zero H k]
  have hwt : ∑ h ∈ Finset.Icc 1 H,
      (1 - (h : ℝ) / N) *
        (Real.cos (Real.pi * ((h : ℝ) / N)) / Real.sin (Real.pi * ((h : ℝ) / N))) *
        Real.sin (2 * Real.pi * (h : ℝ) * ((k : ℝ) / N)) = (N - 2 * (k : ℝ)) / 2 := by
    linarith
  rw [hwt]
  field_simp
  ring

/-! ## Section 3: Root-Multiplicity Bound on Degree-`H` Trigonometric Polynomials -/

/-- The additive character `t ↦ e(t)` is injective on `[0, 1)`. -/
theorem e_injOn_Ico : Set.InjOn e (Set.Ico (0 : ℝ) 1) := by
  intro t1 ht1 t2 ht2 heq
  have h1 : e (t1 - t2) = 1 := by
    rw [sub_eq_add_neg, e_add, e_neg, heq]
    have : e t2 * starRingEnd ℂ (e t2) = ((Complex.normSq (e t2) : ℝ) : ℂ) := Complex.mul_conj _
    rw [this, Complex.normSq_eq_norm_sq, norm_e]; simp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
  have hne0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiffC : ((t1 - t2 : ℝ) : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ hne0
    calc (2 * Real.pi * Complex.I) * ((t1 - t2 : ℝ) : ℂ)
        = ((2 * Real.pi * (t1 - t2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
      _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
  have hdiff : t1 - t2 = (m : ℝ) := by exact_mod_cast hdiffC
  have hm_lt : (m : ℝ) < 1 := by linarith [ht1.2, ht2.1]
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith [ht1.1, ht2.2]
  have hm0 : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast hm_lt
    have h2' : -1 < m := by exact_mod_cast hm_gt
    omega
  rw [hm0, Int.cast_zero] at hdiff
  linarith

/-- If `Q ≠ 0` over `ℂ` vanishes with its derivative at `z`, then `2 ≤ Q.rootMultiplicity z`. -/
private theorem two_le_rootMultiplicity_of_deriv_eq_zero {Q : Polynomial ℂ} (hQ : Q ≠ 0) {z : ℂ}
    (hz : Q.eval z = 0) (hd : Q.derivative.eval z = 0) :
    2 ≤ Q.rootMultiplicity z := by
  have hdvd1 : (X - C z) ∣ Q := Polynomial.dvd_iff_isRoot.mpr hz
  obtain ⟨R, rfl⟩ := hdvd1
  have hR0 : R ≠ 0 := right_ne_zero_of_mul hQ
  have hderiv : ((X - C z) * R).derivative = R + (X - C z) * R.derivative := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul]
  rw [hderiv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
  have hdvd2 : (X - C z) ∣ R := Polynomial.dvd_iff_isRoot.mpr hd
  obtain ⟨S, rfl⟩ := hdvd2
  rw [Polynomial.le_rootMultiplicity_iff hQ]
  refine ⟨S, ?_⟩
  ring

/-- Every real trigonometric polynomial `P(t) = a₀ + ∑_{h=1}^H (a_h cos(2πht) + b_h sin(2πht))`
with `a₀ ≠ 0` satisfies the multiplicity-weighted zero bound on `[0, 1)`:
`∑_{t ∈ S} (if deriv P t = 0 then 2 else 1) ≤ 2 * H` for every finite zero set `S ⊂ [0, 1)`. -/
private theorem trigPoly_zero_multiplicity_le (H : ℕ) (a0 : ℝ) (ha0 : a0 ≠ 0)
    (a b : ℕ → ℝ) (S : Finset ℝ)
    (hS_sub : ∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) 1)
    (P : ℝ → ℝ)
    (hP : ∀ t, P t = a0 + ∑ h ∈ Finset.Icc 1 H,
      (a h * Real.cos (2 * Real.pi * (h : ℝ) * t) + b h * Real.sin (2 * Real.pi * (h : ℝ) * t)))
    (hzeros : ∀ t ∈ S, P t = 0) :
    ∑ t ∈ S, (if deriv P t = 0 then 2 else 1) ≤ 2 * H := by
  -- Express P(t) as ∑_{m=0}^{2H} c_m e((m - H) t) so Q(e(t)) = e(H t) * P(t)
  let c : ℤ → ℂ := fun h =>
    if h = 0 then (a0 : ℂ)
    else if 0 < h then ((a h.toNat : ℂ) - Complex.I * (b h.toNat : ℂ)) / 2
    else ((a (-h).toNat : ℂ) + Complex.I * (b (-h).toNat : ℂ)) / 2
  let Q : Polynomial ℂ :=
    ∑ m ∈ Finset.range (2 * H + 1), Polynomial.C (c ((m : ℤ) - (H : ℤ))) * Polynomial.X ^ m
  have hQ_deg : Q.natDegree ≤ 2 * H := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun m hm => ?_⟩
    rw [Finset.mem_range] at hm
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    omega
  have hQ_coeff_H : Q.coeff H = (a0 : ℂ) := by
    unfold Q
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single H]
    · simp [c]
    · intro m _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h => absurd h hne.symm), mul_zero]
    · intro hnot
      exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hQ_coeff_H
    exact ha0 (Complex.ofReal_eq_zero.mp hQ_coeff_H.symm)
  -- Check Q.eval (e t) = e (H t) * (P t : ℂ) for all t : ℝ
  have hQ_eval : ∀ t : ℝ, Q.eval (e t) = e ((H : ℝ) * t) * (P t : ℂ) := by
    intro t
    have hP_exp : (P t : ℂ) =
        ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), c h * e ((h : ℝ) * t) := by
      rw [hP t]
      have hsplit : Finset.Icc (-(H : ℤ)) (H : ℤ) =
          {0} ∪ (Finset.Icc (1 : ℤ) (H : ℤ) ∪ (Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h)) := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          rcases lt_trichotomy z 0 with hlt | rfl | hgt
          · right; right; exact ⟨-z, ⟨by omega, by omega⟩, by omega⟩
          · left; rfl
          · right; left; exact ⟨by omega, h2⟩
        · rintro (rfl | ⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
      have hdisj1 : Disjoint ({0} : Finset ℤ)
          (Finset.Icc (1 : ℤ) (H : ℤ) ∪ (Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h)) := by
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
        rintro (⟨h1, _⟩ | ⟨y, ⟨h1, _⟩, hy⟩) <;> omega
      have hdisj2 : Disjoint (Finset.Icc (1 : ℤ) (H : ℤ))
          ((Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h)) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_Icc] at hz1
        simp only [Finset.mem_image, Finset.mem_Icc] at hz2
        rcases hz2 with ⟨y, ⟨hy1, _⟩, rfl⟩; omega
      have hpos : (Finset.Icc (1 : ℤ) (H : ℤ)) = (Finset.Icc 1 H).map ⟨Nat.cast, Nat.cast_injective⟩ := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨z.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
        · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
          Finset.sum_image (fun _ _ _ _ heq => neg_injective heq), ← Finset.sum_add_distrib,
          hpos, Finset.sum_map]
      simp only [c, ↓reduceIte, Int.cast_zero, zero_mul, e_zero, mul_one,
                 Complex.ofReal_add, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_Icc] at hh
      have hh_pos : (0 : ℤ) < (h : ℤ) := by omega
      have hh_ne : (h : ℤ) ≠ 0 := by omega
      have hneg_ne : -(h : ℤ) ≠ 0 := by omega
      have hneg_not_pos : ¬ ((0 : ℤ) < -(h : ℤ)) := by omega
      simp only [Function.Embedding.coeFn_mk, hh_ne, hh_pos, hneg_ne, hneg_not_pos,
                 ↓reduceIte, neg_neg, Int.toNat_natCast, Int.cast_neg, Int.cast_natCast, neg_mul]
      have hsum_e : ((a h : ℂ) - Complex.I * (b h : ℂ)) / 2 * e ((h : ℝ) * t) +
            ((a h : ℂ) + Complex.I * (b h : ℂ)) / 2 * e (-((h : ℝ) * t)) =
          (a h : ℂ) * ((e ((h : ℝ) * t) + e (-((h : ℝ) * t))) / 2) +
          (b h : ℂ) * ((e ((h : ℝ) * t) - e (-((h : ℝ) * t))) / (2 * Complex.I)) := by
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        field_simp
        linear_combination (b h : ℂ) * (e ((h : ℝ) * t) - e (-((h : ℝ) * t))) * (-hI2)
      rw [hsum_e, e_add_e_neg, e_sub_e_neg]
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      push_cast
      field_simp
    rw [hP_exp, Finset.mul_sum]
    unfold Q
    rw [Polynomial.eval_finsetSum]
    have he_pow : ∀ n : ℕ, (e t) ^ n = e ((n : ℝ) * t) := by
      intro n
      induction n with
      | zero => simp [e_zero]
      | succ n ih => rw [pow_succ, ih, ← e_add]; congr 1; push_cast; ring
    refine Finset.sum_bij (fun m _ => (m : ℤ) - (H : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
    · intro m1 _ m2 _ heq; omega
    · intro h hh
      rw [Finset.mem_Icc] at hh
      refine ⟨(h + (H : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      have : ((h + (H : ℤ)).toNat : ℤ) = h + (H : ℤ) := Int.toNat_of_nonneg (by omega)
      omega
    · intro m _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          he_pow m, mul_left_comm, ← e_add]
      congr 2; push_cast; ring
  -- Differentiate both sides to link deriv P t = 0 with Q.derivative.eval (e t) = 0
  have hP_diff : ∀ t, DifferentiableAt ℝ P t := by
    intro t
    have hfun : P = fun x => a0 + ∑ h ∈ Finset.Icc 1 H,
        (a h * Real.cos (2 * Real.pi * (h : ℝ) * x) + b h * Real.sin (2 * Real.pi * (h : ℝ) * x)) :=
      funext hP
    rw [hfun]
    fun_prop
  have hderiv_link : ∀ t : ℝ, P t = 0 → deriv P t = 0 → Q.derivative.eval (e t) = 0 := by
    intro t hPt hdPt
    -- Compute HasDerivAt of (fun x => Q.eval (e x)) at t in two ways
    have he_deriv : HasDerivAt e (2 * Real.pi * Complex.I * e t) t := by
      unfold e
      have hlin : HasDerivAt (fun x : ℝ => ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
        have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
        simpa using h1.ofReal_comp.mul_const Complex.I
      have hexp := hlin.cexp
      convert hexp using 1
      push_cast; ring
    have he_pow_deriv : ∀ n : ℕ, HasDerivAt (fun x : ℝ => (e x) ^ n)
        ((n : ℂ) * (e t) ^ (n - 1) * (2 * Real.pi * Complex.I * e t)) t := by
      intro n
      induction n with
      | zero => simpa using hasDerivAt_const t (1 : ℂ)
      | succ k ih =>
        have hmul := ih.mul he_deriv
        have hfun : (fun x : ℝ => (e x) ^ (k + 1)) = fun x : ℝ => (e x) ^ k * e x := by
          ext x; exact pow_succ (e x) k
        rw [hfun]
        convert hmul using 1
        cases k with
        | zero => simp
        | succ j => simp only [Nat.add_sub_cancel]; push_cast; rw [pow_succ]; ring
    have hLHS : HasDerivAt (fun x : ℝ => Q.eval (e x))
        (Q.derivative.eval (e t) * (2 * Real.pi * Complex.I * e t)) t := by
      have hterm : ∀ m ∈ Finset.range (2 * H + 1),
          HasDerivAt (fun x : ℝ => (Polynomial.C (c ((m : ℤ) - (H : ℤ))) * Polynomial.X ^ m).eval (e x))
            (((Polynomial.C (c ((m : ℤ) - (H : ℤ))) * Polynomial.X ^ m).derivative.eval (e t)) *
              (2 * Real.pi * Complex.I * e t)) t := by
        intro m _
        have hfun : (fun x : ℝ => (Polynomial.C (c ((m : ℤ) - (H : ℤ))) * Polynomial.X ^ m).eval (e x)) =
            fun x : ℝ => c ((m : ℤ) - (H : ℤ)) * (e x) ^ m := by
          ext x; simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [hfun]
        have hd := (he_pow_deriv m).const_mul (c ((m : ℤ) - (H : ℤ)))
        convert hd using 1
        rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
        ring
      have hsum := HasDerivAt.fun_sum hterm
      convert hsum using 1
      · ext x; simp [Q, Polynomial.eval_finsetSum]
      · rw [show Q.derivative = ∑ m ∈ Finset.range (2 * H + 1),
            (Polynomial.C (c ((m : ℤ) - (H : ℤ))) * Polynomial.X ^ m).derivative by
              simp [Q],
            Polynomial.eval_finsetSum, Finset.sum_mul]
    have heH_deriv : HasDerivAt (fun x : ℝ => e ((H : ℝ) * x))
        (2 * Real.pi * Complex.I * (H : ℂ) * e ((H : ℝ) * t)) t := by
      have hfun : (fun x : ℝ => e ((H : ℝ) * x)) =
          fun x : ℝ => Complex.exp (((2 * Real.pi * (H : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
        ext x; unfold e; congr 2; push_cast; ring
      rw [hfun]
      have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (H : ℝ) * x) (2 * Real.pi * (H : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (H : ℝ))
      have hl : HasDerivAt (fun x : ℝ => ((2 * Real.pi * (H : ℝ) * x : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi * (H : ℝ) : ℝ) : ℂ) * Complex.I) t := by
        simpa using h1.ofReal_comp.mul_const Complex.I
      convert hl.cexp using 1
      unfold e; push_cast; ring
    have hP_c : HasDerivAt (fun x : ℝ => (P x : ℂ)) ((deriv P t : ℝ) : ℂ) t :=
      (hP_diff t).hasDerivAt.ofReal_comp
    have hRHS : HasDerivAt (fun x : ℝ => e ((H : ℝ) * x) * (P x : ℂ))
        ((2 * Real.pi * Complex.I * (H : ℂ) * e ((H : ℝ) * t)) * (P t : ℂ) +
          e ((H : ℝ) * t) * ((deriv P t : ℝ) : ℂ)) t :=
      heH_deriv.mul hP_c
    have hRHS' : HasDerivAt (fun x : ℝ => Q.eval (e x))
        ((2 * Real.pi * Complex.I * (H : ℂ) * e ((H : ℝ) * t)) * (P t : ℂ) +
          e ((H : ℝ) * t) * ((deriv P t : ℝ) : ℂ)) t := by
      convert hRHS using 1; exact funext hQ_eval
    have heq := hLHS.unique hRHS'
    rw [hPt, hdPt, Complex.ofReal_zero, mul_zero, mul_zero, add_zero] at heq
    have hfac_ne : 2 * Real.pi * Complex.I * e t ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp heq).resolve_right hfac_ne
  -- Sum root multiplicities over S.image e
  have hmult_le : ∀ t ∈ S, (if deriv P t = 0 then 2 else 1) ≤ Q.rootMultiplicity (e t) := by
    intro t ht
    have hPt := hzeros t ht
    have hQz : Q.eval (e t) = 0 := by rw [hQ_eval, hPt, Complex.ofReal_zero, mul_zero]
    split_ifs with hd
    · exact two_le_rootMultiplicity_of_deriv_eq_zero hQ_ne hQz (hderiv_link t hPt hd)
    · exact (Polynomial.rootMultiplicity_pos hQ_ne).mpr hQz
  have hsum_le : ∑ t ∈ S, (if deriv P t = 0 then 2 else 1) ≤
      ∑ z ∈ S.image e, Q.rootMultiplicity z := by
    rw [Finset.sum_image (fun t1 ht1 t2 ht2 heq =>
      e_injOn_Ico (hS_sub t1 ht1) (hS_sub t2 ht2) heq)]
    exact Finset.sum_le_sum hmult_le
  have hroots_le : ∑ z ∈ S.image e, Q.rootMultiplicity z ≤ Q.roots.card := by
    have hcnt : ∀ z ∈ S.image e, Q.rootMultiplicity z = Multiset.count z Q.roots :=
      fun z _ => (Polynomial.count_roots Q (a := z)).symm
    rw [Finset.sum_congr rfl hcnt]
    -- Multiset.sum_count_le_card: ∑ z ∈ T, count z M ≤ card M
    have hsub : (S.image e).val.bind (fun z => Multiset.replicate (Multiset.count z Q.roots) z) ≤
        Q.roots := by
      rw [Multiset.le_iff_count]
      intro a
      rw [Multiset.count_bind]
      by_cases ha : a ∈ S.image e
      · have hsum_eq : (Multiset.map (fun z => Multiset.count a
            (Multiset.replicate (Multiset.count z Q.roots) z)) (S.image e).val).sum =
            Multiset.count a Q.roots := by
          have : ∑ z ∈ S.image e, Multiset.count a (Multiset.replicate (Multiset.count z Q.roots) z) =
              Multiset.count a Q.roots := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro z _ hza; rw [Multiset.count_replicate, ite_eq_right_iff.mpr (fun h => absurd h hza)]
            · intro hnot; exact absurd ha hnot
          exact this
        exact le_of_eq hsum_eq
      · have hzero : (Multiset.map (fun z => Multiset.count a
            (Multiset.replicate (Multiset.count z Q.roots) z)) (S.image e).val).sum = 0 := by
          have : ∑ z ∈ S.image e, Multiset.count a (Multiset.replicate (Multiset.count z Q.roots) z) = 0 := by
            apply Finset.sum_eq_zero
            intro z hz
            have hza : z ≠ a := fun h => ha (h ▸ hz)
            rw [Multiset.count_replicate, ite_eq_right_iff.mpr (fun h => absurd h hza)]
          exact this
        rw [hzero]; exact Nat.zero_le _
    have hcard := Multiset.card_le_card hsub
    rw [Multiset.card_bind] at hcard
    have hmap : Multiset.map (Multiset.card ∘ fun z => Multiset.replicate (Multiset.count z Q.roots) z)
        (S.image e).val = Multiset.map (fun z => Multiset.count z Q.roots) (S.image e).val := by
      congr 1; ext z; exact Multiset.card_replicate _ _
    rw [hmap] at hcard
    exact hcard
  exact le_trans hsum_le (le_trans hroots_le (le_trans (Polynomial.card_roots' Q) hQ_deg))

/-! ## Section 4: Nonnegativity of `vaalerM H t - (t - 1/2)` on `[0, 1]` -/

/-- Sign preservation on an open interval with no zeros of a continuous function. -/
private theorem sign_const_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (_hab : a < b)
    (hcont : ContinuousOn f (Set.Ioo a b)) (hnozero : ∀ t ∈ Set.Ioo a b, f t ≠ 0)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {t0 : ℝ} (ht0 : t0 ∈ Set.Ioo a b) (hpos : 0 < s * f t0) :
    ∀ t ∈ Set.Ioo a b, 0 < s * f t := by
  intro t ht
  by_contra hle
  push Not at hle
  have hne : s * f t ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) (hnozero t ht)
  have hlt : s * f t < 0 := lt_of_le_of_ne hle hne
  rcases lt_trichotomy t t0 with h1 | rfl | h2
  · have hsub : Set.Icc t t0 ⊆ Set.Ioo a b := fun x hx => ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 ht0.2⟩
    have hcont' : ContinuousOn (fun x => s * f x) (Set.Icc t t0) :=
      continuousOn_const.mul (hcont.mono hsub)
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (le_of_lt h1) hcont' ⟨le_of_lt hlt, le_of_lt hpos⟩
    have hfc0 : f c = 0 := (mul_eq_zero.mp hfc).resolve_left (by rcases hs with rfl | rfl <;> norm_num)
    exact hnozero c (hsub hc) hfc0
  · linarith
  · have hsub : Set.Icc t0 t ⊆ Set.Ioo a b := fun x hx => ⟨lt_of_lt_of_le ht0.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩
    have hcont' : ContinuousOn (fun x => s * f x) (Set.Icc t0 t) :=
      continuousOn_const.mul (hcont.mono hsub)
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' (le_of_lt h2) hcont' ⟨le_of_lt hlt, le_of_lt hpos⟩
    have hfc0 : f c = 0 := (mul_eq_zero.mp hfc).resolve_left (by rcases hs with rfl | rfl <;> norm_num)
    exact hnozero c (hsub hc) hfc0

/-- Key Theorem: Vaaler's polynomial majorizes the linear sawtooth on `[0, 1]`:
`t - 1/2 ≤ vaalerM H t` for all `H ≥ 1` and all `t ∈ [0, 1]`. -/
theorem vaalerM_ge_sawtooth {H : ℕ} (hH : 1 ≤ H) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t - 1 / 2 ≤ vaalerM H t := by
  set N : ℝ := (H : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let g : ℝ → ℝ := fun x => vaalerM H x - (x - 1 / 2)
  let P : ℝ → ℝ := fun x => vaalerM_deriv H x - 1
  have hg_deriv : ∀ x, HasDerivAt g (P x) x := by
    intro x
    have h1 := hasDerivAt_vaalerM H x
    have h2 : HasDerivAt (fun y : ℝ => y - 1 / 2) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
    exact h1.sub h2
  have hP_cont : Continuous P := by
    unfold P vaalerM_deriv
    fun_prop
  have hP_diff : ∀ x, DifferentiableAt ℝ P x := by
    intro x
    unfold P vaalerM_deriv
    fun_prop
  -- Boundary and node values of g and P
  have hg0 : g 0 = 1 := by simp [g, vaalerM_zero]; ring
  have hg1 : g 1 = 0 := by
    have hper : vaalerM H 1 = vaalerM H 0 := by simpa using vaalerM_add_int H 0 1
    simp [g, hper, vaalerM_zero]; ring
  have hP0 : P 0 = -N := by simp [P, vaalerM_deriv_zero, N]; ring
  have hg_node : ∀ k : ℕ, 1 ≤ k → k ≤ H → g ((k : ℝ) / N) = 0 := fun k hk1 hkH => by
    simp only [g, N, vaalerM_node H hk1 (by omega : k < H + 1)]; ring
  have hP_node : ∀ k : ℕ, 1 ≤ k → k ≤ H → P ((k : ℝ) / N) = 0 := fun k hk1 hkH => by
    simp only [P, N, vaalerM_deriv_node H hk1 (by omega : k < H + 1)]; ring
  -- Rolle's theorem on each [k/N, (k+1)/N] for k = 1, ..., H produces ξ k ∈ (k/N, (k+1)/N)
  have hrolle : ∀ k : ℕ, 1 ≤ k → k ≤ H →
      ∃ ξ ∈ Set.Ioo ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N), P ξ = 0 := by
    intro k hk1 hkH
    have hlt : (k : ℝ) / N < ((k + 1 : ℕ) : ℝ) / N := by
      rw [div_lt_div_iff_of_pos_right hN_pos]; push_cast; linarith
    have hg_right : g (((k + 1 : ℕ) : ℝ) / N) = 0 := by
      by_cases hkeq : k = H
      · rw [hkeq]
        have : ((H + 1 : ℕ) : ℝ) / N = 1 := by unfold N; push_cast; exact div_self (ne_of_gt hN_pos)
        rw [this, hg1]
      · exact hg_node (k + 1) (by omega) (by omega)
    have hgx : g ((k : ℝ) / N) = g (((k + 1 : ℕ) : ℝ) / N) := by
      rw [hg_node k hk1 hkH, hg_right]
    obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_deriv_eq_zero hlt
      (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt) hgx
    rw [(hg_deriv ξ).deriv] at hξ_d
    exact ⟨ξ, hξ_mem, hξ_d⟩
  -- Choose the sequence of 2H sorted zeros z 0 < z 1 < ... < z (2H - 1) in (0, 1)
  choose ξ hξ_mem hξ_zero using fun (k : ℕ) (hk : 1 ≤ k ∧ k ≤ H) => hrolle k hk.1 hk.2
  let z : ℕ → ℝ := fun j =>
    if j = 0 then 0
    else if j = 2 * H + 1 then 1
    else if j % 2 = 1 then (((j + 1) / 2 : ℕ) : ℝ) / N
    else if h : 1 ≤ j / 2 ∧ j / 2 ≤ H then ξ (j / 2) h else 1
  -- So z 0 = 0, z 1 = 1/N, z 2 = ξ 1, z 3 = 2/N, ..., z (2H-1) = H/N, z (2H) = ξ H, z (2H+1) = 1!
  have hz_strict : ∀ j ≤ 2 * H, z j < z (j + 1) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      simp only [z, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                 show (1 : ℕ) ≠ 2 * H + 1 by omega]
      positivity
    · by_cases hj2H : j = 2 * H
      · subst hj2H
        have hmod : (2 * H) % 2 = 0 := by omega
        have hne : 2 * H ≠ 0 := by omega
        have hne2 : 2 * H ≠ 2 * H + 1 := by omega
        have hdiv : 2 * H / 2 = H := by omega
        simp only [z, hne, hne2, hmod, ↓reduceIte, hdiv, hH, le_rfl, and_self]
        have hm := (hξ_mem H ⟨hH, le_rfl⟩).2
        have hN1 : ((H + 1 : ℕ) : ℝ) / N = 1 := by
          unfold N; push_cast; exact div_self (ne_of_gt hN_pos)
        rwa [hN1] at hm
      · by_cases hodd : j % 2 = 1
        · -- j = 2k - 1, j + 1 = 2k: z j = k/N < ξ k = z (j + 1)
          have hne1 : j ≠ 2 * H + 1 := by omega
          have hne2 : j + 1 ≠ 0 := by omega
          have hne3 : j + 1 ≠ 2 * H + 1 := by omega
          have hmod2 : (j + 1) % 2 = 0 := by omega
          have hk_bounds : 1 ≤ (j + 1) / 2 ∧ (j + 1) / 2 ≤ H := by omega
          simp only [z, hj0, hne1, hodd, hne2, hne3, hmod2, ↓reduceIte, hk_bounds]
          exact (hξ_mem ((j + 1) / 2) hk_bounds).1
        · -- j = 2k, j + 1 = 2k + 1: z j = ξ k < (k + 1)/N = z (j + 1)
          have hne1 : j ≠ 2 * H + 1 := by omega
          have hne2 : j + 1 ≠ 0 := by omega
          have hne3 : j + 1 ≠ 2 * H + 1 := by omega
          have hmod2 : (j + 1) % 2 = 1 := by omega
          have hk_bounds : 1 ≤ j / 2 ∧ j / 2 ≤ H := by omega
          have hdiv_eq : (j + 1 + 1) / 2 = j / 2 + 1 := by omega
          simp only [z, hj0, hne1, hodd, hne2, hne3, hmod2, ↓reduceIte, hk_bounds, hdiv_eq]
          exact (hξ_mem (j / 2) hk_bounds).2
  have hz_mono : StrictMonoOn z (Set.Icc 0 (2 * H + 1)) := by
    intro a ha b hb hab
    have hstep : ∀ d : ℕ, ∀ x : ℕ, x + d ≤ 2 * H + 1 → 0 < d → z x < z (x + d) := by
      intro d
      induction d with
      | zero => intro _ _ h; omega
      | succ m ih =>
        intro x hx _
        cases m with
        | zero => exact hz_strict x (by omega)
        | succ m' => exact lt_trans (ih x (by omega) (by omega)) (hz_strict (x + (m' + 1)) (by omega))
    have := hstep (b - a) a (by simp at hb; omega) (by omega)
    rwa [Nat.add_sub_of_le (le_of_lt hab)] at this
  have hz_zero : ∀ j ∈ Finset.Icc 1 (2 * H), P (z j) = 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hne0 : j ≠ 0 := by omega
    have hne2H1 : j ≠ 2 * H + 1 := by omega
    by_cases hodd : j % 2 = 1
    · simp only [z, hne0, hne2H1, hodd, ↓reduceIte]
      exact hP_node ((j + 1) / 2) (by omega) (by omega)
    · have hk_bounds : 1 ≤ j / 2 ∧ j / 2 ≤ H := by omega
      simp only [z, hne0, hne2H1, hodd, ↓reduceIte, hk_bounds]
      exact hξ_zero (j / 2) hk_bounds
  have hz_in_Ioo : ∀ j ∈ Finset.Icc 1 (2 * H), z j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have h0 : z 0 = 0 := by simp [z]
    have h1 : z (2 * H + 1) = 1 := by simp [z]
    refine ⟨?_, ?_⟩
    · rw [← h0]; exact hz_mono ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    · rw [← h1]; exact hz_mono ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
  -- Apply trigPoly_zero_multiplicity_le to P!
  have hP_form : ∀ x, P x = (-1 : ℝ) + ∑ h ∈ Finset.Icc 1 H,
      ((-2 * vaalerJ ((h : ℝ) / N)) * Real.cos (2 * Real.pi * (h : ℝ) * x) +
       (-(2 * Real.pi * (h : ℝ) / N) * (1 - (h : ℝ) / N)) * Real.sin (2 * Real.pi * (h : ℝ) * x)) := by
    intro x; unfold P vaalerM_deriv
    rw [sub_eq_add_neg, add_comm]
    congr 1; refine Finset.sum_congr rfl fun h _ => by ring
  let S : Finset ℝ := (Finset.Icc 1 (2 * H)).image z
  have hS_card : S.card = 2 * H := by
    rw [Finset.card_image_of_injOn (fun a ha b hb heq => by
          rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
          exact hz_mono.injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq)]
    simp
  have hS_sub : ∀ x ∈ S, x ∈ Set.Ico (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hm := hz_in_Ioo j hj
    exact ⟨le_of_lt hm.1, hm.2⟩
  have hS_zeros : ∀ x ∈ S, P x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact hz_zero j hj
  -- Consequence 1: P has NO other zeros in [0, 1)
  have hP_no_other_zero : ∀ x ∈ Set.Ico (0 : ℝ) 1, x ∉ S → P x ≠ 0 := by
    intro x hx hnot hPx
    have hmult := trigPoly_zero_multiplicity_le H (-1) (by norm_num)
      (fun h => -2 * vaalerJ ((h : ℝ) / N))
      (fun h => -(2 * Real.pi * (h : ℝ) / N) * (1 - (h : ℝ) / N))
      (insert x S)
      (fun y hy => by rcases Finset.mem_insert.mp hy with rfl | hyS; exact hx; exact hS_sub y hyS)
      P hP_form
      (fun y hy => by rcases Finset.mem_insert.mp hy with rfl | hyS; exact hPx; exact hS_zeros y hyS)
    have hge : (insert x S).card ≤ ∑ y ∈ insert x S, (if deriv P y = 0 then 2 else 1) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun y _ => by split_ifs <;> omega
    rw [Finset.card_insert_of_notMem hnot, hS_card] at hge
    omega
  -- Consequence 2: Every zero z j (1 ≤ j ≤ 2H) is simple: deriv P (z j) ≠ 0!
  have hP_simple : ∀ j ∈ Finset.Icc 1 (2 * H), deriv P (z j) ≠ 0 := by
    intro j hj hdz
    have hmult := trigPoly_zero_multiplicity_le H (-1) (by norm_num)
      (fun h => -2 * vaalerJ ((h : ℝ) / N))
      (fun h => -(2 * Real.pi * (h : ℝ) / N) * (1 - (h : ℝ) / N))
      S hS_sub P hP_form hS_zeros
    have hmem : z j ∈ S := Finset.mem_image_of_mem z hj
    have hge : S.card + 1 ≤ ∑ y ∈ S, (if deriv P y = 0 then 2 else 1) := by
      rw [← Finset.add_sum_erase _ _ hmem, ite_eq_left_iff.mpr (fun h => absurd hdz h)]
      have hrest : (S.erase (z j)).card ≤ ∑ y ∈ S.erase (z j), (if deriv P y = 0 then 2 else 1) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun y _ => by split_ifs <;> omega
      rw [Finset.card_erase_of_mem hmem] at hrest
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z j, hmem⟩
      omega
    rw [hS_card] at hge
    omega
  -- Consequence 3: On each open interval (z j, z (j+1)) (0 ≤ j ≤ 2H), P has NO zeros!
  have hnozero_Ioo : ∀ j ≤ 2 * H, ∀ x ∈ Set.Ioo (z j) (z (j + 1)), P x ≠ 0 := by
    intro j hj x hx
    have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := by
      have h0 : (0 : ℝ) ≤ z j := by
        by_cases hj0 : j = 0
        · subst hj0; simp [z]
        · exact le_of_lt (hz_in_Ioo j (Finset.mem_Icc.mpr ⟨by omega, hj⟩)).1
      have h1 : z (j + 1) ≤ 1 := by
        by_cases hj2H : j = 2 * H
        · subst hj2H; simp [z]
        · exact le_of_lt (hz_in_Ioo (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
      exact ⟨le_trans h0 (le_of_lt hx.1), lt_of_lt_of_le hx.2 h1⟩
    have hxnotS : x ∉ S := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, hi, hzi⟩
      rw [Finset.mem_Icc] at hi
      rcases lt_or_ge i (j + 1) with hilt | hige
      · have hle : z i ≤ z j := by
          rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hz_mono ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hlt)
        linarith [hx.1]
      · have hge : z (j + 1) ≤ z i := by
          rcases eq_or_lt_of_le hige with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (hz_mono ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hlt)
        linarith [hx.2]
    exact hP_no_other_zero x hxIco hxnotS
  -- Sign alternation: on (z j, z (j + 1)), (-1)^(j + 1) * P x > 0!
  have hsign : ∀ j ≤ 2 * H, ∀ x ∈ Set.Ioo (z j) (z (j + 1)),
      0 < ((-1 : ℝ) ^ (j + 1)) * P x := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hlt := hz_strict 0 hj
      -- Since P 0 = -N < 0 and P is continuous, there is t0 ∈ (z 0, z 1) with P t0 < 0
      have hneg0 : P (z 0) < 0 := by simp only [z, ↓reduceIte, hP0]; linarith
      have hev : ∀ᶠ x in nhds (z 0), P x < 0 := hP_cont.continuousAt.eventually (gt_mem_nhds hneg0)
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδpos, hδ⟩ := hev
      let t0 := z 0 + min (δ / 2) ((z 1 - z 0) / 2)
      have ht0_mem : t0 ∈ Set.Ioo (z 0) (z 1) := by
        constructor
        · have : 0 < min (δ / 2) ((z 1 - z 0) / 2) := lt_min (by linarith) (by linarith)
          linarith
        · have : min (δ / 2) ((z 1 - z 0) / 2) ≤ (z 1 - z 0) / 2 := min_le_right _ _
          linarith
      have ht0_dist : dist t0 (z 0) < δ := by
        rw [Real.dist_eq, show t0 - z 0 = min (δ / 2) ((z 1 - z 0) / 2) by ring]
        rw [abs_of_pos (lt_min (by linarith) (by linarith))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have ht0_pos : 0 < ((-1 : ℝ) ^ (0 + 1)) * P t0 := by
        have := hδ ht0_dist; simp; linarith
      exact sign_const_on_Ioo hlt hP_cont.continuousOn (hnozero_Ioo 0 hj)
        (Or.inr (by norm_num)) ht0_mem ht0_pos
    | succ m ih =>
      intro hm
      have hm_le : m ≤ 2 * H := by omega
      have hprev := ih hm_le
      have hzm_mem : m + 1 ∈ Finset.Icc 1 (2 * H) := Finset.mem_Icc.mpr ⟨by omega, hm⟩
      have hPzm : P (z (m + 1)) = 0 := hz_zero (m + 1) hzm_mem
      have hd_ne : deriv P (z (m + 1)) ≠ 0 := hP_simple (m + 1) hzm_mem
      -- Left difference quotient shows (-1)^(m + 2) * deriv P (z (m + 1)) ≥ 0, hence > 0!
      have hd_nonneg : 0 ≤ ((-1 : ℝ) ^ (m + 2)) * deriv P (z (m + 1)) := by
        have hslope := ((hP_diff (z (m + 1))).hasDerivAt).tendsto_slope_zero_left
        have hmul_slope : Filter.Tendsto
            (fun h : ℝ => ((-1 : ℝ) ^ (m + 2)) * ((h⁻¹) • (P (z (m + 1) + h) - P (z (m + 1)))))
            (nhdsWithin 0 (Set.Iio 0))
            (nhds (((-1 : ℝ) ^ (m + 2)) * deriv P (z (m + 1)))) :=
          hslope.const_mul _
        apply ge_of_tendsto hmul_slope
        have hlt_prev := hz_strict m hm_le
        filter_upwards [Ioo_mem_nhdsLT (show z m - z (m + 1) < 0 by linarith)] with h hh
        simp only [smul_eq_mul, hPzm, sub_zero]
        have hxmem : z (m + 1) + h ∈ Set.Ioo (z m) (z (m + 1)) := ⟨by linarith [hh.1], by linarith [hh.2]⟩
        have hpx := hprev (z (m + 1) + h) hxmem
        have hneg_h : 0 < -h⁻¹ := by rw [neg_pos, inv_lt_zero]; exact hh.2
        have hrew : ((-1 : ℝ) ^ (m + 2)) * (h⁻¹ * P (z (m + 1) + h)) =
            (-h⁻¹) * (((-1 : ℝ) ^ (m + 1)) * P (z (m + 1) + h)) := by
          rw [pow_succ]; ring
        rw [hrew]
        exact le_of_lt (mul_pos hneg_h hpx)
      have hd_pos : 0 < ((-1 : ℝ) ^ (m + 2)) * deriv P (z (m + 1)) := by
        refine lt_of_le_of_ne hd_nonneg ?_
        intro h0
        have hsign_ne : ((-1 : ℝ) ^ (m + 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
        exact hd_ne ((mul_eq_zero.mp h0.symm).resolve_left hsign_ne)
      -- Right difference quotient gives t0 ∈ (z (m + 1), z (m + 2)) with (-1)^(m+2) * P t0 > 0
      have hslope_r := ((hP_diff (z (m + 1))).hasDerivAt).tendsto_slope_zero_right
      have hmul_r : Filter.Tendsto
          (fun h : ℝ => ((-1 : ℝ) ^ (m + 2)) * ((h⁻¹) • (P (z (m + 1) + h) - P (z (m + 1)))))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (((-1 : ℝ) ^ (m + 2)) * deriv P (z (m + 1)))) :=
        hslope_r.const_mul _
      have hev_r := hmul_r.eventually (lt_mem_nhds hd_pos)
      have hlt_next := hz_strict (m + 1) hm
      have hev_both := Filter.Eventually.and hev_r
        (Ioo_mem_nhdsGT (show 0 < z (m + 2) - z (m + 1) by linarith))
      obtain ⟨h0, hh_pos, hh_Ioo⟩ := hev_both.exists
      simp only [smul_eq_mul, hPzm, sub_zero] at hh_pos
      have ht0_mem : z (m + 1) + h0 ∈ Set.Ioo (z (m + 1)) (z (m + 2)) :=
        ⟨by linarith [hh_Ioo.1], by linarith [hh_Ioo.2]⟩
      have ht0_pos : 0 < ((-1 : ℝ) ^ (m + 2)) * P (z (m + 1) + h0) := by
        have hmul := mul_pos hh_Ioo.1 hh_pos
        have hrew : h0 * (((-1 : ℝ) ^ (m + 2)) * (h0⁻¹ * P (z (m + 1) + h0))) =
            ((-1 : ℝ) ^ (m + 2)) * P (z (m + 1) + h0) := by
          have h0_ne : h0 ≠ 0 := ne_of_gt hh_Ioo.1
          field_simp
        rwa [hrew] at hmul
      have hsign_val : ((-1 : ℝ) ^ (m + 2)) = 1 ∨ ((-1 : ℝ) ^ (m + 2)) = -1 := by
        rcases Nat.even_or_odd (m + 2) with he | ho
        · left; exact he.neg_one_pow
        · right; exact ho.neg_one_pow
      exact sign_const_on_Ioo hlt_next hP_cont.continuousOn (hnozero_Ioo (m + 1) hm)
        hsign_val ht0_mem ht0_pos
  -- Finally, show 0 ≤ g t by locating t in some [z j, z (j + 1)]!
  suffices hgt : 0 ≤ g t by unfold g at hgt; linarith
  have hcover : ∃ j ≤ 2 * H, z j ≤ t ∧ t ≤ z (j + 1) := by
    -- Induction on M = 2 * H + 1
    have haux : ∀ M ≤ 2 * H + 1, z 0 ≤ t → t ≤ z M → M ≠ 0 →
        ∃ j < M, z j ≤ t ∧ t ≤ z (j + 1) := by
      intro M
      induction M with
      | zero => intro _ _ _ h; omega
      | succ m ih =>
        intro hm h0 hle _
        by_cases hzm : z m ≤ t
        · exact ⟨m, by omega, hzm, hle⟩
        · push Not at hzm
          have hm0 : m ≠ 0 := by intro h; subst h; linarith
          obtain ⟨j, hj, h1, h2⟩ := ih (by omega) h0 (le_of_lt hzm) hm0
          exact ⟨j, by omega, h1, h2⟩
    have hz0_eq : z 0 = 0 := by simp [z]
    have hzlast_eq : z (2 * H + 1) = 1 := by simp [z]
    obtain ⟨j, hj, h1, h2⟩ := haux (2 * H + 1) le_rfl (by linarith) (by linarith) (by omega)
    exact ⟨j, by omega, h1, h2⟩
  obtain ⟨j, hj, hzj, hzj1⟩ := hcover
  rcases Nat.even_or_odd j with heven | hodd
  · -- j is even: (-1)^(j+1) = -1, so P < 0 on (z j, z (j+1)), g is decreasing, and g(z (j+1)) = 0!
    have hanti : AntitoneOn g (Set.Icc (z j) (z (j + 1))) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg_deriv x).deriv]
        have hs := hsign j hj x hx
        have hpow : (-1 : ℝ) ^ (j + 1) = -1 := (heven.add_odd odd_one).neg_one_pow
        rw [hpow] at hs
        linarith
    have hgj1 : g (z (j + 1)) = 0 := by
      by_cases hj2H : j = 2 * H
      · subst hj2H; simp [z, hg1]
      · have hodd1 : (j + 1) % 2 = 1 := by obtain ⟨m, rfl⟩ := heven; omega
        have hne0 : j + 1 ≠ 0 := by omega
        have hne2H1 : j + 1 ≠ 2 * H + 1 := by omega
        simp only [z, hne0, hne2H1, hodd1, ↓reduceIte]
        exact hg_node ((j + 1 + 1) / 2) (by omega) (by omega)
    have hge := hanti ⟨hzj, hzj1⟩ ⟨le_of_lt (hz_strict j hj), le_rfl⟩ hzj1
    linarith
  · -- j is odd: (-1)^(j+1) = +1, so P > 0 on (z j, z (j+1)), g is increasing, and g(z j) = 0!
    have hmono : MonotoneOn g (Set.Icc (z j) (z (j + 1))) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg_deriv x).deriv]
        have hs := hsign j hj x hx
        have hpow : (-1 : ℝ) ^ (j + 1) = 1 := (hodd.add_odd odd_one).neg_one_pow
        rw [hpow, one_mul] at hs
        exact le_of_lt hs
    have hgj : g (z j) = 0 := by
      have hodd1 : j % 2 = 1 := by obtain ⟨m, rfl⟩ := hodd; omega
      have hne0 : j ≠ 0 := by omega
      have hne2H1 : j ≠ 2 * H + 1 := by omega
      simp only [z, hne0, hne2H1, hodd1, ↓reduceIte]
      exact hg_node ((j + 1) / 2) (by omega) (by omega)
    have hge := hmono ⟨le_rfl, le_of_lt (hz_strict j hj)⟩ ⟨hzj, hzj1⟩ hzj
    linarith

/-- Periodic form of `vaalerM_ge_sawtooth`: for all `t : ℝ`,
if `t ∉ ℤ` then `Int.fract t - 1/2 ≤ vaalerM H t`, and if `t ∈ ℤ` then `vaalerM H t = 1/2`. -/
theorem vaalerM_ge_fract_sub_half {H : ℕ} (hH : 1 ≤ H) (t : ℝ) :
    Int.fract t - 1 / 2 ≤ vaalerM H t := by
  have hper : vaalerM H t = vaalerM H (Int.fract t) := by
    have ht : t = Int.fract t + (⌊t⌋ : ℤ) := by unfold Int.fract; ring
    conv_lhs => rw [ht]
    exact vaalerM_add_int H (Int.fract t) ⌊t⌋
  rw [hper]
  exact vaalerM_ge_sawtooth hH (Int.fract_nonneg t) (le_of_lt (Int.fract_lt_one t))

theorem vaalerM_of_int {H : ℕ} (m : ℤ) : vaalerM H (m : ℝ) = 1 / 2 := by
  simpa using (vaalerM_add_int H 0 m).trans (vaalerM_zero H)

/-! ## Section 5: Beurling–Selberg Interval Majorant and Minorant (`S_I^+`, `S_I^-`) -/

/-- Fourier coefficients of Vaaler's sawtooth majorant `vaalerM H`. -/
noncomputable def vaalerMCoeff (H : ℕ) (h : ℤ) : ℂ :=
  let N : ℝ := (H : ℝ) + 1
  if h = 0 then ((1 / (2 * N) : ℝ) : ℂ)
  else
    ((1 / (2 * N) * (1 - (|h| : ℝ) / N) : ℝ) : ℂ) +
    Complex.I * ((vaalerJ ((|h| : ℝ) / N) / (2 * Real.pi * (h : ℝ)) : ℝ) : ℂ)

/-- Exact complex exponential expansion of `vaalerM H t`. -/
theorem vaalerM_eq_sum (H : ℕ) (t : ℝ) :
    (vaalerM H t : ℂ) =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), vaalerMCoeff H h * e ((h : ℝ) * t) := by
  set N : ℝ := (H : ℝ) + 1
  have hsplit : Finset.Icc (-(H : ℤ)) (H : ℤ) =
      {0} ∪ (Finset.Icc (1 : ℤ) (H : ℤ) ∪ (Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h)) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · right; right; exact ⟨-z, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨by omega, h2⟩
    · rintro (rfl | ⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hdisj1 : Disjoint ({0} : Finset ℤ)
      (Finset.Icc (1 : ℤ) (H : ℤ) ∪ (Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h)) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    rintro (⟨h1, _⟩ | ⟨y, ⟨h1, _⟩, hy⟩) <;> omega
  have hdisj2 : Disjoint (Finset.Icc (1 : ℤ) (H : ℤ))
      ((Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_Icc] at hz1
    simp only [Finset.mem_image, Finset.mem_Icc] at hz2
    rcases hz2 with ⟨y, ⟨hy1, _⟩, rfl⟩; omega
  have hpos : (Finset.Icc (1 : ℤ) (H : ℤ)) = (Finset.Icc 1 H).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨z.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
      Finset.sum_image (fun _ _ _ _ heq => neg_injective heq), ← Finset.sum_add_distrib,
      hpos, Finset.sum_map]
  unfold vaalerM
  simp only [vaalerMCoeff, ↓reduceIte, Int.cast_zero, zero_mul, e_zero, mul_one,
             Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mem_Icc] at hh
  have hh_ne : (h : ℤ) ≠ 0 := by omega
  have hneg_ne : -(h : ℤ) ≠ 0 := by omega
  have habs_nat : ∀ x : ℕ, |(x : ℝ)| = (x : ℝ) := fun x => abs_of_nonneg (Nat.cast_nonneg x)
  simp only [Function.Embedding.coeFn_mk, hh_ne, hneg_ne, ↓reduceIte,
             abs_neg, Int.cast_natCast, Int.cast_neg,
             neg_mul, mul_neg, div_neg, Complex.ofReal_neg]
  simp_rw [habs_nat]
  set A : ℝ := 1 / (2 * N) * (1 - (h : ℝ) / N)
  set B : ℝ := vaalerJ ((h : ℝ) / N) / (2 * Real.pi * (h : ℝ))
  have hpair : ((A : ℂ) + Complex.I * (B : ℂ)) * e ((h : ℝ) * t) +
        ((A : ℂ) + -(Complex.I * (B : ℂ))) * e (-((h : ℝ) * t)) =
      (A : ℂ) * (e ((h : ℝ) * t) + e (-((h : ℝ) * t))) +
      Complex.I * (B : ℂ) * (e ((h : ℝ) * t) - e (-((h : ℝ) * t))) := by ring
  rw [hpair, e_add_e_neg, e_sub_e_neg]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsimp : (A : ℂ) * ((2 * Real.cos (2 * Real.pi * ((h : ℝ) * t)) : ℝ) : ℂ) +
        Complex.I * (B : ℂ) * (((2 * Real.sin (2 * Real.pi * ((h : ℝ) * t)) : ℝ) : ℂ) * Complex.I) =
      ((2 * A * Real.cos (2 * Real.pi * (h : ℝ) * t) -
        2 * B * Real.sin (2 * Real.pi * (h : ℝ) * t) : ℝ) : ℂ) := by
    have harg : 2 * Real.pi * ((h : ℝ) * t) = 2 * Real.pi * (h : ℝ) * t := by ring
    rw [harg]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination (B : ℂ) * (2 * (Real.sin (2 * Real.pi * (h : ℝ) * t) : ℂ)) * hI2
  rw [hsimp]
  congr 1
  have h2A : 2 * A = (1 / N) * (1 - (h : ℝ) / N) := by
    unfold A
    have hN : N ≠ 0 := by positivity
    field_simp
  have h2B : 2 * B = (1 / (Real.pi * (h : ℝ))) * vaalerJ ((h : ℝ) / N) := by
    unfold B
    have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [h2A, h2B]

/-- Beurling–Selberg majorant Fourier coefficients for `[a, b) ⊂ [0, 1)`. -/
noncomputable def bsPlusCoeff (H : ℕ) (a b : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then (((b - a) + 1 / ((H : ℝ) + 1) : ℝ) : ℂ)
  else vaalerMCoeff H h * e (-(h : ℝ) * b) + vaalerMCoeff H (-h) * e (-(h : ℝ) * a)

/-- Beurling–Selberg minorant Fourier coefficients for `[a, b) ⊂ [0, 1)`. -/
noncomputable def bsMinusCoeff (H : ℕ) (a b : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then (((b - a) - 1 / ((H : ℝ) + 1) : ℝ) : ℂ)
  else -(vaalerMCoeff H (-h) * e (-(h : ℝ) * b)) - vaalerMCoeff H h * e (-(h : ℝ) * a)

/-- Explicit Beurling–Selberg majorant polynomial `S_I^+(x)`. -/
noncomputable def bsPlus (H : ℕ) (a b x : ℝ) : ℝ :=
  (b - a) + vaalerM H (x - b) + vaalerM H (a - x)

/-- Explicit Beurling–Selberg minorant polynomial `S_I^-(x)`. -/
noncomputable def bsMinus (H : ℕ) (a b x : ℝ) : ℝ :=
  (b - a) - vaalerM H (b - x) - vaalerM H (x - a)

theorem bsPlus_eq_sum (H : ℕ) (a b x : ℝ) :
    (bsPlus H a b x : ℂ) =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), bsPlusCoeff H a b h * e ((h : ℝ) * x) := by
  unfold bsPlus
  push_cast
  rw [vaalerM_eq_sum H (x - b), vaalerM_eq_sum H (a - x)]
  -- Reindex the second sum via h ↦ -h
  have h2 : ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), vaalerMCoeff H h * e ((h : ℝ) * (a - x)) =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        (vaalerMCoeff H (-h) * e (-(h : ℝ) * a)) * e ((h : ℝ) * x) := by
    refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
    · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
    · intro h1 _ h2 _ heq; omega
    · intro h hh; exact ⟨-h, by simp only [Finset.mem_Icc] at hh ⊢; omega, neg_neg h⟩
    · intro h _
      rw [neg_neg, mul_assoc, ← e_add]
      congr 2; push_cast; ring
  have h1 : ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), vaalerMCoeff H h * e ((h : ℝ) * (x - b)) =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        (vaalerMCoeff H h * e (-(h : ℝ) * b)) * e ((h : ℝ) * x) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, ← e_add]; congr 2; ring
  rw [h1, h2]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem,
      ← Finset.add_sum_erase _ _ h0mem]
  have hrest :
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, bsPlusCoeff H a b h * e ((h : ℝ) * x) =
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
        (vaalerMCoeff H h * e (-(h : ℝ) * b)) * e ((h : ℝ) * x) +
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
        (vaalerMCoeff H (-h) * e (-(h : ℝ) * a)) * e ((h : ℝ) * x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hne : h ≠ 0 := (Finset.mem_erase.mp hh).1
    simp [bsPlusCoeff, hne, add_mul]
  rw [hrest]
  have h0 : ((b : ℂ) - (a : ℂ)) + vaalerMCoeff H 0 + vaalerMCoeff H 0 = bsPlusCoeff H a b 0 := by
    simp only [bsPlusCoeff, vaalerMCoeff, ↓reduceIte]
    push_cast
    have hN : ((H : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (H : ℝ) + 1 ≠ 0)
    field_simp
    ring
  simp only [Int.cast_zero, neg_zero, zero_mul, e_zero, mul_one]
  linear_combination h0

theorem bsMinus_eq_sum (H : ℕ) (a b x : ℝ) :
    (bsMinus H a b x : ℂ) =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), bsMinusCoeff H a b h * e ((h : ℝ) * x) := by
  unfold bsMinus
  push_cast
  rw [vaalerM_eq_sum H (b - x), vaalerM_eq_sum H (x - a)]
  have h1 : ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), vaalerMCoeff H h * e ((h : ℝ) * (b - x)) =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        (vaalerMCoeff H (-h) * e (-(h : ℝ) * b)) * e ((h : ℝ) * x) := by
    refine Finset.sum_bij (fun h _ => -h) ?_ ?_ ?_ ?_
    · intro h hh; simp only [Finset.mem_Icc] at hh ⊢; omega
    · intro h1 _ h2 _ heq; omega
    · intro h hh; exact ⟨-h, by simp only [Finset.mem_Icc] at hh ⊢; omega, neg_neg h⟩
    · intro h _
      rw [neg_neg, mul_assoc, ← e_add]
      congr 2; push_cast; ring
  have h2 : ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), vaalerMCoeff H h * e ((h : ℝ) * (x - a)) =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        (vaalerMCoeff H h * e (-(h : ℝ) * a)) * e ((h : ℝ) * x) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, ← e_add]; congr 2; ring
  rw [h1, h2]
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem,
      ← Finset.add_sum_erase _ _ h0mem]
  have hrest :
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, bsMinusCoeff H a b h * e ((h : ℝ) * x) =
      -(∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
          (vaalerMCoeff H (-h) * e (-(h : ℝ) * b)) * e ((h : ℝ) * x)) -
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
        (vaalerMCoeff H h * e (-(h : ℝ) * a)) * e ((h : ℝ) * x) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hne : h ≠ 0 := (Finset.mem_erase.mp hh).1
    simp only [bsMinusCoeff, hne, ↓reduceIte]
    ring
  rw [hrest]
  have h0 : ((b : ℂ) - (a : ℂ)) - vaalerMCoeff H 0 - vaalerMCoeff H 0 = bsMinusCoeff H a b 0 := by
    simp only [bsMinusCoeff, vaalerMCoeff, ↓reduceIte]
    push_cast
    have hN : ((H : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (H : ℝ) + 1 ≠ 0)
    field_simp
    ring
  simp only [Int.cast_zero, neg_zero, zero_mul, e_zero, mul_one]
  linear_combination h0

/-- Pointwise sandwich `S_I^-(x) ≤ 1_{[a, b)}(x) ≤ S_I^+(x)` for every `x ∈ [0, 1)`
(including both endpoints `x = a` and `x = b`)! -/
theorem bsMinus_le_indicator_le_bsPlus {H : ℕ} (hH : 1 ≤ H) {a b x : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hlen : b - a < 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    bsMinus H a b x ≤ (if a ≤ x ∧ x < b then (1 : ℝ) else 0) ∧
    (if a ≤ x ∧ x < b then (1 : ℝ) else 0) ≤ bsPlus H a b x := by
  have hM_pos : ∀ y : ℝ, 0 < y → y ≤ 1 → y - 1 / 2 ≤ vaalerM H y := fun y hy0 hy1 =>
    vaalerM_ge_sawtooth hH (le_of_lt hy0) hy1
  have hM_neg : ∀ y : ℝ, -1 ≤ y → y < 0 → y + 1 / 2 ≤ vaalerM H y := fun y hy0 hy1 => by
    have hper : vaalerM H y = vaalerM H (y + 1) := by
      simpa using (vaalerM_add_int H y 1).symm
    rw [hper]
    have := vaalerM_ge_sawtooth hH (t := y + 1) (by linarith) (by linarith)
    linarith
  have hM0 : vaalerM H 0 = 1 / 2 := vaalerM_zero H
  unfold bsMinus bsPlus
  split_ifs with hmem
  · -- Case x ∈ [a, b): either x = a or a < x < b
    rcases eq_or_lt_of_le hmem.1 with hax | hax
    · -- x = a: b - a ∈ (0, 1), a - b ∈ (-1, 0), a - a = 0
      rw [← hax]
      have h1 := hM_pos (b - a) (by linarith) (le_of_lt hlen)
      have h2 := hM_neg (a - b) (by linarith) (by linarith)
      simp only [sub_self, hM0]
      constructor <;> linarith
    · -- a < x < b
      have h1 := hM_pos (b - x) (by linarith) (by linarith)
      have h2 := hM_pos (x - a) (by linarith) (by linarith)
      have h3 := hM_neg (x - b) (by linarith) (by linarith)
      have h4 := hM_neg (a - x) (by linarith) (by linarith)
      constructor <;> linarith
  · -- Case x ∉ [a, b): x < a, x = b, or b < x
    have hcases : x < a ∨ x = b ∨ b < x := by
      push Not at hmem
      by_cases hxa : x < a
      · exact Or.inl hxa
      · have hbx := hmem (le_of_not_gt hxa)
        rcases eq_or_lt_of_le hbx with hxb | hlt
        · exact Or.inr (Or.inl hxb.symm)
        · exact Or.inr (Or.inr hlt)
    rcases hcases with hxa | hxb | hbx
    · -- 0 ≤ x < a < b ≤ 1 (note b - x ≤ 1, x - b ≥ -1)
      have h1 := hM_pos (b - x) (by linarith) (by linarith)
      have h2 := hM_neg (x - a) (by linarith) (by linarith)
      have h3 := hM_neg (x - b) (by linarith) (by linarith)
      have h4 := hM_pos (a - x) (by linarith) (by linarith)
      constructor <;> linarith
    · -- x = b
      rw [hxb]
      have h1 := hM_pos (b - a) (by linarith) (le_of_lt hlen)
      have h2 := hM_neg (a - b) (by linarith) (by linarith)
      simp only [sub_self, hM0]
      constructor <;> linarith
    · -- 0 ≤ a < b < x < 1
      have h1 := hM_neg (b - x) (by linarith) (by linarith)
      have h2 := hM_pos (x - a) (by linarith) (by linarith)
      have h3 := hM_pos (x - b) (by linarith) (by linarith)
      have h4 := hM_neg (a - x) (by linarith) (by linarith)
      constructor <;> linarith

/-- Exact Fourier coefficient bound for both `S_I^+` and `S_I^-`:
`‖c^±(h)‖ ≤ 1 / (H + 1) + min (b - a) (1 / (π |h|))` for all `1 ≤ |h| ≤ H`. -/
theorem norm_bsCoeff_le {H : ℕ} {a b : ℝ} (hab : a < b) {h : ℤ}
    (hh0 : h ≠ 0) (hhH : |h| ≤ (H : ℤ)) :
    ‖bsPlusCoeff H a b h‖ ≤ 1 / ((H : ℝ) + 1) + min (b - a) (1 / (Real.pi * (|h| : ℝ))) ∧
    ‖bsMinusCoeff H a b h‖ ≤ 1 / ((H : ℝ) + 1) + min (b - a) (1 / (Real.pi * (|h| : ℝ))) := by
  set N : ℝ := (H : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have habs_pos : (0 : ℝ) < (|h| : ℝ) := by
    have : (0 : ℤ) < |h| := abs_pos.mpr hh0
    exact_mod_cast this
  have habs_lt_N : (|h| : ℝ) < N := by
    have : |h| < (H : ℤ) + 1 := by omega
    unfold N; exact_mod_cast this
  have hu0 : 0 < (|h| : ℝ) / N := div_pos habs_pos hN_pos
  have hu1 : (|h| : ℝ) / N < 1 := (div_lt_one hN_pos).mpr habs_lt_N
  have hJ := vaalerJ_mem_Icc hu0 hu1
  set A : ℝ := 1 / (2 * N) * (1 - (|h| : ℝ) / N)
  set B : ℝ := vaalerJ ((|h| : ℝ) / N) / (2 * Real.pi * (h : ℝ))
  have hA_nonneg : 0 ≤ A := by unfold A; exact mul_nonneg (by positivity) (by linarith)
  have h2A : 2 * A ≤ 1 / N := by
    unfold A
    have : 2 * (1 / (2 * N) * (1 - (|h| : ℝ) / N)) = (1 / N) * (1 - (|h| : ℝ) / N) := by
      field_simp
    rw [this]
    nlinarith [div_pos one_pos hN_pos]
  have hnorm_sum : ‖e (-(h : ℝ) * b) + e (-(h : ℝ) * a)‖ ≤ 2 := by
    calc ‖e (-(h : ℝ) * b) + e (-(h : ℝ) * a)‖
        ≤ ‖e (-(h : ℝ) * b)‖ + ‖e (-(h : ℝ) * a)‖ := norm_add_le _ _
      _ = 2 := by rw [norm_e, norm_e]; norm_num
  have hnorm_diff : ‖e (-(h : ℝ) * b) - e (-(h : ℝ) * a)‖ =
      2 * |Real.sin (Real.pi * (h : ℝ) * (b - a))| := by
    have hfac : e (-(h : ℝ) * b) - e (-(h : ℝ) * a) =
        e (-(h : ℝ) * a) * (e (-(h : ℝ) * (b - a)) - 1) := by
      rw [mul_sub, mul_one, ← e_add]; congr 2; ring
    rw [hfac, norm_mul, norm_e, one_mul, norm_e_sub_one]
    have : Real.pi * (-(h : ℝ) * (b - a)) = -(Real.pi * (h : ℝ) * (b - a)) := by ring
    rw [this, Real.sin_neg, abs_neg]
  have hB_bound : |B| * (2 * |Real.sin (Real.pi * (h : ℝ) * (b - a))|) ≤
      min (b - a) (1 / (Real.pi * (|h| : ℝ))) := by
    have hB_abs : |B| = vaalerJ ((|h| : ℝ) / N) / (2 * Real.pi * (|h| : ℝ)) := by
      unfold B
      rw [abs_div, abs_of_nonneg hJ.1, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    rw [hB_abs]
    have hsin1 : |Real.sin (Real.pi * (h : ℝ) * (b - a))| ≤ 1 := Real.abs_sin_le_one _
    have hsin2 : |Real.sin (Real.pi * (h : ℝ) * (b - a))| ≤ Real.pi * (|h| : ℝ) * (b - a) := by
      calc |Real.sin (Real.pi * (h : ℝ) * (b - a))|
          ≤ |Real.pi * (h : ℝ) * (b - a)| := Real.abs_sin_le_abs
        _ = Real.pi * (|h| : ℝ) * (b - a) := by
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos,
                abs_of_pos (by linarith : 0 < b - a)]
    have hden_pos : 0 < Real.pi * (|h| : ℝ) := mul_pos Real.pi_pos habs_pos
    apply le_min
    · calc vaalerJ ((|h| : ℝ) / N) / (2 * Real.pi * (|h| : ℝ)) *
              (2 * |Real.sin (Real.pi * (h : ℝ) * (b - a))|)
          ≤ 1 / (2 * Real.pi * (|h| : ℝ)) * (2 * (Real.pi * (|h| : ℝ) * (b - a))) := by
            gcongr; exact hJ.2
        _ = b - a := by field_simp
    · calc vaalerJ ((|h| : ℝ) / N) / (2 * Real.pi * (|h| : ℝ)) *
              (2 * |Real.sin (Real.pi * (h : ℝ) * (b - a))|)
          ≤ 1 / (2 * Real.pi * (|h| : ℝ)) * (2 * 1) := by
            gcongr; exact hJ.2
        _ = 1 / (Real.pi * (|h| : ℝ)) := by field_simp
  have hmc : vaalerMCoeff H h = (A : ℂ) + Complex.I * (B : ℂ) := by
    simp [vaalerMCoeff, hh0, A, B, N]
  have hmc_neg : vaalerMCoeff H (-h) = (A : ℂ) - Complex.I * (B : ℂ) := by
    have hne : -h ≠ 0 := neg_ne_zero.mpr hh0
    simp only [vaalerMCoeff, hne, ↓reduceIte, abs_neg, Int.cast_neg, mul_neg, div_neg,
               Complex.ofReal_neg]
    unfold A B N
    ring
  constructor
  · have hrew : bsPlusCoeff H a b h =
        (A : ℂ) * (e (-(h : ℝ) * b) + e (-(h : ℝ) * a)) +
        Complex.I * (B : ℂ) * (e (-(h : ℝ) * b) - e (-(h : ℝ) * a)) := by
      simp only [bsPlusCoeff, hh0, ↓reduceIte, hmc, hmc_neg]; ring
    rw [hrew]
    calc ‖(A : ℂ) * (e (-(h : ℝ) * b) + e (-(h : ℝ) * a)) +
            Complex.I * (B : ℂ) * (e (-(h : ℝ) * b) - e (-(h : ℝ) * a))‖
        ≤ ‖(A : ℂ) * (e (-(h : ℝ) * b) + e (-(h : ℝ) * a))‖ +
          ‖Complex.I * (B : ℂ) * (e (-(h : ℝ) * b) - e (-(h : ℝ) * a))‖ := norm_add_le _ _
      _ = A * ‖e (-(h : ℝ) * b) + e (-(h : ℝ) * a)‖ +
          |B| * ‖e (-(h : ℝ) * b) - e (-(h : ℝ) * a)‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hA_nonneg,
              Real.norm_eq_abs]
      _ ≤ A * 2 + |B| * (2 * |Real.sin (Real.pi * (h : ℝ) * (b - a))|) := by
          rw [hnorm_diff]; gcongr
      _ ≤ 1 / N + min (b - a) (1 / (Real.pi * (|h| : ℝ))) := by linarith
  · have hrew : bsMinusCoeff H a b h =
        (-(A : ℂ)) * (e (-(h : ℝ) * b) + e (-(h : ℝ) * a)) +
        Complex.I * (B : ℂ) * (e (-(h : ℝ) * b) - e (-(h : ℝ) * a)) := by
      simp only [bsMinusCoeff, hh0, ↓reduceIte, hmc, hmc_neg]; ring
    rw [hrew]
    calc ‖(-(A : ℂ)) * (e (-(h : ℝ) * b) + e (-(h : ℝ) * a)) +
            Complex.I * (B : ℂ) * (e (-(h : ℝ) * b) - e (-(h : ℝ) * a))‖
        ≤ ‖(-(A : ℂ)) * (e (-(h : ℝ) * b) + e (-(h : ℝ) * a))‖ +
          ‖Complex.I * (B : ℂ) * (e (-(h : ℝ) * b) - e (-(h : ℝ) * a))‖ := norm_add_le _ _
      _ = A * ‖e (-(h : ℝ) * b) + e (-(h : ℝ) * a)‖ +
          |B| * ‖e (-(h : ℝ) * b) - e (-(h : ℝ) * a)‖ := by
          rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hA_nonneg,
              Real.norm_eq_abs]
      _ ≤ A * 2 + |B| * (2 * |Real.sin (Real.pi * (h : ℝ) * (b - a))|) := by
          rw [hnorm_diff]; gcongr
      _ ≤ 1 / N + min (b - a) (1 / (Real.pi * (|h| : ℝ))) := by linarith

section
open Classical

/-- Two-sided Erdős–Turán / Beurling–Selberg discrepancy bound for a single arc `[a, b) ⊂ [0, 1)`
applied to `r ∈ R_t` at angles `r * α` (exact single-arc engine for Proposition 2). -/
theorem beurling_selberg_arc_discrepancy {t H : ℕ} (hH : 1 ≤ H) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hlen : b - a < 1) :
    |(((R t).filter (fun r : ℕ => a ≤ Int.fract ((r : ℝ) * alpha) ∧
        Int.fract ((r : ℝ) * alpha) < b)).card : ℝ) - ((R t).card : ℝ) * (b - a)| ≤
      ((R t).card : ℝ) / ((H : ℝ) + 1) +
      2 * ∑ h ∈ Finset.Icc 1 H,
        (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖ := by
  set cnt : ℝ := (((R t).filter (fun r : ℕ => a ≤ Int.fract ((r : ℝ) * alpha) ∧
    Int.fract ((r : ℝ) * alpha) < b)).card : ℝ)
  have hcnt_sum : cnt = ∑ r ∈ R t,
      (if a ≤ Int.fract ((r : ℝ) * alpha) ∧ Int.fract ((r : ℝ) * alpha) < b then (1 : ℝ) else 0) := by
    simp [cnt, Finset.sum_boole]
  -- Helper to bound |∑_{h ≠ 0} c h * W t h|
  have htail_bound : ∀ c : ℤ → ℂ,
      (∀ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
        ‖c h‖ ≤ 1 / ((H : ℝ) + 1) + 1 / (Real.pi * (|h| : ℝ))) →
      ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, c h * W t h‖ ≤
        2 * ∑ h ∈ Finset.Icc 1 H,
          (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖ := by
    intro c hc
    calc ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, c h * W t h‖
        ≤ ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, ‖c h * W t h‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
            (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (|h| : ℝ))) * ‖W t h‖ := by
          refine Finset.sum_le_sum fun h hh => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hc h hh) (norm_nonneg _)
      _ = 2 * ∑ h ∈ Finset.Icc 1 H,
            (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖ := by
          have hsplit : (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 =
              Finset.Icc (1 : ℤ) (H : ℤ) ∪ (Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h) := by
            ext z
            simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨hne, h1, h2⟩
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · right; exact ⟨-z, ⟨by omega, by omega⟩, by omega⟩
              · left; exact ⟨by omega, h2⟩
            · rintro (⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
          have hdisj : Disjoint (Finset.Icc (1 : ℤ) (H : ℤ))
              ((Finset.Icc (1 : ℤ) (H : ℤ)).image (fun h => -h)) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            simp only [Finset.mem_Icc] at hz1
            simp only [Finset.mem_image, Finset.mem_Icc] at hz2
            rcases hz2 with ⟨y, ⟨hy1, _⟩, rfl⟩; omega
          have hpos : Finset.Icc (1 : ℤ) (H : ℤ) =
              (Finset.Icc 1 H).map ⟨Nat.cast, Nat.cast_injective⟩ := by
            ext z; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨z.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
            · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
          rw [hsplit, Finset.sum_union hdisj,
              Finset.sum_image (fun _ _ _ _ heq => neg_injective heq)]
          have hneg_sum : ∑ x ∈ Finset.Icc (1 : ℤ) (H : ℤ),
                (1 / ((H : ℝ) + 1) + 1 / (Real.pi * |((-x : ℤ) : ℝ)|)) * ‖W t (-x)‖ =
              ∑ x ∈ Finset.Icc (1 : ℤ) (H : ℤ),
                (1 / ((H : ℝ) + 1) + 1 / (Real.pi * |(x : ℝ)|)) * ‖W t x‖ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Int.cast_neg, abs_neg, norm_W_neg]
          rw [hneg_sum, hpos, Finset.sum_map]
          have habs_nat : ∀ x : ℕ, |(x : ℝ)| = (x : ℝ) := fun x => abs_of_nonneg (Nat.cast_nonneg x)
          simp only [Function.Embedding.coeFn_mk, Int.cast_natCast]
          simp_rw [habs_nat]
          ring
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  -- Key periodic rewrite: e(h * fract(r * alpha)) = e(h * r * alpha)
  have he_fract : ∀ (h : ℤ) (r : ℕ),
      e ((h : ℝ) * Int.fract ((r : ℝ) * alpha)) = e ((h : ℝ) * (r : ℝ) * alpha) := by
    intro h r
    have hsub : (h : ℝ) * ((r : ℝ) * alpha) =
        (h : ℝ) * Int.fract ((r : ℝ) * alpha) + ((h * ⌊(r : ℝ) * alpha⌋ : ℤ) : ℝ) := by
      unfold Int.fract; push_cast; ring
    rw [mul_assoc, hsub, e_add_int]
  rw [abs_le]
  constructor
  · -- Lower bound via bsMinus
    have hlow : ∑ r ∈ R t, bsMinus H a b (Int.fract ((r : ℝ) * alpha)) ≤ cnt := by
      rw [hcnt_sum]
      exact Finset.sum_le_sum fun r _ =>
        (bsMinus_le_indicator_le_bsPlus hH ha0 hab hb1 hlen
          (Int.fract_nonneg _) (Int.fract_lt_one _)).1
    have hsum_minus : ((∑ r ∈ R t, bsMinus H a b (Int.fract ((r : ℝ) * alpha)) : ℝ) : ℂ) =
        ((((R t).card : ℝ) * ((b - a) - 1 / ((H : ℝ) + 1)) : ℝ) : ℂ) +
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, bsMinusCoeff H a b h * W t h := by
      rw [Complex.ofReal_sum]
      simp_rw [bsMinus_eq_sum]
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      · simp only [bsMinusCoeff, ↓reduceIte, Int.cast_zero, zero_mul, e_zero, mul_one,
                   Finset.sum_const, nsmul_eq_mul]
        push_cast; ring
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.mul_sum]; congr 1
        unfold W
        exact Finset.sum_congr rfl fun r _ => he_fract h r
    have hre := congrArg Complex.re hsum_minus
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hre_ge : -‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, bsMinusCoeff H a b h * W t h‖ ≤
        (∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, bsMinusCoeff H a b h * W t h).re :=
      neg_le_of_abs_le (Complex.abs_re_le_norm _)
    have htb := htail_bound (bsMinusCoeff H a b) (fun h hh => by
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hh
      rw [Finset.mem_Icc] at hmem
      have habs : |h| ≤ (H : ℤ) := abs_le.mpr hmem
      calc ‖bsMinusCoeff H a b h‖
          ≤ 1 / ((H : ℝ) + 1) + min (b - a) (1 / (Real.pi * (|h| : ℝ))) :=
            (norm_bsCoeff_le hab hne habs).2
        _ ≤ 1 / ((H : ℝ) + 1) + 1 / (Real.pi * (|h| : ℝ)) := by gcongr; exact min_le_right _ _)
    have hmul_sub : ((R t).card : ℝ) * (b - a - 1 / ((H : ℝ) + 1)) =
        ((R t).card : ℝ) * (b - a) - ((R t).card : ℝ) / ((H : ℝ) + 1) := by ring
    linarith
  · -- Upper bound via bsPlus
    have hhi : cnt ≤ ∑ r ∈ R t, bsPlus H a b (Int.fract ((r : ℝ) * alpha)) := by
      rw [hcnt_sum]
      exact Finset.sum_le_sum fun r _ =>
        (bsMinus_le_indicator_le_bsPlus hH ha0 hab hb1 hlen
          (Int.fract_nonneg _) (Int.fract_lt_one _)).2
    have hsum_plus : ((∑ r ∈ R t, bsPlus H a b (Int.fract ((r : ℝ) * alpha)) : ℝ) : ℂ) =
        ((((R t).card : ℝ) * ((b - a) + 1 / ((H : ℝ) + 1)) : ℝ) : ℂ) +
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, bsPlusCoeff H a b h * W t h := by
      rw [Complex.ofReal_sum]
      simp_rw [bsPlus_eq_sum]
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      · simp only [bsPlusCoeff, ↓reduceIte, Int.cast_zero, zero_mul, e_zero, mul_one,
                   Finset.sum_const, nsmul_eq_mul]
        push_cast; ring
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.mul_sum]; congr 1
        unfold W
        exact Finset.sum_congr rfl fun r _ => he_fract h r
    have hre := congrArg Complex.re hsum_plus
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have hre_le : (∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, bsPlusCoeff H a b h * W t h).re ≤
        ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, bsPlusCoeff H a b h * W t h‖ :=
      Complex.re_le_norm _
    have htb := htail_bound (bsPlusCoeff H a b) (fun h hh => by
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hh
      rw [Finset.mem_Icc] at hmem
      have habs : |h| ≤ (H : ℤ) := abs_le.mpr hmem
      calc ‖bsPlusCoeff H a b h‖
          ≤ 1 / ((H : ℝ) + 1) + min (b - a) (1 / (Real.pi * (|h| : ℝ))) :=
            (norm_bsCoeff_le hab hne habs).1
        _ ≤ 1 / ((H : ℝ) + 1) + 1 / (Real.pi * (|h| : ℝ)) := by gcongr; exact min_le_right _ _)
    have hmul_add : ((R t).card : ℝ) * (b - a + 1 / ((H : ℝ) + 1)) =
        ((R t).card : ℝ) * (b - a) + ((R t).card : ℝ) / ((H : ℝ) + 1) := by ring
    linarith

end

end ErdosTernaryReduction
