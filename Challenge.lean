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
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

@[expose] public section

namespace ErdosTernaryReduction

open Finset Complex Real

def ternaryDigit (m x : ℕ) : ℕ := (x / 3 ^ (m - 1)) % 3

def IsTwoFreeUpTo (t x : ℕ) : Prop :=
  ∀ j < t, (x / 3 ^ j) % 3 ≠ 2

instance (t x : ℕ) : Decidable (IsTwoFreeUpTo t x) :=
  Nat.decidableBallLT t (fun j _ => (x / 3 ^ j) % 3 ≠ 2)

def isTwoFreeFuel : ℕ → ℕ → Bool
  | 0, x => x == 0
  | fuel + 1, x =>
    if x == 0 then true
    else if x % 3 == 2 then false
    else isTwoFreeFuel fuel (x / 3)

def IsTwoFree (x : ℕ) : Prop :=
  ∀ j : ℕ, (x / 3 ^ j) % 3 ≠ 2

theorem isTwoFreeFuel_eq_true_iff {fuel x : ℕ} (hx : x < 3 ^ fuel) :
    isTwoFreeFuel fuel x = true ↔ IsTwoFree x := by
  sorry

theorem lt_three_pow_succ (x : ℕ) : x < 3 ^ (x + 1) := by
  sorry

instance : DecidablePred IsTwoFree :=
  fun x => decidable_of_iff (isTwoFreeFuel (x + 1) x = true)
    (isTwoFreeFuel_eq_true_iff (lt_three_pow_succ x))

def E_nat (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => IsTwoFree (2 ^ n))).card

noncomputable def E (X : ℝ) : ℕ :=
  E_nat (Nat.ceil X)

noncomputable def alpha : ℝ := Real.log 2 / Real.log 3
noncomputable def L : ℝ := Real.log 3 / Real.log 2
def u (t : ℕ) : ℕ := 2 * 3 ^ (t - 1)

def F (t : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (3 ^ t)).filter (fun x => x % 3 = 1 ∧ IsTwoFreeUpTo t x)

def R (t : ℕ) : Finset ℕ :=
  (Finset.range (u t)).filter (fun r => (2 ^ r) % (3 ^ t) ∈ F t)

noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

noncomputable def distToInt (x : ℝ) : ℝ :=
  abs (x - (round x : ℝ))

noncomputable def W (t : ℕ) (h : ℤ) : ℂ :=
  ∑ r ∈ R t, e ((h : ℝ) * (r : ℝ) * alpha)

noncomputable def S (t : ℕ) (j : ℤ) : ℂ :=
  ∑ r ∈ R t, e ((j : ℝ) * (r : ℝ) / (u t : ℝ))

def primFreqs (k : ℕ) : Finset ℕ :=
  (Finset.range (u k)).filter (fun j => ¬ (3 ∣ j))

noncomputable def psi (k : ℕ) : ℝ :=
  if h : (primFreqs k).Nonempty then
    (primFreqs k).sup' h (fun j => ‖S k (j : ℤ)‖ / ((R k).card : ℝ))
  else 0

def HypW (δ : ℝ) : Prop :=
  ∃ C > 0, ∀ t : ℕ, 1 ≤ t → ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ (2 : ℝ) ^ (δ * (t : ℝ)) →
    ‖W t (h : ℤ)‖ ≤ C * ((R t).card : ℝ) * (2 : ℝ) ^ (-δ * (t : ℝ))

def HypW2 (δ : ℝ) : Prop :=
  ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
    ∑ h ∈ Finset.Icc 1 (Nat.floor ((2 : ℝ) ^ (δ * (t : ℝ)))), ‖W t (h : ℤ)‖ ^ 2 ≤
      C * (((R t).card : ℝ) ^ 2) * (2 : ℝ) ^ (-(2 * δ * (t : ℝ)))

def HypPsi (c : ℝ) : Prop :=
  ∃ C > 0, ∀ k : ℕ, 1 ≤ k → psi k ≤ C * (2 : ℝ) ^ (-c * (k : ℝ))

def IrrationalityMeasure (κ c₀ : ℝ) : Prop :=
  0 < κ ∧ 0 < c₀ ∧ ∀ q : ℕ, 1 ≤ q → c₀ * ((q : ℝ) ^ (-κ)) ≤ distToInt ((q : ℝ) * alpha)

def LagariasIrrationalityMeasure : Prop :=
  IrrationalityMeasure (133 / 10) (1 / 1200)

noncomputable def deltaStar (c κ : ℝ) : ℝ :=
  L * c / ((κ + 1) * (L + c))

noncomputable def betaStar (c κ : ℝ) : ℝ :=
  alpha - alpha * (1 - alpha) * deltaStar c κ

def nu (t : ℕ) (d : ℤ) : ℕ :=
  ((R t ×ˢ R t).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = d)).card

def kappa (t : ℕ) (d : ℕ) : ℕ :=
  ((F t).filter (fun x => (2 ^ d * x) % (3 ^ t) ∈ F t)).card

noncomputable def fejerKernel (H : ℕ) (x : ℝ) : ℂ :=
  ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
    ((1 - (|h| : ℝ) / ((H : ℝ) + 1) : ℝ) : ℂ) * e ((h : ℝ) * x)

def headDigits (t2 : ℕ) : Finset ℕ :=
  (Finset.Ico (3 ^ (t2 - 1)) (2 * 3 ^ (t2 - 1))).filter (fun d => IsTwoFreeUpTo t2 d)

def headArcStarts (t2 : ℕ) : Finset ℕ :=
  (headDigits t2).filter (fun d => d % 3 = 0)

def headArc (t2 d : ℕ) : Set ℝ :=
  Set.Ico (Real.log (d : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ))
          (Real.log ((d + 2 : ℕ) : ℝ) / Real.log 3 - ((t2 - 1 : ℕ) : ℝ))

def I_head (t2 : ℕ) : Set ℝ :=
  ⋃ d ∈ headArcStarts t2, headArc t2 d

noncomputable def q_measure (t2 : ℕ) : ℝ :=
  ∑ d ∈ headArcStarts t2,
    (Real.log ((d + 2 : ℕ) : ℝ) - Real.log (d : ℝ)) / Real.log 3

noncomputable def n0 (t2 : ℕ) : ℕ :=
  Nat.ceil (((t2 - 1 : ℕ) : ℝ) / alpha)

noncomputable def N_count (t t2 : ℕ) : ℕ :=
  open Classical in
  ((R t).filter (fun r : ℕ => Int.fract ((r : ℝ) * alpha) ∈ I_head t2)).card

theorem witness_pow0_twoFree : IsTwoFree (2 ^ 0) := by sorry
theorem witness_pow2_twoFree : IsTwoFree (2 ^ 2) := by sorry
theorem witness_pow8_twoFree : IsTwoFree (2 ^ 8) := by sorry
theorem witness_pow9_not_twoFree : ¬ IsTwoFree (2 ^ 9) := by sorry
theorem witness_pow10_not_twoFree : ¬ IsTwoFree (2 ^ 10) := by sorry

theorem twoFree_exponents_le_1000 :
    (Finset.range 1001).filter (fun n => IsTwoFree (2 ^ n)) = {0, 2, 8} := by sorry
theorem E_nat_1001 : E_nat 1001 = 3 := by sorry
theorem R_one_eq : R 1 = {0} := by sorry
theorem R_two_eq : R 2 = {0, 2} := by sorry
theorem R_three_eq : R 3 = {0, 2, 6, 8} := by sorry
theorem R_four_eq : R 4 = {0, 2, 8, 18, 20, 24, 26, 42} := by sorry

theorem two_pow_u_eq (k : ℕ) (hk : 1 ≤ k) :
    ∃ a : ℕ, a % 3 = 1 ∧ 2 ^ (u k) = 1 + 3 ^ k * a := by sorry

theorem orderOf_two_mod_three_pow {k : ℕ} (hk : 1 ≤ k) :
    orderOf (2 : ZMod (3 ^ k)) = u k := by sorry

theorem image_R_two_pow_eq_F {k : ℕ} (hk : 1 ≤ k) :
    (R k).image (fun r => 2 ^ r % 3 ^ k) = F k := by sorry

theorem card_R {k : ℕ} (hk : 1 ≤ k) : (R k).card = 2 ^ (k - 1) := by sorry
theorem even_of_mem_R {k r : ℕ} (hk : 1 ≤ k) (hr : r ∈ R k) : Even r := by sorry
theorem lagarias_E_le_two_rpow_alpha {X : ℝ} (hX : 1 ≤ X) :
    (E X : ℝ) ≤ 2 * X ^ alpha := by sorry

theorem card_lifts_R {k t r' : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) (hr' : r' ∈ R k) :
    ((R t).filter (fun r => r % u k = r')).card = 2 ^ (t - k) := by sorry

theorem S_succ_recursion {k : ℕ} (hk : 1 ≤ k) {j : ℤ} (hj : ¬ (3 : ℤ) ∣ j) :
    S (k + 1) j =
      -e (2 * (j : ℝ) / 3) *
        ∑ r ∈ R k, e ((j : ℝ) * (r : ℝ) / (u (k + 1) : ℝ) -
          (j : ℝ) * (ternaryDigit (k + 1) (2 ^ r) : ℝ) / 3) := by sorry

theorem parseval_S {k : ℕ} (_hk : 1 ≤ k) :
    (1 / (u k : ℝ)) * ∑ j ∈ Finset.range (u k), ‖S k (j : ℤ)‖ ^ 2 = ((R k).card : ℝ) := by sorry

theorem kappa_two_eq_fib {t : ℕ} (ht : 1 ≤ t) : kappa t 2 = Nat.fib t := by sorry

theorem prop_bridge_fejer (t H : ℕ) :
    ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        (1 - (|h| : ℝ) / ((H : ℝ) + 1)) * ‖W t h‖ ^ 2 =
      ∑ d ∈ Finset.Ioo (-(u t : ℤ)) (u t : ℤ),
        (nu t d : ℝ) * (fejerKernel H ((d : ℝ) * alpha)).re := by sorry

theorem prop_bridge_kappa_zero {t : ℕ} (ht : 1 ≤ t) :
    kappa t 0 = nu t 0 ∧ nu t 0 = (R t).card := by sorry

theorem prop_bridge_kappa_odd {t d : ℕ} (ht : 1 ≤ t) (hd : Odd d) :
    kappa t d = 0 := by sorry

theorem prop_bridge_kappa_wrap {t d : ℕ} (ht : 1 ≤ t) (_hd0 : 0 < d) (hdu : d < u t) :
    kappa t d = nu t (d : ℤ) + nu t ((u t - d : ℕ) : ℤ) := by sorry

theorem prop_bridge_char_sq {t : ℕ} (ht : 1 ≤ t) (j : ℤ) :
    ((‖S t j‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ Finset.range (u t),
        (kappa t d : ℂ) * e (-(j : ℝ) * (d : ℝ) / (u t : ℝ)) := by sorry

theorem hypPsi_iff_kappa_dft (c : ℝ) :
    HypPsi c ↔
      ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ j ∈ primFreqs k,
        ‖∑ d ∈ Finset.range (u k),
          (kappa k d : ℂ) * e (-(j : ℝ) * (d : ℝ) / (u k : ℝ))‖ ≤
        C ^ 2 * (((R k).card : ℝ) ^ 2) * (2 : ℝ) ^ (-(2 * c * (k : ℝ))) := by sorry

theorem riesz_product_parseval (m : ℕ) :
    ∑ ξ ∈ Finset.range (3 ^ m),
      ∏ j ∈ Finset.Icc 1 m, ‖(1 : ℂ) + e ((ξ : ℝ) / (3 ^ j : ℝ))‖ ^ 2 = (6 : ℝ) ^ m := by sorry

theorem beurling_selberg_arc_discrepancy {t H : ℕ} (hH : 1 ≤ H) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hlen : b - a < 1) :
    |(((R t).filter (fun r : ℕ => a ≤ Int.fract ((r : ℝ) * alpha) ∧
        Int.fract ((r : ℝ) * alpha) < b)).card : ℝ) - ((R t).card : ℝ) * (b - a)| ≤
      ((R t).card : ℝ) / ((H : ℝ) + 1) +
      2 * ∑ h ∈ Finset.Icc 1 H,
        (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖ := by sorry

theorem q_measure_le {t2 : ℕ} (ht2 : 2 ≤ t2) :
    q_measure t2 < (1 / Real.log 3) * ((2 / 3 : ℝ) ^ (t2 - 1)) ∧
    q_measure t2 ≤ (92 / 100 : ℝ) * ((2 / 3 : ℝ) ^ (t2 - 1)) := by sorry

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
            (1 / ((H : ℝ) + 1) + 1 / (Real.pi * (h : ℝ))) * ‖W t (h : ℤ)‖) := by sorry

theorem delta_lt_one_of_hypW2 {δ : ℝ} (hW2 : HypW2 δ) : δ < 1 := by sorry
theorem delta_lt_one_of_hypW {δ : ℝ} (hW : HypW δ) : δ < 1 := by sorry

theorem cor_w2_saving {δ : ℝ} (hδ : 0 < δ) (hW2 : HypW2 δ) :
    δ < 1 ∧
    (∃ K > 0, ∀ X : ℝ, 2 ≤ X → (E X : ℝ) ≤ K * X ^ (alpha - alpha * (1 - alpha) * δ)) ∧
    (∃ K_ind > 0, ∀ t : ℕ, 1 ≤ t →
      let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
        K_ind * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) := by sorry

theorem cor_w_pointwise_saving {δ : ℝ} (hδ : 0 < δ) (hW : HypW δ) :
    δ < 1 ∧
    (∃ K > 0, ∀ X : ℝ, 2 ≤ X →
      (E X : ℝ) ≤ K * X ^ (alpha - alpha * (1 - alpha) * δ) * Real.log X) ∧
    (∃ K_ind > 0, ∀ t : ℕ, 1 ≤ t →
      let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
      |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
        K_ind * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) := by sorry

theorem prop_fourier_tail {t h : ℕ} (ht : 1 ≤ t) (hh : 1 ≤ h) :
    ‖W t (h : ℤ)‖ / ((R t).card : ℝ) ≤
      min 1 (1 / (2 * (u t : ℝ) * distToInt ((h : ℝ) * alpha))) +
      ∑ k ∈ Finset.Icc 1 t,
        psi k * (min 1 (1 / (2 * (3 : ℝ) ^ (t - k) * distToInt ((u k : ℝ) * (h : ℝ) * alpha))) +
          ((3 : ℝ) ^ ((k : ℤ) - (t : ℤ))) * (2 + Real.log (u k : ℝ))) := by sorry

theorem betaStar_lt_alpha {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) : betaStar c κ < alpha := by sorry

theorem thm_conditional_saving_W {κ c₀ c δ : ℝ}
    (hirr : IrrationalityMeasure κ c₀) (hpsi : HypPsi c)
    (hc : 0 < c) (hδ0 : 0 < δ) (hδlt : δ < deltaStar c κ) :
    HypW δ := by sorry

theorem thm_conditional_saving {κ c₀ c : ℝ}
    (hirr : IrrationalityMeasure κ c₀) (hpsi : HypPsi c) (hc : 0 < c) :
    (∀ δ : ℝ, 0 < δ → δ < deltaStar c κ → HypW δ) ∧
    (∀ β : ℝ, betaStar c κ < β →
      ∃ K > 0, ∀ X : ℝ, 2 ≤ X → (E X : ℝ) ≤ K * X ^ β) ∧
    (∀ δ : ℝ, 0 < δ → δ < deltaStar c κ →
      ∃ K_ind > 0, ∀ t : ℕ, 1 ≤ t →
        let t2 := max 2 (Nat.ceil (δ * (t : ℝ) / L))
        |(N_count t t2 : ℝ) - ((R t).card : ℝ) * q_measure t2| ≤
          K_ind * (t : ℝ) * ((R t).card : ℝ) * (2 : ℝ) ^ (-(δ * (1 - alpha) * (t : ℝ)))) := by sorry

theorem numerical_bounds_lagarias_half :
    (0.026579 : ℝ) < deltaStar (1 / 2) (133 / 10) ∧
    deltaStar (1 / 2) (133 / 10) < (0.026581 : ℝ) ∧
    (0.624740 : ℝ) < betaStar (1 / 2) (133 / 10) ∧
    betaStar (1 / 2) (133 / 10) < (0.624741 : ℝ) := by sorry

theorem numerical_bounds_lagarias_035 :
    (0.020048 : ℝ) < deltaStar (7 / 20) (133 / 10) ∧
    deltaStar (7 / 20) (133 / 10) < (0.020049 : ℝ) ∧
    (0.626261 : ℝ) < betaStar (7 / 20) (133 / 10) ∧
    betaStar (7 / 20) (133 / 10) < (0.626262 : ℝ) := by sorry

theorem numerical_bounds_optimal_half :
    (0.190046 : ℝ) < deltaStar (1 / 2) 1 ∧
    deltaStar (1 / 2) 1 < (0.190047 : ℝ) ∧
    (0.586675 : ℝ) < betaStar (1 / 2) 1 ∧
    betaStar (1 / 2) 1 < (0.586676 : ℝ) := by sorry

theorem thm_conditional_saving_lagarias_half
    (hLag : LagariasIrrationalityMeasure) (hpsi : HypPsi (1 / 2)) :
    HypW (0.0265 : ℝ) ∧
    (∃ K > 0, ∀ X : ℝ, 2 ≤ X → (E X : ℝ) ≤ K * X ^ (0.6248 : ℝ)) := by sorry

theorem thm_conditional_saving_lagarias_035
    (hLag : LagariasIrrationalityMeasure) (hpsi : HypPsi (7 / 20)) :
    HypW (0.0200 : ℝ) ∧
    (∃ K > 0, ∀ X : ℝ, 2 ≤ X → (E X : ℝ) ≤ K * X ^ (0.6263 : ℝ)) := by sorry

theorem thm_conditional_saving_optimal_kappa
    (hopt : ∀ ε > 0, ∃ c₀ > 0, IrrationalityMeasure (1 + ε) c₀) (hpsi : HypPsi (1 / 2)) :
    HypW (0.1900 : ℝ) ∧
    (∃ K > 0, ∀ X : ℝ, 2 ≤ X → (E X : ℝ) ≤ K * X ^ (0.5867 : ℝ)) := by sorry

end ErdosTernaryReduction
