/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosTernaryReduction.TailLift

import Mathlib.Tactic

/-!
# Proposition 4 (Prop. 21): Fejér Mean-Square and Autocorrelation Bridge

Proves all three parts of Proposition 4 (`prop:bridge`) unconditionally in pure-kernel
Lean 4, together with the Fejér kernel nonnegativity identity, the equivalence of
Hypothesis `Ψ(c)` to the DFT bound on `κ_k(d)`, and the Riesz-product Parseval identity
`∑_{ξ < 3^m} ∏_{j=1}^m |1 + e(ξ / 3^j)|^2 = 6^m` from Section 3.4.
-/

@[expose] public section

namespace ErdosTernaryReduction

open Finset Complex Real

/-! ## Section 1: Fejér Kernel Identities and Nonnegativity -/

/-- Exact pair-count identity: for `h ∈ [-H, H]`, the number of `(k, l) ∈ [0, H]^2` with
`k - l = h` is `H + 1 - |h|`. -/
private theorem card_diff_pairs_range (H : ℕ) {h : ℤ}
    (hh : h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ)) :
    (((Finset.range (H + 1) ×ˢ Finset.range (H + 1)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℝ) =
      ((H : ℝ) + 1) - (|h| : ℝ) := by
  rw [Finset.mem_Icc] at hh
  have hcard :
      ((Finset.range (H + 1) ×ˢ Finset.range (H + 1)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card = H + 1 - h.natAbs := by
    by_cases h0 : 0 ≤ h
    · set a := h.toNat
      have ha : (a : ℤ) = h := Int.toNat_of_nonneg h0
      have hna : h.natAbs = a := by omega
      rw [hna, ← Finset.card_range (H + 1 - a)]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
        ext <;> omega
      · intro l hl
        simp only [Finset.mem_range] at hl
        refine ⟨(l + a, l), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
    · set a := (-h).toNat
      have ha : (a : ℤ) = -h := Int.toNat_of_nonneg (by omega)
      have hna : h.natAbs = a := by omega
      rw [hna, ← Finset.card_range (H + 1 - a)]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
        ext <;> omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        refine ⟨(k, k + a), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
  rw [hcard]
  have hle : h.natAbs ≤ H + 1 := by omega
  have habs : (h.natAbs : ℝ) = (|h| : ℝ) := by simp
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, habs]

/-- The Fejér kernel equals the normalized squared modulus of the Dirichlet exponential sum:
`((H + 1) : ℂ) * fejerKernel H x = ‖∑_{k=0}^H e(k x)‖^2`. -/
theorem fejerKernel_mul_eq_norm_sq (H : ℕ) (x : ℝ) :
    (((H : ℝ) + 1 : ℝ) : ℂ) * fejerKernel H x =
      ((‖∑ k ∈ Finset.range (H + 1), e ((k : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) := by
  have hHpos : ((H : ℝ) + 1) ≠ 0 := by positivity
  -- Expand RHS as double sum over (k, l) and group by h = k - l
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
  have hrhs : ∑ k ∈ Finset.range (H + 1),
      e ((k : ℝ) * x) * ∑ l ∈ Finset.range (H + 1), starRingEnd ℂ (e ((l : ℝ) * x)) =
      ∑ p ∈ Finset.range (H + 1) ×ˢ Finset.range (H + 1),
        e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← e_neg, ← e_add]
    congr 1; push_cast; ring
  rw [hrhs]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc (-(H : ℤ)) (H : ℤ))
        (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
        (fun p hp => by
          simp only [Finset.mem_product, Finset.mem_range] at hp
          simp only [Finset.mem_Icc]; omega)]
  unfold fejerKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hconst : ∑ p ∈ (Finset.range (H + 1) ×ˢ Finset.range (H + 1)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h),
        e ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) =
      (((Finset.range (H + 1) ×ˢ Finset.range (H + 1)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℂ) * e ((h : ℝ) * x) := by
    rw [Finset.sum_congr rfl (fun p hp => by
          rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
  rw [hconst, ← mul_assoc]
  congr 1
  have hc := card_diff_pairs_range H hh
  have hreal : ((H : ℝ) + 1) * (1 - (|h| : ℝ) / ((H : ℝ) + 1)) =
      (((Finset.range (H + 1) ×ˢ Finset.range (H + 1)).filter
        (fun p => (p.1 : ℤ) - (p.2 : ℤ) = h)).card : ℝ) := by
    rw [hc]; field_simp
  exact_mod_cast hreal

theorem fejerKernel_eq_ofReal (H : ℕ) (x : ℝ) :
    fejerKernel H x =
      ((‖∑ k ∈ Finset.range (H + 1), e ((k : ℝ) * x)‖ ^ 2 / ((H : ℝ) + 1) : ℝ) : ℂ) := by
  have hHpos : (((H : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply mul_left_cancel₀ hHpos
  rw [fejerKernel_mul_eq_norm_sq, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ (by positivity : ((H : ℝ) + 1) ≠ 0)]

theorem fejerKernel_im_eq_zero (H : ℕ) (x : ℝ) : (fejerKernel H x).im = 0 := by
  rw [fejerKernel_eq_ofReal, Complex.ofReal_im]

theorem fejerKernel_re_nonneg (H : ℕ) (x : ℝ) : 0 ≤ (fejerKernel H x).re := by
  rw [fejerKernel_eq_ofReal, Complex.ofReal_re]
  positivity

theorem fejerKernel_zero (H : ℕ) : (fejerKernel H 0).re = (H : ℝ) + 1 := by
  rw [fejerKernel_eq_ofReal, Complex.ofReal_re]
  simp only [mul_zero, e_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hnorm : ‖((H + 1 : ℕ) : ℂ)‖ = (H : ℝ) + 1 := by
    rw [show ((H + 1 : ℕ) : ℂ) = (((H : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm, sq, mul_div_cancel_right₀ _ (by positivity)]

theorem fejerKernel_re_eq_sum (H : ℕ) (x : ℝ) :
    (fejerKernel H x).re =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        (1 - (|h| : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * Real.pi * ((h : ℝ) * x)) := by
  unfold fejerKernel
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, e_re]

/-! ## Section 2: Proposition 4(1) — Fejér Mean-Square Identity -/

/-- Expanding `‖W_t(h)‖^2` over difference counts `ν_t(d)`. -/
theorem norm_W_sq_eq_sum_nu (t : ℕ) (h : ℤ) :
    ((‖W t h‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ Finset.Ioo (-(u t : ℤ)) (u t : ℤ),
        (nu t d : ℂ) * e ((h : ℝ) * (d : ℝ) * alpha) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, W, map_sum, Finset.sum_mul]
  have hprod : ∑ r ∈ R t, e ((h : ℝ) * (r : ℝ) * alpha) *
        ∑ r' ∈ R t, starRingEnd ℂ (e ((h : ℝ) * (r' : ℝ) * alpha)) =
      ∑ p ∈ R t ×ˢ R t, e ((h : ℝ) * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * alpha) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [← e_neg, ← e_add]
    congr 1; push_cast; ring
  rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Ioo (-(u t : ℤ)) (u t : ℤ))
        (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
        (fun p hp => by
          simp only [Finset.mem_product] at hp
          have h1 := (mem_R_iff.mp hp.1).1
          have h2 := (mem_R_iff.mp hp.2).1
          simp only [Finset.mem_Ioo]; omega)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Proposition 4(1) (`prop:bridge` part 1): Exact Fejér mean-square identity. -/
theorem prop_bridge_fejer (t H : ℕ) :
    ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        (1 - (|h| : ℝ) / ((H : ℝ) + 1)) * ‖W t h‖ ^ 2 =
      ∑ d ∈ Finset.Ioo (-(u t : ℤ)) (u t : ℤ),
        (nu t d : ℝ) * (fejerKernel H ((d : ℝ) * alpha)).re := by
  have hC : ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
        ((1 - (|h| : ℝ) / ((H : ℝ) + 1) : ℝ) : ℂ) * ((‖W t h‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ Finset.Ioo (-(u t : ℤ)) (u t : ℤ),
        (nu t d : ℂ) * fejerKernel H ((d : ℝ) * alpha) := by
    simp_rw [norm_W_sq_eq_sum_nu, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold fejerKernel
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have harg : (h : ℝ) * (d : ℝ) * alpha = (h : ℝ) * ((d : ℝ) * alpha) := by ring
    rw [harg]
    ring
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
             zero_mul, sub_zero, Complex.natCast_re, Complex.natCast_im] at hre
  exact hre

/-- Folded form of Proposition 4(1) (splitting `h = 0` and pairing `h` with `-h`, used in
Corollary 3 to prove `δ < 1`). -/
theorem prop_bridge_fejer_folded (t H : ℕ) :
    ((R t).card : ℝ) ^ 2 +
      2 * ∑ h ∈ Finset.Icc 1 H, (1 - (h : ℝ) / ((H : ℝ) + 1)) * ‖W t (h : ℤ)‖ ^ 2 =
      ∑ d ∈ Finset.Ioo (-(u t : ℤ)) (u t : ℤ),
        (nu t d : ℝ) * (fejerKernel H ((d : ℝ) * alpha)).re := by
  rw [← prop_bridge_fejer t H]
  -- Split Icc (-H) H into {0} ∪ Icc 1 H ∪ (Icc 1 H).image (-·)
  let f : ℤ → ℝ := fun h => (1 - (|h| : ℝ) / ((H : ℝ) + 1)) * ‖W t h‖ ^ 2
  have hfeven : ∀ h : ℤ, f (-h) = f h := fun h => by
    simp [f, norm_W_neg]
  have hf0 : f 0 = ((R t).card : ℝ) ^ 2 := by
    simp only [f, abs_zero, Int.cast_zero, zero_div, sub_zero, one_mul, W_zero]
    rw [Complex.norm_natCast]
  have hpos : (Finset.Icc (1 : ℤ) (H : ℤ)) = (Finset.Icc 1 H).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨z.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      omega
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
    rcases hz2 with ⟨y, ⟨hy1, _⟩, rfl⟩
    omega
  change _ = ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f h
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, hf0,
      Finset.sum_image (fun _ _ _ _ heq => neg_injective heq)]
  simp_rw [hfeven]
  rw [hpos, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, f, Int.cast_natCast]
  have habs_nat : ∀ x : ℕ, |(x : ℝ)| = (x : ℝ) := fun x => abs_of_nonneg (Nat.cast_nonneg x)
  simp_rw [habs_nat]
  ring

/-! ## Section 3: Proposition 4(2) — Cyclic Wrap `κ_t(d) = ν_t(d) + ν_t(u_t - d)` -/

theorem nu_zero (t : ℕ) : nu t 0 = (R t).card := by
  unfold nu
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    ext <;> omega
  · intro r hr
    refine ⟨(r, r), ?_, rfl⟩
    simp [hr]

theorem nu_neg (t : ℕ) (d : ℤ) : nu t (-d) = nu t d := by
  unfold nu
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p1 _ p2 _ heq
    ext
    · exact congrArg Prod.snd heq
    · exact congrArg Prod.fst heq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩

/-- Via the bijection `r ↦ 2^r % 3^t` from `R_t` onto `F_t`, `κ_t(d)` counts shifted
pairs `r' ∈ R_t` with `(r' + d) % u_t ∈ R_t`. -/
theorem kappa_eq_card_R_shift {t : ℕ} (ht : 1 ≤ t) (d : ℕ) :
    kappa t d = ((R t).filter (fun r' => (r' + d) % u t ∈ R t)).card := by
  unfold kappa
  symm
  refine Finset.card_bij (fun r' _ => 2 ^ r' % 3 ^ t) ?_ ?_ ?_
  · intro r' hr'
    simp only [Finset.mem_filter] at hr' ⊢
    rcases hr' with ⟨hr'R, hshift⟩
    have hr'F := (mem_R_iff.mp hr'R).2
    refine ⟨hr'F, ?_⟩
    -- (2^d * (2^r' % 3^t)) % 3^t = 2^((r' + d) % u t) % 3^t
    have hmod : (2 ^ d * (2 ^ r' % 3 ^ t)) % 3 ^ t = 2 ^ ((r' + d) % u t) % 3 ^ t := by
      have h1 : 2 ^ d * (2 ^ r' % 3 ^ t) ≡ 2 ^ (r' + d) [MOD 3 ^ t] := by
        calc 2 ^ d * (2 ^ r' % 3 ^ t) ≡ 2 ^ d * 2 ^ r' [MOD 3 ^ t] :=
              (Nat.ModEq.refl _).mul (Nat.mod_modEq _ _)
          _ = 2 ^ (r' + d) := by rw [pow_add, mul_comm]
      have h2 : 2 ^ (r' + d) ≡ 2 ^ ((r' + d) % u t) [MOD 3 ^ t] := by
        conv_lhs => rw [show r' + d = (r' + d) % u t + ((r' + d) / u t) * u t by
          have := Nat.div_add_mod (r' + d) (u t); linarith]
        rw [pow_add, pow_mul]
        have hpow : (2 ^ ((r' + d) / u t)) ^ u t ≡ 1 [MOD 3 ^ t] := by
          rw [← pow_mul, mul_comm, pow_mul]
          simpa using (two_pow_u_mod_three_pow ht).pow ((r' + d) / u t)
        simpa using (Nat.ModEq.refl (2 ^ ((r' + d) % u t))).mul hpow
      exact h1.trans h2
    rw [hmod]
    exact (mem_R_iff.mp hshift).2
  · intro r1 hr1 r2 hr2 heq
    exact two_pow_mod_injOn_R ht (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 heq
  · intro x hx
    simp only [Finset.mem_filter] at hx
    rcases hx with ⟨hxF, h2dxF⟩
    have hxImg : x ∈ (R t).image (fun r => 2 ^ r % 3 ^ t) := by
      rwa [image_R_two_pow_eq_F ht]
    rcases Finset.mem_image.mp hxImg with ⟨r', hr'R, rfl⟩
    refine ⟨r', ?_, rfl⟩
    simp only [Finset.mem_filter]
    refine ⟨hr'R, ?_⟩
    rw [mem_R_iff]
    refine ⟨Nat.mod_lt _ (u_pos t), ?_⟩
    have hmod : 2 ^ ((r' + d) % u t) % 3 ^ t = (2 ^ d * (2 ^ r' % 3 ^ t)) % 3 ^ t := by
      have h1 : 2 ^ d * (2 ^ r' % 3 ^ t) ≡ 2 ^ (r' + d) [MOD 3 ^ t] := by
        calc 2 ^ d * (2 ^ r' % 3 ^ t) ≡ 2 ^ d * 2 ^ r' [MOD 3 ^ t] :=
              (Nat.ModEq.refl _).mul (Nat.mod_modEq _ _)
          _ = 2 ^ (r' + d) := by rw [pow_add, mul_comm]
      have h2 : 2 ^ (r' + d) ≡ 2 ^ ((r' + d) % u t) [MOD 3 ^ t] := by
        conv_lhs => rw [show r' + d = (r' + d) % u t + ((r' + d) / u t) * u t by
          have := Nat.div_add_mod (r' + d) (u t); linarith]
        rw [pow_add, pow_mul]
        have hpow : (2 ^ ((r' + d) / u t)) ^ u t ≡ 1 [MOD 3 ^ t] := by
          rw [← pow_mul, mul_comm, pow_mul]
          simpa using (two_pow_u_mod_three_pow ht).pow ((r' + d) / u t)
        simpa using (Nat.ModEq.refl (2 ^ ((r' + d) % u t))).mul hpow
      exact (h1.trans h2).symm
    rw [hmod]
    exact h2dxF

/-- Proposition 4(2a): `κ_t(0) = ν_t(0) = |R_t|`. -/
theorem prop_bridge_kappa_zero {t : ℕ} (ht : 1 ≤ t) :
    kappa t 0 = nu t 0 ∧ nu t 0 = (R t).card := by
  rw [nu_zero, kappa_eq_card_R_shift ht]
  refine ⟨?_, rfl⟩
  congr 1
  ext r'
  simp only [Finset.mem_filter, add_zero, and_iff_left_iff_imp]
  intro hr'
  rwa [Nat.mod_eq_of_lt (mem_R_iff.mp hr').1]

/-- Proposition 4(2b): `κ_t(d) = 0` for every odd `d`. -/
theorem prop_bridge_kappa_odd {t d : ℕ} (ht : 1 ≤ t) (hd : Odd d) :
    kappa t d = 0 := by
  rw [kappa_eq_card_R_shift ht, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r' hr' hshift
  have hr'_even : Even r' := even_of_mem_R ht hr'
  have hs_even : Even ((r' + d) % u t) := even_of_mem_R ht hshift
  have hu_even : 2 ∣ u t := ⟨3 ^ (t - 1), rfl⟩
  have hmod2 : ((r' + d) % u t) % 2 = (r' + d) % 2 := Nat.mod_mod_of_dvd _ hu_even
  obtain ⟨a, ha⟩ := hr'_even
  obtain ⟨b, hb⟩ := hd
  obtain ⟨c, hc⟩ := hs_even
  omega

/-- Proposition 4(2c): Cyclic wrap identity `κ_t(d) = ν_t(d) + ν_t(u_t - d)` for `0 < d < u_t`. -/
theorem prop_bridge_kappa_wrap {t d : ℕ} (ht : 1 ≤ t) (_hd0 : 0 < d) (hdu : d < u t) :
    kappa t d = nu t (d : ℤ) + nu t ((u t - d : ℕ) : ℤ) := by
  rw [kappa_eq_card_R_shift ht]
  -- Split {r' ∈ R t : (r' + d) % u t ∈ R t} into r' + d < u t (no wrap) and u t ≤ r' + d (wrap)
  let A := (R t).filter (fun r' => (r' + d) % u t ∈ R t ∧ r' + d < u t)
  let B := (R t).filter (fun r' => (r' + d) % u t ∈ R t ∧ u t ≤ r' + d)
  have hsplit : (R t).filter (fun r' => (r' + d) % u t ∈ R t) = A ∪ B := by
    ext r'
    simp only [A, B, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge (r' + d) (u t) with hlt | hge
      · exact Or.inl ⟨h1, h2, hlt⟩
      · exact Or.inr ⟨h1, h2, hge⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]; intro r' _ h1 h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · -- |A| = nu t d via r' ↦ (r' + d, r')
    unfold nu
    refine Finset.card_bij (fun r' _ => (r' + d, r')) ?_ ?_ ?_
    · intro r' hr'
      simp only [A, Finset.mem_filter, Finset.mem_product] at hr' ⊢
      rcases hr' with ⟨hr'R, hshift, hlt⟩
      rw [Nat.mod_eq_of_lt hlt] at hshift
      exact ⟨⟨hshift, hr'R⟩, by omega⟩
    · intro r1 _ r2 _ heq; exact congrArg Prod.snd heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hp1, hp2⟩, hdiff⟩
      have hp1lt := (mem_R_iff.mp hp1).1
      have heq1 : p.1 = p.2 + d := by omega
      refine ⟨p.2, ?_, by ext <;> omega⟩
      simp only [A, Finset.mem_filter]
      refine ⟨hp2, ?_, by omega⟩
      rwa [Nat.mod_eq_of_lt (by omega), ← heq1]
  · -- |B| = nu t (u_t - d) via r' ↦ (r', r' + d - u_t)
    unfold nu
    refine Finset.card_bij (fun r' _ => (r', r' + d - u t)) ?_ ?_ ?_
    · intro r' hr'
      simp only [B, Finset.mem_filter, Finset.mem_product] at hr' ⊢
      rcases hr' with ⟨hr'R, hshift, hge⟩
      have hr'lt := (mem_R_iff.mp hr'R).1
      have hmod : (r' + d) % u t = r' + d - u t := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hshift
      exact ⟨⟨hr'R, hshift⟩, by omega⟩
    · intro r1 _ r2 _ heq; exact congrArg Prod.fst heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hp1, hp2⟩, hdiff⟩
      have hp1lt := (mem_R_iff.mp hp1).1
      have hp2lt := (mem_R_iff.mp hp2).1
      refine ⟨p.1, ?_, by ext <;> omega⟩
      simp only [B, Finset.mem_filter]
      have hge : u t ≤ p.1 + d := by omega
      have hmod : (p.1 + d) % u t = p.2 := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      exact ⟨hp1, hmod.symm ▸ hp2, hge⟩

theorem kappa_symm {t d : ℕ} (ht : 1 ≤ t) (hd0 : 0 < d) (hdu : d < u t) :
    kappa t (u t - d) = kappa t d := by
  rw [prop_bridge_kappa_wrap ht (by omega) (by omega),
      prop_bridge_kappa_wrap ht hd0 hdu, Nat.sub_sub_self (le_of_lt hdu), add_comm]

/-! ## Section 4: Proposition 4(3) — Cyclic Fourier Identity for `|S_t(j)|^2` -/

/-- Proposition 4(3) (`prop:bridge` part 3):
`|S_t(j)|^2 = ∑_{d = 0}^{u_t - 1} κ_t(d) e(-j d / u_t)`. -/
theorem prop_bridge_char_sq {t : ℕ} (ht : 1 ≤ t) (j : ℤ) :
    ((‖S t j‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ Finset.range (u t),
        (kappa t d : ℂ) * e (-(j : ℝ) * (d : ℝ) / (u t : ℝ)) := by
  -- First express ‖S t j‖^2 = ∑_{r, r' ∈ R t} e(j(r' - r) / u t) = ∑_{d < u t} κ_t(d) e(-j d / u t)
  -- Since (‖S t j‖^2) = S t (-j) * S t j = ∑_{r, r' ∈ R t} e(-j (r - r') / u t)!
  have hconj : ((‖S t j‖ ^ 2 : ℝ) : ℂ) = S t (-j) * S t j := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, S_neg, mul_comm]
  rw [hconj, S, S, Finset.sum_mul]
  have hprod : ∑ r ∈ R t, e (((-j : ℤ) : ℝ) * (r : ℝ) / (u t : ℝ)) *
        ∑ r' ∈ R t, e ((j : ℝ) * (r' : ℝ) / (u t : ℝ)) =
      ∑ p ∈ R t ×ˢ R t,
        e (-(j : ℝ) * ((((p.1 + u t - p.2) % u t : ℕ) : ℝ)) / (u t : ℝ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' hr' => ?_
    rw [← e_add]
    have hu_ne : (u t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (u_pos t))
    have hr'lt := (mem_R_iff.mp hr').1
    set d := (r + u t - r') % u t
    have hd_mod : ∃ q : ℤ, (r : ℤ) - (r' : ℤ) = (d : ℤ) + q * (u t : ℤ) := by
      set qn : ℕ := (r + u t - r') / u t
      refine ⟨(qn : ℤ) - 1, ?_⟩
      have hdiv : u t * qn + d = r + u t - r' := Nat.div_add_mod (r + u t - r') (u t)
      have hle : r' ≤ r + u t := by omega
      have hdivZ : (u t : ℤ) * (qn : ℤ) + (d : ℤ) = (r : ℤ) + (u t : ℤ) - (r' : ℤ) := by
        have h1 : ((u t * qn + d : ℕ) : ℤ) = ((r + u t - r' : ℕ) : ℤ) := by exact_mod_cast hdiv
        rw [Nat.cast_sub hle] at h1
        push_cast at h1
        exact h1
      linarith
    obtain ⟨q, hq⟩ := hd_mod
    have harg : ((-j : ℤ) : ℝ) * (r : ℝ) / (u t : ℝ) + (j : ℝ) * (r' : ℝ) / (u t : ℝ) =
        -(j : ℝ) * (d : ℝ) / (u t : ℝ) + ((-j * q : ℤ) : ℝ) := by
      have hqr : (r : ℝ) - (r' : ℝ) = (d : ℝ) + (q : ℝ) * (u t : ℝ) := by exact_mod_cast hq
      push_cast
      field_simp
      linear_combination -(j : ℝ) * hqr
    rw [harg, e_add_int]
  rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (u t))
        (g := fun p : ℕ × ℕ => (p.1 + u t - p.2) % u t)
        (fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ (u_pos t)))]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
      Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Show the fiber cardinality equals kappa t d!
  rw [kappa_eq_card_R_shift ht d]
  congr 1
  rw [Finset.mem_range] at hd
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases hp with ⟨⟨hp1, hp2⟩, hmod⟩
    have hp1lt := (mem_R_iff.mp hp1).1
    have hp2lt := (mem_R_iff.mp hp2).1
    refine ⟨hp2, ?_⟩
    have heq : (p.2 + d) % u t = p.1 := by
      have h1 : p.2 + d ≡ p.2 + (p.1 + u t - p.2) [MOD u t] :=
        (Nat.ModEq.refl p.2).add (hmod.symm ▸ Nat.mod_modEq _ _)
      have h2 : p.2 + (p.1 + u t - p.2) = p.1 + u t := by omega
      rw [h2, Nat.ModEq] at h1
      have h3 : (p.1 + u t) % u t = p.1 := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hp1lt]
      exact h1.trans h3
    rwa [heq]
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_product] at hp1 hp2
    have h1lt := (mem_R_iff.mp hp1.1.1).1
    have h2lt := (mem_R_iff.mp hp2.1.1).1
    have h12lt := (mem_R_iff.mp hp1.1.2).1
    have hmod1 : (p1.2 + d) % u t = p1.1 := by
      have h1 : p1.2 + d ≡ p1.2 + (p1.1 + u t - p1.2) [MOD u t] :=
        (Nat.ModEq.refl p1.2).add (hp1.2.symm ▸ Nat.mod_modEq _ _)
      rw [show p1.2 + (p1.1 + u t - p1.2) = p1.1 + u t by omega, Nat.ModEq] at h1
      exact h1.trans (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1lt])
    have hmod2 : (p2.2 + d) % u t = p2.1 := by
      have h1 : p2.2 + d ≡ p2.2 + (p2.1 + u t - p2.2) [MOD u t] :=
        (Nat.ModEq.refl p2.2).add (hp2.2.symm ▸ Nat.mod_modEq _ _)
      rw [show p2.2 + (p2.1 + u t - p2.2) = p2.1 + u t by omega, Nat.ModEq] at h1
      exact h1.trans (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2lt])
    ext
    · rw [← hmod1, ← hmod2, heq]
    · exact heq
  · intro r' hr'
    simp only [Finset.mem_filter] at hr'
    rcases hr' with ⟨hr'R, hshift⟩
    have hr'lt := (mem_R_iff.mp hr'R).1
    refine ⟨((r' + d) % u t, r'), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hshift, hr'R⟩, ?_⟩
    have h1 : ((r' + d) % u t + u t - r') % u t = d := by
      have hge : r' ≤ (r' + d) % u t + u t := by omega
      have hu0 : u t ≡ 0 [MOD u t] := by rw [Nat.ModEq, Nat.mod_self, Nat.zero_mod]
      have hcong : (r' + d) % u t + u t - r' + r' ≡ d + r' [MOD u t] := by
        rw [Nat.sub_add_cancel hge]
        calc (r' + d) % u t + u t ≡ (r' + d) + 0 [MOD u t] :=
              (Nat.mod_modEq _ _).add hu0
          _ = d + r' := by ring
      have hcancel : ((r' + d) % u t + u t - r') % u t = d % u t :=
        Nat.ModEq.add_right_cancel' r' hcong
      exact hcancel.trans (Nat.mod_eq_of_lt hd)
    exact h1

/-- Equivalence of `HypPsi c` with the power-saving DFT bound on `κ_k(d)` (display after
Proposition 4 in the paper). -/
theorem hypPsi_iff_kappa_dft (c : ℝ) :
    HypPsi c ↔
      ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ j ∈ primFreqs k,
        ‖∑ d ∈ Finset.range (u k),
          (kappa k d : ℂ) * e (-(j : ℝ) * (d : ℝ) / (u k : ℝ))‖ ≤
        C ^ 2 * (((R k).card : ℝ) ^ 2) * (2 : ℝ) ^ (-(2 * c * (k : ℝ))) := by
  constructor
  · rintro ⟨C, hC, hpsi⟩
    refine ⟨C, hC, fun k hk j hj => ?_⟩
    have hcsq := prop_bridge_char_sq hk (j : ℤ)
    simp only [Int.cast_natCast] at hcsq
    rw [← hcsq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖S k (j : ℤ)‖ / ((R k).card : ℝ) ≤ psi k := by
      unfold psi
      split_ifs with h
      · exact Finset.le_sup' (f := fun j : ℕ => ‖S k (j : ℤ)‖ / ((R k).card : ℝ)) hj
      · exact absurd (primFreqs_nonempty hk) h
    have hRpos : (0 : ℝ) < ((R k).card : ℝ) := Nat.cast_pos.mpr (card_R_pos hk)
    have hS : ‖S k (j : ℤ)‖ ≤ C * ((R k).card : ℝ) * (2 : ℝ) ^ (-c * (k : ℝ)) := by
      have h1 := le_trans hle (hpsi k hk)
      rw [div_le_iff₀ hRpos] at h1
      linarith
    have hsq := sq_le_sq' (by linarith [norm_nonneg (S k (j : ℤ))]) hS
    calc ‖S k (j : ℤ)‖ ^ 2
        ≤ (C * ((R k).card : ℝ) * (2 : ℝ) ^ (-c * (k : ℝ))) ^ 2 := hsq
      _ = C ^ 2 * (((R k).card : ℝ) ^ 2) * ((2 : ℝ) ^ (-c * (k : ℝ))) ^ 2 := by ring
      _ = C ^ 2 * (((R k).card : ℝ) ^ 2) * (2 : ℝ) ^ (-(2 * c * (k : ℝ))) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
  · rintro ⟨C, hC, hdft⟩
    refine ⟨C, hC, fun k hk => ?_⟩
    unfold psi
    split_ifs with h
    · rw [Finset.sup'_le_iff]
      intro j hj
      have h1 := hdft k hk j hj
      have hcsq := prop_bridge_char_sq hk (j : ℤ)
      simp only [Int.cast_natCast] at hcsq
      rw [← hcsq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
      have hRpos : (0 : ℝ) < ((R k).card : ℝ) := Nat.cast_pos.mpr (card_R_pos hk)
      rw [div_le_iff₀ hRpos]
      have htarget_nonneg : 0 ≤ C * (2 : ℝ) ^ (-c * (k : ℝ)) * ((R k).card : ℝ) := by positivity
      have hsq : ‖S k (j : ℤ)‖ ^ 2 ≤ (C * (2 : ℝ) ^ (-c * (k : ℝ)) * ((R k).card : ℝ)) ^ 2 := by
        calc ‖S k (j : ℤ)‖ ^ 2
            ≤ C ^ 2 * (((R k).card : ℝ) ^ 2) * (2 : ℝ) ^ (-(2 * c * (k : ℝ))) := h1
          _ = (C * (2 : ℝ) ^ (-c * (k : ℝ)) * ((R k).card : ℝ)) ^ 2 := by
              have h2pow : ((2 : ℝ) ^ (-c * (k : ℝ))) ^ 2 = (2 : ℝ) ^ (-(2 * c * (k : ℝ))) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                congr 1; push_cast; ring
              calc C ^ 2 * (((R k).card : ℝ) ^ 2) * (2 : ℝ) ^ (-(2 * c * (k : ℝ)))
                  = C ^ 2 * (((R k).card : ℝ) ^ 2) * ((2 : ℝ) ^ (-c * (k : ℝ))) ^ 2 := by rw [h2pow]
                _ = (C * (2 : ℝ) ^ (-c * (k : ℝ)) * ((R k).card : ℝ)) ^ 2 := by ring
      exact le_of_sq_le_sq hsq htarget_nonneg
    · exact absurd (primFreqs_nonempty hk) h

/-! ## Section 5: Riesz-Product Parseval Identity (§3.4) -/

/-- Exact Riesz-product Parseval identity from Section 3.4:
`∑_{ξ = 0}^{3^m - 1} ∏_{j = 1}^m |1 + e(ξ / 3^j)|^2 = 6^m`. -/
theorem riesz_product_parseval (m : ℕ) :
    ∑ ξ ∈ Finset.range (3 ^ m),
      ∏ j ∈ Finset.Icc 1 m, ‖(1 : ℂ) + e ((ξ : ℝ) / (3 ^ j : ℝ))‖ ^ 2 = (6 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    -- Split ξ ∈ range (3^(n+1)) as ξ0 + 3^n * a with ξ0 ∈ range (3^n), a ∈ range 3
    have hbij : ∑ ξ ∈ Finset.range (3 ^ (n + 1)),
          ∏ j ∈ Finset.Icc 1 (n + 1), ‖(1 : ℂ) + e ((ξ : ℝ) / (3 ^ j : ℝ))‖ ^ 2 =
        ∑ ξ0 ∈ Finset.range (3 ^ n), ∑ a ∈ Finset.range 3,
          ∏ j ∈ Finset.Icc 1 (n + 1),
            ‖(1 : ℂ) + e (((ξ0 + 3 ^ n * a : ℕ) : ℝ) / (3 ^ j : ℝ))‖ ^ 2 := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun ξ _ => (ξ % 3 ^ n, ξ / 3 ^ n)) ?_ ?_ ?_ ?_
      · intro ξ hξ
        simp only [Finset.mem_range, Finset.mem_product] at hξ ⊢
        have h3n : 3 ^ (n + 1) = 3 ^ n * 3 := by rw [pow_succ]
        refine ⟨Nat.mod_lt _ (by positivity), Nat.div_lt_of_lt_mul (by linarith)⟩
      · intro ξ1 _ ξ2 _ heq
        have h1 : ξ1 % 3 ^ n = ξ2 % 3 ^ n := congrArg Prod.fst heq
        have h2 : ξ1 / 3 ^ n = ξ2 / 3 ^ n := congrArg Prod.snd heq
        have d1 := Nat.div_add_mod ξ1 (3 ^ n)
        have d2 := Nat.div_add_mod ξ2 (3 ^ n)
        rw [h1, h2] at d1
        linarith
      · rintro ⟨ξ0, a⟩ h
        simp only [Finset.mem_product, Finset.mem_range] at h
        have h3n : 3 ^ (n + 1) = 3 ^ n * 3 := by rw [pow_succ]
        refine ⟨ξ0 + 3 ^ n * a, Finset.mem_range.mpr (by nlinarith), ?_⟩
        ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1]
        · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h.1, zero_add]
      · intro ξ _
        refine Finset.prod_congr rfl fun j _ => ?_
        have hξ : ξ = ξ % 3 ^ n + 3 ^ n * (ξ / 3 ^ n) := by
          have := Nat.div_add_mod ξ (3 ^ n); linarith
        conv_lhs => rw [hξ]
    rw [hbij]
    have hstep : ∀ ξ0 ∈ Finset.range (3 ^ n),
        ∑ a ∈ Finset.range 3,
          ∏ j ∈ Finset.Icc 1 (n + 1),
            ‖(1 : ℂ) + e (((ξ0 + 3 ^ n * a : ℕ) : ℝ) / (3 ^ j : ℝ))‖ ^ 2 =
        6 * ∏ j ∈ Finset.Icc 1 n, ‖(1 : ℂ) + e ((ξ0 : ℝ) / (3 ^ j : ℝ))‖ ^ 2 := by
      intro ξ0 _
      have hprod_split : ∀ a : ℕ,
          ∏ j ∈ Finset.Icc 1 (n + 1),
            ‖(1 : ℂ) + e (((ξ0 + 3 ^ n * a : ℕ) : ℝ) / (3 ^ j : ℝ))‖ ^ 2 =
          (∏ j ∈ Finset.Icc 1 n, ‖(1 : ℂ) + e ((ξ0 : ℝ) / (3 ^ j : ℝ))‖ ^ 2) *
          ‖(1 : ℂ) + e (((ξ0 + 3 ^ n * a : ℕ) : ℝ) / (3 ^ (n + 1) : ℝ))‖ ^ 2 := by
        intro a
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_Icc] at hj
        have harg : ((ξ0 + 3 ^ n * a : ℕ) : ℝ) / (3 ^ j : ℝ) =
            (ξ0 : ℝ) / (3 ^ j : ℝ) + ((3 ^ (n - j) * a : ℕ) : ℝ) := by
          have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ j * (3 : ℝ) ^ (n - j) := by
            rw [← pow_add, Nat.add_sub_of_le hj.2]
          push_cast
          rw [hpow]
          have h3j : (3 : ℝ) ^ j ≠ 0 := by positivity
          field_simp
        rw [harg, e_periodic_nat]
      simp_rw [hprod_split, ← Finset.mul_sum]
      rw [mul_comm]
      congr 1
      -- Show ∑_{a=0}^2 ‖1 + e((ξ0 + 3^n * a) / 3^(n+1))‖^2 = 6
      set θ := (ξ0 : ℝ) / (3 ^ (n + 1) : ℝ)
      have hterm : ∀ a : ℕ,
          ‖(1 : ℂ) + e (((ξ0 + 3 ^ n * a : ℕ) : ℝ) / (3 ^ (n + 1) : ℝ))‖ ^ 2 =
          2 + (e (θ + (a : ℝ) / 3) + e (-(θ + (a : ℝ) / 3))).re := by
        intro a
        have harg : ((ξ0 + 3 ^ n * a : ℕ) : ℝ) / (3 ^ (n + 1) : ℝ) = θ + (a : ℝ) / 3 := by
          unfold θ; push_cast; rw [pow_succ]; field_simp
        rw [harg]
        set z := e (θ + (a : ℝ) / 3)
        have hsq : ((‖(1 : ℂ) + z‖ ^ 2 : ℝ) : ℂ) = 2 + z + starRingEnd ℂ z := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, map_one]
          have hzz : z * starRingEnd ℂ z = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]; simp
          calc (1 + z) * (1 + starRingEnd ℂ z)
              = 1 + z + starRingEnd ℂ z + z * starRingEnd ℂ z := by ring
            _ = 1 + z + starRingEnd ℂ z + 1 := by rw [hzz]
            _ = 2 + z + starRingEnd ℂ z := by ring
        have hre := congrArg Complex.re hsq
        simp only [Complex.ofReal_re, Complex.add_re, Complex.re_ofNat] at hre ⊢
        rw [← e_neg] at hre
        linarith
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hzero : ∑ a ∈ Finset.range 3, (e (θ + (a : ℝ) / 3) + e (-(θ + (a : ℝ) / 3))).re = 0 := by
        rw [← Complex.re_sum]
        have hC : ∑ a ∈ Finset.range 3, (e (θ + (a : ℝ) / 3) + e (-(θ + (a : ℝ) / 3))) = 0 := by
          rw [Finset.sum_add_distrib]
          have h1 : ∑ a ∈ Finset.range 3, e (θ + (a : ℝ) / 3) =
              e θ * ∑ a ∈ Finset.range 3, e ((a : ℝ) * (1 : ℤ) / 3) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by rw [← e_add]; congr 1; simp
          have h2 : ∑ a ∈ Finset.range 3, e (-(θ + (a : ℝ) / 3)) =
              e (-θ) * ∑ a ∈ Finset.range 3, e ((a : ℝ) * ((-1 : ℤ) : ℝ) / 3) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by
              rw [← e_add]; congr 1; push_cast; ring
          rw [h1, h2, sum_cube_roots_eq_zero (by decide), sum_cube_roots_eq_zero (by decide)]
          simp
        rw [hC, Complex.zero_re]
      rw [hzero]; norm_num
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih, pow_succ']

end ErdosTernaryReduction
