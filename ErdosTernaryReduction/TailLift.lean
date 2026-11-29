/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErdosTernaryReduction.Defs
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic

/-!
# Lemma 6: Primitive-Root Periodicity, Uniform Lifting, Character-Sum Recursion, and Parseval

Proves all three parts of Lemma 6 (`lem:tail-lift`) unconditionally in pure-kernel Lean 4,
plus Lagarias's trivial bound `E(X) ≤ 2 X^α`, the exact Parseval identity for `S_k`,
character-sum lift scaling `S_t(3^(t-k) j') = 2^(t-k) S_k(j')`, and the exact Fibonacci
identity `κ_t(2) = Fib(t)` for all `t ≥ 1`.
-/

@[expose] public section

namespace ErdosTernaryReduction

open Finset Complex Real

/-! ## Section 1: Lifting-the-Exponent `2^{u_k} = 1 + 3^k a_k` and Order of `2 mod 3^k` -/

/-- Lemma 6(1a): For every `k ≥ 1`, `2^(u k) = 1 + 3^k * a_k` for some `a_k ≡ 1 (mod 3)`. -/
theorem two_pow_u_eq (k : ℕ) (hk : 1 ≤ k) :
    ∃ a : ℕ, a % 3 = 1 ∧ 2 ^ (u k) = 1 + 3 ^ k * a := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨1, rfl, by decide⟩
  | succ m hm ih =>
    rcases ih with ⟨a, ha, hpow⟩
    refine ⟨a + 3 ^ m * a ^ 2 + 3 ^ (2 * m - 1) * a ^ 3, ?_, ?_⟩
    · obtain ⟨c1, hc1⟩ : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      obtain ⟨c2, hc2⟩ : 3 ∣ 3 ^ (2 * m - 1) := dvd_pow_self 3 (by omega)
      rw [hc1, hc2]
      have hrew : a + 3 * c1 * a ^ 2 + 3 * c2 * a ^ 3 = a + 3 * (c1 * a ^ 2 + c2 * a ^ 3) := by ring
      rw [hrew, Nat.add_mul_mod_self_left, ha]
    · rw [u_succ hm, mul_comm 3 (u m), pow_mul, hpow]
      have h3m : 3 ^ (m + 1) * 3 ^ (2 * m - 1) = (3 ^ m) ^ 3 := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      have h2m : 3 ^ (m + 1) * 3 ^ m = 3 * (3 ^ m) ^ 2 := by
        rw [pow_succ', sq]
        ring
      have h1m : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
      calc (1 + 3 ^ m * a) ^ 3
          = 1 + 3 * 3 ^ m * a + 3 * (3 ^ m) ^ 2 * a ^ 2 + (3 ^ m) ^ 3 * a ^ 3 := by ring
        _ = 1 + 3 ^ (m + 1) * a + 3 ^ (m + 1) * 3 ^ m * a ^ 2 +
            3 ^ (m + 1) * 3 ^ (2 * m - 1) * a ^ 3 := by rw [← h1m, ← h2m, ← h3m]
        _ = 1 + 3 ^ (m + 1) * (a + 3 ^ m * a ^ 2 + 3 ^ (2 * m - 1) * a ^ 3) := by ring

theorem two_pow_u_mod_three_pow {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (u k) ≡ 1 [MOD 3 ^ k] := by
  obtain ⟨a, _, ha⟩ := two_pow_u_eq k hk
  rw [Nat.ModEq, ha]
  have h1 : (1 + 3 ^ k * a) % 3 ^ k = 1 % 3 ^ k := by
    rw [Nat.add_mul_mod_self_left]
  exact h1

theorem two_pow_u_mod_three_pow_succ {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (u k) ≡ 1 + 3 ^ k [MOD 3 ^ (k + 1)] := by
  obtain ⟨a, ha, hpow⟩ := two_pow_u_eq k hk
  rw [Nat.ModEq, hpow]
  have hq : a = 3 * (a / 3) + 1 := by omega
  have hmul : 3 ^ k * a = 3 ^ k + 3 ^ (k + 1) * (a / 3) := by
    conv_lhs => rw [hq]
    rw [pow_succ]
    ring
  rw [hmul, ← add_assoc, Nat.add_mul_mod_self_left]

theorem two_pow_u_pred_not_modEq {k : ℕ} (hk : 2 ≤ k) :
    ¬ (2 ^ (u (k - 1)) ≡ 1 [MOD 3 ^ k]) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hmod := two_pow_u_mod_three_pow_succ hk1
  rw [show k - 1 + 1 = k by omega] at hmod
  intro h1
  have htrans : 1 + 3 ^ (k - 1) ≡ 1 [MOD 3 ^ k] := hmod.symm.trans h1
  rw [Nat.ModEq] at htrans
  have hlt1 : 1 < 3 ^ k := Nat.one_lt_pow (by omega) (by norm_num)
  have hlt2 : 1 + 3 ^ (k - 1) < 3 ^ k := by
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ']
    have hp : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  rw [Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1] at htrans
  have hp : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Auxiliary: if `2^d ≡ 1 (mod 3^k)` with `d > 0`, then `u k ∣ d`. -/
theorem u_dvd_of_two_pow_modEq {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ^ d ≡ 1 [MOD 3 ^ k]) :
    u k ∣ d := by
  -- Use orderOf in ZMod (3^k) or direct divisibility on g = gcd d (u k)
  set g := Nat.gcd d (u k)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (u k)
  have hg_dvd_u : g ∣ u k := Nat.gcd_dvd_right d (u k)
  suffices hgu : g = u k by rwa [← hgu]
  -- First show 2^g ≡ 1 (mod 3^k) via Bezout in ZMod (3^k)
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have h2_unit : IsUnit (2 : ZMod (3 ^ k)) := by
    change IsUnit ((2 : ℕ) : ZMod (3 ^ k))
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right k (by decide)
  have hd_z : (2 : ZMod (3 ^ k)) ^ d = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
    simpa using this
  have hu_z : (2 : ZMod (3 ^ k)) ^ (u k) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (two_pow_u_mod_three_pow hk)
    simpa using this
  have hord_dvd_d : orderOf (2 : ZMod (3 ^ k)) ∣ d := orderOf_dvd_of_pow_eq_one hd_z
  have hord_dvd_u : orderOf (2 : ZMod (3 ^ k)) ∣ u k := orderOf_dvd_of_pow_eq_one hu_z
  have hord_dvd_g : orderOf (2 : ZMod (3 ^ k)) ∣ g := Nat.dvd_gcd hord_dvd_d hord_dvd_u
  have hg_z : (2 : ZMod (3 ^ k)) ^ g = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_g
  have hg_mod : 2 ^ g ≡ 1 [MOD 3 ^ k] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using hg_z
  -- g is positive (since g ∣ u k and u k > 0? Wait: d could be 0, in which case u k ∣ 0 trivially!)
  by_cases hd0 : d = 0
  · simp [g, hd0]
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (u_pos k)
  -- g must be even since 2^g ≡ 1 (mod 3)
  have hg_mod3 : 2 ^ g ≡ 1 [MOD 3] := hg_mod.of_dvd (dvd_pow_self 3 (by omega))
  have hg_even : 2 ∣ g := by
    by_contra hodd
    have hrem : g % 2 = 1 := by omega
    have h2 : 2 ^ g % 3 = 2 := by
      rw [show g = 2 * (g / 2) + 1 by omega, pow_add, pow_mul, pow_one]
      have h4 : (2 ^ 2) ^ (g / 2) % 3 = 1 := by
        have : (4 : ℕ) % 3 = 1 := rfl
        rw [show 2 ^ 2 = 4 by norm_num, Nat.pow_mod, this, one_pow]
        rfl
      rw [Nat.mul_mod, h4]
    rw [Nat.ModEq] at hg_mod3
    omega
  -- Write g = 2 * m; then m ∣ 3^(k - 1), so m = 3^j for some j ≤ k - 1
  obtain ⟨m, hm⟩ := hg_even
  have hm_dvd : m ∣ 3 ^ (k - 1) := by
    unfold u at hg_dvd_u
    rw [hm] at hg_dvd_u
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hg_dvd_u
  obtain ⟨j, hjle, hmj⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hm_dvd
  by_cases hjeq : j = k - 1
  · rw [hm, hmj, hjeq]; rfl
  · exfalso
    have hk2 : 2 ≤ k := by omega
    have hj_lt : j ≤ k - 2 := by omega
    have hg_dvd_upred : g ∣ u (k - 1) := by
      rw [hm, hmj]; unfold u
      have : k - 1 - 1 = k - 2 := by omega
      rw [this]
      exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 hj_lt)
    obtain ⟨c, hc⟩ := hg_dvd_upred
    have hpow1 : 2 ^ (u (k - 1)) ≡ 1 [MOD 3 ^ k] := by
      rw [hc, pow_mul]
      simpa using hg_mod.pow c
    exact two_pow_u_pred_not_modEq hk2 hpow1

/-- Lemma 6(1b): The multiplicative order of `2` modulo `3^k` equals `u_k = 2 * 3^(k - 1)`. -/
theorem orderOf_two_mod_three_pow {k : ℕ} (hk : 1 ≤ k) :
    orderOf (2 : ZMod (3 ^ k)) = u k := by
  have hu_z : (2 : ZMod (3 ^ k)) ^ (u k) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (two_pow_u_mod_three_pow hk)
    simpa using this
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one hu_z
  · apply u_dvd_of_two_pow_modEq hk
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [pow_orderOf_eq_one]

/-- The map `r ↦ 2^r % 3^k` is injective on `[0, u_k)`. -/
theorem two_pow_mod_injOn {k : ℕ} (hk : 1 ≤ k) :
    Set.InjOn (fun r => 2 ^ r % 3 ^ k) (Finset.range (u k) : Set ℕ) := by
  have haux : ∀ a b : ℕ, a < u k → b < u k → 2 ^ a % 3 ^ k = 2 ^ b % 3 ^ k → a ≤ b → a = b := by
    intro a b ha hb heq hle
    have : NeZero (3 ^ k) := ⟨by positivity⟩
    have h2_unit : IsUnit (2 : ZMod (3 ^ k)) := by
      change IsUnit ((2 : ℕ) : ZMod (3 ^ k))
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right k (by decide)
    have hzeq : (2 : ZMod (3 ^ k)) ^ a = (2 : ZMod (3 ^ k)) ^ b := by
      have := (ZMod.natCast_eq_natCast_iff (2 ^ a) (2 ^ b) (3 ^ k)).mpr heq
      simpa using this
    have hdiff : (2 : ZMod (3 ^ k)) ^ (b - a) = 1 := by
      have hmul : (2 : ZMod (3 ^ k)) ^ a * (2 : ZMod (3 ^ k)) ^ (b - a) =
          (2 : ZMod (3 ^ k)) ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hle, mul_one, hzeq]
      exact (h2_unit.pow a).mul_left_cancel hmul
    have hdvd : u k ∣ (b - a) := by
      rw [← orderOf_two_mod_three_pow hk]
      exact orderOf_dvd_of_pow_eq_one hdiff
    have hlt : b - a < u k := by omega
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  intro r1 hr1 r2 hr2 heq
  simp only [Finset.coe_range, Set.mem_Iio] at hr1 hr2
  rcases le_total r1 r2 with hle | hle
  · exact haux r1 r2 hr1 hr2 heq hle
  · exact (haux r2 r1 hr2 hr1 heq.symm hle).symm

/-- The set of units in `{0, ..., 3^k - 1}` (numbers coprime to `3`). -/
def unitsMod (k : ℕ) : Finset ℕ :=
  (Finset.range (3 ^ k)).filter (fun x => x % 3 ≠ 0)

theorem card_unitsMod {k : ℕ} (hk : 1 ≤ k) : (unitsMod k).card = u k := by
  have hsplit : unitsMod k = (Finset.range (3 ^ k)).filter (fun x => x % 3 = 1) ∪
      (Finset.range (3 ^ k)).filter (fun x => x % 3 = 2) := by
    ext x
    simp only [unitsMod, Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    omega
  have hdisj : Disjoint ((Finset.range (3 ^ k)).filter (fun x => x % 3 = 1))
      ((Finset.range (3 ^ k)).filter (fun x => x % 3 = 2)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  have hcard1 : ((Finset.range (3 ^ k)).filter (fun x => x % 3 = 1)).card = 3 ^ (k - 1) := by
    rw [← Finset.card_range (3 ^ (k - 1))]
    refine Finset.card_bij (fun x _ => x / 3) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      omega
    · intro x1 hx1 x2 hx2 hdiv
      simp only [Finset.mem_filter, Finset.mem_range] at hx1 hx2
      omega
    · intro q hq
      simp only [Finset.mem_range] at hq
      refine ⟨3 * q + 1, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
  have hcard2 : ((Finset.range (3 ^ k)).filter (fun x => x % 3 = 2)).card = 3 ^ (k - 1) := by
    rw [← Finset.card_range (3 ^ (k - 1))]
    refine Finset.card_bij (fun x _ => x / 3) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      omega
    · intro x1 hx1 x2 hx2 hdiv
      simp only [Finset.mem_filter, Finset.mem_range] at hx1 hx2
      omega
    · intro q hq
      simp only [Finset.mem_range] at hq
      refine ⟨3 * q + 2, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
  rw [hcard1, hcard2]; unfold u; ring

/-- Lemma 6(1c): `r ↦ 2^r % 3^k` maps `Finset.range (u k)` bijectively onto `unitsMod k`. -/
theorem image_range_two_pow_eq_unitsMod {k : ℕ} (hk : 1 ≤ k) :
    (Finset.range (u k)).image (fun r => 2 ^ r % 3 ^ k) = unitsMod k := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    simp only [unitsMod, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    exact two_pow_mod_three_ne_zero r
  · rw [Finset.card_image_of_injOn (two_pow_mod_injOn hk), Finset.card_range, card_unitsMod hk]

/-- Lemma 6(1d): `r ↦ 2^r % 3^k` maps `R k` bijectively onto `F k`. -/
theorem image_R_two_pow_eq_F {k : ℕ} (hk : 1 ≤ k) :
    (R k).image (fun r => 2 ^ r % 3 ^ k) = F k := by
  ext y
  simp only [Finset.mem_image, mem_R_iff]
  constructor
  · rintro ⟨r, ⟨_, hrF⟩, rfl⟩
    exact hrF
  · intro hyF
    have hyU : y ∈ unitsMod k := by
      rw [mem_F_iff] at hyF
      simp only [unitsMod, Finset.mem_filter, Finset.mem_range]
      exact ⟨hyF.2.1, by omega⟩
    rw [← image_range_two_pow_eq_unitsMod hk, Finset.mem_image] at hyU
    rcases hyU with ⟨r, hr, hry⟩
    rw [Finset.mem_range] at hr
    exact ⟨r, ⟨hr, hry.symm ▸ hyF⟩, hry⟩

theorem two_pow_mod_injOn_R {k : ℕ} (hk : 1 ≤ k) :
    Set.InjOn (fun r => 2 ^ r % 3 ^ k) (R k : Set ℕ) :=
  (two_pow_mod_injOn hk).mono (by intro r hr; exact Finset.mem_range.mpr (mem_R_iff.mp hr).1)

/-- Cardinality of `F k`: `|F k| = 2^(k - 1)` for all `k ≥ 1`. -/
theorem card_F {k : ℕ} (hk : 1 ≤ k) : (F k).card = 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hsplit : F (m + 1) =
        (F m).image (fun x => x) ∪ (F m).image (fun x => x + 3 ^ m) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_image, mem_F_iff]
      have h3m_pos : 0 < 3 ^ m := by positivity
      have h3ms : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
      constructor
      · rintro ⟨hy1, hylt, hymod, hyf⟩
        have hq_lt : y / 3 ^ m < 3 := Nat.div_lt_of_lt_mul (by linarith)
        have hq_ne2 : y / 3 ^ m ≠ 2 := by
          have := hyf m (by omega)
          rwa [Nat.mod_eq_of_lt hq_lt] at this
        have hrem_mod : (y % 3 ^ m) % 3 = 1 := by
          rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
          exact hymod
        have hrem_ge1 : 1 ≤ y % 3 ^ m := by omega
        have hrem_lt : y % 3 ^ m < 3 ^ m := Nat.mod_lt _ h3m_pos
        have hrem_f : IsTwoFreeUpTo m (y % 3 ^ m) := by
          rw [isTwoFreeUpTo_mod_three_pow]
          exact fun j hj => hyf j (by omega)
        have hq01 : y / 3 ^ m = 0 ∨ y / 3 ^ m = 1 := by
          match hq : y / 3 ^ m with
          | 0 => exact Or.inl rfl
          | 1 => exact Or.inr rfl
          | n + 2 => exfalso; rw [hq] at hq_lt hq_ne2; omega
        rcases hq01 with hq0 | hq1
        · left
          refine ⟨y, ⟨hy1, ?_, hymod, fun j hj => hyf j (by omega)⟩, rfl⟩
          have hdiv := Nat.div_add_mod y (3 ^ m)
          rw [hq0, mul_zero, zero_add] at hdiv
          omega
        · right
          refine ⟨y % 3 ^ m, ⟨hrem_ge1, hrem_lt, hrem_mod, hrem_f⟩, ?_⟩
          have hdiv := Nat.div_add_mod y (3 ^ m)
          rw [hq1, mul_one] at hdiv
          omega
      · rintro (⟨x, ⟨hx1, hxlt, hxmod, hxf⟩, rfl⟩ | ⟨x, ⟨hx1, hxlt, hxmod, hxf⟩, rfl⟩)
        · refine ⟨hx1, by omega, hxmod, ?_⟩
          intro j hj
          by_cases hjm : j < m
          · exact hxf j hjm
          · have hjeq : j = m := by omega
            rw [hjeq, Nat.div_eq_of_lt hxlt]
            decide
        · refine ⟨by omega, by omega, ?_, ?_⟩
          · obtain ⟨c, hc⟩ : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
            rw [hc, Nat.add_mul_mod_self_left, hxmod]
          · intro j hj
            by_cases hjm : j < m
            · have hq : (x + 3 ^ m) / 3 ^ j = x / 3 ^ j + 3 ^ (m - j) := by
                have h1 : 3 ^ m = 3 ^ (m - j) * 3 ^ j := by
                  rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjm)]
                rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
              rw [hq]
              obtain ⟨c, hc⟩ : 3 ∣ 3 ^ (m - j) := dvd_pow_self 3 (by omega)
              rw [hc, Nat.add_mul_mod_self_left]
              exact hxf j hjm
            · have hjeq : j = m := by omega
              rw [hjeq]
              have hq : (x + 3 ^ m) / 3 ^ m = 1 := by
                rw [Nat.add_div_right _ h3m_pos, Nat.div_eq_of_lt hxlt]
              rw [hq]
              decide
    have hdisj : Disjoint ((F m).image (fun x => x)) ((F m).image (fun x => x + 3 ^ m)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨x2, hx2, heq⟩
      have hlt1 := (mem_F_iff.mp hx1).2.1
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => h),
        Finset.card_image_of_injective _ (add_left_injective (3 ^ m)), ih]
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, pow_succ]
    ring

/-- Lemma 6(1e): `|R_k| = |F_k| = 2^(k - 1)` for all `k ≥ 1`. -/
theorem card_R {k : ℕ} (hk : 1 ≤ k) : (R k).card = 2 ^ (k - 1) := by
  rw [← card_F hk, ← image_R_two_pow_eq_F hk, Finset.card_image_of_injOn (two_pow_mod_injOn_R hk)]

theorem card_R_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (R k).card := by
  rw [card_R hk]; positivity

/-- Lemma 6(1f): Every `r ∈ R_k` is even. -/
theorem even_of_mem_R {k r : ℕ} (hk : 1 ≤ k) (hr : r ∈ R k) : Even r := by
  rw [mem_R_iff, mem_F_iff] at hr
  have hmod3 : (2 ^ r) % 3 = 1 := by
    have h := hr.2.2.2.1
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))] at h
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨m, rfl⟩ := hodd
  have hpow : (2 ^ (2 * m + 1)) % 3 = 2 := by
    rw [pow_add, pow_mul, pow_one, Nat.mul_mod]
    have h4 : (2 ^ 2) ^ m % 3 = 1 := by
      rw [show 2 ^ 2 = 4 by norm_num, Nat.pow_mod]; norm_num
    rw [h4]
  rw [hpow] at hmod3
  norm_num at hmod3

/-- Bonus (Lagarias 2009, Theorem 1.4): `E(u_t) ≤ |R_t| = 2^(t - 1)`. -/
theorem E_u_le_card_R {t : ℕ} (ht : 1 ≤ t) : E (u t : ℝ) ≤ (R t).card := by
  rw [E_natCast]
  unfold E_nat
  refine Finset.card_le_card ?_
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_range] at hn
  exact mem_R_of_isTwoFree ht hn.2 hn.1

/-- Bonus (Lagarias 2009, Theorem 1.4): `E(X) ≤ 2 * X^α` for all `X ≥ 1`. -/
theorem lagarias_E_le_two_rpow_alpha {X : ℝ} (hX : 1 ≤ X) :
    (E X : ℝ) ≤ 2 * X ^ alpha := by
  -- Choose t ≥ 1 minimal with u_t ≥ X? Even simpler: let t = Nat.ceil (log_3 X) + 1
  -- Wait: if X ≤ 2, u_1 = 2 ≥ X, E(X) ≤ E(2) ≤ |R_1| = 1 ≤ 2 * X^α!
  -- In general, pick t = ⌊log X / log 3⌋₊ + 1 ≥ 1 so 3^(t - 1) ≤ X < 3^t, hence u_t = 2*3^(t-1)?
  -- Wait: if X = 2.5, 3^0 = 1 ≤ 2.5 < 3, u_1 = 2 < 2.5! So take t = ⌊log(X/2)/log 3⌋₊ + 2 for X ≥ 2!
  by_cases hX2 : X ≤ 2
  · have h1 : E X ≤ E (u 1 : ℝ) := E_mono (by simpa [u_one] using hX2)
    have h2 : E (u 1 : ℝ) ≤ 1 := by
      calc E (u 1 : ℝ) ≤ (R 1).card := E_u_le_card_R le_rfl
        _ = 1 := by rw [card_R le_rfl]; norm_num
    have hXpow : (1 : ℝ) ≤ X ^ alpha := Real.one_le_rpow hX (le_of_lt alpha_pos)
    have hE1 : (E X : ℝ) ≤ 1 := by exact_mod_cast le_trans h1 h2
    linarith
  · push Not at hX2
    set m := Nat.floor (Real.log (X / 2) / Real.log 3)
    set t := m + 2
    have hdiv_ge1 : (1 : ℝ) ≤ X / 2 := by linarith
    have hlog_nonneg : 0 ≤ Real.log (X / 2) / Real.log 3 :=
      div_nonneg (Real.log_nonneg hdiv_ge1) (le_of_lt log_three_pos)
    have hm_le : (m : ℝ) ≤ Real.log (X / 2) / Real.log 3 := Nat.floor_le hlog_nonneg
    have hlt_msucc : Real.log (X / 2) / Real.log 3 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    -- X / 2 < 3^(m + 1) so X < 2 * 3^(m + 1) = u t
    have hX_le_u : X ≤ (u t : ℝ) := by
      have h1 : Real.log (X / 2) < ((m + 1 : ℕ) : ℝ) * Real.log 3 := by
        rw [div_lt_iff₀ log_three_pos] at hlt_msucc
        push_cast; exact hlt_msucc
      have h2 : X / 2 < (3 : ℝ) ^ (m + 1) := by
        rw [← Real.exp_log (by linarith : (0 : ℝ) < X / 2), ← Real.rpow_natCast,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
        exact Real.exp_lt_exp.mpr h1
      have hut : (u t : ℝ) = 2 * (3 : ℝ) ^ (m + 1) := by
        unfold u; simp [t]
      linarith
    -- Also 3^m ≤ X / 2 < X, so 2^m ≤ X^α, hence |R t| = 2^(m + 1) = 2 * 2^m ≤ 2 * X^α!
    have h3m_le : (3 : ℝ) ^ m ≤ X / 2 := by
      have h1 : (m : ℝ) * Real.log 3 ≤ Real.log (X / 2) := (le_div_iff₀ log_three_pos).mp hm_le
      rw [← Real.exp_log (by linarith : (0 : ℝ) < X / 2), ← Real.rpow_natCast,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
      exact Real.exp_le_exp.mpr h1
    have h2m_le : (2 : ℝ) ^ m ≤ X ^ alpha := by
      have h1 : (2 : ℝ) ^ m = ((3 : ℝ) ^ m) ^ alpha := by
        rw [← Real.rpow_natCast (3 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm,
            Real.rpow_mul (by norm_num), three_rpow_alpha, Real.rpow_natCast]
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (le_of_lt alpha_pos)
    have hEt : (E X : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      have h1 : E X ≤ (R t).card := le_trans (E_mono hX_le_u) (E_u_le_card_R (by omega))
      rw [card_R (by omega)] at h1
      have hsub : t - 1 = m + 1 := by omega
      rw [hsub] at h1
      exact_mod_cast h1
    calc (E X : ℝ) ≤ (2 : ℝ) ^ (m + 1) := hEt
      _ = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
      _ ≤ 2 * X ^ alpha := by linarith

/-! ## Section 2: Uniform 2-of-3 Lifting (Lemma 6(2)) -/

/-- Lemma 6(2a): For `k ≥ 1`, `r ∈ R k`, and `i : ℕ`, `2^(r + i * u k) ≡ 2^r + i * 3^k (mod 3^(k+1))`. -/
theorem two_pow_lift_modEq {k r : ℕ} (hk : 1 ≤ k) (hr : r ∈ R k) (i : ℕ) :
    2 ^ (r + i * u k) ≡ 2 ^ r + i * 3 ^ k [MOD 3 ^ (k + 1)] := by
  have hiu : 2 ^ (i * u k) ≡ 1 + i * 3 ^ k [MOD 3 ^ (k + 1)] := by
    induction i with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      conv_lhs => rw [Nat.succ_mul, pow_add]
      have hstep : 2 ^ (j * u k) * 2 ^ u k ≡ (1 + j * 3 ^ k) * (1 + 3 ^ k) [MOD 3 ^ (k + 1)] :=
        ih.mul (two_pow_u_mod_three_pow_succ hk)
      refine hstep.trans ?_
      rw [Nat.ModEq]
      have h2k : 3 ^ (k + 1) ∣ 3 ^ k * 3 ^ k := by
        rw [← pow_add]
        exact Nat.pow_dvd_pow 3 (by omega)
      obtain ⟨c, hc⟩ := h2k
      have hring : (1 + j * 3 ^ k) * (1 + 3 ^ k) =
          1 + (j + 1) * 3 ^ k + 3 ^ (k + 1) * (j * c) := by
        calc (1 + j * 3 ^ k) * (1 + 3 ^ k)
            = 1 + (j + 1) * 3 ^ k + j * (3 ^ k * 3 ^ k) := by ring
          _ = 1 + (j + 1) * 3 ^ k + j * (3 ^ (k + 1) * c) := by rw [hc]
          _ = 1 + (j + 1) * 3 ^ k + 3 ^ (k + 1) * (j * c) := by ring
      rw [hring, Nat.add_mul_mod_self_left]
  conv_lhs => rw [pow_add]
  have hmul : 2 ^ r * 2 ^ (i * u k) ≡ 2 ^ r * (1 + i * 3 ^ k) [MOD 3 ^ (k + 1)] :=
    (Nat.ModEq.refl (2 ^ r)).mul hiu
  refine hmul.trans ?_
  -- 2^r * (1 + i * 3^k) = 2^r + 2^r * i * 3^k ≡ 2^r + i * 3^k since 2^r ≡ 1 (mod 3)
  have hr1 : (2 ^ r) % 3 = 1 := by
    have hF := (mem_R_iff.mp hr).2
    have hm := (mem_F_iff.mp hF).2.2.1
    rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))] at hm
  have hq : 2 ^ r = 3 * (2 ^ r / 3) + 1 := by omega
  rw [Nat.ModEq]
  have hring : 2 ^ r * (1 + i * 3 ^ k) =
      (2 ^ r + i * 3 ^ k) + 3 ^ (k + 1) * ((2 ^ r / 3) * i) := by
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
    calc 2 ^ r * (1 + i * 3 ^ k)
        = 2 ^ r + 2 ^ r * (i * 3 ^ k) := by ring
      _ = 2 ^ r + (3 * (2 ^ r / 3) + 1) * (i * 3 ^ k) := by rw [← hq]
      _ = (2 ^ r + i * 3 ^ k) + (3 * 3 ^ k) * ((2 ^ r / 3) * i) := by ring
      _ = (2 ^ r + i * 3 ^ k) + 3 ^ (k + 1) * ((2 ^ r / 3) * i) := by rw [← hpow]
  rw [hring, Nat.add_mul_mod_self_left]

/-- Lemma 6(2b): The lowest `k` ternary digits of `2^(r + i * u k)` agree with those of `2^r`,
and the `(k+1)`-th ternary digit shifts by `i mod 3`. -/
theorem ternaryDigit_lift {k r : ℕ} (hk : 1 ≤ k) (hr : r ∈ R k) (i : ℕ) :
    IsTwoFreeUpTo k (2 ^ (r + i * u k)) ∧
    ternaryDigit (k + 1) (2 ^ (r + i * u k)) = (ternaryDigit (k + 1) (2 ^ r) + i) % 3 := by
  have hmod := two_pow_lift_modEq hk hr i
  constructor
  · have hmod_k : 2 ^ (r + i * u k) ≡ 2 ^ r [MOD 3 ^ k] := by
      have h1 := hmod.of_dvd (Nat.pow_dvd_pow 3 (Nat.le_succ k))
      refine h1.trans ?_
      rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    rw [← isTwoFreeUpTo_mod_three_pow, hmod_k, isTwoFreeUpTo_mod_three_pow]
    exact ((mem_R_iff_isTwoFreeUpTo hk).mp hr).2
  · unfold ternaryDigit
    simp only [Nat.add_sub_cancel]
    have hmod_div : (2 ^ (r + i * u k) / 3 ^ k) % 3 =
        ((2 ^ (r + i * u k) % 3 ^ (k + 1)) / 3 ^ k) := by
      have h1 : 3 ^ (k + 1) = 3 ^ k * 3 := by rw [pow_succ]
      rw [h1, Nat.mod_mul_right_div_self]
    have hmod_div2 : ((2 ^ r + i * 3 ^ k) % 3 ^ (k + 1)) / 3 ^ k =
        ((2 ^ r / 3 ^ k) + i) % 3 := by
      have h1 : 3 ^ (k + 1) = 3 ^ k * 3 := by rw [pow_succ]
      rw [h1, Nat.mod_mul_right_div_self, Nat.add_mul_div_right _ _ (by positivity)]
    rw [hmod_div, hmod, hmod_div2]
    simp [Nat.add_mod]

/-- The unique excluded lift index `i_bad(r) ∈ {0, 1, 2}` for `r ∈ R_k`. -/
def iBad (k r : ℕ) : ℕ :=
  (5 - ternaryDigit (k + 1) (2 ^ r)) % 3

theorem iBad_lt_three (k r : ℕ) : iBad k r < 3 := Nat.mod_lt _ (by norm_num)

theorem iBad_add_digit_mod (k r : ℕ) :
    (ternaryDigit (k + 1) (2 ^ r) + iBad k r) % 3 = 2 := by
  unfold iBad ternaryDigit
  have hlt : (2 ^ r / 3 ^ (k + 1 - 1)) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  omega

theorem lift_mem_R_succ_iff {k r i : ℕ} (hk : 1 ≤ k) (hr : r ∈ R k) (hi : i < 3) :
    r + i * u k ∈ R (k + 1) ↔ i ≠ iBad k r := by
  rw [mem_R_iff_isTwoFreeUpTo (by omega : 1 ≤ k + 1)]
  have hlt : r + i * u k < u (k + 1) := by
    rw [u_succ hk]
    have hrlt := (mem_R_iff.mp hr).1
    nlinarith
  have ⟨hlow, hdig⟩ := ternaryDigit_lift hk hr i
  constructor
  · rintro ⟨_, hf⟩ heq
    have h2 : ternaryDigit (k + 1) (2 ^ (r + i * u k)) = 2 := by
      rw [hdig, heq, iBad_add_digit_mod]
    have hne := hf k (by omega)
    unfold ternaryDigit at h2
    simp only [Nat.add_sub_cancel] at h2
    exact hne h2
  · intro hne
    refine ⟨hlt, ?_⟩
    intro j hj
    by_cases hjk : j < k
    · exact hlow j hjk
    · have hjeq : j = k := by omega
      rw [hjeq]
      have hbad := iBad_add_digit_mod k r
      have hbadlt := iBad_lt_three k r
      change ternaryDigit (k + 1) (2 ^ (r + i * u k)) ≠ 2
      rw [hdig]
      have hdlt : ternaryDigit (k + 1) (2 ^ r) < 3 := Nat.mod_lt _ (by norm_num)
      omega

/-- Every `s ∈ R (k + 1)` splits uniquely as `r + i * u k` with `r ∈ R k`, `i < 3`, `i ≠ iBad k r`. -/
theorem mem_R_succ_iff_split {k s : ℕ} (hk : 1 ≤ k) :
    s ∈ R (k + 1) ↔
      s % u k ∈ R k ∧ s / u k < 3 ∧ s / u k ≠ iBad k (s % u k) := by
  constructor
  · intro hs
    have hslt := (mem_R_iff.mp hs).1
    have hsf := ((mem_R_iff_isTwoFreeUpTo (by omega)).mp hs).2
    have hq_lt : s / u k < 3 := by
      rw [u_succ hk] at hslt
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hr_lt : s % u k < u k := Nat.mod_lt _ (u_pos k)
    have hseq : s = s % u k + (s / u k) * u k := by
      have := Nat.div_add_mod s (u k)
      linarith
    have hr_mem : s % u k ∈ R k := by
      rw [mem_R_iff_isTwoFreeUpTo hk]
      refine ⟨hr_lt, ?_⟩
      -- 2^s ≡ 2^(s % u k) (mod 3^k) since 2^(u k) ≡ 1 (mod 3^k)
      have hmod : 2 ^ s ≡ 2 ^ (s % u k) [MOD 3 ^ k] := by
        conv_lhs => rw [hseq, pow_add, pow_mul]
        have h1 : (2 ^ (s / u k)) ^ u k ≡ 1 [MOD 3 ^ k] := by
          rw [← pow_mul, mul_comm, pow_mul]
          simpa using (two_pow_u_mod_three_pow hk).pow (s / u k)
        have := (Nat.ModEq.refl (2 ^ (s % u k))).mul h1
        simpa using this
      rw [← isTwoFreeUpTo_mod_three_pow, ← hmod, isTwoFreeUpTo_mod_three_pow]
      exact fun j hj => hsf j (by omega)
    have hne : s / u k ≠ iBad k (s % u k) :=
      (lift_mem_R_succ_iff hk hr_mem hq_lt).mp (hseq ▸ hs)
    exact ⟨hr_mem, hq_lt, hne⟩
  · rintro ⟨hr, hq, hne⟩
    have hseq : s = s % u k + (s / u k) * u k := by
      have := Nat.div_add_mod s (u k)
      linarith
    rw [hseq]
    exact (lift_mem_R_succ_iff hk hr hq).mpr hne

/-- Decomposition of sums over `R (k + 1)` into double sums over `r ∈ R k` and valid lifts `i`. -/
theorem sum_R_succ {α : Type*} [AddCommMonoid α] {k : ℕ} (hk : 1 ≤ k) (f : ℕ → α) :
    ∑ s ∈ R (k + 1), f s =
      ∑ r ∈ R k, ∑ i ∈ (Finset.range 3).filter (fun i => i ≠ iBad k r), f (r + i * u k) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ => ⟨s % u k, s / u k⟩) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hr, hq, hne⟩ := (mem_R_succ_iff_split hk).mp hs
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
    exact ⟨hr, hq, hne⟩
  · intro s1 _ s2 _ heq
    have h1 : s1 % u k = s2 % u k := congrArg Sigma.fst heq
    have h2 : s1 / u k = s2 / u k := by
      have := congrArg Sigma.snd heq
      simpa using this
    have d1 := Nat.div_add_mod s1 (u k)
    have d2 := Nat.div_add_mod s2 (u k)
    rw [h1, h2] at d1
    linarith
  · rintro ⟨r, i⟩ hri
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hri
    rcases hri with ⟨hr, hi, hne⟩
    refine ⟨r + i * u k, (lift_mem_R_succ_iff hk hr hi).mpr hne, ?_⟩
    have hrlt := (mem_R_iff.mp hr).1
    have hmod : (r + i * u k) % u k = r := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]
    have hdiv : (r + i * u k) / u k = i := by
      rw [Nat.add_mul_div_right _ _ (u_pos k), Nat.div_eq_of_lt hrlt, zero_add]
    exact Sigma.ext hmod (heq_of_eq hdiv)
  · intro s _
    congr 1
    have := Nat.div_add_mod s (u k)
    linarith

/-- Lemma 6(2c): Multi-step uniform lifting: for `1 ≤ k ≤ t` and `r' ∈ R k`, there are
exact `2^(t - k)` lifts in `R t` congruent to `r' mod u k`. -/
theorem card_lifts_R {k t r' : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) (hr' : r' ∈ R k) :
    ((R t).filter (fun r => r % u k = r')).card = 2 ^ (t - k) := by
  induction t, hkt using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero]
    have hfilter : (R k).filter (fun r => r % u k = r') = {r'} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, hmod⟩
        have hrlt := (mem_R_iff.mp hr).1
        rwa [Nat.mod_eq_of_lt hrlt] at hmod
      · rintro rfl
        exact ⟨hr', Nat.mod_eq_of_lt (mem_R_iff.mp hr').1⟩
    rw [hfilter, Finset.card_singleton]
  | succ m hkm ih =>
    have hm1 : 1 ≤ m := le_trans hk hkm
    have hdvd : u k ∣ u m := by
      rw [u_mul_three_pow hk hkm]
      exact dvd_mul_left _ _
    have hcard_eq : ((R (m + 1)).filter (fun r => r % u k = r')).card =
        ∑ r ∈ (R m).filter (fun r => r % u k = r'),
          ((Finset.range 3).filter (fun i => i ≠ iBad m r)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, sum_R_succ hm1]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hmod_eq : ∀ i, (r + i * u m) % u k = r % u k := fun i => by
        obtain ⟨c, hc⟩ := hdvd
        rw [hc, show i * (u k * c) = (i * c) * u k by ring, Nat.add_mul_mod_self_right]
      by_cases hcond : r % u k = r'
      · simp only [hcond, ↓reduceIte, Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hmod_eq, hcond]; simp
      · simp only [hcond, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i _
        rw [hmod_eq]; simp [hcond]
    rw [hcard_eq]
    have htwo : ∀ r, ((Finset.range 3).filter (fun i => i ≠ iBad m r)).card = 2 := by
      intro r
      have hmem : iBad m r ∈ Finset.range 3 := Finset.mem_range.mpr (iBad_lt_three m r)
      have hfilt : (Finset.range 3).filter (fun i => i ≠ iBad m r) =
          (Finset.range 3).erase (iBad m r) := by
        ext i; simp [Finset.mem_erase, and_comm]
      rw [hfilt, Finset.card_erase_of_mem hmem, Finset.card_range]
    simp_rw [htwo]
    rw [Finset.sum_const, smul_eq_mul, ih]
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    rw [hsub, pow_succ]

/-- Every `r ∈ R t` reduces modulo `u k` into `R k` (for `1 ≤ k ≤ t`). -/
theorem mod_u_mem_R {k t r : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) (hr : r ∈ R t) :
    r % u k ∈ R k := by
  induction t, hkt using Nat.le_induction generalizing r with
  | base =>
    rwa [Nat.mod_eq_of_lt (mem_R_iff.mp hr).1]
  | succ m hkm ih =>
    have hm1 : 1 ≤ m := le_trans hk hkm
    have hm_mem := ((mem_R_succ_iff_split hm1).mp hr).1
    have hdvd : u k ∣ u m := by rw [u_mul_three_pow hk hkm]; exact dvd_mul_left _ _
    have hmod : (r % u m) % u k = r % u k := Nat.mod_mod_of_dvd r hdvd
    rw [← hmod]
    exact ih hm_mem

/-- Character-sum lift scaling (used in Proposition 5):
`S_t(3^(t - k) * j') = 2^(t - k) * S_k(j')` for all `1 ≤ k ≤ t`. -/
theorem S_lift_scaling {k t : ℕ} (hk : 1 ≤ k) (hkt : k ≤ t) (j' : ℤ) :
    S t ((3 ^ (t - k) : ℕ) * j') = (2 ^ (t - k) : ℂ) * S k j' := by
  unfold S
  have harg : ∀ r ∈ R t,
      e ((((3 ^ (t - k) : ℕ) * j' : ℤ) : ℝ) * (r : ℝ) / (u t : ℝ)) =
      e ((j' : ℝ) * ((r % u k : ℕ) : ℝ) / (u k : ℝ)) := by
    intro r _
    rw [u_mul_three_pow hk hkt]
    have h3pos : ((3 ^ (t - k) : ℕ) : ℝ) ≠ 0 := by positivity
    have huk : (u k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (u_pos k))
    have hdiv : (((3 ^ (t - k) : ℕ) * j' : ℤ) : ℝ) * (r : ℝ) /
        (((3 ^ (t - k) * u k : ℕ) : ℝ)) = (j' : ℝ) * (r : ℝ) / (u k : ℝ) := by
      push_cast; field_simp
    rw [hdiv]
    set q : ℕ := r / u k
    have hr_eq : (r : ℝ) = ((r % u k : ℕ) : ℝ) + (q : ℝ) * (u k : ℝ) := by
      exact_mod_cast (Nat.mod_add_div' r (u k)).symm
    have hshift : (j' : ℝ) * (r : ℝ) / (u k : ℝ) =
        (j' : ℝ) * ((r % u k : ℕ) : ℝ) / (u k : ℝ) + ((j' * (q : ℤ) : ℤ) : ℝ) := by
      rw [hr_eq]; push_cast; field_simp
    rw [hshift, e_add_int]
  rw [Finset.sum_congr rfl harg]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun r => r % u k)
        (fun r hr => mod_u_mem_R hk hkt hr)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' hr' => ?_
  rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]),
      Finset.sum_const, nsmul_eq_mul, card_lifts_R hk hkt hr']
  push_cast
  rfl

/-! ## Section 3: Exact Primitive Character-Sum Recursion (Lemma 6(3)) and Parseval -/

/-- Cube roots of unity sum to zero when `3 ∤ j`. -/
theorem sum_cube_roots_eq_zero {j : ℤ} (hj : ¬ (3 : ℤ) ∣ j) :
    ∑ i ∈ Finset.range 3, e ((i : ℝ) * (j : ℝ) / 3) = 0 := by
  set z := e ((j : ℝ) / 3)
  have hz3 : z ^ 3 = 1 := by
    have hpow : z ^ 3 = e (3 * ((j : ℝ) / 3)) := by
      unfold z
      rw [show (3 : ℝ) * ((j : ℝ) / 3) = (j : ℝ) / 3 + ((j : ℝ) / 3 + (j : ℝ) / 3) by ring,
          e_add, e_add]
      ring
    rw [hpow, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), e_int]
  have hzne1 : z ≠ 1 := by
    intro h1
    have harg := Complex.exp_eq_one_iff.mp h1
    obtain ⟨m, hm⟩ := harg
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hreal : ((j : ℝ) / 3 : ℂ) = (m : ℂ) := by
      have hmul : (2 * Real.pi * Complex.I) * ((j : ℝ) / 3 : ℂ) =
          (2 * Real.pi * Complex.I) * (m : ℂ) := by
        calc (2 * Real.pi * Complex.I) * ((j : ℝ) / 3 : ℂ)
            = ((2 * Real.pi * ((j : ℝ) / 3) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have hne0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
      exact mul_left_cancel₀ hne0 hmul
    have hreal' : (j : ℝ) / 3 = (m : ℝ) := by exact_mod_cast hreal
    have hint : (j : ℝ) = ((3 * m : ℤ) : ℝ) := by push_cast; linarith
    have hjeq : j = 3 * m := by exact_mod_cast hint
    exact hj ⟨m, hjeq⟩
  have hsum : ∑ i ∈ Finset.range 3, e ((i : ℝ) * (j : ℝ) / 3) = 1 + z + z ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_mul, zero_div, e_zero, Nat.cast_one, one_mul,
               Nat.cast_ofNat]
    have h2 : e (2 * (j : ℝ) / 3) = z ^ 2 := by
      unfold z
      rw [show 2 * (j : ℝ) / 3 = (j : ℝ) / 3 + (j : ℝ) / 3 by ring, e_add, sq]
    rw [h2]
  rw [hsum]
  have hfac : (z - 1) * (1 + z + z ^ 2) = 0 := by
    calc (z - 1) * (1 + z + z ^ 2) = z ^ 3 - 1 := by ring
      _ = 0 := by rw [hz3, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hzne1)

/-- Lemma 6(3): Exact primitive character-sum lift recursion for `3 ∤ j`:
`S_{k+1}(j) = -e(2j/3) * ∑_{r ∈ R_k} e(jr / u_{k+1} - j d_{k+1}(2^r) / 3)`. -/
theorem S_succ_recursion {k : ℕ} (hk : 1 ≤ k) {j : ℤ} (hj : ¬ (3 : ℤ) ∣ j) :
    S (k + 1) j =
      -e (2 * (j : ℝ) / 3) *
        ∑ r ∈ R k, e ((j : ℝ) * (r : ℝ) / (u (k + 1) : ℝ) -
          (j : ℝ) * (ternaryDigit (k + 1) (2 ^ r) : ℝ) / 3) := by
  unfold S
  rw [sum_R_succ hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have huk_ne : (u k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (u_pos k))
  have hterm : ∀ i : ℕ,
      e ((j : ℝ) * ((r + i * u k : ℕ) : ℝ) / (u (k + 1) : ℝ)) =
      e ((j : ℝ) * (r : ℝ) / (u (k + 1) : ℝ)) * e ((i : ℝ) * (j : ℝ) / 3) := by
    intro i
    rw [← e_add]
    congr 1
    rw [u_succ hk]
    push_cast
    field_simp
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  -- Evaluate the inner sum over i ∈ {0, 1, 2} \ {iBad k r}
  have hbad_mem : iBad k r ∈ Finset.range 3 := Finset.mem_range.mpr (iBad_lt_three k r)
  have hfilt : (Finset.range 3).filter (fun i => i ≠ iBad k r) =
      (Finset.range 3).erase (iBad k r) := by
    ext i; simp [Finset.mem_erase, and_comm]
  rw [hfilt]
  have hsum_erase : ∑ i ∈ (Finset.range 3).erase (iBad k r), e ((i : ℝ) * (j : ℝ) / 3) =
      -e ((iBad k r : ℝ) * (j : ℝ) / 3) := by
    have htot := Finset.add_sum_erase (Finset.range 3) (fun i => e ((i : ℝ) * (j : ℝ) / 3)) hbad_mem
    rw [sum_cube_roots_eq_zero hj] at htot
    exact eq_neg_of_add_eq_zero_right htot
  rw [hsum_erase]
  -- Simplify e(iBad * j / 3) = e(2j/3 - j * d / 3)
  have hmod := iBad_add_digit_mod k r
  have hdiv3 : ∃ q : ℤ, (iBad k r : ℤ) = 2 - (ternaryDigit (k + 1) (2 ^ r) : ℤ) + 3 * q := by
    refine ⟨((ternaryDigit (k + 1) (2 ^ r) + iBad k r) / 3 : ℕ), ?_⟩
    have := Nat.div_add_mod (ternaryDigit (k + 1) (2 ^ r) + iBad k r) 3
    omega
  obtain ⟨q, hq⟩ := hdiv3
  have hexp : e ((iBad k r : ℝ) * (j : ℝ) / 3) =
      e (2 * (j : ℝ) / 3) * e (-((j : ℝ) * (ternaryDigit (k + 1) (2 ^ r) : ℝ) / 3)) := by
    rw [← e_add]
    have harg : (iBad k r : ℝ) * (j : ℝ) / 3 =
        (2 * (j : ℝ) / 3 + -((j : ℝ) * (ternaryDigit (k + 1) (2 ^ r) : ℝ) / 3)) +
        ((q * j : ℤ) : ℝ) := by
      have hqr : (iBad k r : ℝ) = 2 - (ternaryDigit (k + 1) (2 ^ r) : ℝ) + 3 * (q : ℝ) := by
        exact_mod_cast hq
      rw [hqr]; push_cast; ring
    rw [harg, e_add_int]
  rw [hexp]
  have he_comb : e ((j : ℝ) * (r : ℝ) / (u (k + 1) : ℝ) -
        (j : ℝ) * (ternaryDigit (k + 1) (2 ^ r) : ℝ) / 3) =
      e ((j : ℝ) * (r : ℝ) / (u (k + 1) : ℝ)) *
      e (-((j : ℝ) * (ternaryDigit (k + 1) (2 ^ r) : ℝ) / 3)) := by
    rw [sub_eq_add_neg, e_add]
  rw [he_comb]
  ring

/-- Orthogonality of discrete additive characters modulo `M`:
`∑_{j=0}^{M-1} e(j d / M) = M` if `M ∣ d`, else `0`. -/
theorem sum_e_div_eq {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ j ∈ Finset.range M, e ((j : ℝ) * (d : ℝ) / (M : ℝ)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  split_ifs with hd
  · obtain ⟨c, rfl⟩ := hd
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
    have h1 : ∀ j : ℕ, e ((j : ℝ) * (((M : ℤ) * c : ℤ) : ℝ) / (M : ℝ)) = 1 := fun j => by
      have : (j : ℝ) * (((M : ℤ) * c : ℤ) : ℝ) / (M : ℝ) = ((j * c : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, e_int]
    calc ∑ j ∈ Finset.range M, e ((j : ℝ) * (((M : ℤ) * c : ℤ) : ℝ) / (M : ℝ))
        = ∑ _j ∈ Finset.range M, (1 : ℂ) := Finset.sum_congr rfl fun j _ => h1 j
      _ = (M : ℂ) := by simp
  · set z := e ((d : ℝ) / (M : ℝ))
    have hzM : z ^ M = 1 := by
      have hpow : ∀ n : ℕ, z ^ n = e ((n : ℝ) * ((d : ℝ) / (M : ℝ))) := fun n => by
        induction n with
        | zero => simp [e_zero]
        | succ m ih =>
          rw [pow_succ, ih, ← e_add]
          congr 1; push_cast; ring
      rw [hpow M]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
      rw [mul_div_cancel₀ _ hM_ne, e_int]
    have hzne1 : z ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hne0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hreal : ((d : ℝ) / (M : ℝ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ hne0
        calc (2 * Real.pi * Complex.I) * ((d : ℝ) / (M : ℝ) : ℂ)
            = ((2 * Real.pi * ((d : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have hreal' : (d : ℝ) / (M : ℝ) = (m : ℝ) := by exact_mod_cast hreal
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
      have hdeq : (d : ℝ) = (((M : ℤ) * m : ℤ) : ℝ) := by
        push_cast; exact (div_eq_iff hM_ne).mp hreal' |>.trans (mul_comm _ _)
      exact hd ⟨m, by exact_mod_cast hdeq⟩
    have hterm : ∀ j : ℕ, e ((j : ℝ) * (d : ℝ) / (M : ℝ)) = z ^ j := fun j => by
      induction j with
      | zero => simp [e_zero]
      | succ m ih =>
        rw [pow_succ, ← ih, ← e_add]
        congr 1; push_cast; ring
    simp_rw [hterm]
    rw [geom_sum_eq hzne1, hzM, sub_self, zero_div]

/-- Exact Parseval identity (§3.4): `(1 / u_k) ∑_{j=0}^{u_k - 1} ‖S_k(j)‖^2 = |R_k|`. -/
theorem parseval_S {k : ℕ} (_hk : 1 ≤ k) :
    (1 / (u k : ℝ)) * ∑ j ∈ Finset.range (u k), ‖S k (j : ℤ)‖ ^ 2 = ((R k).card : ℝ) := by
  have hcomplex : ∑ j ∈ Finset.range (u k), ((‖S k (j : ℤ)‖ ^ 2 : ℝ) : ℂ) =
      ((u k : ℂ) * ((R k).card : ℂ)) := by
    have hsq : ∀ j : ℕ, ((‖S k (j : ℤ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ R k, ∑ r' ∈ R k, e ((j : ℝ) * (((r : ℤ) - (r' : ℤ) : ℤ) : ℝ) / (u k : ℝ)) := by
      intro j
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, S, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [← e_neg, ← e_add]
      congr 1; push_cast; ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    calc ∑ r ∈ R k, ∑ j ∈ Finset.range (u k), ∑ r' ∈ R k,
            e ((j : ℝ) * (((r : ℤ) - (r' : ℤ) : ℤ) : ℝ) / (u k : ℝ))
        = ∑ r ∈ R k, ∑ r' ∈ R k, ∑ j ∈ Finset.range (u k),
            e ((j : ℝ) * (((r : ℤ) - (r' : ℤ) : ℤ) : ℝ) / (u k : ℝ)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r ∈ R k, ∑ r' ∈ R k, if r = r' then (u k : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun r' hr' => ?_
          rw [sum_e_div_eq (u_pos k)]
          have hrlt := (mem_R_iff.mp hr).1
          have hr'lt := (mem_R_iff.mp hr').1
          have hiff : ((u k : ℤ) ∣ (r : ℤ) - (r' : ℤ)) ↔ r = r' := by
            constructor
            · rintro ⟨c, hc⟩
              by_cases hc0 : c = 0
              · rw [hc0, mul_zero] at hc; omega
              · have habs : (u k : ℤ) ≤ |(r : ℤ) - (r' : ℤ)| := by
                  rw [hc, abs_mul, abs_of_pos (by exact_mod_cast u_pos k)]
                  have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc0
                  nlinarith
                have hlt : |(r : ℤ) - (r' : ℤ)| < (u k : ℤ) := by
                  rw [abs_lt]; omega
                omega
            · rintro rfl; simp
          simp [hiff]
      _ = ∑ _r ∈ R k, (u k : ℂ) := by
          refine Finset.sum_congr rfl fun r hr => by simp [hr]
      _ = (u k : ℂ) * ((R k).card : ℂ) := by simp [mul_comm]
  have hreal : ∑ j ∈ Finset.range (u k), ‖S k (j : ℤ)‖ ^ 2 = (u k : ℝ) * ((R k).card : ℝ) := by
    have hre := congrArg Complex.re hcomplex
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
               Complex.natCast_im, zero_mul, sub_zero] at hre
    exact hre
  rw [hreal]
  have hu : (u k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (u_pos k))
  field_simp

/-! ## Section 4: Exact Fibonacci Theorem `κ_t(2) = Fib(t)` for All `t ≥ 1` -/

/-- Auxiliary: `x ∈ F t` satisfies `(4 * x) % 3^t ∈ F t` iff `x` has no two consecutive
base-3 digits equal to `1` (within the lowest `t` digits). -/
private def noAdjOnes (t x : ℕ) : Prop :=
  ∀ j < t - 1, ¬ ((x / 3 ^ j) % 3 = 1 ∧ (x / 3 ^ (j + 1)) % 3 = 1)

private instance (t x : ℕ) : Decidable (noAdjOnes t x) := by
  unfold noAdjOnes; infer_instance

private lemma four_mul_mod_bound {t x : ℕ} (hf : IsTwoFreeUpTo t x) (hna : noAdjOnes t x) :
    (∀ j ≤ t, 4 * (x % 3 ^ j) < (if j ≠ 0 ∧ (x / 3 ^ (j - 1)) % 3 = 1 then 2 else 1) * 3 ^ j) ∧
    IsTwoFreeUpTo t (4 * x) := by
  induction t with
  | zero =>
    refine ⟨?_, fun j hj => by omega⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [Nat.mod_one]
  | succ m ih =>
    have hf_m : IsTwoFreeUpTo m x := fun j hj => hf j (by omega)
    have hna_m : noAdjOnes m x := fun j hj => hna j (by omega)
    obtain ⟨hb_m, h4_m⟩ := ih hf_m hna_m
    have hdm_ne2 : (x / 3 ^ m) % 3 ≠ 2 := hf m (by omega)
    have hdm_lt : (x / 3 ^ m) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hsplit : x % 3 ^ (m + 1) = x % 3 ^ m + ((x / 3 ^ m) % 3) * 3 ^ m := by
      have h1 : 3 ^ (m + 1) = 3 ^ m * 3 := by rw [pow_succ]
      rw [h1, Nat.mod_mul]; ring
    have h3m_pos : 0 < 3 ^ m := by positivity
    have h3ms : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
    have hbm := hb_m m le_rfl
    have hbound_succ :
        4 * (x % 3 ^ (m + 1)) <
          (if m + 1 ≠ 0 ∧ (x / 3 ^ m) % 3 = 1 then 2 else 1) * 3 ^ (m + 1) := by
      rw [hsplit]
      by_cases hd1 : (x / 3 ^ m) % 3 = 1
      · simp only [hd1, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
                   and_self, ↓reduceIte]
        have hprev : ¬ (m ≠ 0 ∧ (x / 3 ^ (m - 1)) % 3 = 1) := by
          rintro ⟨hm0, hp1⟩
          have hna' := hna (m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega] at hna'
          exact hna' ⟨hp1, hd1⟩
        simp only [hprev, ↓reduceIte, one_mul] at hbm
        omega
      · have hd0 : (x / 3 ^ m) % 3 = 0 := by omega
        simp only [hd0, ne_eq, zero_ne_one, and_false, ↓reduceIte, one_mul, zero_mul, add_zero]
        split_ifs at hbm <;> omega
    have hdigit_m : (4 * x / 3 ^ m) % 3 ≠ 2 := by
      have hdiv_mod : (4 * x / 3 ^ m) % 3 = (4 * (x % 3 ^ (m + 1)) / 3 ^ m) % 3 := by
        have hcong : 4 * x ≡ 4 * (x % 3 ^ (m + 1)) [MOD 3 ^ (m + 1)] :=
          (Nat.ModEq.refl 4).mul (Nat.mod_modEq x (3 ^ (m + 1))).symm
        have h1 : 3 ^ (m + 1) = 3 ^ m * 3 := by rw [pow_succ]
        rw [← Nat.mod_mul_right_div_self, ← h1, hcong, h1, Nat.mod_mul_right_div_self]
      rw [hdiv_mod, hsplit]
      by_cases hd1 : (x / 3 ^ m) % 3 = 1
      · have hprev : ¬ (m ≠ 0 ∧ (x / 3 ^ (m - 1)) % 3 = 1) := by
          rintro ⟨hm0, hp1⟩
          have hna' := hna (m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega] at hna'
          exact hna' ⟨hp1, hd1⟩
        simp only [hprev, ↓reduceIte, one_mul] at hbm
        rw [hd1, one_mul]
        have hq : 4 * (x % 3 ^ m + 3 ^ m) / 3 ^ m = 4 := by
          have : 4 * (x % 3 ^ m + 3 ^ m) = 4 * (x % 3 ^ m) + 4 * 3 ^ m := by ring
          rw [this, Nat.add_mul_div_right _ _ h3m_pos, Nat.div_eq_of_lt hbm]
        rw [hq]; decide
      · have hd0 : (x / 3 ^ m) % 3 = 0 := by omega
        rw [hd0, zero_mul, add_zero]
        have hq_lt2 : 4 * (x % 3 ^ m) / 3 ^ m < 2 := by
          split_ifs at hbm
          · exact Nat.div_lt_of_lt_mul (by omega)
          · exact Nat.div_lt_of_lt_mul (by omega)
        rw [Nat.mod_eq_of_lt (by omega : 4 * (x % 3 ^ m) / 3 ^ m < 3)]
        omega
    refine ⟨?_, ?_⟩
    · intro j hj
      by_cases hjm : j ≤ m
      · exact hb_m j hjm
      · have hjeq : j = m + 1 := by omega
        rw [hjeq]
        simpa using hbound_succ
    · intro j hj
      by_cases hjm : j < m
      · exact h4_m j hjm
      · have hjeq : j = m := by omega
        rw [hjeq]
        exact hdigit_m

private theorem mul_four_twoFree_iff_noAdjOnes {t x : ℕ} (ht : 1 ≤ t) (hx : x ∈ F t) :
    (4 * x) % (3 ^ t) ∈ F t ↔ noAdjOnes t x := by
  have hxF := mem_F_iff.mp hx
  rcases hxF with ⟨hx1, hxlt, hxmod, hxf⟩
  have h4mod3 : (4 * x % 3 ^ t) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    omega
  constructor
  · intro h4F
    have h4f : IsTwoFreeUpTo t (4 * x) :=
      isTwoFreeUpTo_mod_three_pow.mp (mem_F_iff.mp h4F).2.2.2
    by_contra hnot
    unfold noAdjOnes at hnot
    push Not at hnot
    let P : ℕ → Prop := fun j => j < t - 1 ∧ (x / 3 ^ j) % 3 = 1 ∧ (x / 3 ^ (j + 1)) % 3 = 1
    have hex : ∃ j, P j := hnot
    let j := Nat.find hex
    obtain ⟨hjlt, hdj, hdj1⟩ := Nat.find_spec hex
    have hna_j : noAdjOnes (j + 1) x := by
      intro i hi ⟨hi0, hi1⟩
      exact Nat.find_min hex (show i < j by omega) ⟨by omega, hi0, hi1⟩
    have hf_j : IsTwoFreeUpTo (j + 1) x := fun i hi => hxf i (by omega)
    obtain ⟨hb, _⟩ := four_mul_mod_bound hf_j hna_j
    have hprev : ¬ (j ≠ 0 ∧ (x / 3 ^ (j - 1)) % 3 = 1) := by
      rintro ⟨hj0, hp1⟩
      have h := hna_j (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at h
      exact h ⟨hp1, hdj⟩
    have hbj := hb j (by omega)
    simp only [hprev, ↓reduceIte, one_mul] at hbj
    have hsplit1 : x % 3 ^ (j + 1) = x % 3 ^ j + 3 ^ j := by
      have h1 : 3 ^ (j + 1) = 3 ^ j * 3 := by rw [pow_succ]
      rw [h1, Nat.mod_mul, hdj]; ring
    have hsplit2 : x % 3 ^ (j + 2) = x % 3 ^ j + 4 * 3 ^ j := by
      have h1 : 3 ^ (j + 2) = 3 ^ (j + 1) * 3 := by rw [pow_succ]
      have h2 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
      rw [h1, Nat.mod_mul, hsplit1, hdj1, h2]; ring
    have h3j_pos : 0 < 3 ^ j := by positivity
    have h3j1_pos : 0 < 3 ^ (j + 1) := by positivity
    have h3j1 : 3 ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ']
    have h4x_dig : (4 * x / 3 ^ (j + 1)) % 3 = 2 := by
      have hdiv_mod : (4 * x / 3 ^ (j + 1)) % 3 = (4 * (x % 3 ^ (j + 2)) / 3 ^ (j + 1)) % 3 := by
        have hcong : 4 * x ≡ 4 * (x % 3 ^ (j + 2)) [MOD 3 ^ (j + 2)] :=
          (Nat.ModEq.refl 4).mul (Nat.mod_modEq x (3 ^ (j + 2))).symm
        have h1 : 3 ^ (j + 2) = 3 ^ (j + 1) * 3 := by rw [pow_succ]
        rw [← Nat.mod_mul_right_div_self, ← h1, hcong, h1, Nat.mod_mul_right_div_self]
      rw [hdiv_mod, hsplit2]
      have hval : 4 * (x % 3 ^ j + 4 * 3 ^ j) = (4 * (x % 3 ^ j) + 3 ^ j) + 5 * 3 ^ (j + 1) := by
        rw [h3j1]; ring
      have hlt : 4 * (x % 3 ^ j) + 3 ^ j < 3 ^ (j + 1) := by omega
      rw [hval, Nat.add_mul_div_right _ _ h3j1_pos, Nat.div_eq_of_lt hlt, zero_add]
    exact h4f (j + 1) (by omega) h4x_dig
  · intro hna
    rw [mem_F_iff]
    refine ⟨by omega, Nat.mod_lt _ (by positivity), h4mod3, ?_⟩
    rw [isTwoFreeUpTo_mod_three_pow]
    exact (four_mul_mod_bound hxf hna).2

private theorem card_noAdjOnes_split {t : ℕ} (ht : 1 ≤ t) :
    ((F t).filter (fun x => noAdjOnes t x ∧ (x / 3 ^ (t - 1)) % 3 = 0)).card = Nat.fib (t - 1) ∧
    ((F t).filter (fun x => noAdjOnes t x ∧ (x / 3 ^ (t - 1)) % 3 = 1)).card =
      (if t = 1 then 1 else Nat.fib (t - 2)) := by
  induction t, ht using Nat.le_induction with
  | base =>
    constructor <;> decide
  | succ m hm ih =>
    have hzero :
        (F (m + 1)).filter (fun x => noAdjOnes (m + 1) x ∧ (x / 3 ^ m) % 3 = 0) =
        (F m).filter (fun x => noAdjOnes m x) := by
      ext x
      simp only [Finset.mem_filter, mem_F_iff]
      have h3m_pos : 0 < 3 ^ m := by positivity
      have h3ms : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
      constructor
      · rintro ⟨⟨hx1, hxlt, hxmod, hxf⟩, hna, hd0⟩
        have hqlt : x / 3 ^ m < 3 := Nat.div_lt_of_lt_mul (by linarith)
        have hq0 : x / 3 ^ m = 0 := by rwa [Nat.mod_eq_of_lt hqlt] at hd0
        have hxltm : x < 3 ^ m := by
          have hdiv := Nat.div_add_mod x (3 ^ m)
          rw [hq0, mul_zero, zero_add] at hdiv
          have := Nat.mod_lt x h3m_pos
          omega
        exact ⟨⟨hx1, hxltm, hxmod, fun j hj => hxf j (by omega)⟩, fun j hj => hna j (by omega)⟩
      · rintro ⟨⟨hx1, hxltm, hxmod, hxf⟩, hna⟩
        have hq0 : x / 3 ^ m = 0 := Nat.div_eq_of_lt hxltm
        refine ⟨⟨hx1, by omega, hxmod, ?_⟩, ?_, by simp [hq0]⟩
        · intro j hj
          by_cases hjm : j < m
          · exact hxf j hjm
          · have hjeq : j = m := by omega
            rw [hjeq, hq0]; decide
        · intro j hj
          by_cases hjm : j < m - 1
          · exact hna j hjm
          · have hjeq : j + 1 = m := by omega
            rw [hjeq, hq0]; simp
    have hone :
        (F (m + 1)).filter (fun x => noAdjOnes (m + 1) x ∧ (x / 3 ^ m) % 3 = 1) =
        ((F m).filter (fun y => noAdjOnes m y ∧ (y / 3 ^ (m - 1)) % 3 = 0)).image
          (fun y => y + 3 ^ m) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, mem_F_iff]
      have h3m_pos : 0 < 3 ^ m := by positivity
      have h3ms : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
      constructor
      · rintro ⟨⟨hx1, hxlt, hxmod, hxf⟩, hna, hd1⟩
        have hqlt : x / 3 ^ m < 3 := Nat.div_lt_of_lt_mul (by linarith)
        have hq1 : x / 3 ^ m = 1 := by rwa [Nat.mod_eq_of_lt hqlt] at hd1
        have hx_split : x % 3 ^ m + 3 ^ m = x := by
          have hdiv := Nat.div_add_mod x (3 ^ m)
          rw [hq1, mul_one] at hdiv; omega
        refine ⟨x % 3 ^ m, ?_, hx_split⟩
        have hrmod : (x % 3 ^ m) % 3 = 1 := by
          rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]; exact hxmod
        have hrf : IsTwoFreeUpTo m (x % 3 ^ m) := by
          rw [isTwoFreeUpTo_mod_three_pow]; exact fun j hj => hxf j (by omega)
        have hdig_eq : ∀ j < m, (x % 3 ^ m / 3 ^ j) % 3 = (x / 3 ^ j) % 3 := fun j hj => by
          have h1 : 3 ^ m = 3 ^ j * 3 ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj)]
          rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
        refine ⟨⟨by omega, Nat.mod_lt _ h3m_pos, hrmod, hrf⟩, ?_, ?_⟩
        · intro j hj ⟨h1, h2⟩
          rw [hdig_eq j (by omega)] at h1
          rw [hdig_eq (j + 1) (by omega)] at h2
          exact hna j (by omega) ⟨h1, h2⟩
        · rw [hdig_eq (m - 1) (by omega)]
          have hne1 : (x / 3 ^ (m - 1)) % 3 ≠ 1 := by
            intro h1
            have h := hna (m - 1) (by omega)
            rw [show m - 1 + 1 = m by omega] at h
            exact h ⟨h1, hd1⟩
          have hne2 := hxf (m - 1) (by omega)
          have hlt3 := Nat.mod_lt (x / 3 ^ (m - 1)) (by norm_num : 0 < 3)
          omega
      · rintro ⟨y, ⟨⟨hy1, hylt, hymod, hyf⟩, hyna, hyd0⟩, rfl⟩
        have hdig_eq : ∀ j < m, ((y + 3 ^ m) / 3 ^ j) % 3 = (y / 3 ^ j) % 3 := fun j hj => by
          have h1 : 3 ^ m = 3 ^ (m - j) * 3 ^ j := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj)]
          rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
          obtain ⟨c, hc⟩ : 3 ∣ 3 ^ (m - j) := dvd_pow_self 3 (by omega)
          rw [hc, Nat.add_mul_mod_self_left]
        have htop : (y + 3 ^ m) / 3 ^ m = 1 := by
          rw [Nat.add_div_right _ h3m_pos, Nat.div_eq_of_lt hylt]
        refine ⟨⟨by omega, by omega, ?_, ?_⟩, ?_, by simp [htop]⟩
        · obtain ⟨c, hc⟩ : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
          rw [hc, Nat.add_mul_mod_self_left, hymod]
        · intro j hj
          by_cases hjm : j < m
          · rw [hdig_eq j hjm]; exact hyf j hjm
          · have hjeq : j = m := by omega
            rw [hjeq, htop]; decide
        · intro j hj ⟨h1, h2⟩
          by_cases hjm : j < m - 1
          · rw [hdig_eq j (by omega)] at h1
            rw [hdig_eq (j + 1) (by omega)] at h2
            exact hyna j hjm ⟨h1, h2⟩
          · have hjeq : j = m - 1 := by omega
            rw [hjeq, hdig_eq (m - 1) (by omega)] at h1
            omega
    simp only [Nat.add_sub_cancel]
    constructor
    · rw [hzero]
      have hsplit : (F m).filter (fun x => noAdjOnes m x) =
          (F m).filter (fun x => noAdjOnes m x ∧ (x / 3 ^ (m - 1)) % 3 = 0) ∪
          (F m).filter (fun x => noAdjOnes m x ∧ (x / 3 ^ (m - 1)) % 3 = 1) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hx, hna⟩
          have hne2 := (mem_F_iff.mp hx).2.2.2 (m - 1) (by omega)
          have hlt := Nat.mod_lt (x / 3 ^ (m - 1)) (by norm_num : 0 < 3)
          by_cases h0 : (x / 3 ^ (m - 1)) % 3 = 0
          · left; exact ⟨hx, hna, h0⟩
          · right; exact ⟨hx, hna, by omega⟩
        · rintro (⟨hx, hna, _⟩ | ⟨hx, hna, _⟩) <;> exact ⟨hx, hna⟩
      have hdisj : Disjoint
          ((F m).filter (fun x => noAdjOnes m x ∧ (x / 3 ^ (m - 1)) % 3 = 0))
          ((F m).filter (fun x => noAdjOnes m x ∧ (x / 3 ^ (m - 1)) % 3 = 1)) := by
        rw [Finset.disjoint_filter]
        intro x _ h0 h1; omega
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih.1, ih.2]
      rcases eq_or_lt_of_le hm with rfl | hm2
      · decide
      · simp only [show m ≠ 1 by omega, ↓reduceIte]
        have hfib : Nat.fib m = Nat.fib (m - 2) + Nat.fib (m - 1) := by
          conv_lhs => rw [show m = (m - 2) + 2 by omega]
          rw [Nat.fib_add_two, show m - 2 + 1 = m - 1 by omega]
        omega
    · rw [hone, Finset.card_image_of_injective _ (add_left_injective (3 ^ m)), ih.1]
      split_ifs with h
      · omega
      · congr 1

/-- Bonus exact theorem (verified through `t = 14` in `recompute.py`, proved here for ALL `t ≥ 1`):
`κ_t(2) = Fib(t)`, where `Fib(1) = 1, Fib(2) = 1, Fib(3) = 2, ...`. -/
theorem kappa_two_eq_fib {t : ℕ} (ht : 1 ≤ t) : kappa t 2 = Nat.fib t := by
  have hkappa : kappa t 2 = ((F t).filter (fun x => noAdjOnes t x)).card := by
    unfold kappa
    refine congrArg Finset.card (Finset.filter_congr fun x hx => ?_)
    simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using mul_four_twoFree_iff_noAdjOnes ht hx
  rw [hkappa]
  obtain ⟨h0, h1⟩ := card_noAdjOnes_split ht
  have hsplit : (F t).filter (fun x => noAdjOnes t x) =
      (F t).filter (fun x => noAdjOnes t x ∧ (x / 3 ^ (t - 1)) % 3 = 0) ∪
      (F t).filter (fun x => noAdjOnes t x ∧ (x / 3 ^ (t - 1)) % 3 = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hna⟩
      have hne2 := (mem_F_iff.mp hx).2.2.2 (t - 1) (by omega)
      have hlt := Nat.mod_lt (x / 3 ^ (t - 1)) (by norm_num : 0 < 3)
      by_cases hc0 : (x / 3 ^ (t - 1)) % 3 = 0
      · left; exact ⟨hx, hna, hc0⟩
      · right; exact ⟨hx, hna, by omega⟩
    · rintro (⟨hx, hna, _⟩ | ⟨hx, hna, _⟩) <;> exact ⟨hx, hna⟩
  have hdisj : Disjoint
      ((F t).filter (fun x => noAdjOnes t x ∧ (x / 3 ^ (t - 1)) % 3 = 0))
      ((F t).filter (fun x => noAdjOnes t x ∧ (x / 3 ^ (t - 1)) % 3 = 1)) := by
    rw [Finset.disjoint_filter]
    intro x _ hc0 hc1; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, h0, h1]
  rcases eq_or_lt_of_le ht with rfl | ht2
  · decide
  · simp only [show t ≠ 1 by omega, ↓reduceIte]
    have hfib : Nat.fib t = Nat.fib (t - 2) + Nat.fib (t - 1) := by
      conv_lhs => rw [show t = (t - 2) + 2 by omega]
      rw [Nat.fib_add_two, show t - 2 + 1 = t - 1 by omega]
    omega

end ErdosTernaryReduction
