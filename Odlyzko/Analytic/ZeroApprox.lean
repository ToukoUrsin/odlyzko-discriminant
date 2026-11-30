/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# Approximate partial fractions for `Re Ξ'/Ξ` (zero side of the explicit formula)

Proof route: for large `R` divide `Ξ` by the linear factors of its zeros in `|z| ≤ 2R`
(finite extraction via `dslope`), bound the quotient `g` on `|z| ≤ 8R` by the maximum principle,
take a holomorphic logarithm `F` of `g / g 1` on `ball 1 R`, apply Borel–Carathéodory and two
Cauchy estimates to get `|(g'/g)'| = O(R^{β-2})` near the origin, and use the oddness of
`Re (g'/g)` on the real axis.
-/

namespace Odlyzko

open Metric Set Filter

namespace ZeroApproxAux

lemma prod_lower (S : Multiset ℂ) (z : ℂ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ ρ ∈ S, c ≤ ‖z - ρ‖) :
    c ^ Multiset.card S ≤ ‖(S.map fun ρ => z - ρ).prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    have h1 : c ≤ ‖z - a‖ := h a (Multiset.mem_cons_self a S)
    have h2 := ih (fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ))
    exact mul_le_mul h1 h2 (pow_nonneg hc _) (le_trans hc h1)

lemma prod_upper (S : Multiset ℂ) (z : ℂ) (c : ℝ) (h : ∀ ρ ∈ S, ‖z - ρ‖ ≤ c) :
    ‖(S.map fun ρ => z - ρ).prod‖ ≤ c ^ Multiset.card S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    have h1 : ‖z - a‖ ≤ c := h a (Multiset.mem_cons_self a S)
    have h2 := ih (fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ))
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)

/-- Maximum principle bound for the quotient of `f` by linear factors. -/
lemma quot_bound {f g : ℂ → ℂ} (hg : Differentiable ℂ g) (S : Multiset ℂ) {r ρ₀ Mx : ℝ}
    (hr : 0 ≤ r) (hrρ : r < ρ₀) (hS : ∀ ρ ∈ S, ‖ρ‖ ≤ r)
    (hfac : ∀ z, f z = (S.map fun ρ => z - ρ).prod * g z)
    (hM : ∀ z : ℂ, ‖z‖ = ρ₀ → ‖f z‖ ≤ Mx) {z : ℂ} (hz : ‖z‖ ≤ ρ₀) :
    ‖g z‖ * (ρ₀ - r) ^ Multiset.card S ≤ Mx := by
  have hρ₀ : 0 < ρ₀ := lt_of_le_of_lt hr hrρ
  have hpos : 0 < (ρ₀ - r) ^ Multiset.card S := pow_pos (by linarith) _
  have key : ‖g z‖ ≤ Mx / (ρ₀ - r) ^ Multiset.card S := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) ρ₀) isBounded_ball
      hg.diffContOnCl (fun w hw => ?_) ?_
    · rw [frontier_ball (0:ℂ) hρ₀.ne', mem_sphere_zero_iff_norm] at hw
      rw [le_div_iff₀ hpos]
      have h1 : (ρ₀ - r) ^ Multiset.card S ≤ ‖(S.map fun ρ => w - ρ).prod‖ := by
        apply prod_lower S w _ (by linarith)
        intro ρ hρ
        have h2 := norm_sub_norm_le w ρ
        have h3 := hS ρ hρ
        linarith
      calc ‖g w‖ * (ρ₀ - r) ^ Multiset.card S
          ≤ ‖g w‖ * ‖(S.map fun ρ => w - ρ).prod‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖f w‖ := by rw [hfac w, norm_mul, mul_comm]
        _ ≤ Mx := hM w hw
    · rw [closure_ball (0:ℂ) hρ₀.ne']
      exact mem_closedBall_zero_iff.mpr hz
  rwa [le_div_iff₀ hpos] at key

lemma extract_step {g : ℂ → ℂ} (hg : Differentiable ℂ g) {ρ : ℂ} (hρ : g ρ = 0) :
    Differentiable ℂ (dslope g ρ) ∧ ∀ z, g z = (z - ρ) * dslope g ρ z := by
  refine ⟨?_, fun z => ?_⟩
  · have h := (Complex.differentiableOn_dslope (f := g) (s := univ) (c := ρ) univ_mem).mpr
      hg.differentiableOn
    exact differentiableOn_univ.mp h
  · have h := sub_smul_dslope g ρ z
    rw [hρ, sub_zero, smul_eq_mul] at h
    exact h.symm

/-- Extraction of the zeros of an entire function in a closed disc. -/
lemma exists_factor {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf1 : f 1 ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    ∃ (S : Multiset ℂ) (g : ℂ → ℂ), Differentiable ℂ g ∧ (∀ ρ ∈ S, ‖ρ‖ ≤ r) ∧
      (∀ z, f z = (S.map fun ρ => z - ρ).prod * g z) ∧ ∀ z : ℂ, ‖z‖ ≤ r → g z ≠ 0 := by
  obtain ⟨Mx, hMx⟩ := (isCompact_closedBall (0:ℂ) (3 * r + 2)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hbound : ∀ (S : Multiset ℂ) (g : ℂ → ℂ), Differentiable ℂ g → (∀ ρ ∈ S, ‖ρ‖ ≤ r) →
      (∀ z, f z = (S.map fun ρ => z - ρ).prod * g z) →
      (Multiset.card S : ℝ) ≤ Mx / ‖f 1‖ := by
    intro S g hg hS hfac
    have h1 : ‖g 1‖ * (3 * r + 2 - r) ^ Multiset.card S ≤ Mx :=
      quot_bound (ρ₀ := 3 * r + 2) (Mx := Mx) hg S hr (by linarith) hS hfac
        (fun z hz => hMx z (mem_closedBall_zero_iff.mpr hz.le)) (by rw [norm_one]; linarith)
    have h2 : ‖f 1‖ ≤ (1 + r) ^ Multiset.card S * ‖g 1‖ := by
      rw [hfac 1, norm_mul]
      refine mul_le_mul_of_nonneg_right (prod_upper S 1 (1 + r) ?_) (norm_nonneg _)
      intro ρ hρ
      calc ‖1 - ρ‖ ≤ ‖(1:ℂ)‖ + ‖ρ‖ := norm_sub_le _ _
        _ ≤ 1 + r := by rw [norm_one]; linarith [hS ρ hρ]
    have h3 : (3 * r + 2 - r) ^ Multiset.card S
        = 2 ^ Multiset.card S * (1 + r) ^ Multiset.card S := by
      rw [← mul_pow]; congr 1; ring
    have h4 : ‖f 1‖ * 2 ^ Multiset.card S ≤ Mx := by
      calc ‖f 1‖ * 2 ^ Multiset.card S
          ≤ (1 + r) ^ Multiset.card S * ‖g 1‖ * 2 ^ Multiset.card S :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ‖g 1‖ * (3 * r + 2 - r) ^ Multiset.card S := by rw [h3]; ring
        _ ≤ Mx := h1
    have h5' : Multiset.card S < 2 ^ Multiset.card S := by
      exact Nat.lt_two_pow_self
    have h5 : (Multiset.card S : ℝ) ≤ 2 ^ Multiset.card S := by exact_mod_cast h5'.le
    rw [le_div_iff₀ (norm_pos_iff.mpr hf1)]
    calc (Multiset.card S : ℝ) * ‖f 1‖ ≤ 2 ^ Multiset.card S * ‖f 1‖ :=
          mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
      _ = ‖f 1‖ * 2 ^ Multiset.card S := by ring
      _ ≤ Mx := h4
  obtain ⟨N, hN⟩ := exists_nat_ge (Mx / ‖f 1‖)
  have main : ∀ (d : ℕ) (S : Multiset ℂ) (g : ℂ → ℂ), Differentiable ℂ g → (∀ ρ ∈ S, ‖ρ‖ ≤ r) →
      (∀ z, f z = (S.map fun ρ => z - ρ).prod * g z) → N ≤ Multiset.card S + d →
      ∃ (S : Multiset ℂ) (g : ℂ → ℂ), Differentiable ℂ g ∧ (∀ ρ ∈ S, ‖ρ‖ ≤ r) ∧
      (∀ z, f z = (S.map fun ρ => z - ρ).prod * g z) ∧ ∀ z : ℂ, ‖z‖ ≤ r → g z ≠ 0 := by
    intro d
    induction d with
    | zero =>
      intro S g hg hS hfac hNS
      by_cases hnv : ∀ z : ℂ, ‖z‖ ≤ r → g z ≠ 0
      · exact ⟨S, g, hg, hS, hfac, hnv⟩
      · exfalso
        push Not at hnv
        obtain ⟨ρ, hρr, hρ0⟩ := hnv
        obtain ⟨hd, he⟩ := extract_step hg hρ0
        have hb := hbound (ρ ::ₘ S) (dslope g ρ) hd
          (by
            intro x hx
            rcases Multiset.mem_cons.mp hx with h | h
            · rw [h]; exact hρr
            · exact hS x h)
          (by
            intro z
            rw [hfac z, he z]
            simp only [Multiset.map_cons, Multiset.prod_cons]
            ring)
        have h6 : ((Multiset.card (ρ ::ₘ S) : ℕ) : ℝ) ≤ N := hb.trans hN
        rw [Multiset.card_cons] at h6
        have h7 : Multiset.card S + 1 ≤ N := by exact_mod_cast h6
        omega
    | succ d ih =>
      intro S g hg hS hfac hNS
      by_cases hnv : ∀ z : ℂ, ‖z‖ ≤ r → g z ≠ 0
      · exact ⟨S, g, hg, hS, hfac, hnv⟩
      · push Not at hnv
        obtain ⟨ρ, hρr, hρ0⟩ := hnv
        obtain ⟨hd, he⟩ := extract_step hg hρ0
        exact ih (ρ ::ₘ S) (dslope g ρ) hd
          (by
            intro x hx
            rcases Multiset.mem_cons.mp hx with h | h
            · rw [h]; exact hρr
            · exact hS x h)
          (by
            intro z
            rw [hfac z, he z]
            simp only [Multiset.map_cons, Multiset.prod_cons]
            ring)
          (by rw [Multiset.card_cons]; omega)
  exact main N 0 f hf (by simp) (by simp) (by simp)

/-- Logarithmic derivative of a factorisation. -/
lemma logDeriv_factor (S : Multiset ℂ) : ∀ (f g : ℂ → ℂ), Differentiable ℂ g →
    (∀ z, f z = (S.map fun ρ => z - ρ).prod * g z) → ∀ s : ℂ, f s ≠ 0 →
    logDeriv f s = (S.map fun ρ => 1 / (s - ρ)).sum + logDeriv g s := by
  induction S using Multiset.induction_on with
  | empty =>
    intro f g hg hfac s hs
    have hfg : f = g := funext fun z => by simpa using hfac z
    subst hfg
    simp
  | cons a S ih =>
    intro f g hg hfac s hs
    have hfac' : ∀ z, f z = (S.map fun ρ => z - ρ).prod * ((z - a) * g z) := by
      intro z
      rw [hfac z]
      simp only [Multiset.map_cons, Multiset.prod_cons]
      ring
    have hg' : Differentiable ℂ (fun z => (z - a) * g z) :=
      ((differentiable_id.sub_const a).mul hg)
    have h1 := ih f (fun z => (z - a) * g z) hg' hfac' s hs
    have hne : (s - a) * g s ≠ 0 := by
      intro h0
      apply hs
      rw [hfac' s, h0, mul_zero]
    have hsa : s - a ≠ 0 := left_ne_zero_of_mul hne
    have hgs : g s ≠ 0 := right_ne_zero_of_mul hne
    have h2 : logDeriv (fun z => (z - a) * g z) s = 1 / (s - a) + logDeriv g s := by
      have hm := logDeriv_mul (f := fun z : ℂ => z - a) (g := g) s hsa hgs
        ((differentiable_id.sub_const a) s) (hg s)
      have hd : deriv (fun z : ℂ => z - a) s = 1 := ((hasDerivAt_id' s).sub_const a).deriv
      have hl : logDeriv (fun z : ℂ => z - a) s = 1 / (s - a) := by rw [logDeriv_apply, hd]
      calc logDeriv (fun z => (z - a) * g z) s
          = logDeriv ((fun z : ℂ => z - a) * g) s := rfl
        _ = _ := by rw [hm, hl]
    rw [h1, h2]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    ring

lemma re_sum (S : Multiset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 0) (t : ℝ) :
    ((S.map fun ρ => 1 / ((t:ℂ) - ρ)).sum).re
        = ((S.map Complex.im).map fun γ => t / (t ^ 2 + γ ^ 2)).sum ∧
    ((S.map fun ρ => 1 / (-(t:ℂ) - ρ)).sum).re
        = -((S.map Complex.im).map fun γ => t / (t ^ 2 + γ ^ 2)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun ρ hρ => hS ρ (Multiset.mem_cons_of_mem hρ))
    have ha : a.re = 0 := hS a (Multiset.mem_cons_self a S)
    have e1 : (1 / ((t:ℂ) - a)).re = t / (t ^ 2 + a.im ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, ha]
      congr 1 <;> ring
    have e2 : (1 / (-(t:ℂ) - a)).re = -(t / (t ^ 2 + a.im ^ 2)) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply, ← neg_div]
      simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, ha]
      congr 1 <;> ring
    constructor
    · simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, e1, ih1]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, e2, ih2]
      ring

lemma logDeriv_neg_of_even {Ξ : ℂ → ℂ} (heven : ∀ z, Ξ (-z) = Ξ z) (s : ℂ) :
    logDeriv Ξ (-s) = -logDeriv Ξ s := by
  have h0 := deriv_comp_neg (f := Ξ) (x := s)
  have h1 : deriv Ξ s = -deriv Ξ (-s) := by
    rw [← h0]
    congr 1
    funext x
    exact (heven x).symm
  rw [logDeriv_apply, logDeriv_apply, heven s, h1]
  ring

lemma growth_normalize {Ξ : ℂ → ℂ} (h1 : Ξ 1 ≠ 0)
    (hgrowth : ∃ A B α : ℝ, α < 2 ∧ ∀ z : ℂ, ‖Ξ z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ α)) :
    ∃ C β : ℝ, 0 ≤ C ∧ 1 ≤ β ∧ β < 2 ∧ ∀ z : ℂ, ‖Ξ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ β) := by
  obtain ⟨A, B, α, hα, hb⟩ := hgrowth
  have hA : 0 < A := by
    by_contra hA
    push Not at hA
    have h2 := hb 1
    have h3 : A * Real.exp (B * (1 + ‖(1:ℂ)‖) ^ α) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hA (Real.exp_pos _).le
    exact absurd (norm_pos_iff.mpr h1) (not_lt.mpr (h2.trans h3))
  refine ⟨|Real.log A| + |B|, max α 1, by positivity, le_max_right _ _,
    max_lt hα (by norm_num), fun z => ?_⟩
  have hbz := hb z
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 + ‖z‖ := ⟨_, rfl⟩
  rw [← hx] at hbz ⊢
  have hx1 : 1 ≤ x := by rw [hx]; linarith [norm_nonneg z]
  have e1 : x ^ α ≤ x ^ max α 1 := Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have e2 : 1 ≤ x ^ max α 1 :=
    Real.one_le_rpow hx1 (le_trans zero_le_one (le_max_right _ _))
  have e0 : 0 ≤ x ^ α := Real.rpow_nonneg (by linarith) _
  calc ‖Ξ z‖ ≤ A * Real.exp (B * x ^ α) := hbz
    _ = Real.exp (Real.log A + B * x ^ α) := by rw [Real.exp_add, Real.exp_log hA]
    _ ≤ Real.exp ((|Real.log A| + |B|) * x ^ max α 1) := by
      apply Real.exp_le_exp.mpr
      have i1 : Real.log A ≤ |Real.log A| * x ^ max α 1 :=
        (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) e2)
      have i2 : B * x ^ α ≤ |B| * x ^ max α 1 :=
        (mul_le_mul_of_nonneg_right (le_abs_self B) e0).trans
          (mul_le_mul_of_nonneg_left e1 (abs_nonneg _))
      rw [add_mul]
      linarith

/-- The quantitative approximation at scale `R`. -/
lemma main_bound {Ξ : ℂ → ℂ} (hΞ : Differentiable ℂ Ξ)
    (heven : ∀ z, Ξ (-z) = Ξ z) (hzero : ∀ z, Ξ z = 0 → z.re = 0)
    {C β : ℝ} (hC : 0 ≤ C) (hgr : ∀ z : ℂ, ‖Ξ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ β))
    {T R : ℝ} (hT : 0 < T) (hR : 4 * (T + 1) ≤ R) :
    ∃ Γ : Multiset ℝ, ∀ t : ℝ, 0 < t → t ≤ T →
      |(logDeriv Ξ (t : ℂ)).re - (Γ.map fun γ => t / (t ^ 2 + γ ^ 2)).sum| ≤
        128 * (C * (1 + 8 * R) ^ β + |Real.log ‖Ξ 1‖| + 1) * T / R ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = C * (1 + 8 * R) ^ β + |Real.log ‖Ξ 1‖| + 1 := ⟨_, rfl⟩
  rw [← hM]
  have hR4 : 4 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hΞ1 : Ξ 1 ≠ 0 := fun h => by simpa using hzero 1 h
  have hn1 : 0 < ‖Ξ 1‖ := norm_pos_iff.mpr hΞ1
  have hMpos : 0 < M := by
    rw [hM]
    have h1 := abs_nonneg (Real.log ‖Ξ 1‖)
    have h2 : 0 ≤ C * (1 + 8 * R) ^ β := mul_nonneg hC (Real.rpow_nonneg (by linarith) _)
    linarith
  obtain ⟨S, g, hg, hS, hfac, hnv⟩ := exists_factor hΞ hΞ1 (r := 2 * R) (by linarith)
  have hSre : ∀ ρ ∈ S, ρ.re = 0 := by
    intro ρ hρ
    apply hzero
    rw [hfac ρ]
    have h0 : (0:ℂ) ∈ S.map fun ρ' => ρ - ρ' := Multiset.mem_map.mpr ⟨ρ, hρ, sub_self ρ⟩
    rw [Multiset.prod_eq_zero h0, zero_mul]
  have hg1 : g 1 ≠ 0 := hnv 1 (by rw [norm_one]; linarith)
  have hg1p : 0 < ‖g 1‖ := norm_pos_iff.mpr hg1
  have hgbound : ∀ z : ℂ, ‖z‖ ≤ 8 * R →
      ‖g z‖ * ‖Ξ 1‖ ≤ Real.exp (C * (1 + 8 * R) ^ β) * ‖g 1‖ := by
    intro z hz
    have h1 : ‖g z‖ * (8 * R - 2 * R) ^ Multiset.card S ≤ Real.exp (C * (1 + 8 * R) ^ β) :=
      quot_bound (ρ₀ := 8 * R) (Mx := Real.exp (C * (1 + 8 * R) ^ β)) hg S (by linarith)
        (by linarith) hS hfac
        (fun w hw => by have h := hgr w; rwa [hw] at h) hz
    have h2 : ‖Ξ 1‖ ≤ (1 + 2 * R) ^ Multiset.card S * ‖g 1‖ := by
      rw [hfac 1, norm_mul]
      refine mul_le_mul_of_nonneg_right (prod_upper S 1 (1 + 2 * R) ?_) (norm_nonneg _)
      intro ρ hρ
      calc ‖1 - ρ‖ ≤ ‖(1:ℂ)‖ + ‖ρ‖ := norm_sub_le _ _
        _ ≤ 1 + 2 * R := by rw [norm_one]; linarith [hS ρ hρ]
    have h3 : (1 + 2 * R) ^ Multiset.card S ≤ (8 * R - 2 * R) ^ Multiset.card S :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    calc ‖g z‖ * ‖Ξ 1‖ ≤ ‖g z‖ * ((1 + 2 * R) ^ Multiset.card S * ‖g 1‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ ‖g z‖ * ((8 * R - 2 * R) ^ Multiset.card S * ‖g 1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖g z‖ * (8 * R - 2 * R) ^ Multiset.card S * ‖g 1‖ := by ring
      _ ≤ Real.exp (C * (1 + 8 * R) ^ β) * ‖g 1‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have tri : ∀ w z : ℂ, ‖w - 1‖ ≤ ‖w - z‖ + ‖z - 1‖ := by
    intro w z
    calc ‖w - 1‖ = ‖(w - z) + (z - 1)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖w - z‖ + ‖z - 1‖ := norm_add_le _ _
  have hUsub : ∀ z ∈ ball (1:ℂ) R, ‖z‖ ≤ 2 * R := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - 1‖ + ‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ 2 * R := by rw [norm_one]; linarith
  have hgU : ∀ z ∈ ball (1:ℂ) R, g z ≠ 0 := fun z hz => hnv z (hUsub z hz)
  have hh : DifferentiableOn ℂ (logDeriv g) (ball (1:ℂ) R) :=
    (hg.differentiableOn.deriv isOpen_ball).div hg.differentiableOn hgU
  obtain ⟨F, hF1, hFd⟩ := (hh.isExactOn_ball).with_val_at 1 0
  have hFdiff : DifferentiableOn ℂ F (ball (1:ℂ) R) :=
    fun z hz => (hFd z hz).differentiableAt.differentiableWithinAt
  have h1U : (1:ℂ) ∈ ball (1:ℂ) R := mem_ball_self hRpos
  have hexp : ∀ z ∈ ball (1:ℂ) R, g z = g 1 * Complex.exp (F z) := by
    intro z hz
    have hd : ∀ w ∈ ball (1:ℂ) R, HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 w := by
      intro w hw
      have hgw : HasDerivAt g (deriv g w) w := (hg w).hasDerivAt
      have hneg : HasDerivAt (fun w => -F w) (-logDeriv g w) w := (hFd w hw).neg
      have hprod := hgw.mul hneg.cexp
      have hgw0 := hgU w hw
      have e : g w * (deriv g w / g w) = deriv g w := by
        field_simp
      have hval : deriv g w * Complex.exp (-F w)
          + g w * (Complex.exp (-F w) * -logDeriv g w) = 0 := by
        rw [logDeriv_apply]
        linear_combination (-Complex.exp (-F w)) * e
      exact hprod.congr_deriv hval
    have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (1:ℂ) R).isPreconnected
      (f := fun w => g w * Complex.exp (-F w))
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h1U
    simp only [hF1, neg_zero, Complex.exp_zero, mul_one] at hconst
    rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hRe : ∀ z ∈ ball (1:ℂ) R, (F z).re ≤ M := by
    intro z hz
    have h1 := hgbound z (by linarith [hUsub z hz])
    rw [hexp z hz, norm_mul, Complex.norm_exp] at h1
    have h2 : Real.exp (F z).re * ‖Ξ 1‖ ≤ Real.exp (C * (1 + 8 * R) ^ β) := by
      have h : ‖g 1‖ * (Real.exp (F z).re * ‖Ξ 1‖)
          ≤ ‖g 1‖ * Real.exp (C * (1 + 8 * R) ^ β) := by
        calc ‖g 1‖ * (Real.exp (F z).re * ‖Ξ 1‖)
            = ‖g 1‖ * Real.exp (F z).re * ‖Ξ 1‖ := by ring
          _ ≤ Real.exp (C * (1 + 8 * R) ^ β) * ‖g 1‖ := h1
          _ = ‖g 1‖ * Real.exp (C * (1 + 8 * R) ^ β) := by ring
      exact le_of_mul_le_mul_left h hg1p
    have h3 : Real.exp ((F z).re + Real.log ‖Ξ 1‖) ≤ Real.exp (C * (1 + 8 * R) ^ β) := by
      rw [Real.exp_add, Real.exp_log hn1]
      exact h2
    have h4 := Real.exp_le_exp.mp h3
    have h5 := neg_abs_le (Real.log ‖Ξ 1‖)
    rw [hM]
    linarith
  have hFb : ∀ z ∈ closedBall (1:ℂ) (R / 2), ‖F z‖ ≤ 2 * M := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hd : DifferentiableOn ℂ (fun w => F (1 + w)) (ball (0:ℂ) R) := by
      apply hFdiff.comp ((differentiable_const (1:ℂ)).add differentiable_id).differentiableOn
      intro w hw
      simpa [mem_ball, dist_eq_norm] using hw
    have hmaps : Set.MapsTo (fun w => F (1 + w)) (ball (0:ℂ) R) {z | z.re ≤ M} := by
      intro w hw
      exact hRe (1 + w) (by simpa [mem_ball, dist_eq_norm] using hw)
    have hzb : z - 1 ∈ ball (0:ℂ) R := by
      rw [mem_ball_zero_iff]
      linarith
    have hb := Complex.borelCaratheodory_zero hMpos hd hmaps hRpos hzb (by simpa using hF1)
    have hzz : (1:ℂ) + (z - 1) = z := by ring
    have hb' : ‖F z‖ ≤ 2 * M * ‖z - 1‖ / (R - ‖z - 1‖) := by simpa only [hzz] using hb
    refine hb'.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hMpos.le (sub_nonneg.mpr hz), norm_nonneg (z - 1)]
  have hderivF : ∀ z ∈ ball (1:ℂ) R, deriv F z = logDeriv g z := fun z hz => (hFd z hz).deriv
  have hsub : ∀ z : ℂ, ‖z - 1‖ ≤ 3 * R / 8 → closedBall z (R / 8) ⊆ ball (1:ℂ) R := by
    intro z hz w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    have h := tri w z
    linarith
  have hhb : ∀ z ∈ closedBall (1:ℂ) (3 * R / 8), ‖logDeriv g z‖ ≤ 16 * M / R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hz' : z ∈ ball (1:ℂ) R := hsub z hz (mem_closedBall_self (by linarith))
    have hsph : ∀ w ∈ sphere z (R / 8), ‖F w‖ ≤ 2 * M := by
      intro w hw
      apply hFb
      rw [mem_sphere, dist_eq_norm] at hw
      rw [mem_closedBall, dist_eq_norm]
      have h := tri w z
      linarith
    rw [← hderivF z hz']
    calc ‖deriv F z‖ ≤ 2 * M / (R / 8) :=
          Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
            (hFdiff.diffContOnCl_ball (hsub z hz)) hsph
      _ = 16 * M / R := by rw [div_div_eq_mul_div]; ring
  have hh'b : ∀ z ∈ closedBall (1:ℂ) (R / 4), ‖deriv (logDeriv g) z‖ ≤ 128 * M / R ^ 2 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsph : ∀ w ∈ sphere z (R / 8), ‖logDeriv g w‖ ≤ 16 * M / R := by
      intro w hw
      apply hhb
      rw [mem_sphere, dist_eq_norm] at hw
      rw [mem_closedBall, dist_eq_norm]
      have h := tri w z
      linarith
    calc ‖deriv (logDeriv g) z‖ ≤ 16 * M / R / (R / 8) :=
          Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
            (hh.diffContOnCl_ball (hsub z (by linarith))) hsph
      _ = 128 * M / R ^ 2 := by
          have hR0 : R ≠ 0 := hRpos.ne'
          field_simp; ring
  have hcb : closedBall (1:ℂ) (R / 4) ⊆ ball (1:ℂ) R := closedBall_subset_ball (by linarith)
  have hlip : ∀ t : ℝ, 0 < t → t ≤ T →
      ‖logDeriv g (t:ℂ) - logDeriv g (-(t:ℂ))‖ ≤ 128 * M / R ^ 2 * (2 * t) := by
    intro t ht htT
    have hmem : ∀ s : ℂ, ‖s‖ ≤ T → s ∈ closedBall (1:ℂ) (R / 4) := by
      intro s hs
      rw [mem_closedBall, dist_eq_norm]
      calc ‖s - 1‖ ≤ ‖s‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ ≤ R / 4 := by rw [norm_one]; linarith
    have hnt : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := logDeriv g)
      (s := closedBall (1:ℂ) (R / 4)) (x := -(t:ℂ)) (y := (t:ℂ))
      (fun x hx => hh.differentiableAt (isOpen_ball.mem_nhds (hcb hx)))
      hh'b (convex_closedBall _ _) (hmem _ (by rw [norm_neg, hnt]; exact htT))
      (hmem _ (by rw [hnt]; exact htT))
    have hn2 : ‖(t:ℂ) - -(t:ℂ)‖ = 2 * t := by
      rw [sub_neg_eq_add, ← two_mul, norm_mul, hnt]
      norm_num
    rw [hn2] at hmv
    exact hmv
  refine ⟨S.map Complex.im, fun t ht htT => ?_⟩
  have hne : ∀ s : ℂ, s.re ≠ 0 → Ξ s ≠ 0 := fun s hs h0 => hs (hzero s h0)
  have hΞt : Ξ (t:ℂ) ≠ 0 := hne _ (by simpa using ht.ne')
  have hΞnt : Ξ (-(t:ℂ)) ≠ 0 := hne _ (by simpa using ht.ne')
  have e1 := logDeriv_factor S Ξ g hg hfac (t:ℂ) hΞt
  have e2 := logDeriv_factor S Ξ g hg hfac (-(t:ℂ)) hΞnt
  obtain ⟨r1, r2⟩ := re_sum S hSre t
  have e3 := logDeriv_neg_of_even heven (t:ℂ)
  have a1 : (logDeriv Ξ (t:ℂ)).re
      = ((S.map Complex.im).map fun γ => t / (t ^ 2 + γ ^ 2)).sum + (logDeriv g (t:ℂ)).re := by
    rw [e1, Complex.add_re, r1]
  have a2 : -(logDeriv Ξ (t:ℂ)).re
      = -((S.map Complex.im).map fun γ => t / (t ^ 2 + γ ^ 2)).sum
        + (logDeriv g (-(t:ℂ))).re := by
    rw [← Complex.neg_re, ← e3, e2, Complex.add_re, r2]
  have hlt := hlip t ht htT
  have b1 : |(logDeriv g (t:ℂ) - logDeriv g (-(t:ℂ))).re|
      ≤ ‖logDeriv g (t:ℂ) - logDeriv g (-(t:ℂ))‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re] at b1
  have key : (logDeriv Ξ (t:ℂ)).re - ((S.map Complex.im).map fun γ => t / (t ^ 2 + γ ^ 2)).sum
      = ((logDeriv g (t:ℂ)).re - (logDeriv g (-(t:ℂ))).re) / 2 := by linarith
  rw [key, abs_div, abs_two]
  have hK : 0 ≤ 128 * M / R ^ 2 := div_nonneg (by linarith) (sq_nonneg R)
  have h5 : |(logDeriv g (t:ℂ)).re - (logDeriv g (-(t:ℂ))).re| ≤ 128 * M / R ^ 2 * (2 * t) :=
    b1.trans hlt
  have h6 : 128 * M / R ^ 2 * (2 * t) ≤ 128 * M / R ^ 2 * (2 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have h7 : 128 * M / R ^ 2 * (2 * T) = 2 * (128 * M * T / R ^ 2) := by ring
  linarith

end ZeroApproxAux

/-- Let `Ξ` be entire, even, of order `< 2`, with all zeros on the imaginary axis. Then on any
interval `(0, T]` the function `Re (Ξ'/Ξ)(t)` is a uniform limit of finite sums
`∑_γ t/(t²+γ²)` (over the ordinates `γ` of zeros `iγ`, with multiplicity). -/
theorem exists_zero_approx {Ξ : ℂ → ℂ} (hΞ : Differentiable ℂ Ξ)
    (heven : ∀ z, Ξ (-z) = Ξ z) (hzero : ∀ z, Ξ z = 0 → z.re = 0)
    (hgrowth : ∃ A B α : ℝ, α < 2 ∧ ∀ z : ℂ, ‖Ξ z‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ α))
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ Γ : Multiset ℝ, ∀ t : ℝ, 0 < t → t ≤ T →
      |(logDeriv Ξ (t : ℂ)).re - (Γ.map fun γ => t / (t ^ 2 + γ ^ 2)).sum| ≤ ε := by
  have hΞ1 : Ξ 1 ≠ 0 := fun h => by simpa using hzero 1 h
  obtain ⟨C, β, hC, hβ1, hβ2, hgr⟩ := ZeroApproxAux.growth_normalize hΞ1 hgrowth
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |Real.log ‖Ξ 1‖| + 1 := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; linarith [abs_nonneg (Real.log ‖Ξ 1‖)]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 128 * T * (C * 9 ^ β + c) := ⟨_, rfl⟩
  have h9 : 0 ≤ C * (9:ℝ) ^ β := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hK : 0 < K := by
    rw [hKdef]
    have h := mul_pos hT (show 0 < C * (9:ℝ) ^ β + c by linarith)
    linarith
  obtain ⟨R, hR1, hR2⟩ := (((tendsto_rpow_neg_atTop (y := 2 - β) (by linarith)).eventually
    (gt_mem_nhds (div_pos hε hK))).and (eventually_ge_atTop (4 * (T + 1)))).exists
  obtain ⟨Γ, hΓ⟩ := ZeroApproxAux.main_bound hΞ heven hzero hC hgr hT hR2
  refine ⟨Γ, fun t ht htT => (hΓ t ht htT).trans ?_⟩
  have hR4 : 4 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have e1 : (1 + 8 * R) ^ β ≤ 9 ^ β * R ^ β := by
    rw [← Real.mul_rpow (by norm_num) hRpos.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have e2 : 1 ≤ R ^ β := Real.one_le_rpow (by linarith) (by linarith)
  have e3 : R ^ β / R ^ 2 = R ^ (-(2 - β)) := by
    rw [neg_sub, Real.rpow_sub hRpos, Real.rpow_two]
  have e4 : C * (1 + 8 * R) ^ β + |Real.log ‖Ξ 1‖| + 1 ≤ (C * 9 ^ β + c) * R ^ β := by
    have h1 : C * (1 + 8 * R) ^ β ≤ C * (9 ^ β * R ^ β) := mul_le_mul_of_nonneg_left e1 hC
    have h2 : c ≤ c * R ^ β := le_mul_of_one_le_right hcpos.le e2
    calc C * (1 + 8 * R) ^ β + |Real.log ‖Ξ 1‖| + 1
        ≤ C * (9 ^ β * R ^ β) + c * R ^ β := by rw [hc] at h2 ⊢; linarith
      _ = (C * 9 ^ β + c) * R ^ β := by ring
  calc 128 * (C * (1 + 8 * R) ^ β + |Real.log ‖Ξ 1‖| + 1) * T / R ^ 2
      ≤ 128 * ((C * 9 ^ β + c) * R ^ β) * T / R ^ 2 := by
        have h1 : 128 * (C * (1 + 8 * R) ^ β + |Real.log ‖Ξ 1‖| + 1) * T
            ≤ 128 * ((C * 9 ^ β + c) * R ^ β) * T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e4 (by norm_num)) hT.le
        exact div_le_div_of_nonneg_right h1 (sq_nonneg R)
    _ = K * (R ^ β / R ^ 2) := by rw [hKdef]; ring
    _ = K * R ^ (-(2 - β)) := by rw [e3]
    _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hR1.le hK.le
    _ = ε := by field_simp

end Odlyzko
