/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Defs
import Odlyzko.Analytic.ZeroApprox
import Odlyzko.Analytic.QuadPos
import Odlyzko.Analytic.CorrBasic

/-!
# The basic inequality: zero side `≥ 0`, prime side `≥ 0`
-/

namespace Odlyzko

namespace ZetaData

/-! ### The shifted function `Ξ(z) = ξ(1/2 + z)` -/

private lemma xi_shift_diff (D : ZetaData) :
    Differentiable ℂ (fun z : ℂ => D.ξ (((1 / 2 : ℝ) : ℂ) + z)) := by
  have h : Differentiable ℂ (fun z : ℂ => ((1 / 2 : ℝ) : ℂ) + z) :=
    differentiable_id.const_add _
  exact D.diff.comp h

private lemma xi_shift_even (D : ZetaData) (z : ℂ) :
    D.ξ (((1 / 2 : ℝ) : ℂ) + -z) = D.ξ (((1 / 2 : ℝ) : ℂ) + z) := by
  have h := D.fe (((1 / 2 : ℝ) : ℂ) + z)
  have e : (1 : ℂ) - (((1 / 2 : ℝ) : ℂ) + z) = ((1 / 2 : ℝ) : ℂ) + -z := by
    push_cast; ring
  rw [e] at h
  exact h

private lemma xi_shift_zero (D : ZetaData) (z : ℂ) (hz : D.ξ (((1 / 2 : ℝ) : ℂ) + z) = 0) :
    z.re = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h2 : D.ξ (((1 / 2 : ℝ) : ℂ) + -z) = 0 := by rw [xi_shift_even]; exact hz
    refine D.ne_zero (((1 / 2 : ℝ) : ℂ) + -z) ?_ h2
    rw [Complex.add_re, Complex.ofReal_re, Complex.neg_re]
    linarith
  · refine D.ne_zero (((1 / 2 : ℝ) : ℂ) + z) ?_ hz
    rw [Complex.add_re, Complex.ofReal_re]
    linarith

private lemma xi_shift_growth (D : ZetaData) :
    ∃ A B α : ℝ, α < 2 ∧ ∀ z : ℂ,
      ‖D.ξ (((1 / 2 : ℝ) : ℂ) + z)‖ ≤ A * Real.exp (B * (1 + ‖z‖) ^ α) := by
  obtain ⟨A, B, α, hα, h⟩ := D.growth
  have hA : 0 ≤ A := by
    have h0 := (norm_nonneg (D.ξ 0)).trans (h 0)
    by_contra hneg
    exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp hneg) (Real.exp_pos _)))
  refine ⟨A, |B| * (3 / 2 : ℝ) ^ (max α 1), max α 1, max_lt hα (by norm_num), fun z => ?_⟩
  refine (h _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hA
  refine Real.exp_le_exp.mpr ?_
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 + ‖((1 / 2 : ℝ) : ℂ) + z‖ := ⟨_, rfl⟩
  rw [← hw]
  have hw1 : 1 ≤ w := by
    have := norm_nonneg (((1 / 2 : ℝ) : ℂ) + z)
    linarith
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hw2 : w ≤ 3 / 2 * (1 + ‖z‖) := by
    have h1 : ‖((1 / 2 : ℝ) : ℂ) + z‖ ≤ ‖((1 / 2 : ℝ) : ℂ)‖ + ‖z‖ := norm_add_le _ _
    have h2 : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hm : (1 : ℝ) ≤ max α 1 := le_max_right _ _
  have s1 : w ^ α ≤ w ^ (max α 1) := Real.rpow_le_rpow_of_exponent_le hw1 (le_max_left _ _)
  have s2 : w ^ (max α 1) ≤ (3 / 2 * (1 + ‖z‖)) ^ (max α 1) :=
    Real.rpow_le_rpow (by linarith) hw2 (by linarith)
  have s3 : (3 / 2 * (1 + ‖z‖)) ^ (max α 1)
      = (3 / 2 : ℝ) ^ (max α 1) * (1 + ‖z‖) ^ (max α 1) :=
    Real.mul_rpow (by norm_num) (by linarith)
  have hwpos : 0 ≤ w ^ α := Real.rpow_nonneg (by linarith) _
  calc B * w ^ α ≤ |B| * w ^ α := mul_le_mul_of_nonneg_right (le_abs_self B) hwpos
    _ ≤ |B| * ((3 / 2 : ℝ) ^ (max α 1) * (1 + ‖z‖) ^ (max α 1)) :=
        mul_le_mul_of_nonneg_left (by rw [← s3]; exact s1.trans s2) (abs_nonneg B)
    _ = |B| * (3 / 2 : ℝ) ^ (max α 1) * (1 + ‖z‖) ^ (max α 1) := by ring

private lemma xi_shift_logDeriv (D : ZetaData) (t : ℝ) :
    logDeriv (fun z : ℂ => D.ξ (((1 / 2 : ℝ) : ℂ) + z)) (t : ℂ)
      = logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ) := by
  have hd : deriv (fun z : ℂ => D.ξ (((1 / 2 : ℝ) : ℂ) + z)) (t : ℂ)
      = deriv D.ξ (((1 / 2 : ℝ) : ℂ) + (t : ℂ)) :=
    deriv_comp_const_add D.ξ _ _
  have hc : ((1 / 2 + t : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) := Complex.ofReal_add _ _
  rw [logDeriv_apply, logDeriv_apply, hd, hc]

/-- Linearity of `quad` for the five-term combination used in the Stark identity. -/
private lemma quad_lin5 (g : ExpSum) (c1 c2 c3 : ℝ) (φ1 φ2 φ3 φ4 φ5 : ℝ → ℝ) :
    g.quad (fun t => c1 * φ1 t + c2 * φ2 t + c3 * φ3 t + φ4 t + φ5 t)
      = c1 * g.quad φ1 + c2 * g.quad φ2 + c3 * g.quad φ3 + g.quad φ4 + g.quad φ5 := by
  have a1 : g.quad (fun t => c1 * φ1 t + c2 * φ2 t + c3 * φ3 t + φ4 t + φ5 t)
      = g.quad (fun t => c1 * φ1 t + c2 * φ2 t + c3 * φ3 t + φ4 t) + g.quad φ5 :=
    g.quad_add (fun t => c1 * φ1 t + c2 * φ2 t + c3 * φ3 t + φ4 t) φ5
  have a2 : g.quad (fun t => c1 * φ1 t + c2 * φ2 t + c3 * φ3 t + φ4 t)
      = g.quad (fun t => c1 * φ1 t + c2 * φ2 t + c3 * φ3 t) + g.quad φ4 :=
    g.quad_add (fun t => c1 * φ1 t + c2 * φ2 t + c3 * φ3 t) φ4
  have a3 : g.quad (fun t => c1 * φ1 t + c2 * φ2 t + c3 * φ3 t)
      = g.quad (fun t => c1 * φ1 t + c2 * φ2 t) + g.quad (fun t => c3 * φ3 t) :=
    g.quad_add (fun t => c1 * φ1 t + c2 * φ2 t) (fun t => c3 * φ3 t)
  have a4 : g.quad (fun t => c1 * φ1 t + c2 * φ2 t)
      = g.quad (fun t => c1 * φ1 t) + g.quad (fun t => c2 * φ2 t) :=
    g.quad_add (fun t => c1 * φ1 t) (fun t => c2 * φ2 t)
  rw [a1, a2, a3, a4, g.quad_const_mul c1 φ1, g.quad_const_mul c2 φ2, g.quad_const_mul c3 φ3]

/-! ### The theorems -/

theorem quad_logDeriv_nonneg (D : ZetaData) (g : ExpSum) (hτ : ∀ i, 0 < g.τ i) :
    0 ≤ g.quad (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re) := by
  refine g.quad_nonneg_of_zero_approx hτ
    (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re) ?_
  intro T ε hT hε
  obtain ⟨Γ, hΓ⟩ := exists_zero_approx (Ξ := fun z : ℂ => D.ξ (((1 / 2 : ℝ) : ℂ) + z))
    (xi_shift_diff D) (xi_shift_even D) (xi_shift_zero D) (xi_shift_growth D) hT hε
  refine ⟨Γ, fun t ht0 htT => ?_⟩
  have h := hΓ t ht0 htT
  rw [xi_shift_logDeriv D t] at h
  exact h

theorem quad_Z_nonneg (D : ZetaData) (g : ExpSum) (adm : Admissible g) :
    0 ≤ g.quad (fun t => D.Z (1 / 2 + t)) := by
  have hτ : ∀ i, 0 < g.τ i := fun i => by
    have := adm.half_lt i
    linarith
  have hs : HasSum (fun k => g.quad (fun t => D.c k * Real.exp (-((1 / 2 + t) * D.x k))))
      (g.quad (fun t => D.Z (1 / 2 + t))) :=
    g.quad_hasSum (fun k t => D.c k * Real.exp (-((1 / 2 + t) * D.x k)))
      (fun t => D.Z (1 / 2 + t))
      (fun i => D.hasSum_Z (1 / 2 + g.τ i) (by have := adm.half_lt i; linarith))
  refine HasSum.nonneg (fun k => ?_) hs
  have e : g.quad (fun t => D.c k * Real.exp (-((1 / 2 + t) * D.x k)))
      = g.quad (fun t => (D.c k * Real.exp (-(D.x k / 2))) * Real.exp (-(t * D.x k))) := by
    refine g.quad_congr (fun i => ?_)
    have e0 : -((1 / 2 + g.τ i) * D.x k) = -(D.x k / 2) + -(g.τ i * D.x k) := by ring
    show D.c k * Real.exp (-((1 / 2 + g.τ i) * D.x k))
      = (D.c k * Real.exp (-(D.x k / 2))) * Real.exp (-(g.τ i * D.x k))
    rw [e0, Real.exp_add]
    ring
  have e2 : g.quad (fun t => (D.c k * Real.exp (-(D.x k / 2))) * Real.exp (-(t * D.x k)))
      = (D.c k * Real.exp (-(D.x k / 2))) * g.quad (fun t => Real.exp (-(t * D.x k))) :=
    g.quad_const_mul (D.c k * Real.exp (-(D.x k / 2))) (fun t => Real.exp (-(t * D.x k)))
  have key : g.quad (fun t => D.c k * Real.exp (-((1 / 2 + t) * D.x k)))
      = (D.c k * Real.exp (-(D.x k / 2))) * (2 * g.corr (D.x k)) := by
    rw [e, e2, g.quad_exp (D.x_nonneg k), ← g.corr_eq_corrSum hτ (D.x k)]
  show 0 ≤ g.quad (fun t => D.c k * Real.exp (-((1 / 2 + t) * D.x k)))
  rw [key]
  exact mul_nonneg (mul_nonneg (D.c_nonneg k) (Real.exp_pos _).le)
    (mul_nonneg (by norm_num) (g.corr_nonneg adm.nonneg _))

theorem quad_ineq (D : ZetaData) (g : ExpSum) (adm : Admissible g) :
    0 ≤ Real.log D.d / 2 * g.quad (fun _ => 1)
      + D.r₁ * g.quad (fun t => (logDeriv Complex.Gammaℝ ((1 / 2 + t : ℝ) : ℂ)).re)
      + D.r₂ * g.quad (fun t => (logDeriv Complex.Gammaℂ ((1 / 2 + t : ℝ) : ℂ)).re)
      + g.quad (fun t => 1 / (1 / 2 + t)) + g.quad (fun t => 1 / (-(1 / 2) + t)) := by
  have hτ : ∀ i, 0 < g.τ i := fun i => by
    have := adm.half_lt i
    linarith
  have h1 := D.quad_logDeriv_nonneg g hτ
  have h2 := D.quad_Z_nonneg g adm
  have e1 : g.quad (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re + D.Z (1 / 2 + t))
      = g.quad (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re)
        + g.quad (fun t => D.Z (1 / 2 + t)) :=
    g.quad_add (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re) (fun t => D.Z (1 / 2 + t))
  have e3 := quad_lin5 g (Real.log D.d / 2) D.r₁ D.r₂ (fun _ => 1)
    (fun t => (logDeriv Complex.Gammaℝ ((1 / 2 + t : ℝ) : ℂ)).re)
    (fun t => (logDeriv Complex.Gammaℂ ((1 / 2 + t : ℝ) : ℂ)).re)
    (fun t => 1 / (1 / 2 + t)) (fun t => 1 / (-(1 / 2) + t))
  have e2 : g.quad (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re + D.Z (1 / 2 + t))
      = g.quad (fun t => Real.log D.d / 2 * 1
          + D.r₁ * (logDeriv Complex.Gammaℝ ((1 / 2 + t : ℝ) : ℂ)).re
          + D.r₂ * (logDeriv Complex.Gammaℂ ((1 / 2 + t : ℝ) : ℂ)).re
          + 1 / (1 / 2 + t) + 1 / (-(1 / 2) + t)) := by
    refine g.quad_congr (fun i => ?_)
    have hi := adm.half_lt i
    have h := D.logDeriv_eq (1 / 2 + g.τ i) (by linarith)
    have e : (1 / 2 + g.τ i) - 1 = -(1 / 2) + g.τ i := by ring
    rw [e] at h
    show (logDeriv D.ξ ((1 / 2 + g.τ i : ℝ) : ℂ)).re + D.Z (1 / 2 + g.τ i)
      = Real.log D.d / 2 * 1
          + D.r₁ * (logDeriv Complex.Gammaℝ ((1 / 2 + g.τ i : ℝ) : ℂ)).re
          + D.r₂ * (logDeriv Complex.Gammaℂ ((1 / 2 + g.τ i : ℝ) : ℂ)).re
          + 1 / (1 / 2 + g.τ i) + 1 / (-(1 / 2) + g.τ i)
    rw [h]
    ring
  have h3 : 0 ≤ g.quad (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re + D.Z (1 / 2 + t)) := by
    rw [e1]
    exact add_nonneg h1 h2
  rw [e2] at h3
  exact e3 ▸ h3

end ZetaData

end Odlyzko
