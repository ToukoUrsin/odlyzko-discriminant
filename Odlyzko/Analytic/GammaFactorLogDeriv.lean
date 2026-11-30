/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# Logarithmic derivatives of the archimedean Gamma factors
-/

namespace Odlyzko

open Real

private lemma logDeriv_const_cpow_aux {c : ℂ} (hc : c ≠ 0) {g : ℂ → ℂ} {a s : ℂ}
    (hg : HasDerivAt g a s) :
    logDeriv (fun z => c ^ g z) s = Complex.log c * a := by
  have h := hg.const_cpow (c := c) (Or.inl hc)
  have hne : c ^ g s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hc h.1
  rw [logDeriv_apply, h.deriv, div_eq_iff hne]
  ring

private lemma ne_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have h2 := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.natCast_re] at h2
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private lemma logDeriv_Gammaℝ_aux {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s =
      -(Complex.log (π : ℂ)) / 2 + Complex.digamma (s / 2) / 2 := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]
    exact div_pos hs two_pos
  have hd1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2 : ℂ) s := by
    have := (hasDerivAt_id' s).const_mul (-1 / 2 : ℂ)
    convert this using 1
    · funext z; ring
    · ring
  have hd2 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2 : ℂ) s := by
    have := (hasDerivAt_id' s).const_mul (1 / 2 : ℂ)
    convert this using 1
    · funext z; ring
    · ring
  have hG : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := ne_neg_nat_of_re_pos hs2
  have hpow : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hπ h.1
  have hdG : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma _ hG).comp s hd2.differentiableAt
  have e : Complex.Gammaℝ = fun z : ℂ => (π : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := by
    funext z; exact Complex.Gammaℝ_def z
  rw [e, logDeriv_fun_mul (f := fun z : ℂ => (π : ℂ) ^ (-z / 2))
      (g := fun z : ℂ => Complex.Gamma (z / 2)) s hpow (Complex.Gamma_ne_zero hG)
      (hd1.const_cpow (Or.inl hπ)).differentiableAt hdG,
    logDeriv_const_cpow_aux hπ hd1, hd2.logDeriv_Gamma hG]
  ring

private lemma logDeriv_Gammaℂ_aux {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℂ s = -(Complex.log (2 * (π : ℂ))) + Complex.digamma s := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2π : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hπ
  have hd1 : HasDerivAt (fun z : ℂ => -z) (-1 : ℂ) s := by
    have := (hasDerivAt_id' s).const_mul (-1 : ℂ)
    convert this using 1
    · funext z; ring
    · ring
  have hG : ∀ m : ℕ, s ≠ -(m : ℂ) := ne_neg_nat_of_re_pos hs
  have hpow : (2 * (π : ℂ)) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => h2π h.1
  have hdp : DifferentiableAt ℂ (fun z : ℂ => (2 * (π : ℂ)) ^ (-z)) s :=
    (hd1.const_cpow (Or.inl h2π)).differentiableAt
  have e : Complex.Gammaℂ =
      fun z : ℂ => (2 * (2 * (π : ℂ)) ^ (-z)) * Complex.Gamma z := by
    funext z; exact Complex.Gammaℂ_def z
  rw [e, logDeriv_fun_mul (f := fun z : ℂ => 2 * (2 * (π : ℂ)) ^ (-z))
      (g := Complex.Gamma) s (mul_ne_zero two_ne_zero hpow) (Complex.Gamma_ne_zero hG)
      (hdp.const_mul 2) (Complex.differentiableAt_Gamma _ hG),
    logDeriv_const_mul (f := fun z : ℂ => (2 * (π : ℂ)) ^ (-z)) s (2 : ℂ) two_ne_zero,
    logDeriv_const_cpow_aux h2π hd1, Complex.digamma_def]
  ring

theorem logDeriv_Gammaℝ_re {σ : ℝ} (hσ : 0 < σ) :
    (logDeriv Complex.Gammaℝ (σ : ℂ)).re =
      -(Real.log π) / 2 + (Complex.digamma ((σ / 2 : ℝ) : ℂ)).re / 2 := by
  have h := logDeriv_Gammaℝ_aux (s := (σ : ℂ)) (by rw [Complex.ofReal_re]; exact hσ)
  have e : ((σ : ℂ) / 2) = ((σ / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h, e, ← Complex.ofReal_log Real.pi_pos.le, Complex.add_re, Complex.div_ofNat_re,
    Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re]

theorem logDeriv_Gammaℂ_re {σ : ℝ} (hσ : 0 < σ) :
    (logDeriv Complex.Gammaℂ (σ : ℂ)).re =
      -Real.log (2 * π) + (Complex.digamma ((σ : ℝ) : ℂ)).re := by
  have h := logDeriv_Gammaℂ_aux (s := (σ : ℂ)) (by rw [Complex.ofReal_re]; exact hσ)
  have e : Complex.log (2 * (π : ℂ)) = ((Real.log (2 * π) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 2 * π)]
    push_cast
    rfl
  rw [h, e, Complex.add_re, Complex.neg_re, Complex.ofReal_re]

end Odlyzko
