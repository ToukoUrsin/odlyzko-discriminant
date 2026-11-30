/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.NumberField.XiDef
import Odlyzko.NumberField.XiBasic
import Odlyzko.NumberField.ZetaLogDeriv

/-!
# The logarithmic derivative of `ξ_K` at real `σ > 1`
-/

namespace Odlyzko

open NumberField

private lemma ld_mul {f g : ℂ → ℂ} {x : ℂ} (hf : f x ≠ 0) (hg : g x ≠ 0)
    (hdf : DifferentiableAt ℂ f x) (hdg : DifferentiableAt ℂ g x) :
    logDeriv (fun z => f z * g z) x = logDeriv f x + logDeriv g x :=
  logDeriv_mul x hf hg hdf hdg

private lemma natCast_mul_re' (n : ℕ) (z : ℂ) : ((n : ℂ) * z).re = n * z.re := by
  simp [Complex.mul_re]

private lemma differentiableAt_Gammaℝ_of_ne {s : ℂ} (h : Complex.Gammaℝ s ≠ 0) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun z => ((Complex.Gammaℝ z)⁻¹)⁻¹) s :=
    (Complex.differentiable_Gammaℝ_inv.differentiableAt (x := s)).fun_inv (inv_ne_zero h)
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (inv_inv _).symm)

private lemma differentiableAt_Gammaℂ_of_ne {s : ℂ} (h : Complex.Gammaℂ s ≠ 0) :
    DifferentiableAt ℂ Complex.Gammaℂ s := by
  have h1 : DifferentiableAt ℂ (fun z => ((Complex.Gammaℂ z)⁻¹)⁻¹) s :=
    (Complex.differentiable_Gammaℂ_inv.differentiableAt (x := s)).fun_inv (inv_ne_zero h)
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => (inv_inv _).symm)

/-- Logarithmic derivative of the Euler-side product formula for `ξ`. -/
private lemma logDeriv_xiProd (D : ℝ) (hD : 0 < D) (r1 r2 : ℕ) (Z : ℂ → ℂ) {s : ℂ}
    (hs : 1 < s.re) (hZ : Z s ≠ 0) (hZd : DifferentiableAt ℂ Z s) :
    logDeriv (fun z : ℂ => z * (z - 1) * (((D : ℂ) ^ (z / 2)) *
      Complex.Gammaℝ z ^ r1 * Complex.Gammaℂ z ^ r2 * Z z)) s
    = 1 / s + 1 / (s - 1) + (Real.log D : ℂ) / 2 + r1 * logDeriv Complex.Gammaℝ s
      + r2 * logDeriv Complex.Gammaℂ s + logDeriv Z s := by
  have hpos : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at h'
    linarith
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hGR : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hpos
  have hGC : Complex.Gammaℂ s ≠ 0 := by
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    refine mul_ne_zero hGR (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hdR : DifferentiableAt ℂ Complex.Gammaℝ s := differentiableAt_Gammaℝ_of_ne hGR
  have hdC : DifferentiableAt ℂ Complex.Gammaℂ s := differentiableAt_Gammaℂ_of_ne hGC
  have hdD : HasDerivAt (fun z : ℂ => (D : ℂ) ^ (z / 2))
      ((D : ℂ) ^ (s / 2) * Complex.log D * (1 / 2)) s :=
    ((hasDerivAt_id' s).div_const 2).const_cpow (Or.inl hDc)
  have hDne : (D : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hDc]
    exact Complex.exp_ne_zero _
  have hldD : logDeriv (fun z : ℂ => (D : ℂ) ^ (z / 2)) s = (Real.log D : ℂ) / 2 := by
    rw [logDeriv_apply, hdD.deriv, Complex.ofReal_log hD.le]
    field_simp
  have dA : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_fun_id
  have hB : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id' s).sub_const 1
  have dB : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := hB.differentiableAt
  have dD : DifferentiableAt ℂ (fun z : ℂ => (D : ℂ) ^ (z / 2)) s := hdD.differentiableAt
  have dRp : DifferentiableAt ℂ (fun z => Complex.Gammaℝ z ^ r1) s := hdR.fun_pow r1
  have dCp : DifferentiableAt ℂ (fun z => Complex.Gammaℂ z ^ r2) s := hdC.fun_pow r2
  have h1 : logDeriv (fun z : ℂ => z) s = 1 / s := logDeriv_id' s
  have h2 : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply, hB.deriv]
  have hR : logDeriv (fun z => Complex.Gammaℝ z ^ r1) s = r1 * logDeriv Complex.Gammaℝ s :=
    logDeriv_fun_pow hdR r1
  have hC : logDeriv (fun z => Complex.Gammaℂ z ^ r2) s = r2 * logDeriv Complex.Gammaℂ s :=
    logDeriv_fun_pow hdC r2
  have e1 : logDeriv (fun z : ℂ => z * (z - 1)) s = 1 / s + 1 / (s - 1) :=
    (ld_mul (f := fun z : ℂ => z) (g := fun z : ℂ => z - 1) hs0 hs1 dA dB).trans
      (by rw [h1, h2])
  have e2 : logDeriv (fun z : ℂ => (D : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ r1) s
      = (Real.log D : ℂ) / 2 + r1 * logDeriv Complex.Gammaℝ s :=
    (ld_mul (f := fun z : ℂ => (D : ℂ) ^ (z / 2)) (g := fun z => Complex.Gammaℝ z ^ r1)
      hDne (pow_ne_zero _ hGR) dD dRp).trans (by rw [hldD, hR])
  have d2 : DifferentiableAt ℂ
      (fun z : ℂ => (D : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ r1) s := dD.fun_mul dRp
  have n2 : (D : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ r1 ≠ 0 :=
    mul_ne_zero hDne (pow_ne_zero _ hGR)
  have e3 : logDeriv (fun z : ℂ => (D : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ r1 *
        Complex.Gammaℂ z ^ r2) s
      = (Real.log D : ℂ) / 2 + r1 * logDeriv Complex.Gammaℝ s
        + r2 * logDeriv Complex.Gammaℂ s :=
    (ld_mul (f := fun z : ℂ => (D : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ r1)
      (g := fun z => Complex.Gammaℂ z ^ r2) n2 (pow_ne_zero _ hGC) d2 dCp).trans
      (by rw [e2, hC])
  have d3 : DifferentiableAt ℂ (fun z : ℂ => (D : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ r1 *
        Complex.Gammaℂ z ^ r2) s := d2.fun_mul dCp
  have n3 : (D : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ r1 * Complex.Gammaℂ s ^ r2 ≠ 0 :=
    mul_ne_zero n2 (pow_ne_zero _ hGC)
  have e4 : logDeriv (fun z : ℂ => (D : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ r1 *
        Complex.Gammaℂ z ^ r2 * Z z) s
      = (Real.log D : ℂ) / 2 + r1 * logDeriv Complex.Gammaℝ s
        + r2 * logDeriv Complex.Gammaℂ s + logDeriv Z s :=
    (ld_mul (f := fun z : ℂ => (D : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ r1 *
        Complex.Gammaℂ z ^ r2) (g := Z) n3 hZ d3 hZd).trans (by rw [e3])
  have d4 : DifferentiableAt ℂ (fun z : ℂ => (D : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ r1 *
        Complex.Gammaℂ z ^ r2 * Z z) s := d3.fun_mul hZd
  have n4 : (D : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ r1 * Complex.Gammaℂ s ^ r2 * Z s ≠ 0 :=
    mul_ne_zero n3 hZ
  refine (ld_mul (f := fun z : ℂ => z * (z - 1))
    (g := fun z : ℂ => (D : ℂ) ^ (z / 2) * Complex.Gammaℝ z ^ r1 *
        Complex.Gammaℂ z ^ r2 * Z z) (mul_ne_zero hs0 hs1) n4 (dA.fun_mul dB) d4).trans ?_
  rw [e1, e4]
  ring

variable (K : Type) [Field K] [NumberField K]

theorem xi_logDeriv_re {σ : ℝ} (hσ : 1 < σ) :
    (logDeriv (xi K) (σ : ℂ)).re = 1 / σ + 1 / (σ - 1) + Real.log ((|discr K| : ℤ) : ℝ) / 2
      + InfinitePlace.nrRealPlaces K * (logDeriv Complex.Gammaℝ (σ : ℂ)).re
      + InfinitePlace.nrComplexPlaces K * (logDeriv Complex.Gammaℂ (σ : ℂ)).re
      - (-(logDeriv (dedekindZeta K) (σ : ℂ)).re) := by
  have hD : (0 : ℝ) < ((|discr K| : ℤ) : ℝ) := by
    exact_mod_cast abs_pos.mpr (discr_ne_zero K)
  have hσ' : 1 < (σ : ℂ).re := by rw [Complex.ofReal_re]; exact hσ
  have hev : xi K =ᶠ[nhds (σ : ℂ)] fun s : ℂ => s * (s - 1) *
      ((((((|discr K| : ℤ) : ℝ) : ℂ)) ^ (s / 2)) *
      Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
      Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K * dedekindZeta K s) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hσ'] with s hs
    rw [xi_eq_of_one_lt_re K hs, Complex.ofReal_intCast]
  have key := logDeriv_xiProd ((|discr K| : ℤ) : ℝ) hD (InfinitePlace.nrRealPlaces K)
    (InfinitePlace.nrComplexPlaces K) (dedekindZeta K) hσ'
    (dedekindZeta_ne_zero_of_one_lt_re K hσ')
    (dedekindZeta_differentiableAt_of_one_lt_re K hσ')
  have a1 : (1 / (σ : ℂ)).re = 1 / σ := by
    have : (1 / (σ : ℂ)) = ((1 / σ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have a2 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    have : (1 / ((σ : ℂ) - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have a3 : ((Real.log ((|discr K| : ℤ) : ℝ) : ℂ) / 2).re
      = Real.log ((|discr K| : ℤ) : ℝ) / 2 := by
    have : ((Real.log ((|discr K| : ℤ) : ℝ) : ℂ) / 2)
        = ((Real.log ((|discr K| : ℤ) : ℝ) / 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]; rfl
    rw [this, Complex.ofReal_re]
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, key]
  simp only [Complex.add_re, a1, a2, a3, natCast_mul_re']
  ring

end Odlyzko
