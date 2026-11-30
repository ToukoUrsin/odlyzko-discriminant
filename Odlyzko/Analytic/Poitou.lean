/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Defs
import Odlyzko.Analytic.Stark
import Odlyzko.Analytic.GammaTerm
import Odlyzko.Analytic.GammaFactorLogDeriv
import Odlyzko.Analytic.DigammaQuarter

/-!
# Poitou's explicit inequality (abstract form)
-/

namespace Odlyzko

open MeasureTheory

namespace PoitouAux

/-! ### Kernel algebra -/

theorem alg_sinh {E v : ℝ} (hEv : E * v = 1) (hv0 : 0 < v) (hv1 : v < 1) (hE : 1 < E) :
    v / (1 - v * v) = 1 / (2 * ((E - v) / 2)) := by
  have hvv : 0 < 1 - v * v := by nlinarith [mul_pos hv0 (sub_pos.mpr hv1)]
  have h2 : (2 * ((E - v) / 2)) ≠ 0 := (by linarith : (0 : ℝ) < 2 * ((E - v) / 2)).ne'
  rw [div_eq_div_iff hvv.ne' h2]
  linear_combination hEv

theorem alg_cosh {E v : ℝ} (hEv : E * v = 1) (hv0 : 0 < v) (hv1 : v < 1) (hE : 1 < E) :
    1 / (2 * ((E + v) / 2)) = 2 * (v / (1 - v * v * (v * v))) - v / (1 - v * v) := by
  have hvv : 0 < 1 - v * v := by nlinarith [mul_pos hv0 (sub_pos.mpr hv1)]
  have hvv' : 0 < 1 + v * v := by nlinarith [mul_pos hv0 hv0]
  have h4 : 0 < 1 - v * v * (v * v) := by nlinarith [mul_pos hvv hvv']
  have hm : (E - v) ≠ 0 := (by linarith : (0 : ℝ) < E - v).ne'
  have hp : (E + v) ≠ 0 := (by linarith : (0 : ℝ) < E + v).ne'
  have a : v / (1 - v * v) = 1 / (E - v) := by
    rw [div_eq_div_iff hvv.ne' hm]
    linear_combination hEv
  have b : 2 * (v / (1 - v * v * (v * v))) = 1 / (E - v) + 1 / (E + v) := by
    rw [div_add_div _ _ hm hp, ← mul_div_assoc, div_eq_div_iff h4.ne' (mul_ne_zero hm hp)]
    linear_combination (2 * E + 2 * v ^ 3) * hEv
  rw [a, b, show 2 * ((E + v) / 2) = E + v by ring]
  ring

theorem exp_half_facts (x : ℝ) (hx : 0 < x) :
    Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 ∧ 0 < Real.exp (-(x / 2)) ∧
      Real.exp (-(x / 2)) < 1 ∧ 1 < Real.exp (x / 2) := by
  refine ⟨?_, Real.exp_pos _, ?_, ?_⟩
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · have h : Real.exp (-(x / 2)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_zero] at h
  · have h : Real.exp 0 < Real.exp (x / 2) := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_zero] at h

/-- `e^{-x/2}/(1-e^{-x}) = 1/(2 sinh(x/2))` (the kernel for `(a,b) = (1/2,1)`). -/
theorem gammaKernel_half_one (c x : ℝ) (hx : 0 < x) :
    c * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))) = c / (2 * Real.sinh (x / 2)) := by
  obtain ⟨hEv, hv0, hv1, hE⟩ := exp_half_facts x hx
  have e1 : Real.exp (-(1 / 2 / 1 * x)) = Real.exp (-(x / 2)) := by congr 1; ring
  have e2 : Real.exp (-(x / 1)) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, mul_div_assoc, alg_sinh hEv hv0 hv1 hE, Real.sinh_eq, mul_one_div]

/-- `1/(2 cosh(x/2)) = 2·2e^{-x/2}/(1-e^{-2x})/2 - e^{-x/2}/(1-e^{-x})`. -/
theorem gammaKernel_quarter_half (c x : ℝ) (hx : 0 < x) :
    c / (2 * Real.cosh (x / 2)) =
      2 * (c * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2)))))
        - c * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))) := by
  obtain ⟨hEv, hv0, hv1, hE⟩ := exp_half_facts x hx
  have e1 : Real.exp (-(1 / 2 / 1 * x)) = Real.exp (-(x / 2)) := by congr 1; ring
  have e2 : Real.exp (-(x / 1)) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-(1 / 4 / (1 / 2) * x)) = Real.exp (-(x / 2)) := by congr 1; ring
  have e4 : Real.exp (-(x / (1 / 2))) =
      Real.exp (-(x / 2)) * Real.exp (-(x / 2)) * (Real.exp (-(x / 2)) * Real.exp (-(x / 2))) := by
    simp only [← Real.exp_add]; congr 1; ring
  rw [e1, e2, e3, e4, Real.cosh_eq, ← mul_one_div c, alg_cosh hEv hv0 hv1 hE]
  ring

/-! ### Pointwise normalisation -/

theorem one_sub_F_div (g : ExpSum) (hne : g.corr 0 ≠ 0) (x s : ℝ) :
    (1 - g.F x) / s = (g.corr 0)⁻¹ * ((g.corr 0 - g.corr x) / s) := by
  have h : 1 - g.corr x / g.corr 0 = (g.corr 0)⁻¹ * (g.corr 0 - g.corr x) := by
    rw [mul_sub, inv_mul_cancel₀ hne, div_eq_inv_mul]
  rw [ExpSum.F, h, mul_div_assoc]

theorem F_mul_cosh (g : ExpSum) (x : ℝ) :
    g.F x * Real.cosh (x / 2) = (g.corr 0)⁻¹ * (g.corr x * Real.cosh (x / 2)) := by
  rw [ExpSum.F]; ring

theorem corr_mul_cosh (g : ExpSum) (hτ : ∀ i, 0 < g.τ i) (x : ℝ) :
    g.corr x * Real.cosh (x / 2) = 1 / 2 * ((Real.exp (-(-(1 / 2) * x)) * g.corrSum x) + (Real.exp (-(1 / 2 * x)) * g.corrSum x)) := by
  have e5 : Real.exp (-(-(1 / 2) * x)) = Real.exp (x / 2) := by congr 1; ring
  have e6 : Real.exp (-(1 / 2 * x)) = Real.exp (-(x / 2)) := by congr 1; ring
  rw [e5, e6, Real.cosh_eq, g.corr_eq_corrSum hτ x]
  ring

theorem quad_affine (g : ExpSum) (c k : ℝ) (φ : ℝ → ℝ) :
    g.quad (fun t => c + k * φ t) = 2 * c * g.corrSum 0 + k * g.quad φ := by
  have h1 := g.quad_add (fun _ => c) (fun t => k * φ t)
  have h2 := g.quad_const_mul k φ
  have h3 := g.quad_const c
  rw [← h3, ← h2]
  exact h1

theorem log_eight_pi : Real.log (8 * Real.pi) = 3 * Real.log 2 + Real.log Real.pi := by
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  norm_num

theorem log_two_pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
  Real.log_mul (by norm_num) Real.pi_ne_zero

/-! ### The unnormalised inequality -/

theorem poitou_unnormalised (D : ZetaData) (g : ExpSum) (adm : Admissible g) :
    0 ≤ g.corr 0 * Real.log D.d
      + D.r₁ * (g.corr 0 * (-Real.eulerMascheroniConstant - Real.pi / 2 - Real.log (8 * Real.pi))
          + (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2)))) + (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2)))))
      + D.r₂ * (2 * g.corr 0 * (-Real.eulerMascheroniConstant - Real.log (8 * Real.pi)) + 2 * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2)))))
      + 4 * (∫ x in Set.Ioi (0 : ℝ), (g.corr x * Real.cosh (x / 2))) := by
  have hτ : ∀ i, 0 < g.τ i := fun i => by linarith [adm.half_lt i]
  have hK1 : IntegrableOn (fun x => ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) (Set.Ioi 0) :=
    g.integrableOn_gammaKernel adm (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  have hK2 : IntegrableOn (fun x => ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2)))))) (Set.Ioi 0) :=
    g.integrableOn_gammaKernel adm (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
  have hIp : IntegrableOn (fun x => (Real.exp (-(1 / 2 * x)) * g.corrSum x)) (Set.Ioi 0) :=
    g.integrableOn_exp_mul_corrSum (1 / 2) (fun i => by linarith [hτ i])
  have hIm : IntegrableOn (fun x => (Real.exp (-(-(1 / 2) * x)) * g.corrSum x)) (Set.Ioi 0) :=
    g.integrableOn_exp_mul_corrSum (-(1 / 2)) (fun i => by linarith [adm.half_lt i])
  -- the three integrals
  have hA : (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2)))) = (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) :=
    setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => (gammaKernel_half_one _ x (Set.mem_Ioi.mp hx)).symm)
  have hC : (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2)))) = 2 * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2)))))) - (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) := by
    have e1 : (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2)))) = (∫ x in Set.Ioi (0 : ℝ), 2 * ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2))))) - ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) :=
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx => gammaKernel_quarter_half _ x (Set.mem_Ioi.mp hx))
    have e2 : (∫ x in Set.Ioi (0 : ℝ), 2 * ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2))))) - ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) = (∫ x in Set.Ioi (0 : ℝ), 2 * ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2)))))) - (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) :=
      integral_sub (Integrable.const_mul hK2 2) hK1
    have e3 : (∫ x in Set.Ioi (0 : ℝ), 2 * ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2)))))) = 2 * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2)))))) := integral_const_mul 2 _
    rw [e1, e2, e3]
  have hH : (∫ x in Set.Ioi (0 : ℝ), (g.corr x * Real.cosh (x / 2))) = 1 / 2 * ((∫ x in Set.Ioi (0 : ℝ), (Real.exp (-(-(1 / 2) * x)) * g.corrSum x)) + (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-(1 / 2 * x)) * g.corrSum x))) := by
    have e1 : (∫ x in Set.Ioi (0 : ℝ), (g.corr x * Real.cosh (x / 2))) = (∫ x in Set.Ioi (0 : ℝ), 1 / 2 * ((Real.exp (-(-(1 / 2) * x)) * g.corrSum x) + (Real.exp (-(1 / 2 * x)) * g.corrSum x))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x _ => corr_mul_cosh g hτ x)
    have e2 : (∫ x in Set.Ioi (0 : ℝ), 1 / 2 * ((Real.exp (-(-(1 / 2) * x)) * g.corrSum x) + (Real.exp (-(1 / 2 * x)) * g.corrSum x))) = 1 / 2 * (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-(-(1 / 2) * x)) * g.corrSum x) + (Real.exp (-(1 / 2 * x)) * g.corrSum x)) :=
      integral_const_mul (1 / 2) _
    have e3 : (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-(-(1 / 2) * x)) * g.corrSum x) + (Real.exp (-(1 / 2 * x)) * g.corrSum x)) = (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-(-(1 / 2) * x)) * g.corrSum x)) + (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-(1 / 2 * x)) * g.corrSum x)) := integral_add hIm hIp
    rw [e1, e2, e3]
  -- the quadratic functional on each term
  have hQ1 : g.quad (fun _ => (1 : ℝ)) = 2 * g.corr 0 := by
    have h := g.quad_const 1
    rw [← g.corr_eq_corrSum hτ 0] at h
    linarith
  have hQR : g.quad (fun t => (logDeriv Complex.Gammaℝ ((1 / 2 + t : ℝ) : ℂ)).re) =
      g.corr 0 * (-Real.eulerMascheroniConstant - Real.pi / 2 - Real.log (8 * Real.pi)) + 2 * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2)))))) := by
    have e : g.quad (fun t => (logDeriv Complex.Gammaℝ ((1 / 2 + t : ℝ) : ℂ)).re) =
        g.quad (fun t => -(Real.log Real.pi) / 2 + 1 / 2 * (Complex.digamma ((1 / 4 + 1 / 2 * t : ℝ) : ℂ)).re) := by
      apply g.quad_congr
      intro i
      show (logDeriv Complex.Gammaℝ ((1 / 2 + g.τ i : ℝ) : ℂ)).re =
        -(Real.log Real.pi) / 2 + 1 / 2 * (Complex.digamma ((1 / 4 + 1 / 2 * g.τ i : ℝ) : ℂ)).re
      rw [logDeriv_Gammaℝ_re (σ := 1 / 2 + g.τ i) (by linarith [hτ i]),
        show (1 / 2 + g.τ i) / 2 = 1 / 4 + 1 / 2 * g.τ i by ring]
      ring
    have e' := quad_affine g (-(Real.log Real.pi) / 2) (1 / 2) (fun t => (Complex.digamma ((1 / 4 + 1 / 2 * t : ℝ) : ℂ)).re)
    have e'' : g.quad (fun t => (Complex.digamma ((1 / 4 + 1 / 2 * t : ℝ) : ℂ)).re) =
        2 * g.corr 0 * (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re + 2 / (1 / 2) * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2)))))) :=
      g.quad_digamma adm (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
    rw [e, e', e'', digamma_one_quarter_re, ← g.corr_eq_corrSum hτ 0, log_eight_pi]
    ring
  have hQC : g.quad (fun t => (logDeriv Complex.Gammaℂ ((1 / 2 + t : ℝ) : ℂ)).re) =
      2 * g.corr 0 * (-Real.eulerMascheroniConstant - Real.log (8 * Real.pi)) + 2 * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) := by
    have e : g.quad (fun t => (logDeriv Complex.Gammaℂ ((1 / 2 + t : ℝ) : ℂ)).re) =
        g.quad (fun t => -Real.log (2 * Real.pi) + 1 * (Complex.digamma ((1 / 2 + 1 * t : ℝ) : ℂ)).re) := by
      apply g.quad_congr
      intro i
      show (logDeriv Complex.Gammaℂ ((1 / 2 + g.τ i : ℝ) : ℂ)).re =
        -Real.log (2 * Real.pi) + 1 * (Complex.digamma ((1 / 2 + 1 * g.τ i : ℝ) : ℂ)).re
      rw [logDeriv_Gammaℂ_re (σ := 1 / 2 + g.τ i) (by linarith [hτ i])]
      simp only [one_mul]
    have e' := quad_affine g (-Real.log (2 * Real.pi)) 1 (fun t => (Complex.digamma ((1 / 2 + 1 * t : ℝ) : ℂ)).re)
    have e'' : g.quad (fun t => (Complex.digamma ((1 / 2 + 1 * t : ℝ) : ℂ)).re) =
        2 * g.corr 0 * (Complex.digamma ((1 / 2 : ℝ) : ℂ)).re + 2 / 1 * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) :=
      g.quad_digamma adm (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    rw [e, e', e'', digamma_one_half_re, ← g.corr_eq_corrSum hτ 0, log_eight_pi, log_two_pi]
    ring
  have hQp : g.quad (fun t => 1 / (1 / 2 + t)) = 2 * (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-(1 / 2 * x)) * g.corrSum x)) :=
    g.quad_inv_add hτ (1 / 2) (fun i => by linarith [hτ i])
  have hQm : g.quad (fun t => 1 / (-(1 / 2) + t)) = 2 * (∫ x in Set.Ioi (0 : ℝ), (Real.exp (-(-(1 / 2) * x)) * g.corrSum x)) :=
    g.quad_inv_add hτ (-(1 / 2)) (fun i => by linarith [adm.half_lt i])
  have hq := D.quad_ineq g adm
  rw [hQ1, hQR, hQC, hQp, hQm] at hq
  rw [hA, hC, hH]
  refine hq.trans (le_of_eq ?_)
  ring

theorem poitou_algebra (c0 L r1 r2 γ p l S C H : ℝ) (hc0 : 0 < c0)
    (hmain : 0 ≤ c0 * L + r1 * (c0 * (-γ - p / 2 - l) + S + C)
      + r2 * (2 * c0 * (-γ - l) + 2 * S) + 4 * H) :
    r1 * (p / 2) + (r1 + 2 * r2) * (γ + l) - (r1 + 2 * r2) * (c0⁻¹ * S) - r1 * (c0⁻¹ * C)
      - 4 * (c0⁻¹ * H) ≤ L := by
  have hci : c0 * c0⁻¹ = 1 := mul_inv_cancel₀ hc0.ne'
  have h2 : 0 ≤ c0 * (L - (r1 * (p / 2) + (r1 + 2 * r2) * (γ + l) - (r1 + 2 * r2) * (c0⁻¹ * S)
      - r1 * (c0⁻¹ * C) - 4 * (c0⁻¹ * H))) := by
    refine hmain.trans (le_of_eq ?_)
    linear_combination (-((r1 + 2 * r2) * S + r1 * C + 4 * H)) * hci
  have h3 := nonneg_of_mul_nonneg_right h2 hc0
  linarith

end PoitouAux

open PoitouAux

theorem integrableOn_poitou_sinh (g : ExpSum) (adm : Admissible g) :
    IntegrableOn (fun x => (1 - g.F x) / (2 * Real.sinh (x / 2))) (Set.Ioi 0) := by
  have hne : g.corr 0 ≠ 0 := adm.corr_pos.ne'
  have hK1 : IntegrableOn (fun x => ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) (Set.Ioi 0) :=
    g.integrableOn_gammaKernel adm (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  have h : IntegrableOn (fun x => (g.corr 0)⁻¹ * ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) (Set.Ioi 0) :=
    Integrable.const_mul hK1 _
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x hx
  show (g.corr 0)⁻¹ * ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1)))) = (1 - g.F x) / (2 * Real.sinh (x / 2))
  rw [gammaKernel_half_one _ x (Set.mem_Ioi.mp hx), one_sub_F_div g hne x _]

theorem integrableOn_poitou_cosh (g : ExpSum) (adm : Admissible g) :
    IntegrableOn (fun x => (1 - g.F x) / (2 * Real.cosh (x / 2))) (Set.Ioi 0) := by
  have hne : g.corr 0 ≠ 0 := adm.corr_pos.ne'
  have hK1 : IntegrableOn (fun x => ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) (Set.Ioi 0) :=
    g.integrableOn_gammaKernel adm (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
  have hK2 : IntegrableOn (fun x => ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2)))))) (Set.Ioi 0) :=
    g.integrableOn_gammaKernel adm (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
  have h : IntegrableOn (fun x => (g.corr 0)⁻¹ * (2 * ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2))))) - ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1)))))) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.sub' (Integrable.const_mul hK2 2) hK1) _
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x hx
  show (g.corr 0)⁻¹ * (2 * ((g.corr 0 - g.corr x) * Real.exp (-(1 / 4 / (1 / 2) * x)) / (1 - Real.exp (-(x / (1 / 2))))) - ((g.corr 0 - g.corr x) * Real.exp (-(1 / 2 / 1 * x)) / (1 - Real.exp (-(x / 1))))) = (1 - g.F x) / (2 * Real.cosh (x / 2))
  rw [← gammaKernel_quarter_half _ x (Set.mem_Ioi.mp hx), one_sub_F_div g hne x _]

theorem integrableOn_poitou_F_cosh (g : ExpSum) (adm : Admissible g) :
    IntegrableOn (fun x => g.F x * Real.cosh (x / 2)) (Set.Ioi 0) := by
  have hτ : ∀ i, 0 < g.τ i := fun i => by linarith [adm.half_lt i]
  have hIp : IntegrableOn (fun x => (Real.exp (-(1 / 2 * x)) * g.corrSum x)) (Set.Ioi 0) :=
    g.integrableOn_exp_mul_corrSum (1 / 2) (fun i => by linarith [hτ i])
  have hIm : IntegrableOn (fun x => (Real.exp (-(-(1 / 2) * x)) * g.corrSum x)) (Set.Ioi 0) :=
    g.integrableOn_exp_mul_corrSum (-(1 / 2)) (fun i => by linarith [adm.half_lt i])
  have h0 : IntegrableOn (fun x => (Real.exp (-(-(1 / 2) * x)) * g.corrSum x) + (Real.exp (-(1 / 2 * x)) * g.corrSum x)) (Set.Ioi 0) := Integrable.add hIm hIp
  have h : IntegrableOn (fun x => (g.corr 0)⁻¹ * (1 / 2 * ((Real.exp (-(-(1 / 2) * x)) * g.corrSum x) + (Real.exp (-(1 / 2 * x)) * g.corrSum x)))) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.const_mul h0 (1 / 2)) _
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x _
  show (g.corr 0)⁻¹ * (1 / 2 * ((Real.exp (-(-(1 / 2) * x)) * g.corrSum x) + (Real.exp (-(1 / 2 * x)) * g.corrSum x))) = g.F x * Real.cosh (x / 2)
  rw [F_mul_cosh, corr_mul_cosh g hτ x]

theorem ZetaData.poitou (D : ZetaData) (g : ExpSum) (adm : Admissible g) :
    poitouBound g D.r₁ D.r₂ ≤ Real.log D.d := by
  have hc0 : 0 < g.corr 0 := adm.corr_pos
  have hne : g.corr 0 ≠ 0 := hc0.ne'
  have hmain := poitou_unnormalised D g adm
  have hS : (∫ x in Set.Ioi (0 : ℝ), ((1 - g.F x) / (2 * Real.sinh (x / 2)))) = (g.corr 0)⁻¹ * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2)))) := by
    have e1 : (∫ x in Set.Ioi (0 : ℝ), ((1 - g.F x) / (2 * Real.sinh (x / 2)))) = (∫ x in Set.Ioi (0 : ℝ), (g.corr 0)⁻¹ * ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2)))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x _ => one_sub_F_div g hne x _)
    have e2 : (∫ x in Set.Ioi (0 : ℝ), (g.corr 0)⁻¹ * ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2)))) = (g.corr 0)⁻¹ * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2)))) := integral_const_mul _ _
    exact e1.trans e2
  have hC : (∫ x in Set.Ioi (0 : ℝ), ((1 - g.F x) / (2 * Real.cosh (x / 2)))) = (g.corr 0)⁻¹ * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2)))) := by
    have e1 : (∫ x in Set.Ioi (0 : ℝ), ((1 - g.F x) / (2 * Real.cosh (x / 2)))) = (∫ x in Set.Ioi (0 : ℝ), (g.corr 0)⁻¹ * ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2)))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x _ => one_sub_F_div g hne x _)
    have e2 : (∫ x in Set.Ioi (0 : ℝ), (g.corr 0)⁻¹ * ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2)))) = (g.corr 0)⁻¹ * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2)))) := integral_const_mul _ _
    exact e1.trans e2
  have hH : (∫ x in Set.Ioi (0 : ℝ), (g.F x * Real.cosh (x / 2))) = (g.corr 0)⁻¹ * (∫ x in Set.Ioi (0 : ℝ), (g.corr x * Real.cosh (x / 2))) := by
    have e1 : (∫ x in Set.Ioi (0 : ℝ), (g.F x * Real.cosh (x / 2))) = (∫ x in Set.Ioi (0 : ℝ), (g.corr 0)⁻¹ * (g.corr x * Real.cosh (x / 2))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x _ => F_mul_cosh g x)
    have e2 : (∫ x in Set.Ioi (0 : ℝ), (g.corr 0)⁻¹ * (g.corr x * Real.cosh (x / 2))) = (g.corr 0)⁻¹ * (∫ x in Set.Ioi (0 : ℝ), (g.corr x * Real.cosh (x / 2))) := integral_const_mul _ _
    exact e1.trans e2
  rw [poitouBound, hS, hC, hH]
  exact poitou_algebra _ _ _ _ _ _ _ _ _ _ hc0 hmain

end Odlyzko
