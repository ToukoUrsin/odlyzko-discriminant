/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Main

/-!
# Poitou's inequality with the prime terms kept

The main project drops the non-negative prime sum `Q[Z(1/2+·)] = 2 ∑ᵢ cᵢ e^{-xᵢ/2} corr(xᵢ)`
(`ZetaData.quad_Z_nonneg`).  Here it is kept:

* `ZetaData.quad_Z_eq`: the `HasSum` evaluating `Q[Z(1/2+·)]`;
* `ZetaData.quad_ineq_primes`: the Stark inequality with `Q[Z(1/2+·)]` on the left;
* `ZetaData.poitou_primes`: `poitouBound + 2 ∑' cᵢ e^{-xᵢ/2} F(xᵢ) ≤ log d`;
* `ZetaData.asymptotic_primes`, `poitou_primes_of_zetaGRH`, `basic_inequality_of_zetaGRH`.
-/

namespace Odlyzko

open Real NumberField MeasureTheory

namespace ZetaData

/-- Linearity of `quad` for the five-term combination used in the Stark identity. -/
private lemma pp_quad_lin5 (g : ExpSum) (c1 c2 c3 : ℝ) (φ1 φ2 φ3 φ4 φ5 : ℝ → ℝ) :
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


/-- The prime side, evaluated: `Q[Z(1/2+·)] = ∑ᵢ 2 cᵢ e^{-xᵢ/2} corr(xᵢ)`. -/
theorem quad_Z_eq (D : ZetaData) (g : ExpSum) (adm : Admissible g) :
    HasSum (fun i => 2 * (D.c i * Real.exp (-(D.x i / 2)) * g.corr (D.x i)))
      (g.quad (fun t => D.Z (1 / 2 + t))) := by
  have hτ : ∀ i, 0 < g.τ i := fun i => by
    have := adm.half_lt i
    linarith
  have hs : HasSum (fun k => g.quad (fun t => D.c k * Real.exp (-((1 / 2 + t) * D.x k))))
      (g.quad (fun t => D.Z (1 / 2 + t))) :=
    g.quad_hasSum (fun k t => D.c k * Real.exp (-((1 / 2 + t) * D.x k)))
      (fun t => D.Z (1 / 2 + t))
      (fun i => D.hasSum_Z (1 / 2 + g.τ i) (by have := adm.half_lt i; linarith))
  have key : ∀ k, g.quad (fun t => D.c k * Real.exp (-((1 / 2 + t) * D.x k)))
      = 2 * (D.c k * Real.exp (-(D.x k / 2)) * g.corr (D.x k)) := by
    intro k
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
    rw [e, e2, g.quad_exp (D.x_nonneg k), ← g.corr_eq_corrSum hτ (D.x k)]
    ring
  have hfun : (fun k => g.quad (fun t => D.c k * Real.exp (-((1 / 2 + t) * D.x k))))
      = fun i => 2 * (D.c i * Real.exp (-(D.x i / 2)) * g.corr (D.x i)) := funext key
  rw [hfun] at hs
  exact hs

/-- The normalised prime sum: `∑ᵢ cᵢ e^{-xᵢ/2} F(xᵢ) = Q[Z(1/2+·)] / (2 corr 0)`. -/
theorem hasSum_primeTerm (D : ZetaData) (g : ExpSum) (adm : Admissible g) :
    HasSum (fun i => D.c i * Real.exp (-(D.x i / 2)) * g.F (D.x i))
      (g.quad (fun t => D.Z (1 / 2 + t)) / (2 * g.corr 0)) := by
  have h := (D.quad_Z_eq g adm).div_const (2 * g.corr 0)
  have hfun : (fun i => 2 * (D.c i * Real.exp (-(D.x i / 2)) * g.corr (D.x i)) / (2 * g.corr 0))
      = fun i => D.c i * Real.exp (-(D.x i / 2)) * g.F (D.x i) := by
    funext i
    rw [mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0), ExpSum.F, mul_div_assoc]
  rw [hfun] at h
  exact h

/-- The Stark inequality with the prime side kept. -/
theorem quad_ineq_primes (D : ZetaData) (g : ExpSum) (adm : Admissible g) :
    g.quad (fun t => D.Z (1 / 2 + t)) ≤ Real.log D.d / 2 * g.quad (fun _ => 1)
      + D.r₁ * g.quad (fun t => (logDeriv Complex.Gammaℝ ((1 / 2 + t : ℝ) : ℂ)).re)
      + D.r₂ * g.quad (fun t => (logDeriv Complex.Gammaℂ ((1 / 2 + t : ℝ) : ℂ)).re)
      + g.quad (fun t => 1 / (1 / 2 + t)) + g.quad (fun t => 1 / (-(1 / 2) + t)) := by
  have hτ : ∀ i, 0 < g.τ i := fun i => by
    have := adm.half_lt i
    linarith
  have h1 := D.quad_logDeriv_nonneg g hτ
  have e1 : g.quad (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re + D.Z (1 / 2 + t))
      = g.quad (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re)
        + g.quad (fun t => D.Z (1 / 2 + t)) :=
    g.quad_add (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re) (fun t => D.Z (1 / 2 + t))
  have e3 := pp_quad_lin5 g (Real.log D.d / 2) D.r₁ D.r₂ (fun _ => 1)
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
  have h3 : g.quad (fun t => D.Z (1 / 2 + t))
      ≤ g.quad (fun t => (logDeriv D.ξ ((1 / 2 + t : ℝ) : ℂ)).re + D.Z (1 / 2 + t)) := by
    rw [e1]
    linarith
  rw [e2] at h3
  exact h3.trans (le_of_eq e3)

end ZetaData

open PoitouAux

/-- The unnormalised Poitou inequality with the prime side `Q[Z(1/2+·)]` kept
(same computation as `PoitouAux.poitou_unnormalised`). -/
theorem poitou_unnormalised_primes (D : ZetaData) (g : ExpSum) (adm : Admissible g) :
    g.quad (fun t => D.Z (1 / 2 + t)) ≤ g.corr 0 * Real.log D.d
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
  have hq := D.quad_ineq_primes g adm
  rw [hQ1, hQR, hQC, hQp, hQm] at hq
  rw [hA, hC, hH]
  refine hq.trans (le_of_eq ?_)
  ring


/-- `poitouBound` in terms of the unnormalised integrals. -/
theorem poitouBound_eq_unnormalised (g : ExpSum) (adm : Admissible g) (r₁ r₂ : ℕ) :
    poitouBound g r₁ r₂ = (r₁ : ℝ) * (π / 2)
      + ((r₁ : ℝ) + 2 * (r₂ : ℝ)) * (eulerMascheroniConstant + Real.log (8 * π))
      - ((r₁ : ℝ) + 2 * (r₂ : ℝ)) * ((g.corr 0)⁻¹ *
          (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2)))))
      - (r₁ : ℝ) * ((g.corr 0)⁻¹ *
          (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2)))))
      - 4 * ((g.corr 0)⁻¹ * (∫ x in Set.Ioi (0 : ℝ), (g.corr x * Real.cosh (x / 2)))) := by
  have hne : g.corr 0 ≠ 0 := adm.corr_pos.ne'
  have hS : (∫ x in Set.Ioi (0 : ℝ), ((1 - g.F x) / (2 * Real.sinh (x / 2)))) = (g.corr 0)⁻¹ * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2)))) := by
    have e1 : (∫ x in Set.Ioi (0 : ℝ), ((1 - g.F x) / (2 * Real.sinh (x / 2)))) = (∫ x in Set.Ioi (0 : ℝ), (g.corr 0)⁻¹ * ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2)))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x _ => one_sub_F_div g hne x _)
    exact e1.trans (integral_const_mul _ _)
  have hC : (∫ x in Set.Ioi (0 : ℝ), ((1 - g.F x) / (2 * Real.cosh (x / 2)))) = (g.corr 0)⁻¹ * (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2)))) := by
    have e1 : (∫ x in Set.Ioi (0 : ℝ), ((1 - g.F x) / (2 * Real.cosh (x / 2)))) = (∫ x in Set.Ioi (0 : ℝ), (g.corr 0)⁻¹ * ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2)))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x _ => one_sub_F_div g hne x _)
    exact e1.trans (integral_const_mul _ _)
  have hH : (∫ x in Set.Ioi (0 : ℝ), (g.F x * Real.cosh (x / 2))) = (g.corr 0)⁻¹ * (∫ x in Set.Ioi (0 : ℝ), (g.corr x * Real.cosh (x / 2))) := by
    have e1 : (∫ x in Set.Ioi (0 : ℝ), (g.F x * Real.cosh (x / 2))) = (∫ x in Set.Ioi (0 : ℝ), (g.corr 0)⁻¹ * (g.corr x * Real.cosh (x / 2))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x _ => F_mul_cosh g x)
    exact e1.trans (integral_const_mul _ _)
  rw [poitouBound, hS, hC, hH]

theorem ZetaData.summable_primeTerm (D : ZetaData) (g : ExpSum) (adm : Admissible g) :
    Summable (fun i => D.c i * Real.exp (-(D.x i / 2)) * g.F (D.x i)) :=
  (D.hasSum_primeTerm g adm).summable

/-- Poitou's inequality with prime terms (abstract form). -/
theorem ZetaData.poitou_primes (D : ZetaData) (g : ExpSum) (adm : Admissible g) :
    poitouBound g D.r₁ D.r₂ + 2 * ∑' i, D.c i * Real.exp (-(D.x i / 2)) * g.F (D.x i) ≤ Real.log D.d := by
  have hc0 : 0 < g.corr 0 := adm.corr_pos
  have hne : g.corr 0 ≠ 0 := hc0.ne'
  have hmain := poitou_unnormalised_primes D g adm
  have hts := (D.hasSum_primeTerm g adm).tsum_eq
  have hW : g.corr 0 * (Real.log D.d - g.quad (fun t => D.Z (1 / 2 + t)) / g.corr 0)
      = g.corr 0 * Real.log D.d - g.quad (fun t => D.Z (1 / 2 + t)) := by
    field_simp
  have hW2 : 2 * (g.quad (fun t => D.Z (1 / 2 + t)) / (2 * g.corr 0))
      = g.quad (fun t => D.Z (1 / 2 + t)) / g.corr 0 := by
    field_simp
  have hA := poitou_algebra (g.corr 0)
    (Real.log D.d - g.quad (fun t => D.Z (1 / 2 + t)) / g.corr 0) D.r₁ D.r₂
    eulerMascheroniConstant π (Real.log (8 * π))
    (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.sinh (x / 2))))
    (∫ x in Set.Ioi (0 : ℝ), ((g.corr 0 - g.corr x) / (2 * Real.cosh (x / 2))))
    (∫ x in Set.Ioi (0 : ℝ), (g.corr x * Real.cosh (x / 2))) hc0
    (by rw [hW]; linarith)
  rw [poitouBound_eq_unnormalised g adm, hts, hW2]
  linarith

/-! ### The asymptotic form -/

private lemma pp_integrableOn_exp :
    IntegrableOn (fun x : ℝ => Real.exp (-(1 / 4) * x)) (Set.Ioi 0) :=
  integrableOn_exp_mul_Ioi (by norm_num) 0

private lemma pp_integral_exp : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 4) * x) = 4 := by
  rw [integral_exp_mul_Ioi (by norm_num) 0]
  norm_num

/-- `1 - F x ≤ δ x` for `x > 0` when `‖g'‖₂² ≤ δ² ‖g‖₂²`. -/
private lemma pp_one_sub_F_le {g : ExpSum} (adm : Admissible g) {δ : ℝ} (hδ : 0 < δ)
    (hd : g.derivSum.corr 0 ≤ δ ^ 2 * g.corr 0) {x : ℝ} (hx : 0 ≤ x) : 1 - g.F x ≤ δ * x := by
  have hτ : ∀ i, 0 < g.τ i := fun i => lt_trans (by norm_num) (adm.half_lt i)
  have hc := adm.corr_pos
  have h1 := g.corr_zero_sub_corr_le hτ x
  rw [abs_of_nonneg hx] at h1
  have h2 : Real.sqrt (g.derivSum.corr 0 * g.corr 0) ≤ δ * g.corr 0 := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hδ.le hc.le, ?_⟩
    calc g.derivSum.corr 0 * g.corr 0 ≤ δ ^ 2 * g.corr 0 * g.corr 0 :=
          mul_le_mul_of_nonneg_right hd hc.le
      _ = (δ * g.corr 0) ^ 2 := by ring
  have h3 : g.corr 0 - g.corr x ≤ x * (δ * g.corr 0) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hx)
  have h4 : 1 - g.F x = (g.corr 0 - g.corr x) / g.corr 0 := by
    unfold ExpSum.F
    field_simp
  rw [h4, div_le_iff₀ hc]
  linarith

private lemma pp_sinh_bound {x : ℝ} (hx : 0 < x) :
    x ≤ 2 * Real.exp (-(1 / 4) * x) * (2 * Real.sinh (x / 2)) := by
  have e : -(1 / 4 : ℝ) * x = -(x / 4) := by ring
  rw [e]
  have h1 : Real.sinh (x / 2) = 2 * Real.sinh (x / 4) * Real.cosh (x / 4) := by
    rw [← Real.sinh_two_mul]
    congr 1
    ring
  have hx4 : 0 ≤ x / 4 := by positivity
  have h2 : x / 4 ≤ Real.sinh (x / 4) := Real.self_le_sinh_iff.mpr hx4
  have he := Real.exp_pos (-(x / 4))
  have he' := Real.exp_pos (x / 4)
  have h3 : Real.exp (x / 4) / 2 ≤ Real.cosh (x / 4) := by
    rw [Real.cosh_eq]
    linarith
  have h4 : Real.exp (-(x / 4)) * Real.exp (x / 4) = 1 := by
    rw [← Real.exp_add]
    simp
  have h5 : x / 4 * Real.exp (x / 4) ≤ Real.sinh (x / 2) := by
    rw [h1]
    calc x / 4 * Real.exp (x / 4) = 2 * (x / 4) * (Real.exp (x / 4) / 2) := by ring
      _ ≤ 2 * Real.sinh (x / 4) * Real.cosh (x / 4) :=
          mul_le_mul (by linarith) h3 (by positivity) (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h5 he.le
  calc x = 4 * (Real.exp (-(x / 4)) * (x / 4 * Real.exp (x / 4))) := by
        linear_combination (-x) * h4
    _ ≤ 4 * (Real.exp (-(x / 4)) * Real.sinh (x / 2)) := by linarith
    _ = 2 * Real.exp (-(x / 4)) * (2 * Real.sinh (x / 2)) := by ring

private lemma pp_cosh_bound (x : ℝ) :
    x ≤ 4 * Real.exp (-(1 / 4) * x) * (2 * Real.cosh (x / 2)) := by
  have e : -(1 / 4 : ℝ) * x = -(x / 4) := by ring
  rw [e]
  have he := Real.exp_pos (-(x / 4))
  have he2 := Real.exp_pos (-(x / 2))
  have h3 : Real.exp (x / 2) / 2 ≤ Real.cosh (x / 2) := by
    rw [Real.cosh_eq]
    linarith
  have h4 : Real.exp (-(x / 4)) * Real.exp (x / 2) = Real.exp (x / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h5 : x / 4 + 1 ≤ Real.exp (x / 4) := Real.add_one_le_exp _
  have h6 := mul_le_mul_of_nonneg_left h3 he.le
  calc x ≤ 4 * Real.exp (x / 4) := by linarith
    _ = 8 * (Real.exp (-(x / 4)) * (Real.exp (x / 2) / 2)) := by
        linear_combination (-4 : ℝ) * h4
    _ ≤ 8 * (Real.exp (-(x / 4)) * Real.cosh (x / 2)) := by linarith
    _ = 4 * Real.exp (-(x / 4)) * (2 * Real.cosh (x / 2)) := by ring

private lemma pp_sinh_integral {g : ExpSum} (adm : Admissible g) {δ : ℝ} (hδ : 0 < δ)
    (hd : g.derivSum.corr 0 ≤ δ ^ 2 * g.corr 0) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.sinh (x / 2)) ≤ 8 * δ := by
  have hI : IntegrableOn (fun x : ℝ => δ * (2 * Real.exp (-(1 / 4) * x))) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.const_mul pp_integrableOn_exp 2) δ
  calc ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.sinh (x / 2))
      ≤ ∫ x in Set.Ioi (0 : ℝ), δ * (2 * Real.exp (-(1 / 4) * x)) := by
        refine setIntegral_mono_on (integrableOn_poitou_sinh g adm) hI measurableSet_Ioi ?_
        intro x hx
        have hx' : 0 < x := hx
        have hs : 0 < 2 * Real.sinh (x / 2) := by
          have := Real.sinh_pos_iff.mpr (half_pos hx')
          linarith
        rw [div_le_iff₀ hs]
        calc 1 - g.F x ≤ δ * x := pp_one_sub_F_le adm hδ hd hx'.le
          _ ≤ δ * (2 * Real.exp (-(1 / 4) * x) * (2 * Real.sinh (x / 2))) :=
              mul_le_mul_of_nonneg_left (pp_sinh_bound hx') hδ.le
          _ = δ * (2 * Real.exp (-(1 / 4) * x)) * (2 * Real.sinh (x / 2)) := by ring
    _ = 8 * δ := by
        rw [integral_const_mul, integral_const_mul, pp_integral_exp]
        ring

private lemma pp_cosh_integral {g : ExpSum} (adm : Admissible g) {δ : ℝ} (hδ : 0 < δ)
    (hd : g.derivSum.corr 0 ≤ δ ^ 2 * g.corr 0) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.cosh (x / 2)) ≤ 16 * δ := by
  have hI : IntegrableOn (fun x : ℝ => δ * (4 * Real.exp (-(1 / 4) * x))) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.const_mul pp_integrableOn_exp 4) δ
  calc ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.cosh (x / 2))
      ≤ ∫ x in Set.Ioi (0 : ℝ), δ * (4 * Real.exp (-(1 / 4) * x)) := by
        refine setIntegral_mono_on (integrableOn_poitou_cosh g adm) hI measurableSet_Ioi ?_
        intro x hx
        have hx' : 0 < x := hx
        have hs : 0 < 2 * Real.cosh (x / 2) := by
          have := Real.cosh_pos (x / 2)
          linarith
        rw [div_le_iff₀ hs]
        calc 1 - g.F x ≤ δ * x := pp_one_sub_F_le adm hδ hd hx'.le
          _ ≤ δ * (4 * Real.exp (-(1 / 4) * x) * (2 * Real.cosh (x / 2))) :=
              mul_le_mul_of_nonneg_left (pp_cosh_bound x) hδ.le
          _ = δ * (4 * Real.exp (-(1 / 4) * x)) * (2 * Real.cosh (x / 2)) := by ring
    _ = 16 * δ := by
        rw [integral_const_mul, integral_const_mul, pp_integral_exp]
        ring


private lemma pp_arith {r1 r2 L γ p ε Is Ic IF d : ℝ} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hε : 0 < ε)
    (hs : Is ≤ 8 * (ε / 24)) (hc : Ic ≤ 16 * (ε / 24))
    (hP : r1 * (p / 2) + (r1 + 2 * r2) * (γ + L) - (r1 + 2 * r2) * Is - r1 * Ic - 4 * IF ≤ d) :
    r1 * (L + γ + p / 2 - ε) + 2 * r2 * (L + γ - ε) - 4 * |IF| ≤ d := by
  have h1 := mul_le_mul_of_nonneg_left hs (add_nonneg hr1 (mul_nonneg zero_le_two hr2))
  have h2 := mul_le_mul_of_nonneg_left hc hr1
  have h3 := mul_nonneg hr2 hε.le
  have h4 := le_abs_self IF
  linarith

/-- Uniform asymptotic form: finitely many prime terms survive with weight `1 - ε`. -/
theorem ZetaData.asymptotic_primes {ε : ℝ} (hε : 0 < ε) (X : ℝ) : ∃ C : ℝ, ∀ (D : ZetaData)
    (s : Finset D.ι), (∀ i ∈ s, D.x i ≤ X) →
    D.r₁ * (Real.log (8 * π) + eulerMascheroniConstant + π / 2 - ε)
      + 2 * D.r₂ * (Real.log (8 * π) + eulerMascheroniConstant - ε)
      + 2 * (1 - ε) * ∑ i ∈ s, D.c i * Real.exp (-(D.x i / 2)) - C ≤ Real.log D.d := by
  have hX : 0 < 1 + |X| := by positivity
  have h24 : 0 < ε / 24 := by positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ε / 24) (ε / (1 + |X|)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact lt_min h24 (div_pos hε hX)
  have hδ1 : δ ≤ ε / 24 := by
    rw [hδdef]
    exact min_le_left _ _
  have hδ2 : δ * (1 + |X|) ≤ ε := by
    rw [← le_div_iff₀ hX, hδdef]
    exact min_le_right _ _
  obtain ⟨g, adm, hd⟩ := exists_admissible_small_deriv hδ
  have hd' : g.derivSum.corr 0 ≤ (ε / 24) ^ 2 * g.corr 0 :=
    hd.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hδ1 2) adm.corr_pos.le)
  refine ⟨4 * |∫ x in Set.Ioi (0 : ℝ), g.F x * Real.cosh (x / 2)|, fun D s hs => ?_⟩
  have hsI := pp_sinh_integral adm h24 hd'
  have hcI := pp_cosh_integral adm h24 hd'
  have hP := D.poitou_primes g adm
  have hFnn : ∀ x, 0 ≤ g.F x := fun x =>
    div_nonneg (g.corr_nonneg adm.nonneg x) adm.corr_pos.le
  have hwt : ∀ i, 0 ≤ D.c i * Real.exp (-(D.x i / 2)) := fun i =>
    mul_nonneg (D.c_nonneg i) (Real.exp_pos _).le
  have h1 : ∑ i ∈ s, D.c i * Real.exp (-(D.x i / 2)) * g.F (D.x i)
      ≤ ∑' i, D.c i * Real.exp (-(D.x i / 2)) * g.F (D.x i) :=
    (D.summable_primeTerm g adm).sum_le_tsum s (fun i _ => mul_nonneg (hwt i) (hFnn _))
  have h2 : (1 - ε) * ∑ i ∈ s, D.c i * Real.exp (-(D.x i / 2))
      ≤ ∑ i ∈ s, D.c i * Real.exp (-(D.x i / 2)) * g.F (D.x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hF1 := pp_one_sub_F_le adm hδ hd (D.x_nonneg i)
    have hxi : δ * D.x i ≤ δ * (1 + |X|) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self X, hs i hi]) hδ.le
    have hF : 1 - ε ≤ g.F (D.x i) := by linarith
    calc (1 - ε) * (D.c i * Real.exp (-(D.x i / 2))) = (D.c i * Real.exp (-(D.x i / 2))) * (1 - ε) := by ring
      _ ≤ D.c i * Real.exp (-(D.x i / 2)) * g.F (D.x i) := mul_le_mul_of_nonneg_left hF (hwt i)
  rw [poitouBound] at hP
  have hA := pp_arith (r1 := (D.r₁ : ℝ)) (r2 := (D.r₂ : ℝ)) (L := Real.log (8 * π))
    (γ := eulerMascheroniConstant) (p := π)
    (IF := ∫ x in Set.Ioi (0 : ℝ), g.F x * Real.cosh (x / 2))
    (d := Real.log D.d - 2 * ∑' i, D.c i * Real.exp (-(D.x i / 2)) * g.F (D.x i))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hε hsI hcI (by linarith)
  linarith

/-! ### Number fields -/

private lemma pp_term (N m : ℕ) :
    Real.log N * Real.exp (-(((m + 1 : ℕ) : ℝ) * Real.log N / 2))
      = Real.log N / Real.sqrt ((N : ℝ) ^ (m + 1)) := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp
  · have hN : (0 : ℝ) < N := by exact_mod_cast hpos
    have h1 : (N : ℝ) ^ (m + 1) = Real.exp (((m + 1 : ℕ) : ℝ) * Real.log N) := by
      rw [Real.exp_nat_mul, Real.exp_log hN]
    rw [h1, ← Real.exp_half, Real.exp_neg]
    exact (div_eq_mul_inv _ _).symm

/-- Number fields: Poitou's GRH inequality with the sum over prime ideal powers. -/
theorem poitou_primes_of_zetaGRH (K : Type) [Field K] [NumberField K] (h : ZetaGRH K)
    (g : ExpSum) (adm : Admissible g) :
    poitouBound g (InfinitePlace.nrRealPlaces K) (InfinitePlace.nrComplexPlaces K)
      + 2 * ∑' p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ,
          Real.log (Ideal.absNorm p.1.asIdeal) / Real.sqrt ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 1))
            * g.F ((p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal))
      ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  have h0 := (zetaData K h).poitou_primes g adm
  have e : (∑' p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ,
          Real.log (Ideal.absNorm p.1.asIdeal) / Real.sqrt ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 1))
            * g.F ((p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal)))
      = ∑' p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ,
          Real.log (Ideal.absNorm p.1.asIdeal)
            * Real.exp (-(((p.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm p.1.asIdeal) / 2))
            * g.F ((p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal)) :=
    tsum_congr fun p => by rw [pp_term]
  rw [e]
  exact h0

/-- **GRH Basic Inequality, finite level.** For every `ε > 0` and `X` there is `C` such that for every
number field `K` satisfying GRH and every finite set `s` of prime ideal powers of norm `≤ X`:
`log|d_K| ≥ r₁ (log 8π + γ + π/2 − ε) + 2 r₂ (log 8π + γ − ε) + 2(1−ε) ∑_{(P,m)∈s} log N(P) / N(P)^{m/2} − C`. -/
theorem basic_inequality_of_zetaGRH {ε : ℝ} (hε : 0 < ε) (X : ℝ) : ∃ C : ℝ,
    ∀ (K : Type) [Field K] [NumberField K], ZetaGRH K →
    ∀ s : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ),
      (∀ p ∈ s, ((Ideal.absNorm p.1.asIdeal : ℝ)) ^ (p.2 + 1) ≤ X) →
    (InfinitePlace.nrRealPlaces K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant + π / 2 - ε)
      + 2 * (InfinitePlace.nrComplexPlaces K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant - ε)
      + 2 * (1 - ε) * ∑ p ∈ s,
          Real.log (Ideal.absNorm p.1.asIdeal) / Real.sqrt ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 1))
      - C ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  obtain ⟨C, hC⟩ := ZetaData.asymptotic_primes hε |Real.log X|
  refine ⟨C, fun K _ _ h s hs => ?_⟩
  have hx : ∀ p ∈ s, (zetaData K h).x p ≤ |Real.log X| := by
    intro p hp
    show ((p.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm p.1.asIdeal) ≤ |Real.log X|
    rcases Nat.eq_zero_or_pos (Ideal.absNorm p.1.asIdeal) with h0 | hpos
    · rw [h0]
      simp
    · have hN : (0 : ℝ) < (Ideal.absNorm p.1.asIdeal : ℝ) := by exact_mod_cast hpos
      calc ((p.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm p.1.asIdeal)
          = Real.log ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 1)) := by rw [Real.log_pow]
        _ ≤ Real.log X := Real.log_le_log (by positivity) (hs p hp)
        _ ≤ |Real.log X| := le_abs_self _
  have h0 := hC (zetaData K h) s hx
  have e : ∑ p ∈ s, Real.log (Ideal.absNorm p.1.asIdeal)
        / Real.sqrt ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 1))
      = ∑ p ∈ s, Real.log (Ideal.absNorm p.1.asIdeal)
        * Real.exp (-(((p.2 + 1 : ℕ) : ℝ) * Real.log (Ideal.absNorm p.1.asIdeal) / 2)) :=
    Finset.sum_congr rfl fun p _ => (pp_term _ _).symm
  rw [e]
  exact h0

end Odlyzko

