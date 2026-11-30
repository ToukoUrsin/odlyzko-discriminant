/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Defs
import Odlyzko.Analytic.Poitou
import Odlyzko.Analytic.CorrLip
import Odlyzko.Analytic.Family

/-!
# The asymptotic lower bound for `log d`

For an admissible `g` with `‖g'‖₂² ≤ δ² ‖g‖₂²` we have `1 - F x ≤ δ x` for `x > 0`, and the kernels
satisfy `x / (2 sinh (x/2)) ≤ 2 e^{-x/4}`, `x / (2 cosh (x/2)) ≤ 4 e^{-x/4}`, so the two correction
integrals in `poitouBound` are at most `8 δ` and `16 δ`.  With `δ = ε / 24` this gives the claim.
-/

namespace Odlyzko

open Real MeasureTheory

private lemma as_integrableOn_exp :
    IntegrableOn (fun x : ℝ => Real.exp (-(1 / 4) * x)) (Set.Ioi 0) :=
  integrableOn_exp_mul_Ioi (by norm_num) 0

private lemma as_integral_exp : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 4) * x) = 4 := by
  rw [integral_exp_mul_Ioi (by norm_num) 0]
  norm_num

/-- `1 - F x ≤ δ x` for `x > 0` when `‖g'‖₂² ≤ δ² ‖g‖₂²`. -/
private lemma as_one_sub_F_le {g : ExpSum} (adm : Admissible g) {δ : ℝ} (hδ : 0 < δ)
    (hd : g.derivSum.corr 0 ≤ δ ^ 2 * g.corr 0) {x : ℝ} (hx : 0 < x) : 1 - g.F x ≤ δ * x := by
  have hτ : ∀ i, 0 < g.τ i := fun i => lt_trans (by norm_num) (adm.half_lt i)
  have hc := adm.corr_pos
  have h1 := g.corr_zero_sub_corr_le hτ x
  rw [abs_of_pos hx] at h1
  have h2 : Real.sqrt (g.derivSum.corr 0 * g.corr 0) ≤ δ * g.corr 0 := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hδ.le hc.le, ?_⟩
    calc g.derivSum.corr 0 * g.corr 0 ≤ δ ^ 2 * g.corr 0 * g.corr 0 :=
          mul_le_mul_of_nonneg_right hd hc.le
      _ = (δ * g.corr 0) ^ 2 := by ring
  have h3 : g.corr 0 - g.corr x ≤ x * (δ * g.corr 0) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hx.le)
  have h4 : 1 - g.F x = (g.corr 0 - g.corr x) / g.corr 0 := by
    unfold ExpSum.F
    field_simp
  rw [h4, div_le_iff₀ hc]
  linarith

private lemma as_sinh_bound {x : ℝ} (hx : 0 < x) :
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

private lemma as_cosh_bound (x : ℝ) :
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

private lemma as_sinh_integral {g : ExpSum} (adm : Admissible g) {δ : ℝ} (hδ : 0 < δ)
    (hd : g.derivSum.corr 0 ≤ δ ^ 2 * g.corr 0) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.sinh (x / 2)) ≤ 8 * δ := by
  have hI : IntegrableOn (fun x : ℝ => δ * (2 * Real.exp (-(1 / 4) * x))) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.const_mul as_integrableOn_exp 2) δ
  calc ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.sinh (x / 2))
      ≤ ∫ x in Set.Ioi (0 : ℝ), δ * (2 * Real.exp (-(1 / 4) * x)) := by
        refine setIntegral_mono_on (integrableOn_poitou_sinh g adm) hI measurableSet_Ioi ?_
        intro x hx
        have hx' : 0 < x := hx
        have hs : 0 < 2 * Real.sinh (x / 2) := by
          have := Real.sinh_pos_iff.mpr (half_pos hx')
          linarith
        rw [div_le_iff₀ hs]
        calc 1 - g.F x ≤ δ * x := as_one_sub_F_le adm hδ hd hx'
          _ ≤ δ * (2 * Real.exp (-(1 / 4) * x) * (2 * Real.sinh (x / 2))) :=
              mul_le_mul_of_nonneg_left (as_sinh_bound hx') hδ.le
          _ = δ * (2 * Real.exp (-(1 / 4) * x)) * (2 * Real.sinh (x / 2)) := by ring
    _ = 8 * δ := by
        rw [integral_const_mul, integral_const_mul, as_integral_exp]
        ring

private lemma as_cosh_integral {g : ExpSum} (adm : Admissible g) {δ : ℝ} (hδ : 0 < δ)
    (hd : g.derivSum.corr 0 ≤ δ ^ 2 * g.corr 0) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.cosh (x / 2)) ≤ 16 * δ := by
  have hI : IntegrableOn (fun x : ℝ => δ * (4 * Real.exp (-(1 / 4) * x))) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.const_mul as_integrableOn_exp 4) δ
  calc ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.cosh (x / 2))
      ≤ ∫ x in Set.Ioi (0 : ℝ), δ * (4 * Real.exp (-(1 / 4) * x)) := by
        refine setIntegral_mono_on (integrableOn_poitou_cosh g adm) hI measurableSet_Ioi ?_
        intro x hx
        have hx' : 0 < x := hx
        have hs : 0 < 2 * Real.cosh (x / 2) := by
          have := Real.cosh_pos (x / 2)
          linarith
        rw [div_le_iff₀ hs]
        calc 1 - g.F x ≤ δ * x := as_one_sub_F_le adm hδ hd hx'
          _ ≤ δ * (4 * Real.exp (-(1 / 4) * x) * (2 * Real.cosh (x / 2))) :=
              mul_le_mul_of_nonneg_left (as_cosh_bound x) hδ.le
          _ = δ * (4 * Real.exp (-(1 / 4) * x)) * (2 * Real.cosh (x / 2)) := by ring
    _ = 16 * δ := by
        rw [integral_const_mul, integral_const_mul, as_integral_exp]
        ring

/-- Final arithmetic. -/
private lemma as_arith {r1 r2 L γ p ε Is Ic IF d : ℝ} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hε : 0 < ε)
    (hs : Is ≤ 8 * (ε / 24)) (hc : Ic ≤ 16 * (ε / 24))
    (hP : r1 * (p / 2) + (r1 + 2 * r2) * (γ + L) - (r1 + 2 * r2) * Is - r1 * Ic - 4 * IF ≤ d) :
    r1 * (L + γ + p / 2 - ε) + 2 * r2 * (L + γ - ε) - 4 * |IF| ≤ d := by
  have h1 := mul_le_mul_of_nonneg_left hs (add_nonneg hr1 (mul_nonneg zero_le_two hr2))
  have h2 := mul_le_mul_of_nonneg_left hc hr1
  have h3 := mul_nonneg hr2 hε.le
  have h4 := le_abs_self IF
  linarith

theorem ZetaData.asymptotic {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ D : ZetaData,
    D.r₁ * (Real.log (8 * π) + eulerMascheroniConstant + π / 2 - ε)
      + 2 * D.r₂ * (Real.log (8 * π) + eulerMascheroniConstant - ε) - C ≤ Real.log D.d := by
  have hδ : 0 < ε / 24 := by positivity
  obtain ⟨g, adm, hd⟩ := exists_admissible_small_deriv hδ
  refine ⟨4 * |∫ x in Set.Ioi (0 : ℝ), g.F x * Real.cosh (x / 2)|, fun D => ?_⟩
  have hs := as_sinh_integral adm hδ hd
  have hc := as_cosh_integral adm hδ hd
  have hP := D.poitou g adm
  unfold poitouBound at hP
  exact as_arith (Nat.cast_nonneg _) (Nat.cast_nonneg _) hε hs hc hP

end Odlyzko

