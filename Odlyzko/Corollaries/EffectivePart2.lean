/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Analytic.Poitou
import Odlyzko.Analytic.CorrLip

/-!
# Second-order control of the autocorrelation, and the two kernel integrals

For an exponential sum g with g(0) = 0 (and positive rates),
corr 0 - corr x ≤ x² / 2 * ∫ g'².
Consequently, if g is admissible, g(0) = 0 and ∫ g'² ≤ ε ∫ g², then
∫₀^∞ (1 - F) / (2 sinh (x/2)) ≤ (17/2) ε and ∫₀^∞ (1 - F) / (2 cosh (x/2)) ≤ 8 ε.
-/

namespace Odlyzko

namespace Eff

open MeasureTheory Real

/-- The double exponential sum t ↦ ∑ᵢ ∑ⱼ c i j e^{-τⱼ t}. -/
noncomputable def dsum (g : ExpSum) (c : Fin g.n → Fin g.n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * Real.exp (-(g.τ j * t))

lemma hasDerivAt_dsum (g : ExpSum) (c : Fin g.n → Fin g.n → ℝ) (t : ℝ) :
    HasDerivAt (dsum g c) (dsum g (fun i j => -(g.τ j) * c i j) t) t := by
  show HasDerivAt (fun t => ∑ i, ∑ j, c i j * Real.exp (-(g.τ j * t)))
    (∑ i, ∑ j, -(g.τ j) * c i j * Real.exp (-(g.τ j * t))) t
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have h1 : HasDerivAt (fun t : ℝ => -(g.τ j * t)) (-(g.τ j)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (g.τ j)).fun_neg
  exact (h1.exp.const_mul (c i j)).congr_deriv (by ring)

lemma continuous_dsum (g : ExpSum) (c : Fin g.n → Fin g.n → ℝ) : Continuous (dsum g c) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_dsum g c t).continuousAt

lemma differentiable_dsum (g : ExpSum) (c : Fin g.n → Fin g.n → ℝ) :
    Differentiable ℝ (dsum g c) := fun t => (hasDerivAt_dsum g c t).differentiableAt

/-- The coefficients of the autocorrelation. -/
noncomputable def c0 (g : ExpSum) (i j : Fin g.n) : ℝ := g.a i * g.a j / (g.τ i + g.τ j)

lemma corr_eq_dsum (g : ExpSum) (hτ : ∀ i, 0 < g.τ i) {t : ℝ} (ht : 0 ≤ t) :
    g.corr t = dsum g (c0 g) t := by
  rw [g.corr_eq_corrSum hτ]
  unfold ExpSum.corrSum dsum c0
  rw [abs_of_nonneg ht]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dsum_c1_zero (g : ExpSum) (hτ : ∀ i, 0 < g.τ i) (h0 : ∑ i, g.a i = 0) :
    dsum g (fun i j => -(g.τ j) * c0 g i j) 0 = 0 := by
  have hS : ∀ c : Fin g.n → Fin g.n → ℝ, dsum g c 0 = ∑ i, ∑ j, c i j := by
    intro c; simp [dsum]
  rw [hS]
  have h1 : ∑ i, ∑ j, -(g.τ j) * c0 g i j = ∑ i, ∑ j, -(g.τ i) * c0 g i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold c0
    rw [add_comm (g.τ j), mul_comm (g.a j)]
  have h2 : (∑ i, ∑ j, -(g.τ j) * c0 g i j) + (∑ i, ∑ j, -(g.τ i) * c0 g i j)
      = -((∑ i, g.a i) * ∑ j, g.a j) := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpos : g.τ i + g.τ j ≠ 0 := (add_pos (hτ i) (hτ j)).ne'
    unfold c0
    field_simp
    ring
  rw [h0, zero_mul, neg_zero, ← h1] at h2
  linarith

lemma dsum_c2_eq (g : ExpSum) (hτ : ∀ i, 0 < g.τ i) (h0 : ∑ i, g.a i = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    dsum g (fun i j => -(g.τ j) * (-(g.τ j) * c0 g i j)) t = -(g.derivSum.corr t) := by
  have hτ' : ∀ i, 0 < g.derivSum.τ i := hτ
  rw [g.derivSum.corr_eq_corrSum hτ']
  have key : dsum g (fun i j => -(g.τ j) * (-(g.τ j) * c0 g i j)) t + g.derivSum.corrSum t
      = (∑ i, g.a i) * ∑ j, g.τ j * g.a j * Real.exp (-(g.τ j * t)) := by
    unfold dsum ExpSum.corrSum
    rw [abs_of_nonneg ht]
    show (∑ i : Fin g.n, ∑ j : Fin g.n, -(g.τ j) * (-(g.τ j) * c0 g i j)
          * Real.exp (-(g.τ j * t)))
        + (∑ i : Fin g.n, ∑ j : Fin g.n, (-(g.τ i) * g.a i) * (-(g.τ j) * g.a j)
          * Real.exp (-(g.τ j * t)) / (g.τ i + g.τ j)) = _
    rw [← Finset.sum_add_distrib, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpos : g.τ i + g.τ j ≠ 0 := (add_pos (hτ i) (hτ j)).ne'
    unfold c0
    field_simp
    ring
  rw [h0, zero_mul] at key
  linarith

/-- Second-order bound: if g(0) = 0 then corr 0 - corr x ≤ x²/2 ∫ g'². -/
theorem corr_second_order (g : ExpSum) (hτ : ∀ i, 0 < g.τ i) (h0 : g.eval 0 = 0) (x : ℝ) :
    g.corr 0 - g.corr x ≤ x ^ 2 / 2 * g.derivSum.corr 0 := by
  have ha : ∑ i, g.a i = 0 := by
    have : g.eval 0 = ∑ i, g.a i := by simp [ExpSum.eval]
    rw [← this]; exact h0
  have hτ' : ∀ i, 0 < g.derivSum.τ i := hτ
  set Dd := g.derivSum.corr 0 with hDd
  -- first derivative
  have hχ1 : ∀ t : ℝ, HasDerivAt (fun t => dsum g (fun i j => -(g.τ j) * c0 g i j) t + Dd * t)
      (dsum g (fun i j => -(g.τ j) * (-(g.τ j) * c0 g i j)) t + Dd) t := by
    intro t
    have := (hasDerivAt_dsum g (fun i j => -(g.τ j) * c0 g i j) t).fun_add
      ((hasDerivAt_id' t).const_mul Dd)
    exact this.congr_deriv (by rw [mul_one])
  have hmono1 : MonotoneOn (fun t => dsum g (fun i j => -(g.τ j) * c0 g i j) t + Dd * t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_dsum g (fun i j => -(g.τ j) * c0 g i j)).add (continuous_const.mul continuous_id)).continuousOn
    · exact fun t _ => (hχ1 t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hχ1 t).deriv]
      have h2 : dsum g (fun i j => -(g.τ j) * (-(g.τ j) * c0 g i j)) t = -(g.derivSum.corr t) := dsum_c2_eq g hτ ha (le_of_lt ht)
      have h3 := g.derivSum.corr_le_corr_zero hτ' t
      rw [h2]
      linarith
  have hpos1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ dsum g (fun i j => -(g.τ j) * c0 g i j) t + Dd * t := by
    intro t ht
    have := hmono1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [mul_zero, add_zero] at this
    rw [dsum_c1_zero g hτ ha] at this
    exact this
  have hχ : ∀ t : ℝ, HasDerivAt (fun t => dsum g (c0 g) t + Dd * t ^ 2 / 2)
      (dsum g (fun i j => -(g.τ j) * c0 g i j) t + Dd * t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Dd * t ^ 2 / 2) (Dd * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul Dd).div_const 2
      refine this.congr_deriv ?_
      simp; ring
    exact (hasDerivAt_dsum g (c0 g) t).fun_add h1
  have hmono : MonotoneOn (fun t => dsum g (c0 g) t + Dd * t ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact continuous_iff_continuousAt.mpr (fun t => (hχ t).continuousAt) |>.continuousOn
    · exact fun t _ => (hχ t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hχ t).deriv]
      exact hpos1 t (le_of_lt ht)
  have hx := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
  simp only at hx
  rw [← corr_eq_dsum g hτ le_rfl, ← corr_eq_dsum g hτ (abs_nonneg x), g.corr_abs, sq_abs] at hx
  norm_num at hx
  linarith

/-- 1 - F x ≤ ε x² / 2 when g(0) = 0 and ∫ g'² ≤ ε ∫ g². -/
lemma one_sub_F_le_sq {g : ExpSum} (adm : Admissible g) (h0 : g.eval 0 = 0) {ε : ℝ}
    (hd : g.derivSum.corr 0 ≤ ε * g.corr 0) (x : ℝ) : 1 - g.F x ≤ ε / 2 * x ^ 2 := by
  have hτ : ∀ i, 0 < g.τ i := fun i => lt_trans (by norm_num) (adm.half_lt i)
  have hc := adm.corr_pos
  have h1 := corr_second_order g hτ h0 x
  have h2 : g.corr 0 - g.corr x ≤ x ^ 2 / 2 * (ε * g.corr 0) :=
    h1.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have h4 : 1 - g.F x = (g.corr 0 - g.corr x) / g.corr 0 := by
    unfold ExpSum.F
    field_simp
  rw [h4, div_le_iff₀ hc]
  linarith

/-- x² ≤ (x² e^{-x/2} + x e^{-x}) (2 sinh (x/2)) for x > 0. -/
lemma sinh_kernel_bound {x : ℝ} (hx : 0 < x) :
    x ^ 2 ≤ (x ^ 2 * Real.exp (-(1 / 2 * x)) + x * Real.exp (-(1 * x)))
      * (2 * Real.sinh (x / 2)) := by
  have hE : Real.exp (x / 2) * Real.exp (-(1 / 2 * x)) = 1 := by
    rw [← Real.exp_add, show x / 2 + -(1 / 2 * x) = 0 by ring, Real.exp_zero]
  have hE2 : Real.exp (-(1 * x)) = Real.exp (-(1 / 2 * x)) * Real.exp (-(1 / 2 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs : 2 * Real.sinh (x / 2) = Real.exp (x / 2) - Real.exp (-(1 / 2 * x)) := by
    rw [Real.sinh_eq, show -(x / 2) = -(1 / 2 * x) by ring]; ring
  have hsx : x ≤ 2 * Real.sinh (x / 2) := by
    have := Real.self_le_sinh_iff.mpr (show 0 ≤ x / 2 by positivity)
    linarith
  rw [hE2]
  rw [hs] at hsx ⊢
  have hp := Real.exp_pos (-(1 / 2 * x))
  generalize Real.exp (x / 2) = E at *
  generalize Real.exp (-(1 / 2 * x)) = E' at *
  have h1 : (x ^ 2 * E' + x * (E' * E')) * (E - E')
      = x ^ 2 * (E * E') - x ^ 2 * E' ^ 2 + x * E' ^ 2 * (E - E') := by ring
  rw [h1, hE]
  have h2 : x * E' ^ 2 * x ≤ x * E' ^ 2 * (E - E') :=
    mul_le_mul_of_nonneg_left hsx (by positivity)
  nlinarith

/-- x² ≤ x² e^{-x/2} (2 cosh (x/2)). -/
lemma cosh_kernel_bound (x : ℝ) :
    x ^ 2 ≤ x ^ 2 * Real.exp (-(1 / 2 * x)) * (2 * Real.cosh (x / 2)) := by
  have hE : Real.exp (x / 2) * Real.exp (-(1 / 2 * x)) = 1 := by
    rw [← Real.exp_add, show x / 2 + -(1 / 2 * x) = 0 by ring, Real.exp_zero]
  have hs : 2 * Real.cosh (x / 2) = Real.exp (x / 2) + Real.exp (-(1 / 2 * x)) := by
    rw [Real.cosh_eq, show -(x / 2) = -(1 / 2 * x) by ring]; ring
  rw [hs]
  have hp := Real.exp_pos (-(1 / 2 * x))
  generalize Real.exp (x / 2) = E at *
  generalize Real.exp (-(1 / 2 * x)) = E' at *
  have h1 : x ^ 2 * E' * (E + E') = x ^ 2 * (E * E') + x ^ 2 * E' ^ 2 := by ring
  rw [h1, hE]
  nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg E')]

lemma integral_sq_exp : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(1 / 2 * x)) = 16 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := 1 / 2) (by norm_num)
    (by norm_num)
  have e : ∀ t : ℝ, t ^ ((3 : ℝ) - 1) = t ^ 2 := by
    intro t
    rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  simp only [e] at h
  rw [h, show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  rw [show ((2 : ℕ) : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num [Nat.factorial]

lemma integral_id_exp : ∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(1 * x)) = 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num)
    (by norm_num)
  have e : ∀ t : ℝ, t ^ ((2 : ℝ) - 1) = t := by
    intro t
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  simp only [e] at h
  rw [h, show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num

lemma integrableOn_sq_exp :
    IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2 * x))) (Set.Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [integral_sq_exp]; norm_num)

lemma integrableOn_id_exp :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(1 * x))) (Set.Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [integral_id_exp]; norm_num)

theorem sinh_integral_le {g : ExpSum} (adm : Admissible g) (h0 : g.eval 0 = 0) {ε : ℝ}
    (hε : 0 ≤ ε) (hd : g.derivSum.corr 0 ≤ ε * g.corr 0) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.sinh (x / 2)) ≤ 17 / 2 * ε := by
  have hI : IntegrableOn (fun x : ℝ => ε / 2 *
      (x ^ 2 * Real.exp (-(1 / 2 * x)) + x * Real.exp (-(1 * x)))) (Set.Ioi 0) :=
    Integrable.const_mul (Integrable.add integrableOn_sq_exp integrableOn_id_exp) _
  calc ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.sinh (x / 2))
      ≤ ∫ x in Set.Ioi (0 : ℝ), ε / 2 *
          (x ^ 2 * Real.exp (-(1 / 2 * x)) + x * Real.exp (-(1 * x))) := by
        refine setIntegral_mono_on (integrableOn_poitou_sinh g adm) hI measurableSet_Ioi ?_
        intro x hx
        have hx' : 0 < x := hx
        have hs : 0 < 2 * Real.sinh (x / 2) := by
          have := Real.sinh_pos_iff.mpr (half_pos hx')
          linarith
        rw [div_le_iff₀ hs]
        calc 1 - g.F x ≤ ε / 2 * x ^ 2 := one_sub_F_le_sq adm h0 hd x
          _ ≤ ε / 2 * ((x ^ 2 * Real.exp (-(1 / 2 * x)) + x * Real.exp (-(1 * x)))
                * (2 * Real.sinh (x / 2))) :=
              mul_le_mul_of_nonneg_left (sinh_kernel_bound hx') (by positivity)
          _ = _ := by ring
    _ = 17 / 2 * ε := by
        rw [integral_const_mul, integral_add integrableOn_sq_exp integrableOn_id_exp,
          integral_sq_exp, integral_id_exp]
        ring

theorem cosh_integral_le {g : ExpSum} (adm : Admissible g) (h0 : g.eval 0 = 0) {ε : ℝ}
    (hε : 0 ≤ ε) (hd : g.derivSum.corr 0 ≤ ε * g.corr 0) :
    ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.cosh (x / 2)) ≤ 8 * ε := by
  have hI : IntegrableOn (fun x : ℝ => ε / 2 * (x ^ 2 * Real.exp (-(1 / 2 * x))))
      (Set.Ioi 0) := Integrable.const_mul integrableOn_sq_exp _
  calc ∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.cosh (x / 2))
      ≤ ∫ x in Set.Ioi (0 : ℝ), ε / 2 * (x ^ 2 * Real.exp (-(1 / 2 * x))) := by
        refine setIntegral_mono_on (integrableOn_poitou_cosh g adm) hI measurableSet_Ioi ?_
        intro x hx
        have hs : 0 < 2 * Real.cosh (x / 2) := by
          have := Real.cosh_pos (x / 2)
          linarith
        rw [div_le_iff₀ hs]
        calc 1 - g.F x ≤ ε / 2 * x ^ 2 := one_sub_F_le_sq adm h0 hd x
          _ ≤ ε / 2 * (x ^ 2 * Real.exp (-(1 / 2 * x)) * (2 * Real.cosh (x / 2))) :=
              mul_le_mul_of_nonneg_left (cosh_kernel_bound x) (by positivity)
          _ = _ := by ring
    _ = 8 * ε := by
        rw [integral_const_mul, integral_sq_exp]
        ring

end Eff

end Odlyzko
