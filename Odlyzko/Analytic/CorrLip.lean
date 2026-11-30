/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Defs

/-!
# Lipschitz-type bound for the autocorrelation near `0`
-/

namespace Odlyzko

open MeasureTheory

namespace ExpSum

variable (g : ExpSum)

/-! ### Helper lemmas -/

private theorem clip_expand (g₁ g₂ : ExpSum) (h₁ h₂ y : ℝ) :
    g₁.eval (y + h₁) * g₂.eval (y + h₂) =
      ∑ i, ∑ j, (g₁.a i * Real.exp (-(g₁.τ i * h₁)) * (g₂.a j * Real.exp (-(g₂.τ j * h₂)))) *
        Real.exp (-((g₁.τ i + g₂.τ j) * y)) := by
  unfold eval
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e1 : Real.exp (-(g₁.τ i * (y + h₁))) =
      Real.exp (-(g₁.τ i * h₁)) * Real.exp (-(g₁.τ i * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(g₂.τ j * (y + h₂))) =
      Real.exp (-(g₂.τ j * h₂)) * Real.exp (-(g₂.τ j * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((g₁.τ i + g₂.τ j) * y)) =
      Real.exp (-(g₁.τ i * y)) * Real.exp (-(g₂.τ j * y)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2, e3]; ring

private theorem clip_exp_integrable {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ => Real.exp (-(c * y))) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
  have e : (fun y : ℝ => Real.exp (-(c * y))) = fun y => Real.exp (-c * y) := by
    funext y; rw [neg_mul]
  rw [e]; exact h

private theorem clip_exp_integral {c : ℝ} (hc : 0 < c) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(c * y)) = 1 / c := by
  have h := integral_exp_mul_Ioi (a := -c) (by linarith) 0
  have e : (fun y : ℝ => Real.exp (-(c * y))) = fun y => Real.exp (-c * y) := by
    funext y; rw [neg_mul]
  rw [e, h, mul_zero, Real.exp_zero, neg_div_neg_eq]

private theorem clip_integrable (g₁ g₂ : ExpSum) (hτ₁ : ∀ i, 0 < g₁.τ i)
    (hτ₂ : ∀ i, 0 < g₂.τ i) (h₁ h₂ : ℝ) :
    IntegrableOn (fun y => g₁.eval (y + h₁) * g₂.eval (y + h₂)) (Set.Ioi 0) := by
  rw [show (fun y => g₁.eval (y + h₁) * g₂.eval (y + h₂)) = _ from
    funext fun y => clip_expand g₁ g₂ h₁ h₂ y]
  unfold IntegrableOn
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact Integrable.const_mul (clip_exp_integrable (add_pos (hτ₁ i) (hτ₂ j))) _

private theorem clip_integral (g₁ g₂ : ExpSum) (hτ₁ : ∀ i, 0 < g₁.τ i)
    (hτ₂ : ∀ i, 0 < g₂.τ i) (h₁ h₂ : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), g₁.eval (y + h₁) * g₂.eval (y + h₂) =
      ∑ i, ∑ j, (g₁.a i * Real.exp (-(g₁.τ i * h₁)) * (g₂.a j * Real.exp (-(g₂.τ j * h₂)))) /
        (g₁.τ i + g₂.τ j) := by
  rw [show (fun y => g₁.eval (y + h₁) * g₂.eval (y + h₂)) = _ from
    funext fun y => clip_expand g₁ g₂ h₁ h₂ y]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, clip_exp_integral (add_pos (hτ₁ i) (hτ₂ j))]
      ring
    · intro j _
      exact Integrable.const_mul (clip_exp_integrable (add_pos (hτ₁ i) (hτ₂ j))) _
  · intro i _
    exact integrable_finsetSum _ fun j _ =>
      Integrable.const_mul (clip_exp_integrable (add_pos (hτ₁ i) (hτ₂ j))) _

private theorem clip_integral0 (g₁ g₂ : ExpSum) (hτ₁ : ∀ i, 0 < g₁.τ i)
    (hτ₂ : ∀ i, 0 < g₂.τ i) (h : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), g₁.eval y * g₂.eval (y + h) =
      ∑ i, ∑ j, g₁.a i * g₂.a j * Real.exp (-(g₂.τ j * h)) / (g₁.τ i + g₂.τ j) := by
  have hI := clip_integral g₁ g₂ hτ₁ hτ₂ 0 h
  simp only [add_zero] at hI
  rw [hI]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_zero, neg_zero, Real.exp_zero]; ring

/-- Cauchy–Schwarz via the discriminant trick. -/
private theorem clip_cs {μ : Measure ℝ} {f k : ℝ → ℝ}
    (hff : Integrable (fun y => f y * f y) μ) (hkk : Integrable (fun y => k y * k y) μ)
    (hfk : Integrable (fun y => f y * k y) μ) :
    (∫ y, f y * k y ∂μ) ^ 2 ≤ (∫ y, f y * f y ∂μ) * ∫ y, k y * k y ∂μ := by
  have key : ∀ t : ℝ, 0 ≤ (∫ y, k y * k y ∂μ) * (t * t) + (2 * ∫ y, f y * k y ∂μ) * t
      + ∫ y, f y * f y ∂μ := by
    intro t
    have e : (fun y => (f y + t * k y) * (f y + t * k y)) =
        fun y => (f y * f y + (2 * t) * (f y * k y)) + (t * t) * (k y * k y) := by
      funext y; ring
    have i1 : Integrable (fun y => (2 * t) * (f y * k y)) μ := hfk.const_mul _
    have i2 : Integrable (fun y => (t * t) * (k y * k y)) μ := hkk.const_mul _
    have i3 : Integrable (fun y => f y * f y + (2 * t) * (f y * k y)) μ := hff.add i1
    have h2 : ∫ y, (f y + t * k y) * (f y + t * k y) ∂μ =
        (∫ y, k y * k y ∂μ) * (t * t) + (2 * ∫ y, f y * k y ∂μ) * t + ∫ y, f y * f y ∂μ := by
      rw [e, integral_add i3 i2, integral_add hff i1, integral_const_mul, integral_const_mul]
      ring
    rw [← h2]
    exact integral_nonneg fun y => mul_self_nonneg _
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith [hd]

private theorem clip_shift (k : ExpSum) (hτ : ∀ i, 0 < k.τ i) {h : ℝ} (hh : 0 ≤ h) :
    ∫ y in Set.Ioi (0 : ℝ), k.eval (y + h) * k.eval (y + h) ≤
      ∫ y in Set.Ioi (0 : ℝ), k.eval y * k.eval y := by
  have e : ∫ y in Set.Ioi (0 : ℝ), k.eval (y + h) * k.eval (y + h) =
      ∫ y in Set.Ioi h, k.eval y * k.eval y := by
    have := (measurePreserving_add_right (volume : Measure ℝ) h).setIntegral_preimage_emb
      (measurableEmbedding_addRight h) (fun y => k.eval y * k.eval y) (Set.Ioi h)
    simpa only [Set.preimage_add_const_Ioi, sub_self] using this
  rw [e]
  refine setIntegral_mono_set ?_ ?_ ?_
  · have := clip_integrable k k hτ hτ 0 0
    simpa only [add_zero] using this
  · exact Filter.Eventually.of_forall fun y => mul_self_nonneg _
  · exact Filter.Eventually.of_forall fun y hy => Set.Ioi_subset_Ioi hh hy

private theorem clip_cs_shift (g₁ g₂ : ExpSum) (hτ₁ : ∀ i, 0 < g₁.τ i)
    (hτ₂ : ∀ i, 0 < g₂.τ i) {h : ℝ} (hh : 0 ≤ h) :
    (∫ y in Set.Ioi (0 : ℝ), g₁.eval y * g₂.eval (y + h)) ^ 2 ≤
      (∫ y in Set.Ioi (0 : ℝ), g₂.eval y * g₂.eval y) *
        ∫ y in Set.Ioi (0 : ℝ), g₁.eval y * g₁.eval y := by
  have hff : IntegrableOn (fun y => g₁.eval y * g₁.eval y) (Set.Ioi 0) := by
    simpa only [add_zero] using clip_integrable g₁ g₁ hτ₁ hτ₁ 0 0
  have hkk : IntegrableOn (fun y => g₂.eval (y + h) * g₂.eval (y + h)) (Set.Ioi 0) :=
    clip_integrable g₂ g₂ hτ₂ hτ₂ h h
  have hfk : IntegrableOn (fun y => g₁.eval y * g₂.eval (y + h)) (Set.Ioi 0) := by
    simpa only [add_zero] using clip_integrable g₁ g₂ hτ₁ hτ₂ 0 h
  have h1 : (∫ y in Set.Ioi (0 : ℝ), g₁.eval y * g₂.eval (y + h)) ^ 2 ≤
      (∫ y in Set.Ioi (0 : ℝ), g₁.eval y * g₁.eval y) *
        ∫ y in Set.Ioi (0 : ℝ), g₂.eval (y + h) * g₂.eval (y + h) :=
    clip_cs (μ := volume.restrict (Set.Ioi 0)) (f := g₁.eval) (k := fun y => g₂.eval (y + h))
      hff hkk hfk
  have h2 := clip_shift g₂ hτ₂ hh
  have h3 : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), g₁.eval y * g₁.eval y :=
    integral_nonneg fun y => mul_self_nonneg _
  calc (∫ y in Set.Ioi (0 : ℝ), g₁.eval y * g₂.eval (y + h)) ^ 2
      ≤ (∫ y in Set.Ioi (0 : ℝ), g₁.eval y * g₁.eval y) *
        ∫ y in Set.Ioi (0 : ℝ), g₂.eval (y + h) * g₂.eval (y + h) := h1
    _ ≤ (∫ y in Set.Ioi (0 : ℝ), g₁.eval y * g₁.eval y) *
        ∫ y in Set.Ioi (0 : ℝ), g₂.eval y * g₂.eval y := mul_le_mul_of_nonneg_left h2 h3
    _ = _ := mul_comm _ _

/-- Closed form of the autocorrelation as a function of the shift (no absolute value). -/
private noncomputable def clipΦ (g : ExpSum) (u : ℝ) : ℝ :=
  ∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * u)) / (g.τ i + g.τ j)

private theorem clip_corr_eq (g : ExpSum) (hτ : ∀ i, 0 < g.τ i) (x : ℝ) :
    g.corr x = clipΦ g |x| := by
  unfold corr
  exact clip_integral0 g g hτ hτ |x|

private theorem clip_hasDerivAt (g : ExpSum) (hτ : ∀ i, 0 < g.τ i) (u : ℝ) :
    HasDerivAt (clipΦ g) (∫ y in Set.Ioi (0 : ℝ), g.eval y * g.derivSum.eval (y + u)) u := by
  have hI : ∫ y in Set.Ioi (0 : ℝ), g.eval y * g.derivSum.eval (y + u) =
      ∑ i : Fin g.n, ∑ j : Fin g.n,
        g.a i * g.a j * (Real.exp (-(g.τ j * u)) * (-(g.τ j * 1))) / (g.τ i + g.τ j) := by
    rw [clip_integral0 g g.derivSum hτ hτ u]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show g.a i * (-(g.τ j) * g.a j) * Real.exp (-(g.τ j * u)) / (g.τ i + g.τ j) = _
    ring
  rw [hI]
  show HasDerivAt (fun v : ℝ => ∑ i : Fin g.n, ∑ j : Fin g.n,
    g.a i * g.a j * Real.exp (-(g.τ j * v)) / (g.τ i + g.τ j)) _ u
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  have hd : HasDerivAt (fun v : ℝ => Real.exp (-(g.τ j * v)))
      (Real.exp (-(g.τ j * u)) * (-(g.τ j * 1))) u :=
    (((hasDerivAt_id u).const_mul (g.τ j)).neg).exp
  exact (hd.const_mul (g.a i * g.a j)).div_const (g.τ i + g.τ j)

/-! ### Main statements -/

/-- Cauchy–Schwarz: `corr x ≤ corr 0`. -/
theorem corr_le_corr_zero (hτ : ∀ i, 0 < g.τ i) (x : ℝ) : g.corr x ≤ g.corr 0 := by
  have h0 : g.corr 0 = ∫ y in Set.Ioi (0 : ℝ), g.eval y * g.eval y := by
    unfold corr; simp only [abs_zero, add_zero]
  have h1 := clip_cs_shift g g hτ hτ (abs_nonneg x)
  have h3 : 0 ≤ g.corr 0 := by
    rw [h0]; exact integral_nonneg fun y => mul_self_nonneg _
  have h4 : g.corr x ^ 2 ≤ g.corr 0 ^ 2 := by
    rw [sq (g.corr 0), h0]; exact h1
  exact le_of_sq_le_sq h4 h3

/-- `corr 0 - corr x ≤ |x| ‖g'‖₂ ‖g‖₂`. -/
theorem corr_zero_sub_corr_le (hτ : ∀ i, 0 < g.τ i) (x : ℝ) :
    g.corr 0 - g.corr x ≤ |x| * Real.sqrt (g.derivSum.corr 0 * g.corr 0) := by
  have hτ' : ∀ i, 0 < g.derivSum.τ i := hτ
  have h0 : g.corr 0 = ∫ y in Set.Ioi (0 : ℝ), g.eval y * g.eval y := by
    unfold corr; simp only [abs_zero, add_zero]
  have hd0 : g.derivSum.corr 0 =
      ∫ y in Set.Ioi (0 : ℝ), g.derivSum.eval y * g.derivSum.eval y := by
    unfold corr; simp only [abs_zero, add_zero]
  have hx : g.corr x = clipΦ g |x| := clip_corr_eq g hτ x
  have hz : g.corr 0 = clipΦ g 0 := by
    have := clip_corr_eq g hτ 0
    rwa [abs_zero] at this
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.sqrt (g.derivSum.corr 0 * g.corr 0) := ⟨_, rfl⟩
  rw [← hC]
  have hbound : ∀ u : ℝ, 0 ≤ u →
      -C ≤ ∫ y in Set.Ioi (0 : ℝ), g.eval y * g.derivSum.eval (y + u) := by
    intro u hu
    have h1 := clip_cs_shift g g.derivSum hτ hτ' hu
    have h2 : (∫ y in Set.Ioi (0 : ℝ), g.eval y * g.derivSum.eval (y + u)) ^ 2 ≤
        g.derivSum.corr 0 * g.corr 0 := by
      rw [hd0, h0]; exact h1
    rw [hC]
    exact (abs_le.mp (Real.abs_le_sqrt h2)).1
  have hderiv : ∀ u : ℝ, HasDerivAt (clipΦ g)
      (∫ y in Set.Ioi (0 : ℝ), g.eval y * g.derivSum.eval (y + u)) u :=
    fun u => clip_hasDerivAt g hτ u
  have hmv := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv (f := clipΦ g) (C := -C)
    (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
    (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [interior_Ici] at hu
      rw [(hderiv u).deriv]
      exact hbound u (le_of_lt hu))
    0 (Set.mem_Ici.mpr le_rfl) |x| (Set.mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
  have e : -C * (|x| - 0) = -(|x| * C) := by ring
  rw [e] at hmv
  linarith [hmv, hx, hz]

end ExpSum

end Odlyzko
