/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Defs

/-!
# Basic facts on the autocorrelation of an exponential sum
-/

namespace Odlyzko

open MeasureTheory

namespace ExpSum

variable (g : ExpSum)

/-! ### Helper lemmas -/

private theorem integrableOn_exp_neg_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => Real.exp (-(c * y))) (volume.restrict (Set.Ioi 0)) := by
  have h : Integrable (fun y : ℝ => Real.exp (-c * y)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
  simpa only [neg_mul] using h

private theorem integral_exp_neg_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(c * y)) = 1 / c := by
  have h : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y) = -Real.exp (-c * 0) / -c :=
    integral_exp_mul_Ioi (a := -c) (by linarith) 0
  have h2 : -Real.exp (-c * 0) / -c = 1 / c := by
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  rw [← h2, ← h]
  simp only [neg_mul]

private theorem eval_mul_eval_shift (y x : ℝ) :
    g.eval y * g.eval (y + |x|) =
      ∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |x|)) *
        Real.exp (-((g.τ i + g.τ j) * y)) := by
  show (∑ i, g.a i * Real.exp (-(g.τ i * y))) * (∑ j, g.a j * Real.exp (-(g.τ j * (y + |x|)))) = _
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : Real.exp (-(g.τ i * y)) * Real.exp (-(g.τ j * (y + |x|))) =
      Real.exp (-(g.τ j * |x|)) * Real.exp (-((g.τ i + g.τ j) * y)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc g.a i * Real.exp (-(g.τ i * y)) * (g.a j * Real.exp (-(g.τ j * (y + |x|))))
      = g.a i * g.a j * (Real.exp (-(g.τ i * y)) * Real.exp (-(g.τ j * (y + |x|)))) := by ring
    _ = g.a i * g.a j * Real.exp (-(g.τ j * |x|)) * Real.exp (-((g.τ i + g.τ j) * y)) := by
        rw [h]; ring

private theorem integrable_term (hτ : ∀ i, 0 < g.τ i) (x : ℝ) (i j : Fin g.n) :
    Integrable (fun y : ℝ => g.a i * g.a j * Real.exp (-(g.τ j * |x|)) *
      Real.exp (-((g.τ i + g.τ j) * y))) (volume.restrict (Set.Ioi 0)) :=
  Integrable.const_mul (integrableOn_exp_neg_mul_Ioi_zero (add_pos (hτ i) (hτ j))) _

private theorem integrable_term_sum (hτ : ∀ i, 0 < g.τ i) (x : ℝ) (i : Fin g.n) :
    Integrable (fun y : ℝ => ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |x|)) *
      Real.exp (-((g.τ i + g.τ j) * y))) (volume.restrict (Set.Ioi 0)) :=
  MeasureTheory.integrable_finsetSum _ fun j _ => g.integrable_term hτ x i j

private theorem integral_term (hτ : ∀ i, 0 < g.τ i) (x : ℝ) (i j : Fin g.n) :
    ∫ y in Set.Ioi (0 : ℝ), g.a i * g.a j * Real.exp (-(g.τ j * |x|)) *
      Real.exp (-((g.τ i + g.τ j) * y)) =
      g.a i * g.a j * Real.exp (-(g.τ j * |x|)) / (g.τ i + g.τ j) := by
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_mul_Ioi_zero (add_pos (hτ i) (hτ j))]
  ring

/-! ### Main statements -/

theorem continuous_eval : Continuous g.eval := by
  show Continuous fun y : ℝ => ∑ i, g.a i * Real.exp (-(g.τ i * y))
  exact continuous_finsetSum _ fun i _ => by fun_prop

theorem integrableOn_eval_mul (hτ : ∀ i, 0 < g.τ i) (x : ℝ) :
    IntegrableOn (fun y => g.eval y * g.eval (y + |x|)) (Set.Ioi 0) := by
  have h : (fun y => g.eval y * g.eval (y + |x|)) = fun y : ℝ =>
      ∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |x|)) *
        Real.exp (-((g.τ i + g.τ j) * y)) :=
    funext fun y => g.eval_mul_eval_shift y x
  rw [h]
  show Integrable _ (volume.restrict (Set.Ioi 0))
  exact MeasureTheory.integrable_finsetSum _ fun i _ => g.integrable_term_sum hτ x i

theorem corr_eq_corrSum (hτ : ∀ i, 0 < g.τ i) (x : ℝ) : g.corr x = g.corrSum x := by
  calc g.corr x
      = ∫ y in Set.Ioi (0 : ℝ), ∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |x|)) *
          Real.exp (-((g.τ i + g.τ j) * y)) := by
        show ∫ y in Set.Ioi (0 : ℝ), g.eval y * g.eval (y + |x|) = _
        congr 1
        exact funext fun y => g.eval_mul_eval_shift y x
    _ = ∑ i, ∫ y in Set.Ioi (0 : ℝ), ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |x|)) *
          Real.exp (-((g.τ i + g.τ j) * y)) :=
        MeasureTheory.integral_finsetSum _ fun i _ => g.integrable_term_sum hτ x i
    _ = ∑ i, ∑ j, ∫ y in Set.Ioi (0 : ℝ), g.a i * g.a j * Real.exp (-(g.τ j * |x|)) *
          Real.exp (-((g.τ i + g.τ j) * y)) :=
        Finset.sum_congr rfl fun i _ =>
          MeasureTheory.integral_finsetSum _ fun j _ => g.integrable_term hτ x i j
    _ = ∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |x|)) / (g.τ i + g.τ j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          g.integral_term hτ x i j
    _ = g.corrSum x := rfl

theorem corr_abs (x : ℝ) : g.corr |x| = g.corr x := by
  show ∫ y in Set.Ioi (0 : ℝ), g.eval y * g.eval (y + |(|x|)|) =
    ∫ y in Set.Ioi (0 : ℝ), g.eval y * g.eval (y + |x|)
  rw [abs_abs]

theorem continuous_corrSum : Continuous g.corrSum := by
  show Continuous fun x : ℝ =>
    ∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |x|)) / (g.τ i + g.τ j)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by fun_prop

theorem corrSum_bound {μ : ℝ} (hμ : ∀ i, μ ≤ g.τ i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |g.corrSum x| ≤ C * Real.exp (-(μ * |x|)) := by
  refine ⟨∑ i, ∑ j, |g.a i * g.a j / (g.τ i + g.τ j)|,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _, fun x => ?_⟩
  show |∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |x|)) / (g.τ i + g.τ j)| ≤ _
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 : g.a i * g.a j * Real.exp (-(g.τ j * |x|)) / (g.τ i + g.τ j) =
      g.a i * g.a j / (g.τ i + g.τ j) * Real.exp (-(g.τ j * |x|)) := by ring
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  have h2 : μ * |x| ≤ g.τ j * |x| := mul_le_mul_of_nonneg_right (hμ j) (abs_nonneg x)
  linarith

theorem quad_const (c : ℝ) : g.quad (fun _ => c) = 2 * c * g.corrSum 0 := by
  show ∑ i, ∑ j, g.a i * g.a j * (c + c) / (g.τ i + g.τ j) =
    2 * c * ∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |(0 : ℝ)|)) / (g.τ i + g.τ j)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [abs_zero, mul_zero, neg_zero, Real.exp_zero]
  ring

theorem quad_exp {x : ℝ} (hx : 0 ≤ x) :
    g.quad (fun t => Real.exp (-(t * x))) = 2 * g.corrSum x := by
  show ∑ i, ∑ j, g.a i * g.a j * (Real.exp (-(g.τ i * x)) + Real.exp (-(g.τ j * x))) /
      (g.τ i + g.τ j) =
    2 * ∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |x|)) / (g.τ i + g.τ j)
  rw [abs_of_nonneg hx]
  have h1 : ∀ i j, g.a i * g.a j * (Real.exp (-(g.τ i * x)) + Real.exp (-(g.τ j * x))) /
      (g.τ i + g.τ j) =
      g.a j * g.a i * Real.exp (-(g.τ i * x)) / (g.τ j + g.τ i) +
        g.a i * g.a j * Real.exp (-(g.τ j * x)) / (g.τ i + g.τ j) := by
    intro i j
    rw [add_comm (g.τ j) (g.τ i)]
    ring
  have hs : ∑ i, ∑ j, g.a j * g.a i * Real.exp (-(g.τ i * x)) / (g.τ j + g.τ i) =
      ∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * x)) / (g.τ i + g.τ j) :=
    Finset.sum_comm
  simp only [h1, Finset.sum_add_distrib]
  rw [hs]
  ring

theorem corr_nonneg (hg : ∀ y : ℝ, 0 ≤ y → 0 ≤ g.eval y) (x : ℝ) : 0 ≤ g.corr x := by
  show 0 ≤ ∫ y in Set.Ioi (0 : ℝ), g.eval y * g.eval (y + |x|)
  exact setIntegral_nonneg measurableSet_Ioi fun y hy =>
    mul_nonneg (hg y (le_of_lt hy)) (hg _ (add_nonneg (le_of_lt hy) (abs_nonneg x)))

end ExpSum

end Odlyzko
