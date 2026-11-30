/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Defs

/-!
# Laplace transform of the autocorrelation
-/

namespace Odlyzko

open MeasureTheory

namespace ExpSum

variable (g : ExpSum)

/-- On `x > 0`, `e^{-cx} corrSum(x)` is a finite sum of decaying exponentials. -/
theorem exp_mul_corrSum_eq_sum (c x : ℝ) (hx : 0 < x) :
    Real.exp (-(c * x)) * g.corrSum x =
      ∑ i, ∑ j, g.a i * g.a j / (g.τ i + g.τ j) * Real.exp (-(c + g.τ j) * x) := by
  unfold corrSum
  rw [abs_of_pos hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Real.exp (-(c + g.τ j) * x) = Real.exp (-(c * x)) * Real.exp (-(g.τ j * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h]; ring

theorem integrable_const_mul_exp_Ioi (k c t : ℝ) (h : 0 < c + t) :
    Integrable (fun x : ℝ => k * Real.exp (-(c + t) * x)) (volume.restrict (Set.Ioi 0)) :=
  Integrable.const_mul (exp_neg_integrableOn_Ioi 0 h) k

theorem integrableOn_exp_mul_corrSum_sum (c : ℝ) (hc : ∀ i, 0 < c + g.τ i) :
    IntegrableOn (fun x : ℝ =>
      ∑ i, ∑ j, g.a i * g.a j / (g.τ i + g.τ j) * Real.exp (-(c + g.τ j) * x)) (Set.Ioi 0) := by
  unfold IntegrableOn
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  exact integrable_const_mul_exp_Ioi _ c (g.τ j) (hc j)

theorem integrableOn_exp_mul_corrSum (c : ℝ) (hc : ∀ i, 0 < c + g.τ i) :
    IntegrableOn (fun x => Real.exp (-(c * x)) * g.corrSum x) (Set.Ioi 0) :=
  (g.integrableOn_exp_mul_corrSum_sum c hc).congr_fun
    (fun x hx => (g.exp_mul_corrSum_eq_sum c x (Set.mem_Ioi.mp hx)).symm) measurableSet_Ioi

theorem integral_exp_mul_corrSum (c : ℝ) (hc : ∀ i, 0 < c + g.τ i) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(c * x)) * g.corrSum x =
      ∑ i, ∑ j, g.a i * g.a j / (g.τ i + g.τ j) * (1 / (c + g.τ j)) := by
  rw [setIntegral_congr_fun (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (fun x hx => g.exp_mul_corrSum_eq_sum c x (Set.mem_Ioi.mp hx))]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    fun j _ => integrable_const_mul_exp_Ioi _ c (g.τ j) (hc j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_const_mul_exp_Ioi _ c (g.τ j) (hc j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (a := -(c + g.τ j)) (by linarith [hc j]) 0,
    mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- `Q[t ↦ 1/(c+t)] = 2 ∫₀^∞ e^{-cx} corr(x) dx`. -/
theorem quad_inv_add (hτ : ∀ i, 0 < g.τ i) (c : ℝ) (hc : ∀ i, 0 < c + g.τ i) :
    g.quad (fun t => 1 / (c + t)) =
      2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(c * x)) * g.corrSum x := by
  rw [g.integral_exp_mul_corrSum c hc]
  have hS1 : ∑ i, ∑ j, g.a i * g.a j / (g.τ i + g.τ j) * (1 / (c + g.τ i)) =
      ∑ i, ∑ j, g.a i * g.a j / (g.τ i + g.τ j) * (1 / (c + g.τ j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (g.τ j) (g.τ i)]; ring
  have hq : g.quad (fun t => 1 / (c + t)) =
      (∑ i, ∑ j, g.a i * g.a j / (g.τ i + g.τ j) * (1 / (c + g.τ i))) +
      ∑ i, ∑ j, g.a i * g.a j / (g.τ i + g.τ j) * (1 / (c + g.τ j)) := by
    simp only [quad]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hq, hS1]; ring

end ExpSum

end Odlyzko
