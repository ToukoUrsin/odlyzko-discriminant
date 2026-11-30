/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# Special values of the digamma function
-/

namespace Odlyzko

open Real

private lemma complex_log_two : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  simp

private lemma cot_pi_quarter : Complex.cot ((Real.pi : ℂ) * (1 / 4)) = 1 := by
  have h : (Real.pi : ℂ) * (1 / 4) = ((Real.pi / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, ← Complex.tan_inv_eq_cot, ← Complex.ofReal_tan, Real.tan_pi_div_four]
  simp

private lemma digamma_one_quarter :
    Complex.digamma (1 / 4) =
      ((-eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 : ℝ) : ℂ) := by
  have h1 : Complex.digamma (1 - 1 / 4) =
      Complex.digamma (1 / 4) + (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (1 / 4)) := by
    apply Complex.digamma_one_sub
    intro n h
    have h2 : ((4 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
      push_cast
      rw [← h]
      norm_num
    have h3 : 4 * n = 1 := Int.cast_injective h2
    omega
  have h2 : Complex.digamma (2 * (1 / 4)) =
      (1 / 2) * (Complex.digamma (1 / 4) + Complex.digamma (1 / 4 + 1 / 2)) + Complex.log 2 := by
    apply Complex.digamma_two_mul
    intro m h
    have h' : ((1 / 2 : ℝ) : ℂ) = ((-(m : ℝ) : ℝ) : ℂ) := by
      push_cast
      rw [← h]
      norm_num
    have h'' : (1 / 2 : ℝ) = -(m : ℝ) := Complex.ofReal_injective h'
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  rw [show (2 : ℂ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 4 : ℂ) + 1 / 2 = 1 - 1 / 4 by norm_num, h1, cot_pi_quarter,
    Complex.digamma_one_half, complex_log_two] at h2
  push_cast
  linear_combination -h2

/-- Gauss: `ψ(1/4) = -γ - π/2 - 3 log 2`. -/
theorem digamma_one_quarter_re :
    (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re = -eulerMascheroniConstant - π / 2 - 3 * Real.log 2 := by
  have hc : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by simp
  rw [hc, digamma_one_quarter, Complex.ofReal_re]

theorem digamma_one_half_re :
    (Complex.digamma ((1 / 2 : ℝ) : ℂ)).re = -eulerMascheroniConstant - 2 * Real.log 2 := by
  have hc : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by simp
  have h : (-2 * ((Real.log 2 : ℝ) : ℂ) - (eulerMascheroniConstant : ℂ)) =
      ((-eulerMascheroniConstant - 2 * Real.log 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, Complex.digamma_one_half, complex_log_two, h, Complex.ofReal_re]

end Odlyzko

