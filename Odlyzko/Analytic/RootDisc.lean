/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# From a bound on `log d` to a bound on the root discriminant
-/

namespace Odlyzko

theorem rootDisc_of_log_bound (P : ℕ → ℝ → Prop) (L : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (n : ℕ) (d : ℝ), 0 < n → 0 < d → P n d →
      n * (L - ε) - C ≤ Real.log d) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (d : ℝ), N ≤ n → 0 < n → 0 < d → P n d →
      Real.exp L - ε ≤ d ^ (1 / (n : ℝ)) := by
  intro ε hε
  have hE : 0 < Real.exp L := Real.exp_pos L
  obtain ⟨ε', hε', h7⟩ : ∃ ε' : ℝ, 0 < ε' ∧ Real.exp L * (2 * ε') = ε :=
    ⟨ε / (2 * Real.exp L), by positivity, by field_simp⟩
  obtain ⟨C, hC⟩ := h ε' hε'
  refine ⟨Nat.ceil (|C| / ε'), ?_⟩
  intro n d hNn hn hd hP
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hC n d hn hd hP
  have hCn : |C| / ε' ≤ n := Nat.ceil_le.mp hNn
  have hCn' : C ≤ n * ε' := by
    have habs : |C| ≤ n * ε' := by rwa [div_le_iff₀ hε'] at hCn
    exact (le_abs_self C).trans habs
  have h2 : (n : ℝ) * (L - 2 * ε') ≤ Real.log d := by linarith
  have h3 : L - 2 * ε' ≤ Real.log d * (1 / (n : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ hnR]
    linarith
  have h4 : Real.exp (L - 2 * ε') ≤ d ^ (1 / (n : ℝ)) := by
    rw [Real.rpow_def_of_pos hd]
    exact Real.exp_le_exp.mpr h3
  have h5 : Real.exp L - ε ≤ Real.exp (L - 2 * ε') := by
    have h6 : 1 - 2 * ε' ≤ Real.exp (-(2 * ε')) := by
      have := Real.add_one_le_exp (-(2 * ε'))
      linarith
    have h8 : Real.exp (L - 2 * ε') = Real.exp L * Real.exp (-(2 * ε')) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    rw [h8]
    have h9 := mul_le_mul_of_nonneg_left h6 hE.le
    linarith
  exact h5.trans h4

end Odlyzko
