/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Main
import Odlyzko.Corollaries.Numeric

/-!
# Numerical form of the Odlyzko–Serre bounds
-/

namespace Odlyzko

open NumberField Module Real

/-- Totally real number fields of large degree have root discriminant `> 215.3`. -/
theorem totallyReal_rootDiscr_gt :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], N ≤ finrank ℚ K →
      (215.3 : ℝ) < ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) := by
  have hc := totallyReal_const_gt
  obtain ⟨N, hN⟩ := totallyReal_rootDiscr_asymptotic
    (ε := (8 * π * Real.exp (eulerMascheroniConstant + π / 2) - 215.3) / 2) (by linarith)
  refine ⟨N, fun K _ _ _ hK => ?_⟩
  have h := hN K hK
  linarith

/-- CM fields of large degree have root discriminant `> 44.7`. -/
theorem cm_rootDiscr_gt :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K], N ≤ finrank ℚ K →
      (44.7 : ℝ) < ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) := by
  have hc := cm_const_gt
  obtain ⟨N, hN⟩ := cm_rootDiscr_asymptotic
    (ε := (8 * π * Real.exp eulerMascheroniConstant - 44.7) / 2) (by linarith)
  refine ⟨N, fun K _ _ _ hK => ?_⟩
  have h := hN K hK
  linarith

/-- Totally real fields of root discriminant `≤ 215.3` have bounded degree. -/
theorem totallyReal_degree_lt_of_rootDiscr_le_215 :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
      ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) ≤ 215.3 → finrank ℚ K < N :=
  totallyReal_degree_lt_of_rootDiscr_le totallyReal_const_gt

end Odlyzko

#print axioms Odlyzko.totallyReal_rootDiscr_gt
#print axioms Odlyzko.cm_rootDiscr_gt
