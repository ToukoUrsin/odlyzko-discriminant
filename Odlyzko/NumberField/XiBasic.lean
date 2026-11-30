/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.NumberField.XiDef
import DedekindZetaZeroFree.LFunctions.Dedekind.MixedThetaPairMellin
import DedekindZetaZeroFree.LFunctions.Dedekind.GammaFactors

/-!
# Basic properties of `ξ_K`: entire, functional equation, growth, Euler-side formula
-/

namespace Odlyzko

open NumberField

variable (K : Type) [Field K] [NumberField K]

theorem xi_differentiable : Differentiable ℂ (xi K) :=
  DedekindZetaZeroFree.Hecke.poleCleared_differentiable
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K) rfl

/-- The entire part `Λ₀` of a self-dual weight-one pair is invariant under `s ↦ 1 - s`. -/
private theorem selfDual_Λ₀_one_sub (P : WeakFEPair ℂ) (hk : P.k = 1)
    (hg : P.g = P.f) (hg₀ : P.g₀ = P.f₀) (hε : P.ε = 1) (s : ℂ) :
    P.Λ₀ (1 - s) = P.Λ₀ s := by
  have hsymm : P.symm.Λ₀ = P.Λ₀ := by
    unfold WeakFEPair.Λ₀ WeakFEPair.f_modif
    simp only [WeakFEPair.symm_f, WeakFEPair.symm_f₀,
      WeakFEPair.symm_g₀, WeakFEPair.symm_k, WeakFEPair.symm_ε, hg, hg₀, hε, inv_one]
  have h := P.functional_equation₀ s
  rw [hsymm, hε, one_smul, hk, Complex.ofReal_one] at h
  exact h

theorem xi_one_sub (s : ℂ) : xi K (1 - s) = xi K s := by
  have hΛ := selfDual_Λ₀_one_sub (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K) rfl
    (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K)
    (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_g₀_eq_f₀ K)
    (DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K) s
  simp only [xi, DedekindZetaZeroFree.Hecke.poleCleared]
  rw [hΛ, DedekindZetaZeroFree.Hecke.mixedThetaPair_global_g₀_eq_f₀ K,
    DedekindZetaZeroFree.Hecke.mixedThetaPair_global_ε_eq_one K]
  ring

theorem xi_growth :
    ∃ A B α : ℝ, α < 2 ∧ ∀ s : ℂ, ‖xi K s‖ ≤ A * Real.exp (B * (1 + ‖s‖) ^ α) := by
  obtain ⟨hp, A, B, hA, hB, htail⟩ :=
    DedekindZetaZeroFree.Hecke.mixedThetaPair_exponential_tail K
  obtain ⟨C, hC⟩ := DedekindZetaZeroFree.Hecke.WeakFEPair.orderOneBound_poleClear
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K) rfl
    ⟨A, B, 2 / (Module.finrank ℚ K : ℝ), hA.le, hB, hp, fun t ht => htail t ht⟩
    (xi K) (fun s => rfl) (1 / 2) (by norm_num)
  refine ⟨max C 0, 1, 1 + 1 / 2, by norm_num, fun s => ?_⟩
  have h1 : Real.rpow ‖s‖ (1 + 1 / 2) ≤ (1 + ‖s‖) ^ ((1 : ℝ) + 1 / 2) :=
    Real.rpow_le_rpow (norm_nonneg s) (by linarith [norm_nonneg s]) (by norm_num)
  calc ‖xi K s‖ ≤ C * Real.exp (Real.rpow ‖s‖ (1 + 1 / 2)) := hC s
    _ ≤ max C 0 * Real.exp (Real.rpow ‖s‖ (1 + 1 / 2)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (1 * (1 + ‖s‖) ^ ((1 : ℝ) + 1 / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        rw [one_mul]
        exact Real.exp_le_exp.mpr h1

theorem xi_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    xi K s = s * (s - 1) * ((((|discr K| : ℤ) : ℂ) ^ (s / 2)) *
      Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K *
      Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K * dedekindZeta K s) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at hs
  have hk : (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K).k = 1 := rfl
  have hM := (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K).hasMellin (s := s)
    (by rw [hk]; exact hs)
  have hZ := DedekindZetaZeroFree.AbelianQuotient.Theta.hasMellin_mixedThetaPair K hs
  have hΛ : (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K).Λ s =
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s :=
    hM.2.symm.trans hZ.2
  have hE : xi K s = s * (s - 1) *
      (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K).Λ s :=
    DedekindZetaZeroFree.Hecke.poleCleared_eq _ hk s hs0 hs1
  rw [hE, hΛ]
  rfl

end Odlyzko
