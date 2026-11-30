/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Main

/-!
# An explicit closed-form instance of Poitou's inequality: g(y) = e^{-y}

For g(y) = e^{-y} one has F(x) = e^{-|x|} and the three integrals of Poitou's bound are
2, π - 2 and 4/3. This gives an explicit lower bound for log |d_K| valid in EVERY degree
(under GRH for ζ_K).

A clearly separated bonus section treats the one-parameter family g(y) = e^{-τ y}, τ > 1/2
(expSumTau): admissibility, F(x) = e^{-τ|x|}, and the closed form 4τ/(τ² - 1/4) of the last term.
-/

namespace Odlyzko

open Real NumberField MeasureTheory

/-! ### The one-parameter family (used as helper; bonus statements at the end) -/

/-- The exponential sum g(y) = e^{-τ y}. -/
def expSumTau (τ : ℝ) : ExpSum := ⟨1, fun _ => 1, fun _ => τ⟩

theorem expSumTau_eval (τ y : ℝ) : (expSumTau τ).eval y = Real.exp (-(τ * y)) := by
  show ∑ _i : Fin 1, (1 : ℝ) * Real.exp (-(τ * y)) = _
  simp

theorem expSumTau_corrSum (τ x : ℝ) :
    (expSumTau τ).corrSum x = Real.exp (-(τ * |x|)) / (2 * τ) := by
  show ∑ _i : Fin 1, ∑ _j : Fin 1, (1 : ℝ) * 1 * Real.exp (-(τ * |x|)) / (τ + τ) = _
  simp [two_mul]

theorem expSumTau_corr {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (expSumTau τ).corr x = Real.exp (-(τ * |x|)) / (2 * τ) := by
  rw [ExpSum.corr_eq_corrSum _ (fun _ => hτ), expSumTau_corrSum]

theorem expSumTau_admissible {τ : ℝ} (hτ : 1 / 2 < τ) : Admissible (expSumTau τ) where
  half_lt := fun _ => hτ
  nonneg := fun y _ => by rw [expSumTau_eval]; exact (Real.exp_pos _).le
  corr_pos := by
    have h0 : 0 < τ := by linarith
    rw [expSumTau_corr h0]
    positivity

theorem expSumTau_F {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (expSumTau τ).F x = Real.exp (-(τ * |x|)) := by
  rw [ExpSum.F, expSumTau_corr hτ, expSumTau_corr hτ]
  simp only [abs_zero, mul_zero, neg_zero, Real.exp_zero]
  field_simp

/-! ### Elementary integrals -/

private lemma ex_point (x : ℝ) (hx : 0 < x) :
    0 < Real.exp (-(1 / 2) * x) ∧ Real.exp (-(1 / 2) * x) < 1 ∧
      Real.exp (-|x|) = Real.exp (-(1 / 2) * x) ^ 2 ∧
      Real.sinh (x / 2) = ((Real.exp (-(1 / 2) * x))⁻¹ - Real.exp (-(1 / 2) * x)) / 2 ∧
      Real.cosh (x / 2) = ((Real.exp (-(1 / 2) * x))⁻¹ + Real.exp (-(1 / 2) * x)) / 2 := by
  have e1 : (Real.exp (-(1 / 2) * x))⁻¹ = Real.exp (x / 2) := by
    rw [← Real.exp_neg]; congr 1; ring
  have e2 : Real.exp (-(1 / 2) * x) = Real.exp (-(x / 2)) := by congr 1; ring
  refine ⟨Real.exp_pos _, ?_, ?_, ?_, ?_⟩
  · have h := Real.exp_lt_exp.mpr (show -(1 / 2) * x < 0 by linarith)
    rwa [Real.exp_zero] at h
  · rw [abs_of_pos hx, sq, ← Real.exp_add]; congr 1; ring
  · rw [e1, e2, Real.sinh_eq]
  · rw [e1, e2, Real.cosh_eq]

/-- ∫₀^∞ (1 - e^{-x}) / (2 sinh (x/2)) dx = 2. -/
theorem integral_one_sub_exp_div_sinh :
    ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-|x|)) / (2 * Real.sinh (x / 2)) = 2 := by
  have h : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-|x|)) / (2 * Real.sinh (x / 2)) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2) * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    obtain ⟨h0, h1, hE, hS, -⟩ := ex_point x hx
    show (1 - Real.exp (-|x|)) / (2 * Real.sinh (x / 2)) = Real.exp (-(1 / 2) * x)
    rw [hE, hS]
    generalize Real.exp (-(1 / 2) * x) = u at h0 h1
    have h2 : 1 - u ^ 2 ≠ 0 := by nlinarith
    have h3 : 2 * ((u⁻¹ - u) / 2) = (1 - u ^ 2) / u := by field_simp
    rw [h3]
    field_simp
  rw [h, integral_exp_mul_Ioi (by norm_num) 0]
  norm_num

/-- ∫₀^∞ (1 - e^{-x}) / (2 cosh (x/2)) dx = π - 2. -/
theorem integral_one_sub_exp_div_cosh :
    ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-|x|)) / (2 * Real.cosh (x / 2)) = π - 2 := by
  have h : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-|x|)) / (2 * Real.cosh (x / 2)) =
      ∫ x in Set.Ioi (0 : ℝ), (2 * (-(1 / 2) * Real.exp (-(1 / 2) * x))
        - 4 * (1 / (1 + Real.exp (-(1 / 2) * x) ^ 2) * (-(1 / 2) * Real.exp (-(1 / 2) * x)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    obtain ⟨h0, h1, hE, -, hC⟩ := ex_point x hx
    show (1 - Real.exp (-|x|)) / (2 * Real.cosh (x / 2)) = _
    rw [hE, hC]
    generalize Real.exp (-(1 / 2) * x) = u at h0 h1
    have h3 : 2 * ((u⁻¹ + u) / 2) = (1 + u ^ 2) / u := by field_simp
    rw [h3]
    have h4 : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-(1 / 2) * x))
      (-(1 / 2) * Real.exp (-(1 / 2) * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -(1 / 2) * x) (-(1 / 2)) x := by
      simpa using (hasDerivAt_id' x).const_mul (-(1 / 2) : ℝ)
    exact h1.exp.congr_deriv (by ring)
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt
      (fun x : ℝ => 2 * Real.exp (-(1 / 2) * x) - 4 * Real.arctan (Real.exp (-(1 / 2) * x)))
      (2 * (-(1 / 2) * Real.exp (-(1 / 2) * x))
        - 4 * (1 / (1 + Real.exp (-(1 / 2) * x) ^ 2) * (-(1 / 2) * Real.exp (-(1 / 2) * x)))) x :=
    fun x _ => ((hu x).const_mul 2).sub ((hu x).arctan.const_mul 4)
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (2 * (-(1 / 2) * Real.exp (-(1 / 2) * x))
        - 4 * (1 / (1 + Real.exp (-(1 / 2) * x) ^ 2) * (-(1 / 2) * Real.exp (-(1 / 2) * x)))) := by
    intro x hx
    obtain ⟨h0, h1, -, -, -⟩ := ex_point x hx
    generalize Real.exp (-(1 / 2) * x) = u at h0 h1
    have h4 : 0 < 1 + u ^ 2 := by positivity
    have h5 : 2 * (-(1 / 2) * u) - 4 * (1 / (1 + u ^ 2) * (-(1 / 2) * u)) =
        u * (1 - u ^ 2) / (1 + u ^ 2) := by
      field_simp
      ring
    rw [h5]
    exact div_nonneg (mul_nonneg h0.le (by nlinarith)) h4.le
  have ht0 : Filter.Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-(1 / 2) : ℝ) < 0))
  have ht : Filter.Tendsto
      (fun x : ℝ => 2 * Real.exp (-(1 / 2) * x) - 4 * Real.arctan (Real.exp (-(1 / 2) * x)))
      Filter.atTop (nhds (2 * 0 - 4 * Real.arctan 0)) :=
    (ht0.const_mul 2).sub (((Real.continuous_arctan.tendsto 0).comp ht0).const_mul 4)
  rw [h, integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn ht]
  simp only [mul_zero, Real.arctan_zero, Real.exp_zero, Real.arctan_one]
  ring

/-- ∫₀^∞ e^{-τ x} cosh (x/2) dx = τ / (τ² - 1/4) for τ > 1/2. -/
theorem integral_exp_mul_cosh {τ : ℝ} (hτ : 1 / 2 < τ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(τ * |x|)) * Real.cosh (x / 2) = τ / (τ ^ 2 - 1 / 4) := by
  have h : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(τ * |x|)) * Real.cosh (x / 2) =
      ∫ x in Set.Ioi (0 : ℝ), (1 / 2 * Real.exp ((1 / 2 - τ) * x)
        + 1 / 2 * Real.exp ((-(1 / 2) - τ) * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    show Real.exp (-(τ * |x|)) * Real.cosh (x / 2) = _
    have e1 : Real.exp ((1 / 2 - τ) * x) = Real.exp (-(τ * x)) * Real.exp (x / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp ((-(1 / 2) - τ) * x) = Real.exp (-(τ * x)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [abs_of_pos hx, Real.cosh_eq, e1, e2]
    ring
  have ha : (1 / 2 - τ) < 0 := by linarith
  have hb : (-(1 / 2) - τ) < 0 := by linarith
  rw [h, integral_add ((integrableOn_exp_mul_Ioi ha 0).const_mul _)
      ((integrableOn_exp_mul_Ioi hb 0).const_mul _),
    integral_const_mul, integral_const_mul, integral_exp_mul_Ioi ha 0, integral_exp_mul_Ioi hb 0]
  simp only [mul_zero, Real.exp_zero]
  have h1 : (1 / 2 - τ) ≠ 0 := ha.ne
  have h2 : (-(1 / 2) - τ) ≠ 0 := hb.ne
  have h3 : τ ^ 2 - 1 / 4 ≠ 0 := by nlinarith
  have h4 : τ ^ 2 - 1 / 4 = (1 / 2 - τ) * (-(1 / 2) - τ) := by ring
  have key : ∀ A B : ℝ, A ≠ 0 → B ≠ 0 →
      (1 / 2 * (-1 / A) + 1 / 2 * (-1 / B)) * (A * B) = -(A + B) / 2 := by
    intro A B hA hB
    field_simp
    ring
  rw [eq_div_iff h3, h4, key _ _ h1 h2]
  ring

/-! ### The requested theorems: g(y) = e^{-y} -/

/-- The exponential sum g(y) = e^{-y}. -/
def expSumOne : ExpSum := ⟨1, fun _ => 1, fun _ => 1⟩

theorem expSumOne_admissible : Admissible expSumOne :=
  expSumTau_admissible (τ := 1) (by norm_num)

theorem expSumOne_F (x : ℝ) : expSumOne.F x = Real.exp (-|x|) := by
  show (expSumTau 1).F x = _
  rw [expSumTau_F one_pos, one_mul]

theorem poitouBound_expSumOne (r₁ r₂ : ℕ) :
    poitouBound expSumOne r₁ r₂ =
      (r₁ : ℝ) * (π / 2) + ((r₁ : ℝ) + 2 * (r₂ : ℝ)) * (eulerMascheroniConstant + Real.log (8 * π))
        - ((r₁ : ℝ) + 2 * (r₂ : ℝ)) * 2 - (r₁ : ℝ) * (π - 2) - 16 / 3 := by
  have h3 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-|x|) * Real.cosh (x / 2) = 4 / 3 := by
    have h := integral_exp_mul_cosh (τ := 1) (by norm_num)
    simp only [one_mul] at h
    rw [h]
    norm_num
  simp only [poitouBound, expSumOne_F]
  rw [integral_one_sub_exp_div_sinh, integral_one_sub_exp_div_cosh, h3]
  ring

/-- Explicit bound valid for every number field satisfying GRH. -/
theorem log_discr_ge_of_zetaGRH (K : Type) [Field K] [NumberField K] (h : ZetaGRH K) :
    (InfinitePlace.nrRealPlaces K : ℝ) * (eulerMascheroniConstant + Real.log (8 * π) - π / 2)
      + 2 * (InfinitePlace.nrComplexPlaces K : ℝ) * (eulerMascheroniConstant + Real.log (8 * π) - 2)
      - 16 / 3 ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  have h1 := poitou_of_zetaGRH K h expSumOne expSumOne_admissible
  rw [poitouBound_expSumOne] at h1
  linarith

/-- Totally real fields (GRH from the upstream axiom). -/
theorem totallyReal_log_discr_ge (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    (Module.finrank ℚ K : ℝ) * (eulerMascheroniConstant + Real.log (8 * π) - π / 2) - 16 / 3
      ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  have h := log_discr_ge_of_zetaGRH K (zetaGRH_of_isTotallyReal K)
  rw [IsTotallyReal.nrComplexPlaces_eq_zero K, ← IsTotallyReal.finrank K] at h
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h
  exact h

/-! ### Bonus: the one-parameter family g(y) = e^{-τ y}, τ > 1/2

The last term of Poitou's bound has the closed form 4τ/(τ² - 1/4); the two other integrals are
left as integrals of explicit elementary functions (they are digamma values in general). -/

theorem poitouBound_expSumTau {τ : ℝ} (hτ : 1 / 2 < τ) (r₁ r₂ : ℕ) :
    poitouBound (expSumTau τ) r₁ r₂ =
      (r₁ : ℝ) * (π / 2) + ((r₁ : ℝ) + 2 * (r₂ : ℝ)) * (eulerMascheroniConstant + Real.log (8 * π))
        - ((r₁ : ℝ) + 2 * (r₂ : ℝ)) *
          (∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(τ * x))) / (2 * Real.sinh (x / 2)))
        - (r₁ : ℝ) * (∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(τ * x))) / (2 * Real.cosh (x / 2)))
        - 4 * τ / (τ ^ 2 - 1 / 4) := by
  have h0 : 0 < τ := by linarith
  have h1 : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(τ * |x|))) / (2 * Real.sinh (x / 2)) =
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(τ * x))) / (2 * Real.sinh (x / 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      show (1 - Real.exp (-(τ * |x|))) / _ = _
      rw [abs_of_pos hx]
  have h2 : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(τ * |x|))) / (2 * Real.cosh (x / 2)) =
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(τ * x))) / (2 * Real.cosh (x / 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      show (1 - Real.exp (-(τ * |x|))) / _ = _
      rw [abs_of_pos hx]
  simp only [poitouBound, expSumTau_F h0]
  rw [h1, h2, integral_exp_mul_cosh hτ]
  ring

/-- Poitou's inequality for g(y) = e^{-τ y}, τ > 1/2, under GRH for ζ_K. -/
theorem log_discr_ge_of_zetaGRH_expSumTau (K : Type) [Field K] [NumberField K] (h : ZetaGRH K)
    {τ : ℝ} (hτ : 1 / 2 < τ) :
    (InfinitePlace.nrRealPlaces K : ℝ) * (π / 2)
      + ((InfinitePlace.nrRealPlaces K : ℝ) + 2 * (InfinitePlace.nrComplexPlaces K : ℝ)) *
        (eulerMascheroniConstant + Real.log (8 * π))
      - ((InfinitePlace.nrRealPlaces K : ℝ) + 2 * (InfinitePlace.nrComplexPlaces K : ℝ)) *
        (∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(τ * x))) / (2 * Real.sinh (x / 2)))
      - (InfinitePlace.nrRealPlaces K : ℝ) *
        (∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(τ * x))) / (2 * Real.cosh (x / 2)))
      - 4 * τ / (τ ^ 2 - 1 / 4) ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  have h1 := poitou_of_zetaGRH K h (expSumTau τ) (expSumTau_admissible hτ)
  rwa [poitouBound_expSumTau hτ] at h1

end Odlyzko

