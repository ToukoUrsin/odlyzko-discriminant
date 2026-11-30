/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.NumberField.ZetaDataOf
import Odlyzko.Analytic.Poitou
import Odlyzko.Analytic.Asymptotic
import Odlyzko.Analytic.RootDisc

/-!
# The Odlyzko–Serre GRH lower bounds for discriminants

Main results (all for number fields `K : Type`, `n = [K : ℚ]`, `d_K` the discriminant):

* `Odlyzko.poitou_of_zetaGRH`: Poitou's explicit inequality under GRH for `ζ_K`.
* `Odlyzko.totallyReal_poitou`, `Odlyzko.cm_poitou`: the same for totally real and CM fields,
  with GRH supplied by the upstream theorems (axioms of `Odlyzko/Upstream.lean`).
* `Odlyzko.totallyReal_rootDiscr_asymptotic` (under the upstream GRH axiom):
  `|d_K|^{1/n} ≥ 8π e^{γ+π/2} - ε` for totally real
  `K` of degree `n ≥ N(ε)`.
* `Odlyzko.cm_rootDiscr_asymptotic` (under the upstream GRH axiom):
  `|d_K|^{1/n} ≥ 8π e^{γ} - ε` for CM fields of degree
  `n ≥ N(ε)`.
-/

namespace Odlyzko

open NumberField Module Real

/-! ### GRH for `ζ_K` from the upstream theorems -/

theorem zetaGRH_of_isTotallyReal (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ZetaGRH K :=
  fun _ hρ => LiteratureERH.totallyReal_poleRemovedZeta K hρ

theorem zetaGRH_of_isCMField (K : Type) [Field K] [NumberField K] [IsCMField K] :
    ZetaGRH K :=
  fun _ hρ => LiteratureERH.cm_poleRemovedZeta K hρ

/-! ### The explicit inequality (Poitou's form) -/

/-- **Poitou's explicit GRH inequality.** If `ζ_K` satisfies GRH then for every admissible
exponential sum `g`,
`log |d_K| ≥ r₁ π/2 + n (γ + log 8π) - n ∫₀^∞ (1 - F)/(2 sinh (x/2)) dx
  - r₁ ∫₀^∞ (1 - F)/(2 cosh (x/2)) dx - 4 ∫₀^∞ F(x) cosh (x/2) dx`,
where `F` is the normalised autocorrelation of `g`. -/
theorem poitou_of_zetaGRH (K : Type) [Field K] [NumberField K] (h : ZetaGRH K)
    (g : ExpSum) (adm : Admissible g) :
    poitouBound g (InfinitePlace.nrRealPlaces K) (InfinitePlace.nrComplexPlaces K) ≤
      Real.log ((|discr K| : ℤ) : ℝ) :=
  (zetaData K h).poitou g adm

/-- Poitou's explicit inequality for totally real fields. **Conditional**: GRH for `ζ_K` enters through the axiom
`LiteratureERH.totallyReal_poleRemovedZeta` of `Odlyzko/Upstream.lean`, which is the Riemann
hypothesis for `ζ_K` (for `K = ℚ`: RH); the axiom-free version is the `_of_zetaGRH` theorem. -/
theorem totallyReal_poitou (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (g : ExpSum) (adm : Admissible g) :
    poitouBound g (finrank ℚ K) 0 ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  have h := poitou_of_zetaGRH K (zetaGRH_of_isTotallyReal K) g adm
  rwa [IsTotallyReal.nrComplexPlaces_eq_zero K, ← IsTotallyReal.finrank K] at h

/-- A CM field of degree `n` has `r₂ = n / 2` complex places (and no real place). -/
theorem two_mul_nrComplexPlaces_of_isCMField (K : Type) [Field K] [NumberField K] [IsCMField K] :
    2 * InfinitePlace.nrComplexPlaces K = finrank ℚ K :=
  (IsTotallyComplex.finrank K).symm

/-- Poitou's explicit inequality for CM fields (`r₁ = 0`, `r₂ = n / 2`). **Conditional**: GRH for `ζ_K` enters through the axiom
`LiteratureERH.cm_poleRemovedZeta` of `Odlyzko/Upstream.lean`, which is the Riemann hypothesis
for `ζ_K`; the axiom-free version is the `_of_zetaGRH` theorem. -/
theorem cm_poitou (K : Type) [Field K] [NumberField K] [IsCMField K]
    (g : ExpSum) (adm : Admissible g) :
    poitouBound g 0 (InfinitePlace.nrComplexPlaces K) ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  have h := poitou_of_zetaGRH K (zetaGRH_of_isCMField K) g adm
  rwa [IsTotallyComplex.nrRealPlaces_eq_zero K] at h

/-! ### Asymptotic bounds for `log |d_K|` -/

/-- Under GRH for `ζ_K`:
`log |d_K| ≥ r₁ (log 8π + γ + π/2 - ε) + 2 r₂ (log 8π + γ - ε) - C(ε)`, with `C(ε)` independent
of `K`. -/
theorem log_discr_asymptotic_of_zetaGRH {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], ZetaGRH K →
      (InfinitePlace.nrRealPlaces K : ℝ) *
          (Real.log (8 * π) + eulerMascheroniConstant + π / 2 - ε)
        + 2 * (InfinitePlace.nrComplexPlaces K : ℝ) *
          (Real.log (8 * π) + eulerMascheroniConstant - ε) - C
        ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  obtain ⟨C, hC⟩ := ZetaData.asymptotic hε
  exact ⟨C, fun K _ _ h => hC (zetaData K h)⟩

/-- Under GRH for `ζ_K`, every number field: `log |d_K| ≥ n (log 8π + γ - ε) - C(ε)`. -/
theorem log_discr_asymptotic_of_zetaGRH' {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K], ZetaGRH K →
      (finrank ℚ K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant - ε) - C
        ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  obtain ⟨C, hC⟩ := log_discr_asymptotic_of_zetaGRH hε
  refine ⟨C, fun K _ _ hK => ?_⟩
  have h := hC K hK
  have e : (finrank ℚ K : ℝ) =
      (InfinitePlace.nrRealPlaces K : ℝ) + 2 * (InfinitePlace.nrComplexPlaces K : ℝ) := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank K]
    push_cast
    rfl
  have h1 : (0 : ℝ) ≤ (InfinitePlace.nrRealPlaces K : ℝ) * (π / 2) :=
    mul_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [e]
  linarith

/-- Under GRH for `ζ_K`, totally real fields:
`log |d_K| ≥ n (log 8π + γ + π/2 - ε) - C(ε)`. -/
theorem totallyReal_log_discr_asymptotic_of_zetaGRH {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], ZetaGRH K →
      (finrank ℚ K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant + π / 2 - ε) - C
        ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  obtain ⟨C, hC⟩ := log_discr_asymptotic_of_zetaGRH hε
  refine ⟨C, fun K _ _ _ hK => ?_⟩
  have h := hC K hK
  rw [IsTotallyReal.nrComplexPlaces_eq_zero K, ← IsTotallyReal.finrank K] at h
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h
  exact h

/-! ### Root discriminants -/

private abbrev TRPred (n : ℕ) (d : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K),
    ZetaGRH K ∧ finrank ℚ K = n ∧ ((|discr K| : ℤ) : ℝ) = d

private abbrev GRHPred (n : ℕ) (d : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    ZetaGRH K ∧ finrank ℚ K = n ∧ ((|discr K| : ℤ) : ℝ) = d

theorem abs_discr_cast_pos (K : Type) [Field K] [NumberField K] :
    (0 : ℝ) < ((|discr K| : ℤ) : ℝ) := by
  exact_mod_cast abs_pos.mpr (discr_ne_zero K)

/-- **Odlyzko–Serre bound, totally real fields, with GRH as a hypothesis.** For every `ε > 0`
there is `N` such that every totally real number field `K` of degree `n ≥ N` whose Dedekind
zeta function satisfies GRH has `|d_K|^{1/n} ≥ 8π e^{γ + π/2} - ε` (`≈ 215.33`). -/
theorem totallyReal_rootDiscr_asymptotic_of_zetaGRH {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], ZetaGRH K →
      N ≤ finrank ℚ K →
      8 * π * Real.exp (eulerMascheroniConstant + π / 2) - ε ≤
        ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) := by
  have hlog : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (n : ℕ) (d : ℝ), 0 < n → 0 < d → TRPred n d →
      n * (Real.log (8 * π) + eulerMascheroniConstant + π / 2 - ε) - C ≤ Real.log d := by
    intro ε hε
    obtain ⟨C, hC⟩ := totallyReal_log_discr_asymptotic_of_zetaGRH hε
    refine ⟨C, ?_⟩
    intro n d _ _ hP
    obtain ⟨K, iF, iN, iT, hK, hn, hd⟩ := hP
    have h := @hC K iF iN iT hK
    rw [hn, hd] at h
    exact h
  obtain ⟨N, hN⟩ := rootDisc_of_log_bound TRPred _ hlog ε hε
  refine ⟨N, ?_⟩
  intro K iF iN iT hGRH hK
  have h := hN (finrank ℚ K) ((|discr K| : ℤ) : ℝ) hK finrank_pos (abs_discr_cast_pos K)
    ⟨K, iF, iN, iT, hGRH, rfl, rfl⟩
  rwa [show Real.log (8 * π) + eulerMascheroniConstant + π / 2 =
      Real.log (8 * π) + (eulerMascheroniConstant + π / 2) by ring, Real.exp_add,
    Real.exp_log (show (0 : ℝ) < 8 * π by positivity)] at h

/-- **Odlyzko–Serre bound, all number fields, with GRH as a hypothesis.** For every `ε > 0`
there is `N` such that every number field `K` of degree `n ≥ N` whose Dedekind zeta function
satisfies GRH has `|d_K|^{1/n} ≥ 8π e^{γ} - ε` (`≈ 44.76`). -/
theorem rootDiscr_asymptotic_of_zetaGRH {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K], ZetaGRH K → N ≤ finrank ℚ K →
      8 * π * Real.exp eulerMascheroniConstant - ε ≤
        ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) := by
  have hlog : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (n : ℕ) (d : ℝ), 0 < n → 0 < d → GRHPred n d →
      n * (Real.log (8 * π) + eulerMascheroniConstant - ε) - C ≤ Real.log d := by
    intro ε hε
    obtain ⟨C, hC⟩ := log_discr_asymptotic_of_zetaGRH' hε
    refine ⟨C, ?_⟩
    intro n d _ _ hP
    obtain ⟨K, iF, iN, hK, hn, hd⟩ := hP
    have h := @hC K iF iN hK
    rw [hn, hd] at h
    exact h
  obtain ⟨N, hN⟩ := rootDisc_of_log_bound GRHPred _ hlog ε hε
  refine ⟨N, ?_⟩
  intro K iF iN hGRH hK
  have h := hN (finrank ℚ K) ((|discr K| : ℤ) : ℝ) hK finrank_pos (abs_discr_cast_pos K)
    ⟨K, iF, iN, hGRH, rfl, rfl⟩
  rwa [Real.exp_add, Real.exp_log (show (0 : ℝ) < 8 * π by positivity)] at h

/-! ### The main theorems: GRH supplied by the upstream theorems -/

/-- **Odlyzko–Serre bound, totally real fields.** For every `ε > 0` there is `N` such that every
totally real number field `K` of degree `n ≥ N` has root discriminant
`|d_K|^{1/n} ≥ 8π e^{γ + π/2} - ε` (`≈ 215.33`). **Conditional**: GRH for `ζ_K` enters through the axiom
`LiteratureERH.totallyReal_poleRemovedZeta` of `Odlyzko/Upstream.lean`, which is the Riemann
hypothesis for `ζ_K` (for `K = ℚ`: RH); the axiom-free version is the `_of_zetaGRH` theorem. -/
theorem totallyReal_rootDiscr_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], N ≤ finrank ℚ K →
      8 * π * Real.exp (eulerMascheroniConstant + π / 2) - ε ≤
        ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) := by
  obtain ⟨N, hN⟩ := totallyReal_rootDiscr_asymptotic_of_zetaGRH hε
  exact ⟨N, fun K _ _ _ hK => hN K (zetaGRH_of_isTotallyReal K) hK⟩

/-- **Odlyzko–Serre bound, CM fields.** For every `ε > 0` there is `N` such that every CM field
`K` of degree `n ≥ N` has root discriminant `|d_K|^{1/n} ≥ 8π e^{γ} - ε` (`≈ 44.76`). **Conditional**: GRH for `ζ_K` enters through the axiom
`LiteratureERH.cm_poleRemovedZeta` of `Odlyzko/Upstream.lean`, which is the Riemann hypothesis
for `ζ_K`; the axiom-free version is the `_of_zetaGRH` theorem. -/
theorem cm_rootDiscr_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K], N ≤ finrank ℚ K →
      8 * π * Real.exp eulerMascheroniConstant - ε ≤
        ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) := by
  obtain ⟨N, hN⟩ := rootDiscr_asymptotic_of_zetaGRH hε
  exact ⟨N, fun K _ _ _ hK => hN K (zetaGRH_of_isCMField K) hK⟩

/-- Totally real fields: `log |d_K| ≥ n (log 8π + γ + π/2 - ε) - C(ε)`. **Conditional**: GRH for `ζ_K` enters through the axiom
`LiteratureERH.totallyReal_poleRemovedZeta` of `Odlyzko/Upstream.lean`, which is the Riemann
hypothesis for `ζ_K` (for `K = ℚ`: RH); the axiom-free version is the `_of_zetaGRH` theorem. -/
theorem totallyReal_log_discr_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
      (finrank ℚ K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant + π / 2 - ε) - C
        ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  obtain ⟨C, hC⟩ := totallyReal_log_discr_asymptotic_of_zetaGRH hε
  exact ⟨C, fun K _ _ _ => hC K (zetaGRH_of_isTotallyReal K)⟩

/-- CM fields: `log |d_K| ≥ n (log 8π + γ - ε) - C(ε)`. **Conditional**: GRH for `ζ_K` enters through the axiom
`LiteratureERH.cm_poleRemovedZeta` of `Odlyzko/Upstream.lean`, which is the Riemann hypothesis
for `ζ_K`; the axiom-free version is the `_of_zetaGRH` theorem. -/
theorem cm_log_discr_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      (finrank ℚ K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant - ε) - C
        ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  obtain ⟨C, hC⟩ := log_discr_asymptotic_of_zetaGRH' hε
  exact ⟨C, fun K _ _ _ => hC K (zetaGRH_of_isCMField K)⟩

/-- Totally real fields of root discriminant at most `B < 8π e^{γ+π/2}` have bounded degree. **Conditional**: GRH for `ζ_K` enters through the axiom
`LiteratureERH.totallyReal_poleRemovedZeta` of `Odlyzko/Upstream.lean`, which is the Riemann
hypothesis for `ζ_K` (for `K = ℚ`: RH); the axiom-free version is the `_of_zetaGRH` theorem. -/
theorem totallyReal_degree_lt_of_rootDiscr_le {B : ℝ}
    (hB : B < 8 * π * Real.exp (eulerMascheroniConstant + π / 2)) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K],
      ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) ≤ B → finrank ℚ K < N := by
  obtain ⟨N, hN⟩ := totallyReal_rootDiscr_asymptotic
    (ε := (8 * π * Real.exp (eulerMascheroniConstant + π / 2) - B) / 2) (by linarith)
  refine ⟨N, fun K _ _ _ hK => ?_⟩
  by_contra hlt
  have := hN K (not_lt.mp hlt)
  linarith

/-- CM fields of root discriminant at most `B < 8π e^{γ}` have bounded degree. **Conditional**: GRH for `ζ_K` enters through the axiom
`LiteratureERH.cm_poleRemovedZeta` of `Odlyzko/Upstream.lean`, which is the Riemann hypothesis
for `ζ_K`; the axiom-free version is the `_of_zetaGRH` theorem. -/
theorem cm_degree_lt_of_rootDiscr_le {B : ℝ}
    (hB : B < 8 * π * Real.exp eulerMascheroniConstant) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
      ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) ≤ B → finrank ℚ K < N := by
  obtain ⟨N, hN⟩ := cm_rootDiscr_asymptotic
    (ε := (8 * π * Real.exp eulerMascheroniConstant - B) / 2) (by linarith)
  refine ⟨N, fun K _ _ _ hK => ?_⟩
  by_contra hlt
  have := hN K (not_lt.mp hlt)
  linarith

end Odlyzko

#print axioms Odlyzko.poitou_of_zetaGRH
#print axioms Odlyzko.totallyReal_rootDiscr_asymptotic_of_zetaGRH
#print axioms Odlyzko.rootDiscr_asymptotic_of_zetaGRH
#print axioms Odlyzko.totallyReal_poitou
#print axioms Odlyzko.cm_poitou
#print axioms Odlyzko.totallyReal_rootDiscr_asymptotic
#print axioms Odlyzko.cm_rootDiscr_asymptotic
