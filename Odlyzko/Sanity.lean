/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.

This file contains adapted third-party code; see also the file NOTICE. The private lemmas
`san_zetaGammaReciprocal_differentiable`, `san_zetaGammaReciprocal_zero` and
`san_zetaGammaReciprocal_mul_factor` are adapted from the theorems
`zetaGammaReciprocal_differentiable`, `zetaGammaReciprocal_zero` and
`zetaGammaReciprocal_mul_factor` of
`DedekindZetaZeroFree/LFunctions/Dedekind/ReciprocalGammaFactor.lean` in
https://github.com/AxiomMath/DedekindZetaZeroFree, commit
15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4 (2026-11-25), licensed under the Apache License,
Version 2.0; a few of their proof lines also occur in
`DedekindZetaZeroFree/LFunctions/Hecke/ParityReciprocalGammaFactors.lean` of the same commit.
Changed by Touko Ursin on 2026-11-29 (this header was added on 2026-11-30):
the lemmas are restated as private lemmas with fully qualified names, the hypothesis of the third
is weakened from `1 < s.re` to `0 < s.re`, and the proofs are adjusted to that.
-/
import Odlyzko.Main
import DedekindZetaZeroFree.LFunctions.Dedekind.GammaFactors
import DedekindZetaZeroFree.LFunctions.Dedekind.WeightedIdealEulerProducts

/-!
# Sanity lemmas for the definitions of the project

These lemmas show that the definitions used in the statements of `Odlyzko/Main.lean`
(`ExpSum.corr`, `ExpSum.F`, `poitouBound`, `ZetaGRH`, `xi`) mean what they should.

* `ExpSum.corr_zero_eq`, `ExpSum.F_zero`, `ExpSum.F_nonneg`, `ExpSum.F_le_one`, `ExpSum.F_neg`,
  `ExpSum.continuous_F`, `ExpSum.F_le_exp`: the test function `F` is even, continuous,
  `0 ≤ F ≤ 1 = F 0`, and decays like `e^{-μ|x|}` with `μ > 1/2`.
* `poitouBound_eq`: notation-free form of `poitouBound`.
* `isEntireRayHeckeL_zeta`: the entire function `(s-1) ζ_K(s)` exists *unconditionally*, so
  `New.entireRayHeckeL K χ₀` is never the junk function `0`.
* `zetaGRH_iff_xi_ne_zero`: `ZetaGRH K ↔ ξ_K` has no zeros in `Re s > 1/2`.
* `dedekindZeta_ne_zero_of_zetaGRH`: under `ZetaGRH K`, every continuation of Mathlib's
  `dedekindZeta K` (which is the Dirichlet series, hence junk for `Re s ≤ 1`, see
  `dedekindZeta_eq_zero_of_re_le_one`) that is holomorphic off `s = 1` has no zeros in
  `Re s > 1/2`.
-/

namespace Odlyzko

open MeasureTheory Real NumberField

/-! ### The test function `F` -/

theorem ExpSum.corr_zero_eq (g : ExpSum) :
    g.corr 0 = ∫ y in Set.Ioi (0 : ℝ), g.eval y ^ 2 := by
  simp only [ExpSum.corr, abs_zero, add_zero, sq]

theorem ExpSum.F_zero {g : ExpSum} (adm : Admissible g) : g.F 0 = 1 :=
  div_self adm.corr_pos.ne'

theorem ExpSum.F_nonneg {g : ExpSum} (adm : Admissible g) (x : ℝ) : 0 ≤ g.F x :=
  div_nonneg (g.corr_nonneg adm.nonneg x) adm.corr_pos.le

theorem ExpSum.F_le_one {g : ExpSum} (adm : Admissible g) (x : ℝ) : g.F x ≤ 1 :=
  (div_le_one adm.corr_pos).mpr
    (g.corr_le_corr_zero (fun i => by linarith [adm.half_lt i]) x)

theorem ExpSum.F_neg (g : ExpSum) (x : ℝ) : g.F (-x) = g.F x := by
  simp only [ExpSum.F, ExpSum.corr, abs_neg]

/-- For an admissible `g`, `F` is the normalised closed form `corrSum`. -/
theorem ExpSum.F_eq_corrSum_div {g : ExpSum} (adm : Admissible g) (x : ℝ) :
    g.F x = g.corrSum x / g.corr 0 := by
  rw [ExpSum.F, g.corr_eq_corrSum (fun i => by linarith [adm.half_lt i]) x]

theorem ExpSum.continuous_F {g : ExpSum} (adm : Admissible g) : Continuous g.F := by
  have h : g.F = fun x => g.corrSum x / g.corr 0 := funext fun x => ExpSum.F_eq_corrSum_div adm x
  rw [h]
  exact g.continuous_corrSum.div_const _

/-- `F` decays exponentially: the three integrals in `poitouBound` are honest integrals. -/
theorem ExpSum.F_le_exp {g : ExpSum} (adm : Admissible g) :
    ∃ C μ : ℝ, 1 / 2 < μ ∧ ∀ x : ℝ, g.F x ≤ C * Real.exp (-(μ * |x|)) := by
  obtain ⟨μ, hμ, hle⟩ : ∃ μ : ℝ, 1 / 2 < μ ∧ ∀ i, μ ≤ g.τ i := by
    by_cases hn : Nonempty (Fin g.n)
    · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ g.τ Finset.univ_nonempty
      exact ⟨g.τ i0, adm.half_lt i0, fun i => hi0 i (Finset.mem_univ i)⟩
    · exact ⟨1, by norm_num, fun i => (hn ⟨i⟩).elim⟩
  obtain ⟨C, -, hC⟩ := g.corrSum_bound hle
  refine ⟨C / g.corr 0, μ, hμ, fun x => ?_⟩
  rw [ExpSum.F_eq_corrSum_div adm x, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hC x)) adm.corr_pos.le

/-- The three integrals in `poitouBound` converge (restated from `Odlyzko/Analytic/Poitou.lean`). -/
theorem integrableOn_poitouBound_integrands {g : ExpSum} (adm : Admissible g) :
    IntegrableOn (fun x => (1 - g.F x) / (2 * Real.sinh (x / 2))) (Set.Ioi 0) ∧
    IntegrableOn (fun x => (1 - g.F x) / (2 * Real.cosh (x / 2))) (Set.Ioi 0) ∧
    IntegrableOn (fun x => g.F x * Real.cosh (x / 2)) (Set.Ioi 0) :=
  ⟨integrableOn_poitou_sinh g adm, integrableOn_poitou_cosh g adm,
    integrableOn_poitou_F_cosh g adm⟩

/-- Notation-free guard: `poitouBound` is the difference of three separate integrals. -/
theorem poitouBound_eq (g : ExpSum) (r₁ r₂ : ℕ) :
    poitouBound g r₁ r₂ =
      ((r₁ : ℝ) * (π / 2) + ((r₁ : ℝ) + 2 * (r₂ : ℝ)) * (eulerMascheroniConstant + Real.log (8 * π)))
        - ((r₁ : ℝ) + 2 * (r₂ : ℝ)) *
            MeasureTheory.integral (volume.restrict (Set.Ioi (0 : ℝ)))
              (fun x => (1 - g.F x) / (2 * Real.sinh (x / 2)))
        - (r₁ : ℝ) *
            MeasureTheory.integral (volume.restrict (Set.Ioi (0 : ℝ)))
              (fun x => (1 - g.F x) / (2 * Real.cosh (x / 2)))
        - 4 * MeasureTheory.integral (volume.restrict (Set.Ioi (0 : ℝ)))
              (fun x => g.F x * Real.cosh (x / 2)) :=
  rfl

/-! ### `ZetaGRH` is not about a junk value -/

section NumberField

variable (K : Type) [Field K] [NumberField K]

private lemma san_one_char_apply (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton x)

/-- The norm character attached to the trivial character of modulus `1` is principal. -/
theorem normRayClassChar_one_isPrincipal :
    (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)).IsPrincipal := by
  rw [New.normRayClassChar_isPrincipal_iff]
  intro I _ _
  exact san_one_char_apply _

/-- The ideal series of the trivial norm character is the Dedekind zeta function. -/
theorem tsum_normRayClassChar_one_eq_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    (∑' I : Ideal (𝓞 K), New.normRayClassChar K (1 : DirichletCharacter ℂ 1) I *
      (I.absNorm : ℂ) ^ (-s)) = dedekindZeta K s := by
  rw [New.tsum_rayClassChar_eq_tsum_ne_bot,
    ← (DedekindZetaZeroFree.AbelianQuotient.dedekindZeta_hasSum_nonzeroIdeals K s hs).tsum_eq]
  refine tsum_congr fun I => ?_
  rw [New.normRayClassChar_apply, ite_eq_right I.2, san_one_char_apply, one_mul]

private lemma san_abs_discr_ne_zero : (((|discr K| : ℤ) : ℂ)) ≠ 0 :=
  Int.cast_ne_zero.mpr (abs_ne_zero.mpr (discr_ne_zero K))

private lemma san_Gammaℂ_ne_zero {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have h2π : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  rw [Complex.cpow_def_of_ne_zero h2π]
  exact Complex.exp_ne_zero _

/-- The reciprocal Gamma factor `|d|^{-s/2} Γ_ℝ(s)^{-r₁} Γ_ℂ(s)^{-r₂}` has no zeros in `Re s > 0`. -/
private lemma san_zetaGammaReciprocal_ne_zero {s : ℂ} (hs : 0 < s.re) :
    DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K s ≠ 0 := by
  unfold DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · rw [Complex.cpow_def_of_ne_zero (san_abs_discr_ne_zero K)]
    exact Complex.exp_ne_zero _
  · exact pow_ne_zero _ (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))
  · exact pow_ne_zero _ (inv_ne_zero (san_Gammaℂ_ne_zero hs))

/-- The reciprocal Gamma factor is entire. -/
private lemma san_zetaGammaReciprocal_differentiable :
    Differentiable ℂ (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K) := by
  unfold DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal
  refine Differentiable.mul (Differentiable.mul ?_ ?_) ?_
  · exact (differentiable_id.neg.div_const 2).const_cpow (Or.inl (san_abs_discr_ne_zero K))
  · exact (Complex.differentiable_Gammaℝ_inv.pow _)
  · exact (Complex.differentiable_Gammaℂ_inv.pow _)

/-- The reciprocal Gamma factor vanishes at `s = 0` (because `r₁ + r₂ ≥ 1`). -/
private lemma san_zetaGammaReciprocal_zero :
    DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K 0 = 0 := by
  have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := K)
  have hrank : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hGℝ : Complex.Gammaℝ 0 = 0 := by
    rw [Complex.Gammaℝ_eq_zero_iff]; exact ⟨0, by simp⟩
  have hGℂ : Complex.Gammaℂ 0 = 0 := by
    rw [Complex.Gammaℂ_def, (Complex.Gamma_eq_zero_iff 0).mpr ⟨0, by simp⟩, mul_zero]
  unfold DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal
  simp only [neg_zero, zero_div, Complex.cpow_zero, one_mul, hGℝ, hGℂ, inv_zero]
  rcases eq_or_ne (NumberField.InfinitePlace.nrRealPlaces K) 0 with h1 | h1
  · have h2 : NumberField.InfinitePlace.nrComplexPlaces K ≠ 0 := by
      rw [h1] at hsum; omega
    rw [h1]
    simp only [pow_zero, one_mul]
    exact zero_pow h2
  · rw [zero_pow h1, zero_mul]

/-- On `Re s > 0` the reciprocal Gamma factor is the inverse of the Gamma factor. -/
private lemma san_zetaGammaReciprocal_mul_factor (s : ℂ) (hs : 0 < s.re) :
    DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K s *
      DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s = 1 := by
  have hc := san_abs_discr_ne_zero K
  have hGℝ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hGℂ : Complex.Gammaℂ s ≠ 0 := san_Gammaℂ_ne_zero hs
  have hc1 : ((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
      ((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hc, show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero]
  have hℝ : (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
      Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℝ, one_pow]
  have hℂ : (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
      Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hGℂ, one_pow]
  unfold DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal
    DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor
  calc (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
        (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K) *
      (((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2) *
        Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K)
      = (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2) *
          ((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2)) *
        ((Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
          Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K) *
        ((Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K *
          Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K) := by ring
    _ = 1 := by rw [hc1, hℝ, hℂ]; ring

/-- An entire function vanishing at `0` is `s · u(s)` with `u` entire. -/
private lemma san_entire_division_at_zero (q : ℂ → ℂ) (hq : Differentiable ℂ q) (hq0 : q 0 = 0) :
    ∃ u : ℂ → ℂ, Differentiable ℂ u ∧ ∀ s : ℂ, q s = s * u s := by
  refine ⟨dslope q 0, ?_, ?_⟩
  · rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).mpr
      hq.differentiableOn
  · intro s
    have h := sub_smul_dslope_of_zero hq0 s
    simpa using h.symm

/-- **Unconditional existence** of the entire function `L(s) = (s-1) ζ_K(s)`, built from `ξ_K`:
`s L(s) = ξ_K(s) |d|^{-s/2} Γ_ℝ(s)^{-r₁} Γ_ℂ(s)^{-r₂}` (the right-hand side vanishes at `s = 0`
because `r₁ + r₂ ≥ 1`). -/
theorem exists_isEntireRayHeckeL_zeta :
    ∃ L : ℂ → ℂ,
      New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) L ∧
      ∀ s : ℂ, s * L s =
        xi K s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K s := by
  obtain ⟨u, hu, hqu⟩ := san_entire_division_at_zero
    (DedekindZetaZeroFree.AbelianQuotient.zetaGammaReciprocal K)
    (san_zetaGammaReciprocal_differentiable K) (san_zetaGammaReciprocal_zero K)
  refine ⟨fun s => xi K s * u s, ⟨(xi_differentiable K).mul hu, fun s hs => ?_⟩, fun s => ?_⟩
  · have hxi : xi K s = s * (s - 1) *
        (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s) :=
      xi_eq_of_one_lt_re K hs
    have hrec := san_zetaGammaReciprocal_mul_factor K s (by linarith)
    rw [hqu s] at hrec
    rw [ite_eq_left (normRayClassChar_one_isPrincipal K),
      tsum_normRayClassChar_one_eq_dedekindZeta K hs]
    show xi K s * u s = (s - 1) * dedekindZeta K s
    rw [hxi]
    calc s * (s - 1) *
          (DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s * dedekindZeta K s) * u s
        = (s - 1) * dedekindZeta K s *
            (s * u s * DedekindZetaZeroFree.AbelianQuotient.zetaGammaFactor K s) := by ring
      _ = (s - 1) * dedekindZeta K s := by rw [hrec, mul_one]
  · show s * (xi K s * u s) = _
    rw [hqu s]
    ring

/-- `New.entireRayHeckeL K χ₀` is (unconditionally) the entire function `(s-1) ζ_K(s)`: the `dite`
in its definition is in its first branch. -/
theorem isEntireRayHeckeL_zeta :
    New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1))
      (New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1))) := by
  obtain ⟨L, hL, -⟩ := exists_isEntireRayHeckeL_zeta K
  rw [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL]
  exact hL

/-- The function in `ZetaGRH K` is entire. -/
theorem differentiable_entireRayHeckeL_zeta :
    Differentiable ℂ
      (New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1))) :=
  (isEntireRayHeckeL_zeta K).1

/-- The function in `ZetaGRH K` is `(s-1) ζ_K(s)` on `Re s > 1`. -/
theorem entireRayHeckeL_zeta_eq {s : ℂ} (hs : 1 < s.re) :
    New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) s =
      (s - 1) * dedekindZeta K s := by
  rw [(isEntireRayHeckeL_zeta K).2 s hs, ite_eq_left (normRayClassChar_one_isPrincipal K),
    tsum_normRayClassChar_one_eq_dedekindZeta K hs]

/-- Global identity `s · L(s) = ξ_K(s) |d|^{-s/2} Γ_ℝ(s)^{-r₁} Γ_ℂ(s)^{-r₂}`, `L(s) = (s-1)ζ_K(s)`
the function in `ZetaGRH K`. -/
theorem mul_entireRayHeckeL_zeta_eq (s : ℂ) :
    s * New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) s =
      xi K s * ((((|discr K| : ℤ) : ℂ) ^ (-s / 2)) *
        (Complex.Gammaℝ s)⁻¹ ^ InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ s)⁻¹ ^ InfinitePlace.nrComplexPlaces K) := by
  obtain ⟨L, hL, hid⟩ := exists_isEntireRayHeckeL_zeta K
  rw [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL]
  exact hid s

/-- `ZetaGRH K` is not about a junk value: under it the entire function `(s-1)ζ_K(s)` exists
(in fact unconditionally, `isEntireRayHeckeL_zeta`), and it is equivalent to non-vanishing of
`ζ_K`'s completed function; minimal form: -/
theorem zetaGRH_iff_xi_ne_zero (K : Type) [Field K] [NumberField K] :
    ZetaGRH K ↔ ∀ s : ℂ, 1 / 2 < s.re → xi K s ≠ 0 := by
  refine ⟨fun h s hs => xi_ne_zero_of_grh K h hs, fun h ρ hρ hL => ?_⟩
  have hid := mul_entireRayHeckeL_zeta_eq K ρ
  rw [hL, mul_zero] at hid
  exact mul_ne_zero (h ρ hρ) (san_zetaGammaReciprocal_ne_zero K (by linarith)) hid.symm

/-! ### Mathlib's `dedekindZeta` and its continuation -/

/-- Mathlib's `dedekindZeta K` is *defined* as the Dirichlet series `∑ aₙ n^{-s}`; this series is
not summable for `Re s ≤ 1` (it has non-negative coefficients and a pole at `s = 1`). -/
theorem not_lSeriesSummable_dedekindZeta {s : ℂ} (hs : s.re ≤ 1) :
    ¬ LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  intro hsum
  set a : ℕ → ℂ := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) with ha
  have h1 : LSeriesSummable a 1 := hsum.of_re_le_re (by simpa using hs)
  have h1n : Summable fun n => ‖LSeries.term a 1 n‖ := h1.norm
  set M : ℝ := ∑' n, ‖LSeries.term a 1 n‖ with hM
  have hbound : ∀ t : ℝ, 1 < t → ‖((t : ℂ) - 1) * dedekindZeta K t‖ ≤ (t - 1) * M := by
    intro t ht
    have hre : (1 : ℂ).re ≤ (t : ℂ).re := by simpa using ht.le
    have htn : Summable fun n => ‖LSeries.term a t n‖ := (h1.of_re_le_re hre).norm
    have hz : ‖dedekindZeta K t‖ ≤ M := by
      calc ‖dedekindZeta K t‖ = ‖∑' n, LSeries.term a t n‖ := rfl
        _ ≤ ∑' n, ‖LSeries.term a t n‖ := norm_tsum_le_tsum_norm htn
        _ ≤ M := htn.tsum_le_tsum (fun n => LSeries.norm_term_le_of_re_le_re a hre n) h1n
    have h2 : ‖((t : ℂ) - 1)‖ = t - 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [norm_mul, h2]
    exact mul_le_mul_of_nonneg_left hz (by linarith)
  have hlim0 : Filter.Tendsto (fun t : ℝ => ((t : ℂ) - 1) * dedekindZeta K t)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => (t - 1) * M) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using hbound t ht
    · have hc : Filter.Tendsto (fun t : ℝ => (t - 1) * M) (nhds 1) (nhds ((1 - 1) * M)) :=
        ((continuous_id.sub continuous_const).mul continuous_const).tendsto 1
      rw [sub_self, zero_mul] at hc
      exact hc.mono_left nhdsWithin_le_nhds
  have hres := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have h0 : ((dedekindZeta_residue K : ℝ) : ℂ) = 0 := tendsto_nhds_unique hres hlim0
  exact dedekindZeta_residue_ne_zero K (Complex.ofReal_eq_zero.mp h0)

/-- Mathlib's `dedekindZeta K s` is the junk value `0` for `Re s ≤ 1`. In particular the naive
statement "`ZetaGRH K → ∀ s, 1/2 < Re s → s ≠ 1 → dedekindZeta K s ≠ 0`" is false whenever
`ZetaGRH K` holds; the correct statement is `dedekindZeta_ne_zero_of_zetaGRH`. -/
theorem dedekindZeta_eq_zero_of_re_le_one {s : ℂ} (hs : s.re ≤ 1) : dedekindZeta K s = 0 :=
  tsum_eq_zero_of_not_summable (not_lSeriesSummable_dedekindZeta K hs)

/-- **GRH for the Dedekind zeta function in continuation form.** Mathlib's `dedekindZeta K` is only
meaningful for `Re s > 1`. Under `ZetaGRH K`, *every* function `f` holomorphic on `ℂ ∖ {1}` that
agrees with `dedekindZeta K` on `Re s > 1` (such `f` exists,
`exists_dedekindZeta_continuation_ne_zero_of_zetaGRH` or
`DedekindZetaZeroFree.dedekindZeta_continuation`, and is unique on `ℂ ∖ {1}`) has no zeros in
`Re s > 1/2`, `s ≠ 1`. -/
theorem dedekindZeta_ne_zero_of_zetaGRH (K : Type) [Field K] [NumberField K] :
    ZetaGRH K → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) →
      (∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) →
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → f s ≠ 0 := by
  intro h f hf hfz s hs hs1 hfs
  set L := New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) with hLdef
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => (z - 1) * f z) ({1}ᶜ : Set ℂ) :=
    (((differentiable_id.sub_const (1 : ℂ)).differentiableOn).mul hf).analyticOnNhd hopen
  have hL : AnalyticOnNhd ℂ L ({1}ᶜ : Set ℂ) :=
    fun z _ => (differentiable_entireRayHeckeL_zeta K).analyticAt z
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    simp
  have hev : (fun z : ℂ => (z - 1) * f z) =ᶠ[nhds (2 : ℂ)] L := by
    have h_open : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [h_open] with z hz
    show (z - 1) * f z = L z
    rw [hfz z hz, hLdef, entireRayHeckeL_zeta_eq K hz]
  have heq := hg.eqOn_of_preconnected_of_eventuallyEq hL hconn h2 hev
  have hs' : s ∈ ({1}ᶜ : Set ℂ) := hs1
  have := heq hs'
  simp only [hfs, mul_zero] at this
  exact h s hs this.symm

/-- Under `ZetaGRH K` there is a holomorphic continuation of `ζ_K` to `ℂ ∖ {1}` without zeros in
`Re s > 1/2`. -/
theorem exists_dedekindZeta_continuation_ne_zero_of_zetaGRH (h : ZetaGRH K) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) ∧
      ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → f s ≠ 0 := by
  have hf : DifferentiableOn ℂ (fun s : ℂ =>
      New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) s / (s - 1))
      ({1}ᶜ : Set ℂ) :=
    (differentiable_entireRayHeckeL_zeta K).differentiableOn.div
      ((differentiable_id.sub_const (1 : ℂ)).differentiableOn)
      (fun s hs => sub_ne_zero.mpr hs)
  have hfz : ∀ s : ℂ, 1 < s.re →
      New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) s / (s - 1) =
        dedekindZeta K s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h0
      rw [sub_eq_zero.mp h0] at hs
      simp at hs
    rw [entireRayHeckeL_zeta_eq K hs, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hs1]
  exact ⟨_, hf, hfz, dedekindZeta_ne_zero_of_zetaGRH K h _ hf hfz⟩

/-- The literal Mathlib-`dedekindZeta` form is true exactly on `Re s > 1` (and there it holds
unconditionally, `dedekindZeta_ne_zero_of_one_lt_re`). -/
theorem dedekindZeta_ne_zero_iff_one_lt_re (s : ℂ) : dedekindZeta K s ≠ 0 ↔ 1 < s.re := by
  refine ⟨fun h => ?_, fun h => dedekindZeta_ne_zero_of_one_lt_re K h⟩
  by_contra hle
  exact h (dedekindZeta_eq_zero_of_re_le_one K (not_lt.mp hle))

end NumberField

end Odlyzko

