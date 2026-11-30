/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.NumberField.XiDef
import Odlyzko.NumberField.XiBasic
import DedekindZetaZeroFree.LFunctions.Dedekind.WeightedIdealEulerProducts

/-!
# GRH for `ζ_K` (upstream form) implies `ξ_K(s) ≠ 0` for `Re s > 1/2`
-/

namespace Odlyzko

open NumberField

variable (K : Type) [Field K] [NumberField K]

/-- The trivial Dirichlet character of modulus `1` is identically `1`. -/
private lemma one_dirichletCharacter_one_apply (x : ZMod 1) :
    (1 : DirichletCharacter ℂ 1) x = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton x)

/-- The norm character attached to the trivial character of modulus `1` is principal. -/
private lemma normRayClassChar_one_isPrincipal :
    (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)).IsPrincipal := by
  rw [New.normRayClassChar_isPrincipal_iff]
  intro I _ _
  exact one_dirichletCharacter_one_apply _

/-- The ideal series of the trivial norm character is the Dedekind zeta function. -/
private lemma tsum_normRayClassChar_one {s : ℂ} (hs : 1 < s.re) :
    (∑' I : Ideal (𝓞 K), New.normRayClassChar K (1 : DirichletCharacter ℂ 1) I *
      (I.absNorm : ℂ) ^ (-s)) = dedekindZeta K s := by
  rw [New.tsum_rayClassChar_eq_tsum_ne_bot,
    ← (DedekindZetaZeroFree.AbelianQuotient.dedekindZeta_hasSum_nonzeroIdeals K s hs).tsum_eq]
  refine tsum_congr fun I => ?_
  rw [New.normRayClassChar_apply, ite_eq_right I.2, one_dirichletCharacter_one_apply, one_mul]

/-- Under `ZetaGRH K` the entire function `(s-1) ζ_K(s)` exists (the `dite` defining
`New.entireRayHeckeL` is in its first branch) and has no zeros in `Re s > 1/2`. -/
private lemma exists_isEntireRayHeckeL_of_grh (h : ZetaGRH K) :
    ∃ L : ℂ → ℂ,
      New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) L ∧
      ∀ ρ : ℂ, 1 / 2 < ρ.re → L ρ ≠ 0 := by
  by_cases hex : ∃ L : ℂ → ℂ,
      New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) L
  · obtain ⟨L, hL⟩ := hex
    refine ⟨L, hL, fun ρ hρ => ?_⟩
    have hρ' := h ρ hρ
    rwa [New.entireRayHeckeL_eq_of_isEntireRayHeckeL hL] at hρ'
  · exfalso
    have h1 := h 1 (by norm_num)
    apply h1
    rw [New.entireRayHeckeL, dite_eq_right hex]
    rfl

private lemma Gammaℂ_ne_zero_of_re_pos' {s : ℂ} (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have h2π : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  rw [Complex.cpow_def_of_ne_zero h2π]
  exact Complex.exp_ne_zero _

private lemma abs_discr_cast_ne_zero : (((|discr K| : ℤ) : ℂ)) ≠ 0 :=
  Int.cast_ne_zero.mpr (abs_ne_zero.mpr (discr_ne_zero K))

/-- Global identity `ξ(s) Γ_ℝ(s)^{-r₁} Γ_ℂ(s)^{-r₂} = s |d|^{s/2} L(s)` between entire functions,
where `L(s) = (s-1) ζ_K(s)`. -/
private lemma xi_mul_inv_Gamma_eq {L : ℂ → ℂ}
    (hL : New.IsEntireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) L)
    (s : ℂ) :
    xi K s * (Complex.Gammaℝ s)⁻¹ ^ InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ s)⁻¹ ^ InfinitePlace.nrComplexPlaces K =
      s * (((|discr K| : ℤ) : ℂ)) ^ (s / 2) * L s := by
  have hF1 : Differentiable ℂ (fun z : ℂ =>
      xi K z * (Complex.Gammaℝ z)⁻¹ ^ InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ z)⁻¹ ^ InfinitePlace.nrComplexPlaces K) := by
    have h1 : Differentiable ℂ (fun z : ℂ => xi K z) := xi_differentiable K
    have h2 : Differentiable ℂ
        (fun z : ℂ => (Complex.Gammaℝ z)⁻¹ ^ InfinitePlace.nrRealPlaces K) :=
      Complex.differentiable_Gammaℝ_inv.pow _
    have h3 : Differentiable ℂ
        (fun z : ℂ => (Complex.Gammaℂ z)⁻¹ ^ InfinitePlace.nrComplexPlaces K) :=
      Complex.differentiable_Gammaℂ_inv.pow _
    exact (h1.mul h2).mul h3
  have hF2 : Differentiable ℂ (fun z : ℂ =>
      z * (((|discr K| : ℤ) : ℂ)) ^ (z / 2) * L z) := by
    have h1 : Differentiable ℂ (fun z : ℂ => z) := differentiable_id
    have h2 : Differentiable ℂ (fun z : ℂ => (((|discr K| : ℤ) : ℂ)) ^ (z / 2)) :=
      (h1.div_const (2 : ℂ)).const_cpow (Or.inl (abs_discr_cast_ne_zero K))
    have h3 : Differentiable ℂ (fun z : ℂ => L z) := hL.1
    exact (h1.mul h2).mul h3
  have heq : ∀ z : ℂ, 1 < z.re →
      xi K z * (Complex.Gammaℝ z)⁻¹ ^ InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ z)⁻¹ ^ InfinitePlace.nrComplexPlaces K =
      z * (((|discr K| : ℤ) : ℂ)) ^ (z / 2) * L z := by
    intro z hz
    have ha : Complex.Gammaℝ z ^ InfinitePlace.nrRealPlaces K ≠ 0 :=
      pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
    have hb : Complex.Gammaℂ z ^ InfinitePlace.nrComplexPlaces K ≠ 0 :=
      pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos' (by linarith))
    have hLz : L z = (z - 1) * dedekindZeta K z := by
      rw [hL.2 z hz, ite_eq_left (normRayClassChar_one_isPrincipal K), tsum_normRayClassChar_one K hz]
    have key : ∀ a b D ζ : ℂ, a ≠ 0 → b ≠ 0 →
        z * (z - 1) * (D * a * b * ζ) * a⁻¹ * b⁻¹ = z * D * ((z - 1) * ζ) := by
      intro a b D ζ ha hb
      calc z * (z - 1) * (D * a * b * ζ) * a⁻¹ * b⁻¹
          = z * D * ((z - 1) * ζ) * (a * a⁻¹) * (b * b⁻¹) := by ring
        _ = z * D * ((z - 1) * ζ) := by
          rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_one, mul_one]
    rw [xi_eq_of_one_lt_re K hz, hLz, inv_pow, inv_pow]
    exact key _ _ _ _ ha hb
  have h_eqOn : Set.EqOn
      (fun z : ℂ => xi K z * (Complex.Gammaℝ z)⁻¹ ^ InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ z)⁻¹ ^ InfinitePlace.nrComplexPlaces K)
      (fun z : ℂ => z * (((|discr K| : ℤ) : ℂ)) ^ (z / 2) * L z) Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ ↦ hF1.analyticAt z) (fun z _ ↦ hF2.analyticAt z) isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) ?_
    have h_open : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [h_open] with z hz
    exact heq z hz
  exact h_eqOn (Set.mem_univ s)

theorem xi_ne_zero_of_grh (h : ZetaGRH K) {s : ℂ} (hs : 1 / 2 < s.re) : xi K s ≠ 0 := by
  obtain ⟨L, hL, hLne⟩ := exists_isEntireRayHeckeL_of_grh K h
  intro hxi
  have hid := xi_mul_inv_Gamma_eq K hL s
  rw [hxi, zero_mul, zero_mul] at hid
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    norm_num at hs
  have hD : (((|discr K| : ℤ) : ℂ)) ^ (s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (abs_discr_cast_ne_zero K)]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero (mul_ne_zero hs0 hD) (hLne s hs) hid.symm

end Odlyzko
