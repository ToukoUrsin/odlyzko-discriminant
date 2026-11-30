/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Defs
import Odlyzko.NumberField.XiDef
import Odlyzko.NumberField.XiBasic
import Odlyzko.NumberField.XiNonvanishing
import Odlyzko.NumberField.ZetaLogDeriv
import Odlyzko.NumberField.XiLogDeriv

/-!
# The `ZetaData` of a number field satisfying GRH
-/

namespace Odlyzko

open NumberField

variable (K : Type) [Field K] [NumberField K]

/-- The analytic data of `ζ_K` under GRH: `d = |d_K|`, signature `(r₁, r₂)`, the entire
completed zeta function `ξ_K`, and the prime-power expansion of `-ζ_K'/ζ_K`. -/
noncomputable def zetaData (h : ZetaGRH K) : ZetaData where
  d := ((|discr K| : ℤ) : ℝ)
  r₁ := InfinitePlace.nrRealPlaces K
  r₂ := InfinitePlace.nrComplexPlaces K
  ξ := xi K
  ι := IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ
  c := fun p => Real.log (Ideal.absNorm p.1.asIdeal)
  x := fun p => (p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal)
  Z := fun σ => -(logDeriv (dedekindZeta K) (σ : ℂ)).re
  diff := xi_differentiable K
  fe := xi_one_sub K
  ne_zero := fun _ hs => xi_ne_zero_of_grh K h hs
  growth := xi_growth K
  c_nonneg := fun _ => Real.log_natCast_nonneg _
  x_nonneg := fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  hasSum_Z := fun _ hσ => hasSum_neg_logDeriv_dedekindZeta K hσ
  logDeriv_eq := fun _ hσ => xi_logDeriv_re K hσ

@[simp] theorem zetaData_d (h : ZetaGRH K) : (zetaData K h).d = ((|discr K| : ℤ) : ℝ) := rfl
@[simp] theorem zetaData_r₁ (h : ZetaGRH K) :
    (zetaData K h).r₁ = InfinitePlace.nrRealPlaces K := rfl
@[simp] theorem zetaData_r₂ (h : ZetaGRH K) :
    (zetaData K h).r₂ = InfinitePlace.nrComplexPlaces K := rfl

end Odlyzko
