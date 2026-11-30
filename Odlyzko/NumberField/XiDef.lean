/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Upstream
import DedekindZetaZeroFree.LFunctions.Hecke.FunctionalEquation.Principal

/-!
# The completed Dedekind zeta function `ξ_K` and the GRH hypothesis in upstream form
-/

namespace Odlyzko

open NumberField

/-- GRH for `ζ_K`, in exactly the form of the conclusions of the upstream theorems
`LiteratureERH.totallyReal_poleRemovedZeta` and `LiteratureERH.cm_poleRemovedZeta`:
the entire function `(s-1) ζ_K(s)` has no zeros in `Re s > 1/2`. -/
def ZetaGRH (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ ρ : ℂ, 1 / 2 < ρ.re →
    New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0

/-- The entire completed zeta function
`ξ_K(s) = s (s-1) |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} ζ_K(s)`, defined as the pole-cleared
completed function of the theta pair of `K` from `DedekindZetaZeroFree`. -/
noncomputable def xi (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  DedekindZetaZeroFree.Hecke.poleCleared
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair K)

end Odlyzko
