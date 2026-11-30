/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import Odlyzko.Main

namespace Odlyzko
open NumberField Module Real

/-- Unramified at every finite prime (stated elementarily: all ramification indices are 1;
residue field extensions of number fields are automatically separable).

Note on the spelling: the elementary index `sSup {n | map f p ≤ P ^ n}` is named
`Ideal.ramificationIdx' p P` in this Mathlib (the ring map is the implicit `algebraMap`).
`Ideal.ramificationIdx` is now a different, two-argument function, so the older three-argument
spelling `Ideal.ramificationIdx (algebraMap (𝓞 K) (𝓞 L)) (P.comap _) P` does not typecheck.
The two indices agree here: see `isUnramifiedEverywhere_iff_ramificationIdx` below. -/
def IsUnramifiedEverywhere (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Prop :=
  ∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ →
    Ideal.ramificationIdx' (P.comap (algebraMap (𝓞 K) (𝓞 L))) P = 1

/-- Bridge: for a nonzero prime `P` of `𝓞 L`, the elementary ramification index is `1` iff
`P` does not divide the relative different. -/
theorem ramificationIdx'_eq_one_iff_not_dvd_differentIdeal (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (P : Ideal (𝓞 L)) [hP : P.IsPrime] (hP0 : P ≠ ⊥) :
    Ideal.ramificationIdx' (P.comap (algebraMap (𝓞 K) (𝓞 L))) P = 1 ↔
      ¬ P ∣ differentIdeal (𝓞 K) (𝓞 L) := by
  have hp : P.under (𝓞 K) ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hP0
  have : Ring.HasFiniteQuotients (𝓞 K) := .of_module_finite ℤ _
  rw [not_dvd_differentIdeal_iff, ← Ideal.ramificationIdx_eq_one_iff,
    ← Ideal.ramificationIdx'_eq_ramificationIdx (P.under (𝓞 K)) P hp]

/-- Sanity: the same notion with Mathlib's new localization-length ramification index
`P.ramificationIdx (𝓞 K)`. -/
theorem isUnramifiedEverywhere_iff_ramificationIdx (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] :
    IsUnramifiedEverywhere K L ↔
      ∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 K) = 1 := by
  refine forall_congr' fun P => forall_congr' fun hP => forall_congr' fun hP0 => ?_
  have := hP
  have hp : P.under (𝓞 K) ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hP0
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (P.under (𝓞 K)) P hp]

/-- Sanity: equivalence with Mathlib's notion(s): the relative different is trivial. -/
theorem isUnramifiedEverywhere_iff_differentIdeal (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] :
    IsUnramifiedEverywhere K L ↔ differentIdeal (𝓞 K) (𝓞 L) = ⊤ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      exact differentIdeal_ne_bot (A := 𝓞 K) (B := 𝓞 L) (le_bot_iff.mp hle)
    have hPprime : P.IsPrime := hPmax.isPrime
    exact (ramificationIdx'_eq_one_iff_not_dvd_differentIdeal K L P hP0).mp (h P hPprime hP0)
      (Ideal.dvd_iff_le.mpr hle)
  · intro h P hP hP0
    have := hP
    rw [ramificationIdx'_eq_one_iff_not_dvd_differentIdeal K L P hP0, h, Ideal.dvd_iff_le]
    intro hle
    exact hP.ne_top (top_le_iff.mp hle)

/-- An extension unramified at all finite primes has the same root discriminant. -/
theorem abs_discr_eq_pow_of_isUnramifiedEverywhere (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (h : IsUnramifiedEverywhere K L) :
    |discr L| = |discr K| ^ finrank K L := by
  have h1 := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  rw [(isUnramifiedEverywhere_iff_differentIdeal K L).mp h, Ideal.absNorm_top, one_mul] at h1
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, h1]
  push_cast
  rfl

theorem rootDiscr_eq_of_isUnramifiedEverywhere (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (h : IsUnramifiedEverywhere K L) :
    ((|discr L| : ℤ) : ℝ) ^ (1 / (finrank ℚ L : ℝ)) =
      ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) := by
  have hd := abs_discr_eq_pow_of_isUnramifiedEverywhere K L h
  have hmul : finrank ℚ K * finrank K L = finrank ℚ L := Module.finrank_mul_finrank ℚ K L
  have hK : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hKL : (0 : ℝ) < (finrank K L : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank K L)
  rw [hd, ← hmul, Int.cast_pow, Nat.cast_mul, ← Real.rpow_natCast,
    ← Real.rpow_mul (abs_discr_cast_pos K).le]
  congr 1
  field_simp

/-- **Bounded unramified towers.** If `B < 8π e^{γ+π/2}`, there is `N` such that for every number
field `K` of root discriminant `≤ B`, every totally real extension `L/K` unramified at all finite
primes has `[L : ℚ] < N`. (GRH for `ζ_L` from the upstream axiom.) -/
theorem totallyReal_unramified_degree_lt {B : ℝ}
    (hB : B < 8 * π * Real.exp (eulerMascheroniConstant + π / 2)) :
    ∃ N : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsTotallyReal L], ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ)) ≤ B →
      IsUnramifiedEverywhere K L → finrank ℚ L < N := by
  obtain ⟨N, hN⟩ := totallyReal_degree_lt_of_rootDiscr_le hB
  refine ⟨N, fun K L _ _ _ _ _ _ hK h => hN L ?_⟩
  rw [rootDiscr_eq_of_isUnramifiedEverywhere K L h]
  exact hK

end Odlyzko

