/-
This file contains third-party code; see also the file NOTICE.

Source: https://github.com/AxiomMath/erh-totally-real, commit
c578e9b1b80b7d649bde82eb8f0ff02d176ae301 (2026-11-29), licensed under the Apache License,
Version 2.0 (a copy is in the file LICENSE).
* Namespace `New` below, from `open scoped NumberField Classical` to
  `entireRayHeckeL_eq_of_isEntireRayHeckeL`, is copied from
  `lean/Lib/Analytic/HeckeHalfPlane.lean`.
* The statements of the two axioms in namespace `LiteratureERH` are the statements of the theorems
  `totallyReal_poleRemovedZeta` and `cm_poleRemovedZeta` in `main.lean`.

This file was changed by Touko Ursin on 2026-11-29 (this header was added on
2026-11-30): the `module` line and the imports are replaced by `import Mathlib` and one
DedekindZetaZeroFree import; the module docstring is replaced; the modifiers `public` and
`@[expose] public` are removed from 9 declarations; everything after
`entireRayHeckeL_eq_of_isEntireRayHeckeL` is left out; the two theorems of `main.lean` are
declared as axioms, without their proofs.

Changes and additions: Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import DedekindZetaZeroFree.Arithmetic.RayClasses.Character

/-!
# Upstream results assumed by this project

This file is the *only* place where axioms are introduced.

* The definitions `New.normRayClassChar`, `New.IsEntireRayHeckeL`, `New.entireRayHeckeL` (and the
  lemmas needed to state them) are copied from
  `erh-totally-real/lean/Lib/Analytic/HeckeHalfPlane.lean` (github.com/AxiomMath/erh-totally-real,
  commit c578e9b), over `DedekindZetaZeroFree.RayClassCharacter`
  (github.com/AxiomMath/DedekindZetaZeroFree). The only differences from upstream are listed in the
  header above; no definition differs. They are definitions and proved lemmas, not axioms.
* The two axioms in namespace `LiteratureERH` are the statements of the theorems of the same name in
  `erh-totally-real/main.lean` (commit c578e9b), copied verbatim.

These two statements are GRH for `ζ_K` (totally real, resp. CM, `K`; for `K = ℚ` the Riemann
hypothesis). Upstream proves them only modulo its own axioms `External.averagedColmez`,
`External.dasguptaKakde`, `External.dkswDyadicUnits`; none of this is re-verified here.
-/

open scoped NumberField Classical

namespace New

private lemma prime_dvd_multiset_prod {p : ℕ} (hp : p.Prime) {s : Multiset ℕ} (h : p ∣ s.prod) :
    ∃ n ∈ s, p ∣ n := by
  induction s using Multiset.induction_on with
  | empty => exact absurd (Nat.eq_one_of_dvd_one (by simpa using h)) hp.ne_one
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨n, hn, hpn⟩ := ih hs
      exact ⟨n, Multiset.mem_cons_of_mem hn, hpn⟩

/-- A nonzero ideal `I` of `𝓞 k` is coprime to `(q : 𝓞 k)` iff `q.Coprime I.absNorm`. -/
lemma sup_span_natCast_eq_top_iff_coprime {k : Type} [Field k] [NumberField k]
    {q : ℕ} {I : Ideal (𝓞 k)} (hI : I ≠ ⊥) :
    I ⊔ Ideal.span {(q : 𝓞 k)} = ⊤ ↔ q.Coprime I.absNorm := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [Ideal.absNorm_eq_one_iff]
  have : NeZero q := ⟨hq⟩
  set m : Ideal (𝓞 k) := Ideal.span {(q : 𝓞 k)}
  constructor
  · intro hsup
    by_contra hncop
    have hgcd_ne : q.gcd I.absNorm ≠ 1 := hncop
    set p : ℕ := (q.gcd I.absNorm).minFac
    have hp : p.Prime := Nat.minFac_prime hgcd_ne
    have hp_q : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hp_I : p ∣ I.absNorm := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have h_prod : I.absNorm =
        ((UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm).prod := by
      have h_eq : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
        associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)
      conv_lhs => rw [← h_eq]
      rw [map_multiset_prod]
    rw [h_prod] at hp_I
    obtain ⟨n, hn_mem, hp_n⟩ := prime_dvd_multiset_prod hp hp_I
    obtain ⟨P, hP_mem, rfl⟩ := Multiset.mem_map.mp hn_mem
    have hP_prime : P.IsPrime := (Ideal.mem_normalizedFactors_iff hI).mp hP_mem |>.1
    have hI_le_P : I ≤ P := (Ideal.mem_normalizedFactors_iff hI).mp hP_mem |>.2
    have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ hI (le_bot_iff.mp (hbot ▸ hI_le_P))
    have : P.IsPrime := hP_prime
    have : NeZero P := ⟨hP_ne_bot⟩
    have hP_under_prime : (P.under ℤ).absNorm.Prime := Nat.absNorm_under_prime P
    have hP_pow : (P.under ℤ).absNorm ^ P.inertiaDeg ℤ = P.absNorm :=
      (P.under ℤ).absNorm_pow_inertiaDeg P
    have hp_dvd_under : p ∣ (P.under ℤ).absNorm :=
      hp.dvd_of_dvd_pow (hP_pow.symm ▸ hp_n)
    have hp_eq_under : (P.under ℤ).absNorm = p :=
      ((Nat.prime_dvd_prime_iff_eq hp hP_under_prime).mp hp_dvd_under).symm
    have hp_mem_under : (p : ℤ) ∈ P.under ℤ := by
      obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (P.under ℤ)
      have ha_abs : a.natAbs = p := by
        have h := congrArg Ideal.absNorm ha
        rw [hp_eq_under, Ideal.absNorm_span_singleton, Algebra.norm_self] at h
        simpa using h.symm
      rw [ha, Ideal.mem_span_singleton, ← Int.natAbs_dvd_natAbs, ha_abs, Int.natAbs_natCast]
    have hp_mem_P : (p : 𝓞 k) ∈ P := by
      simpa [Ideal.mem_under] using hp_mem_under
    have hq_mem_P : (q : 𝓞 k) ∈ P := by
      obtain ⟨r, hr⟩ := hp_q
      rw [hr, Nat.cast_mul]
      exact P.mul_mem_right (r : 𝓞 k) hp_mem_P
    have hm_le_P : m ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hq_mem_P
    exact hP_prime.ne_top (top_unique (hsup ▸ sup_le hI_le_P hm_le_P))
  · intro hcop
    by_contra hne
    obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (I ⊔ m) hne
    have hI_le_P : I ≤ P := le_sup_left.trans hle
    have hm_le_P : m ≤ P := le_sup_right.trans hle
    have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ hI (le_bot_iff.mp (hbot ▸ hI_le_P))
    have : P.IsPrime := hP_max.isPrime
    have : P.IsMaximal := hP_max
    have : NeZero P := ⟨hP_ne_bot⟩
    have hP_under_prime : (P.under ℤ).absNorm.Prime := Nat.absNorm_under_prime P
    set p : ℕ := (P.under ℤ).absNorm
    have hq_mem_under : (q : ℤ) ∈ P.under ℤ := by
      have hqP : (q : 𝓞 k) ∈ P := (Ideal.span_singleton_le_iff_mem P).mp hm_le_P
      simpa [Ideal.mem_under] using hqP
    have hp_dvd_q : p ∣ q := by
      have h_le_span : Ideal.span {(q : ℤ)} ≤ P.under ℤ :=
        (Ideal.span_singleton_le_iff_mem (P.under ℤ)).mpr hq_mem_under
      have h_dvd := Ideal.absNorm_dvd_absNorm_of_le h_le_span
      simpa [Ideal.absNorm_span_singleton, Algebra.norm_self] using h_dvd
    have hp_dvd_I : p ∣ I.absNorm := by
      have h1 : p ∣ p ^ P.inertiaDeg ℤ := dvd_pow_self p (P.inertiaDeg_pos ℤ).ne'
      rw [(P.under ℤ).absNorm_pow_inertiaDeg P] at h1
      exact h1.trans (Ideal.absNorm_dvd_absNorm_of_le hI_le_P)
    exact hP_under_prime.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_q hp_dvd_I))

private lemma algebra_norm_pos_of_forall_real_pos {k : Type} [Field k] [NumberField k]
    {α : 𝓞 k} (hα : α ≠ 0) (hpos : ∀ φ : k →+* ℝ, 0 < φ (α : k)) :
    0 < Algebra.norm ℤ α := by
  have hα_k : (α : k) ≠ 0 := by
    intro h0
    exact hα (Subtype.ext h0)
  suffices hC : 0 < (Algebra.norm ℚ (α : k) : ℝ) by
    have h_coe : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : k) :=
      Algebra.coe_norm_int α
    exact_mod_cast (by rwa [← h_coe] at hC : (0 : ℝ) < (Algebra.norm ℤ α : ℤ))
  have h_prod : ((Algebra.norm ℚ (α : k) : ℝ) : ℂ) = ∏ σ : k →ₐ[ℚ] ℂ, σ (α : k) := by
    simpa [Complex.ofReal_ratCast] using Algebra.norm_eq_prod_embeddings ℚ ℂ (α : k)
  let c : (k →ₐ[ℚ] ℂ) → (k →ₐ[ℚ] ℂ) := fun σ ↦
    { toRingHom := (starRingEnd ℂ).comp σ.toRingHom
      commutes' := fun r ↦ by simp }
  have hc_inv : ∀ σ, c (c σ) = σ := fun σ ↦ by
    ext x
    simp [c]
  have h_pos_re : ∀ σ : k →ₐ[ℚ] ℂ,
      (c σ = σ → ∃ r : ℝ, 0 < r ∧ σ (α : k) = (r : ℂ)) ∧
      (c σ ≠ σ → ∃ r : ℝ, 0 < r ∧ σ (α : k) * c σ (α : k) = (r : ℂ)) := by
    intro σ
    constructor
    · intro hfix
      have him : ∀ x : k, (σ x).im = 0 := fun x ↦ by
        have hx := AlgHom.congr_fun hfix x
        exact Complex.conj_eq_iff_im.mp hx
      let φ : k →+* ℝ :=
        { toFun := fun x ↦ (σ x).re
          map_one' := by simp
          map_mul' := fun x y ↦ by simp [him x, him y]
          map_zero' := by simp
          map_add' := fun x y ↦ by simp }
      refine ⟨φ (α : k), hpos φ, Complex.ext rfl (by simp [him])⟩
    · intro _
      refine ⟨Complex.normSq (σ (α : k)),
        Complex.normSq_pos.mpr ((map_ne_zero_iff _ σ.injective).mpr hα_k), ?_⟩
      simp [c, Complex.mul_conj]
  have h_exists_pos : ∀ T : Finset (k →ₐ[ℚ] ℂ), (∀ σ ∈ T, c σ ∈ T) →
      ∃ r : ℝ, 0 < r ∧ ∏ σ ∈ T, σ (α : k) = (r : ℂ) := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hT
      by_cases hEmpty : T = ∅
      · subst hEmpty
        exact ⟨1, one_pos, by simp⟩
      · obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        by_cases hfix : c σ = σ
        · let T' := T.erase σ
          have hT'_sub : T' ⊂ T := Finset.erase_ssubset hσ
          have hT'_inv : ∀ τ ∈ T', c τ ∈ T' := by
            intro τ hτ
            rw [Finset.mem_erase] at hτ ⊢
            refine ⟨fun hEq ↦ hτ.1 ?_, hT τ hτ.2⟩
            have := congrArg c hEq
            rwa [hc_inv, hfix] at this
          obtain ⟨r₁, hr₁, hprod₁⟩ := ih T' hT'_sub hT'_inv
          obtain ⟨r₂, hr₂, hσ_eq⟩ := (h_pos_re σ).1 hfix
          refine ⟨r₂ * r₁, mul_pos hr₂ hr₁, ?_⟩
          rw [← Finset.mul_prod_erase T _ hσ, hσ_eq, hprod₁, Complex.ofReal_mul]
        · let T' := (T.erase σ).erase (c σ)
          have hcσ_mem : c σ ∈ T.erase σ := Finset.mem_erase.mpr ⟨hfix, hT σ hσ⟩
          have hT'_sub : T' ⊂ T :=
            (Finset.erase_ssubset hcσ_mem).trans (Finset.erase_ssubset hσ)
          have hT'_inv : ∀ τ ∈ T', c τ ∈ T' := by
            intro τ hτ
            simp only [T', Finset.mem_erase] at hτ ⊢
            refine ⟨fun h1 ↦ hτ.2.1 ?_, fun h2 ↦ hτ.1 ?_, hT τ hτ.2.2⟩
            · have := congrArg c h1
              rwa [hc_inv, hc_inv] at this
            · have := congrArg c h2
              rwa [hc_inv] at this
          obtain ⟨r₁, hr₁, hprod₁⟩ := ih T' hT'_sub hT'_inv
          obtain ⟨r₂, hr₂, hpair⟩ := (h_pos_re σ).2 hfix
          refine ⟨r₂ * r₁, mul_pos hr₂ hr₁, ?_⟩
          rw [← Finset.mul_prod_erase T _ hσ, ← Finset.mul_prod_erase (T.erase σ) _ hcσ_mem,
            ← mul_assoc, hpair, hprod₁, Complex.ofReal_mul]
  obtain ⟨r, hr, h_eq⟩ := h_exists_pos Finset.univ (fun _ _ ↦ Finset.mem_univ _)
  have h_eq' : ((Algebra.norm ℚ (α : k) : ℝ) : ℂ) = (r : ℂ) := h_prod.trans h_eq
  exact Complex.ofReal_injective h_eq' ▸ hr

private lemma algebra_norm_cast_zmod_eq_one {k : Type} [Field k] [NumberField k]
    {q : ℕ} {α : 𝓞 k} (hmod : α - 1 ∈ Ideal.span {(q : 𝓞 k)}) :
    ((Algebra.norm ℤ α : ℤ) : ZMod q) = 1 := by
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.mp hmod
  have hα : α = 1 + (q : ℤ) • β := by
    rw [zsmul_eq_mul, Int.cast_natCast]
    exact eq_add_of_sub_eq' (by simpa [mul_comm] using hβ)
  let b := Module.Free.chooseBasis ℤ (𝓞 k)
  let M : Matrix _ _ ℤ := LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 k) α)
  have hdet : Algebra.norm ℤ α = M.det := by
    rw [Algebra.norm_apply, LinearMap.det_toMatrix b]
  rw [hdet]
  change (Int.castRingHom (ZMod q)) M.det = 1
  rw [RingHom.map_det]
  have hM_eq : M = 1 + (q : ℤ) • LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 k) β) := by
    simp only [M, hα, map_add, map_one, map_zsmul, LinearMap.toMatrix_one]
  suffices hM : (Int.castRingHom (ZMod q)).mapMatrix M = 1 by rw [hM, Matrix.det_one]
  rw [hM_eq, map_add, map_one, map_zsmul]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, zsmul_eq_mul]
  simp

/-- The narrow ray-class character `χ ∘ Nm_{k/ℚ}` of modulus `q 𝓞 k` induced by a Dirichlet
character `χ : DirichletCharacter ℂ q`. -/
noncomputable def normRayClassChar (k : Type) [Field k] [NumberField k]
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DedekindZetaZeroFree.RayClassCharacter k (Ideal.span {(q : 𝓞 k)}) where
  toFun I := if I = ⊥ then 0 else χ I.absNorm
  map_mul' I J := by
    by_cases hI : I = ⊥
    · simp [hI]
    · by_cases hJ : J = ⊥
      · simp [hJ]
      · have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
        simp [hI, hJ, hIJ, map_mul]
  map_top' := by simp
  eq_zero_iff' I := by
    by_cases hI : I = ⊥
    · simp [hI]
    · simp only [hI, ite_false, false_or, ne_eq, sup_span_natCast_eq_top_iff_coprime hI]
      constructor
      · intro h0 hcop
        have hu : IsUnit ((I.absNorm : ℕ) : ZMod q) := by
          rcases eq_or_ne q 0 with rfl | hq
          · have h1 : I.absNorm = 1 := by simpa using hcop
            simp [h1]
          · have : NeZero q := ⟨hq⟩
            exact (ZMod.isUnit_iff_coprime I.absNorm q).2 (Nat.Coprime.symm hcop)
        exact (hu.map χ).ne_zero h0
      · intro hncop
        have hnu : ¬IsUnit ((I.absNorm : ℕ) : ZMod q) := by
          intro hu
          apply hncop
          rcases eq_or_ne q 0 with rfl | hq
          · have h1 : I.absNorm = 1 := by
              have : IsUnit (I.absNorm : ℤ) := hu
              rw [Int.isUnit_iff] at this
              omega
            simp [h1]
          · have : NeZero q := ⟨hq⟩
            exact Nat.Coprime.symm ((ZMod.isUnit_iff_coprime I.absNorm q).1 hu)
        exact χ.map_nonunit hnu
  map_span' α hα hmod hpos := by
    have hne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hα
    rw [ite_eq_right hne, Ideal.absNorm_span_singleton]
    have hnorm_pos : 0 < Algebra.norm ℤ α := algebra_norm_pos_of_forall_real_pos hα hpos
    have hcast : (((Algebra.norm ℤ α).natAbs : ℕ) : ZMod q) = 1 := by
      have h1 : (((Algebra.norm ℤ α).natAbs : ℤ) : ZMod q) = 1 := by
        rw [Int.natAbs_of_nonneg hnorm_pos.le]
        exact algebra_norm_cast_zmod_eq_one hmod
      simpa using h1
    rw [hcast, map_one]

@[simp]
lemma normRayClassChar_apply (k : Type) [Field k] [NumberField k]
    {q : ℕ} (χ : DirichletCharacter ℂ q) (I : Ideal (𝓞 k)) :
    normRayClassChar k χ I = if I = ⊥ then 0 else χ I.absNorm := rfl

lemma normRayClassChar_isPrincipal_iff (k : Type) [Field k] [NumberField k]
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (normRayClassChar k χ).IsPrincipal ↔
      ∀ I : Ideal (𝓞 k), I ≠ ⊥ → q.Coprime I.absNorm → χ I.absNorm = 1 := by
  constructor
  · intro h I hI hcop
    simpa [normRayClassChar, hI] using h I hI ((sup_span_natCast_eq_top_iff_coprime hI).2 hcop)
  · intro h I hI hsup
    simpa [normRayClassChar, hI] using h I hI ((sup_span_natCast_eq_top_iff_coprime hI).1 hsup)

lemma tsum_rayClassChar_eq_tsum_ne_bot {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) (s : ℂ) :
    (∑' I : Ideal (𝓞 k), χ I * (I.absNorm : ℂ) ^ (-s)) =
      ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, χ I.1 * (I.1.absNorm : ℂ) ^ (-s) := by
  symm
  refine tsum_subtype_eq_of_support_subset (s := {I : Ideal (𝓞 k) | I ≠ ⊥})
    (f := fun I : Ideal (𝓞 k) ↦ χ I * (I.absNorm : ℂ) ^ (-s)) fun I hI ↦ ?_
  simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hI ⊢
  intro hbot
  subst hbot
  have h0 : χ ⊥ = 0 := (χ.eq_zero_iff' ⊥).mpr (Or.inl rfl)
  simp [h0] at hI

/-- `L : ℂ → ℂ` is the entire completion of the Hecke `L`-function of a narrow ray-class character
`χ : DedekindZetaZeroFree.RayClassCharacter k m`: entire on `ℂ`, and on `Re s > 1` equal to
`(if χ.IsPrincipal then s - 1 else 1) * ∑' I : Ideal (𝓞 k), χ I * (I.absNorm : ℂ) ^ (-s)`. -/
def IsEntireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
  ∀ s : ℂ, 1 < s.re →
    L s = (if χ.IsPrincipal then s - 1 else 1) *
      ∑' I : Ideal (𝓞 k), χ I * (I.absNorm : ℂ) ^ (-s)

/-- The unique entire completion of the Hecke `L`-function of
`χ : DedekindZetaZeroFree.RayClassCharacter k m` (and `0` if none exists). -/
noncomputable def entireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) : ℂ → ℂ :=
  if h : ∃ L : ℂ → ℂ, IsEntireRayHeckeL k χ L then h.choose else 0

lemma IsEntireRayHeckeL.unique {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} {χ : DedekindZetaZeroFree.RayClassCharacter k m} {L₁ L₂ : ℂ → ℂ}
    (h₁ : IsEntireRayHeckeL k χ L₁) (h₂ : IsEntireRayHeckeL k χ L₂) : L₁ = L₂ := by
  have h_eqOn : Set.EqOn L₁ L₂ Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ ↦ h₁.1.analyticAt z) (fun z _ ↦ h₂.1.analyticAt z) isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) ?_
    have h_open : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [h_open] with s hs
    rw [h₁.2 s hs, h₂.2 s hs]
  exact funext fun z ↦ h_eqOn (Set.mem_univ z)

lemma entireRayHeckeL_eq_of_isEntireRayHeckeL {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} {χ : DedekindZetaZeroFree.RayClassCharacter k m} {L : ℂ → ℂ}
    (hL : IsEntireRayHeckeL k χ L) : entireRayHeckeL k χ = L := by
  have hex : ∃ L' : ℂ → ℂ, IsEntireRayHeckeL k χ L' := ⟨L, hL⟩
  rw [entireRayHeckeL, dite_eq_left hex]
  exact hex.choose_spec.unique hL

end New

noncomputable section
open New NumberField

namespace LiteratureERH

/-- The pole-removed Dedekind zeta function of every totally real field.
(Statement of `LiteratureERH.totallyReal_poleRemovedZeta`, erh-totally-real/main.lean, verbatim.) -/
axiom totallyReal_poleRemovedZeta
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0

/-- The pole-removed Dedekind zeta function of every CM field.
(Statement of `LiteratureERH.cm_poleRemovedZeta`, erh-totally-real/main.lean, verbatim.) -/
axiom cm_poleRemovedZeta
    (K : Type) [Field K] [NumberField K] [IsCMField K]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0

end LiteratureERH
