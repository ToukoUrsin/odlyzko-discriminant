/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Odlyzko.Corollaries.Primes

/-!
# The GRH Basic Inequality of Tsfasman–Vlăduţ for families of number fields

M. Tsfasman, S. Vlăduţ, *Infinite global fields and the generalized Brauer–Siegel theorem*,
Moscow Math. J. 2 (2002), GRH Theorem 3.1 / GRH Corollary A: for an asymptotically exact family
of number fields, with genus `g = log √|D|`, `φ_q = lim N_q / g`, `φ_ℝ = lim r₁ / g`,
`φ_ℂ = lim r₂ / g`, under GRH

`∑_q φ_q log q / (√q - 1) + φ_ℝ (log (2√(2π)) + π/4 + γ/2) + φ_ℂ (log 8π + γ) ≤ 1`.

This is the passage to the limit from the finite-level `basic_inequality_of_zetaGRH`.
-/

namespace Odlyzko

open NumberField Filter Topology Real

/-- Number of prime ideals of `K` of absolute norm `q`. -/
noncomputable def primeCount (K : Type) [Field K] [NumberField K] (q : ℕ) : ℕ :=
  Nat.card {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q}

/-- Sanity: there are finitely many primes of a given norm (so `Nat.card` is not junk). -/
theorem finite_primes_of_absNorm_eq (K : Type) [Field K] [NumberField K] (q : ℕ) :
    Finite {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // Ideal.absNorm P.asIdeal = q} := by
  have h : {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | Ideal.absNorm P.asIdeal ≤ q}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le q
  have h' : {P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | Ideal.absNorm P.asIdeal = q}.Finite :=
    h.subset fun P hP => le_of_eq hP
  exact h'.to_subtype

namespace TV1

open IsDedekindDomain

lemma finite_primesLt (K : Type) [Field K] [NumberField K] (N : ℕ) :
    {P : HeightOneSpectrum (𝓞 K) | Ideal.absNorm P.asIdeal < N}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le (S := 𝓞 K) N).subset
    fun P (hP : Ideal.absNorm P.asIdeal < N) =>
      (le_of_lt hP : Ideal.absNorm P.asIdeal ≤ N)

/-- The finite set of primes of `K` of norm `< N`. -/
noncomputable def primesLt (K : Type) [Field K] [NumberField K] (N : ℕ) :
    Finset (HeightOneSpectrum (𝓞 K)) :=
  (finite_primesLt K N).toFinset

lemma mem_primesLt (K : Type) [Field K] [NumberField K] (N : ℕ) (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ primesLt K N ↔ Ideal.absNorm P.asIdeal < N := by
  simp [primesLt]

lemma primeCount_eq (K : Type) [Field K] [NumberField K] (N q : ℕ) (hq : q < N) :
    primeCount K q = ((primesLt K N).filter (fun P => Ideal.absNorm P.asIdeal = q)).card := by
  unfold primeCount
  apply Nat.subtype_card
  intro P
  rw [Finset.mem_filter, mem_primesLt]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨h ▸ hq, h⟩

lemma sum_primesLt (K : Type) [Field K] [NumberField K] (N : ℕ) (f : ℕ → ℝ) :
    ∑ P ∈ primesLt K N, f (Ideal.absNorm P.asIdeal)
      = ∑ q ∈ Finset.range N, (primeCount K q : ℝ) * f q := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P => Ideal.absNorm P.asIdeal)
    (t := Finset.range N) (fun P hP => Finset.mem_range.mpr ((mem_primesLt K N P).mp hP))]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [primeCount_eq K N q (Finset.mem_range.mp hq), ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun P hP => by rw [(Finset.mem_filter.mp hP).2]

/-- The truncated geometric sum `∑_{1 ≤ m ≤ M} log q / q^{m/2}`. -/
noncomputable def aSum (q M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M, Real.log q / Real.sqrt ((q : ℝ) ^ (m + 1))

lemma sum_product_eq (K : Type) [Field K] [NumberField K] (N M : ℕ) :
    ∑ p ∈ primesLt K N ×ˢ Finset.range M,
        Real.log (Ideal.absNorm p.1.asIdeal)
          / Real.sqrt ((Ideal.absNorm p.1.asIdeal : ℝ) ^ (p.2 + 1))
      = ∑ q ∈ Finset.range N, (primeCount K q : ℝ) * aSum q M := by
  rw [Finset.sum_product]
  exact sum_primesLt K N (fun q => aSum q M)

/-- Finite level, with the prime sum grouped by norm: explicit double sum over `q < N`,
`1 ≤ m ≤ M`. -/
lemma finite_level {ε : ℝ} (hε : 0 < ε) (N M : ℕ) : ∃ C : ℝ,
    ∀ (K : Type) [Field K] [NumberField K], ZetaGRH K →
    (InfinitePlace.nrRealPlaces K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant + π / 2 - ε)
      + 2 * (InfinitePlace.nrComplexPlaces K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant - ε)
      + 2 * (1 - ε) * ∑ q ∈ Finset.range N, (primeCount K q : ℝ) * aSum q M
      - C ≤ Real.log ((|discr K| : ℤ) : ℝ) := by
  obtain ⟨C, hC⟩ := basic_inequality_of_zetaGRH hε ((N : ℝ) ^ M)
  refine ⟨C, fun K _ _ h => ?_⟩
  have hs : ∀ p ∈ primesLt K N ×ˢ Finset.range M,
      ((Ideal.absNorm p.1.asIdeal : ℝ)) ^ (p.2 + 1) ≤ (N : ℝ) ^ M := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have h1' : Ideal.absNorm p.1.asIdeal < N := (mem_primesLt K N p.1).mp h1
    have h2' := Finset.mem_range.mp h2
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    calc ((Ideal.absNorm p.1.asIdeal : ℝ)) ^ (p.2 + 1) ≤ (N : ℝ) ^ (p.2 + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h1'.le) _
      _ ≤ (N : ℝ) ^ M := pow_le_pow_right₀ hN (by omega)
  have h0 := hC K h (primesLt K N ×ˢ Finset.range M) hs
  rw [sum_product_eq] at h0
  exact h0

lemma div_form {r1 r2 S C D L γ ε : ℝ} (hD : 0 < D)
    (h : r1 * (L + γ + π / 2 - ε) + 2 * r2 * (L + γ - ε) + 2 * (1 - ε) * S - C ≤ D) :
    r1 / (D / 2) * (L / 2 + γ / 2 + π / 4 - ε / 2) + r2 / (D / 2) * (L + γ - ε)
      + (1 - ε) * (S / (D / 2)) - C / D ≤ 1 := by
  have e : r1 / (D / 2) * (L / 2 + γ / 2 + π / 4 - ε / 2) + r2 / (D / 2) * (L + γ - ε)
      + (1 - ε) * (S / (D / 2)) - C / D
      = (r1 * (L + γ + π / 2 - ε) + 2 * r2 * (L + γ - ε) + 2 * (1 - ε) * S - C) / D := by
    field_simp
    ring
  rw [e, div_le_one hD]
  exact h

section family

variable (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    (hGRH : ∀ j, ZetaGRH (K j))
    (hd : Tendsto (fun j => Real.log ((|discr (K j)| : ℤ) : ℝ)) atTop atTop)
    (φR φC : ℝ) (φ : ℕ → ℝ)
    (hR : Tendsto (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φR))
    (hC : Tendsto (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φC))
    (hφ : ∀ q : ℕ, Tendsto (fun j => (primeCount (K j) q : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 (φ q)))

include hGRH hd hR hC hφ

/-- The truncated inequality in the limit `j → ∞`, for fixed `ε`, `N`, `M`. -/
lemma limit_j {ε : ℝ} (hε : 0 < ε) (N M : ℕ) :
    φR * (Real.log (8 * π) / 2 + eulerMascheroniConstant / 2 + π / 4 - ε / 2)
      + φC * (Real.log (8 * π) + eulerMascheroniConstant - ε)
      + (1 - ε) * ∑ q ∈ Finset.range N, φ q * aSum q M ≤ 1 := by
  obtain ⟨C, hC'⟩ := finite_level hε N M
  have hlim : Tendsto (fun j =>
      (InfinitePlace.nrRealPlaces (K j) : ℝ) / (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)
          * (Real.log (8 * π) / 2 + eulerMascheroniConstant / 2 + π / 4 - ε / 2)
        + (InfinitePlace.nrComplexPlaces (K j) : ℝ) / (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)
          * (Real.log (8 * π) + eulerMascheroniConstant - ε)
        + (1 - ε) * ∑ q ∈ Finset.range N,
            (primeCount (K j) q : ℝ) / (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2) * aSum q M
        - C / Real.log ((|discr (K j)| : ℤ) : ℝ)) atTop
      (𝓝 (φR * (Real.log (8 * π) / 2 + eulerMascheroniConstant / 2 + π / 4 - ε / 2)
        + φC * (Real.log (8 * π) + eulerMascheroniConstant - ε)
        + (1 - ε) * ∑ q ∈ Finset.range N, φ q * aSum q M - 0)) :=
    (((hR.mul_const _).add (hC.mul_const _)).add
      ((tendsto_finsetSum _ fun q _ => (hφ q).mul_const _).const_mul _)).sub
      (tendsto_const_nhds.div_atTop hd)
  rw [sub_zero] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [hd.eventually_gt_atTop 0] with j hj
  have e : ∑ q ∈ Finset.range N,
      (primeCount (K j) q : ℝ) / (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2) * aSum q M
      = (∑ q ∈ Finset.range N, (primeCount (K j) q : ℝ) * aSum q M)
          / (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [e]
  exact div_form hj (hC' (K j) (hGRH j))

/-- Letting `ε → 0`. -/
lemma limit_eps (N M : ℕ) :
    φR * (Real.log (8 * π) / 2 + eulerMascheroniConstant / 2 + π / 4)
      + φC * (Real.log (8 * π) + eulerMascheroniConstant)
      + ∑ q ∈ Finset.range N, φ q * aSum q M ≤ 1 := by
  have hcont : Tendsto (fun ε : ℝ =>
      φR * (Real.log (8 * π) / 2 + eulerMascheroniConstant / 2 + π / 4 - ε / 2)
        + φC * (Real.log (8 * π) + eulerMascheroniConstant - ε)
        + (1 - ε) * ∑ q ∈ Finset.range N, φ q * aSum q M) (𝓝[>] 0)
      (𝓝 (φR * (Real.log (8 * π) / 2 + eulerMascheroniConstant / 2 + π / 4 - 0 / 2)
        + φC * (Real.log (8 * π) + eulerMascheroniConstant - 0)
        + (1 - 0) * ∑ q ∈ Finset.range N, φ q * aSum q M)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun ε hε =>
    limit_j K hGRH hd φR φC φ hR hC hφ hε N M)
  simpa using h

end family

lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hx n) (pow_nonneg (Real.sqrt_nonneg x) n),
    ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]

/-- `∑_{m ≥ 1} log q / q^{m/2} = log q / (√q - 1)` (both sides are `0` for `q = 0, 1`). -/
lemma tendsto_aSum (q : ℕ) :
    Tendsto (fun M => aSum q M) atTop (𝓝 (Real.log q / (Real.sqrt q - 1))) := by
  rcases Nat.lt_or_ge q 2 with hq | hq
  · have h0 : Real.log (q : ℝ) = 0 := by interval_cases q <;> simp
    simp [aSum, h0]
  · have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hs1 : 1 < Real.sqrt q := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hs0 : 0 < Real.sqrt q := by linarith
    have hr : (Real.sqrt q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs1
    have hgeo := hasSum_geometric_of_lt_one (inv_nonneg.mpr hs0.le) hr
    have h2 := (hgeo.mul_left (Real.log q / Real.sqrt q)).tendsto_sum_nat
    have e : (fun M => ∑ m ∈ Finset.range M, Real.log q / Real.sqrt q * ((Real.sqrt q)⁻¹) ^ m)
        = fun M => aSum q M := by
      funext M
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sqrt_pow_nat (Nat.cast_nonneg q), inv_pow, pow_succ]
      field_simp
    rw [e] at h2
    have e2 : Real.log q / Real.sqrt q * (1 - (Real.sqrt q)⁻¹)⁻¹
        = Real.log q / (Real.sqrt q - 1) := by
      have hne : Real.sqrt q - 1 ≠ 0 := by linarith
      have e3 : 1 - (Real.sqrt q)⁻¹ = (Real.sqrt q - 1) / Real.sqrt q := by
        field_simp
      rw [e3, inv_div]
      field_simp
    rw [e2] at h2
    exact h2

lemma term_nonneg {a : ℝ} (ha : 0 ≤ a) (q : ℕ) :
    0 ≤ a * Real.log q / (Real.sqrt q - 1) := by
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · subst h0
    simp
  · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hpos
    have h2 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr h1
    exact div_nonneg (mul_nonneg ha (Real.log_nonneg h1)) (by linarith)

lemma log_two_sqrt : Real.log (2 * Real.sqrt (2 * π)) = Real.log (8 * π) / 2 := by
  have h8 : (8 : ℝ) * π = 2 ^ 2 * (2 * π) := by ring
  have h : Real.sqrt (8 * π) = 2 * Real.sqrt (2 * π) := by
    rw [h8, Real.sqrt_mul (x := 2 ^ 2) (by norm_num) (2 * π), Real.sqrt_sq (by norm_num)]
  rw [← h, Real.log_sqrt (by positivity)]

end TV1

open TV1

/-- **GRH Basic Inequality (Tsfasman–Vlăduţ).** -/
theorem basic_inequality_family (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    (hGRH : ∀ j, ZetaGRH (K j))
    (hd : Tendsto (fun j => Real.log ((|discr (K j)| : ℤ) : ℝ)) atTop atTop)
    (φR φC : ℝ) (φ : ℕ → ℝ)
    (hR : Tendsto (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φR))
    (hC : Tendsto (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φC))
    (hφ : ∀ q : ℕ, Tendsto (fun j => (primeCount (K j) q : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 (φ q))) :
    Summable (fun q : ℕ => φ q * Real.log q / (Real.sqrt q - 1)) ∧
    ∑' q : ℕ, φ q * Real.log q / (Real.sqrt q - 1)
      + φR * (Real.log (2 * Real.sqrt (2 * π)) + π / 4 + eulerMascheroniConstant / 2)
      + φC * (Real.log (8 * π) + eulerMascheroniConstant) ≤ 1 := by
  have hφ0 : ∀ q, 0 ≤ φ q := fun q => by
    refine ge_of_tendsto (hφ q) ?_
    filter_upwards [hd.eventually_gt_atTop 0] with j hj
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hnn : ∀ q : ℕ, 0 ≤ φ q * Real.log q / (Real.sqrt q - 1) := fun q => term_nonneg (hφ0 q) q
  have hpart : ∀ N : ℕ, ∑ q ∈ Finset.range N, φ q * Real.log q / (Real.sqrt q - 1)
      ≤ 1 - φR * (Real.log (8 * π) / 2 + eulerMascheroniConstant / 2 + π / 4)
          - φC * (Real.log (8 * π) + eulerMascheroniConstant) := by
    intro N
    have hl : Tendsto (fun M => ∑ q ∈ Finset.range N, φ q * aSum q M) atTop
        (𝓝 (∑ q ∈ Finset.range N, φ q * (Real.log q / (Real.sqrt q - 1)))) :=
      tendsto_finsetSum _ fun q _ => (tendsto_aSum q).const_mul _
    have h := le_of_tendsto' hl (fun M => (by
      linarith [limit_eps K hGRH hd φR φC φ hR hC hφ N M] :
        ∑ q ∈ Finset.range N, φ q * aSum q M
          ≤ 1 - φR * (Real.log (8 * π) / 2 + eulerMascheroniConstant / 2 + π / 4)
            - φC * (Real.log (8 * π) + eulerMascheroniConstant)))
    refine le_trans (le_of_eq ?_) h
    exact Finset.sum_congr rfl fun q _ => mul_div_assoc _ _ _
  have hsum : Summable (fun q : ℕ => φ q * Real.log q / (Real.sqrt q - 1)) :=
    summable_of_sum_range_le hnn hpart
  refine ⟨hsum, ?_⟩
  have h1 := hsum.tsum_le_of_sum_range_le hpart
  rw [log_two_sqrt]
  linarith

/-- The GRH Basic Inequality for families of totally real fields, with GRH from the upstream
axiom `LiteratureERH.totallyReal_poleRemovedZeta`. -/
theorem basic_inequality_family_totallyReal (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    [∀ j, IsTotallyReal (K j)]
    (hd : Tendsto (fun j => Real.log ((|discr (K j)| : ℤ) : ℝ)) atTop atTop)
    (φR φC : ℝ) (φ : ℕ → ℝ)
    (hR : Tendsto (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φR))
    (hC : Tendsto (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φC))
    (hφ : ∀ q : ℕ, Tendsto (fun j => (primeCount (K j) q : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 (φ q))) :
    Summable (fun q : ℕ => φ q * Real.log q / (Real.sqrt q - 1)) ∧
    ∑' q : ℕ, φ q * Real.log q / (Real.sqrt q - 1)
      + φR * (Real.log (2 * Real.sqrt (2 * π)) + π / 4 + eulerMascheroniConstant / 2)
      + φC * (Real.log (8 * π) + eulerMascheroniConstant) ≤ 1 :=
  basic_inequality_family K (fun j => zetaGRH_of_isTotallyReal (K j)) hd φR φC φ hR hC hφ

/-- The GRH Basic Inequality for families of CM fields, with GRH from the upstream
axiom `LiteratureERH.cm_poleRemovedZeta`. -/
theorem basic_inequality_family_cm (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    [∀ j, IsCMField (K j)]
    (hd : Tendsto (fun j => Real.log ((|discr (K j)| : ℤ) : ℝ)) atTop atTop)
    (φR φC : ℝ) (φ : ℕ → ℝ)
    (hR : Tendsto (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φR))
    (hC : Tendsto (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φC))
    (hφ : ∀ q : ℕ, Tendsto (fun j => (primeCount (K j) q : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 (φ q))) :
    Summable (fun q : ℕ => φ q * Real.log q / (Real.sqrt q - 1)) ∧
    ∑' q : ℕ, φ q * Real.log q / (Real.sqrt q - 1)
      + φR * (Real.log (2 * Real.sqrt (2 * π)) + π / 4 + eulerMascheroniConstant / 2)
      + φC * (Real.log (8 * π) + eulerMascheroniConstant) ≤ 1 :=
  basic_inequality_family K (fun j => zetaGRH_of_isCMField (K j)) hd φR φC φ hR hC hφ

/-- In a totally real family `φ_ℂ = 0`. -/
theorem phiC_eq_zero_of_totallyReal (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    [∀ j, IsTotallyReal (K j)] (φC : ℝ)
    (hC : Tendsto (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φC)) : φC = 0 := by
  have h0 : (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) = fun _ => (0 : ℝ) := by
    funext j
    rw [IsTotallyReal.nrComplexPlaces_eq_zero (K j)]
    simp
  rw [h0] at hC
  exact tendsto_nhds_unique hC tendsto_const_nhds

/-- In a CM family `φ_ℝ = 0`. -/
theorem phiR_eq_zero_of_cm (K : ℕ → Type) [∀ j, Field (K j)] [∀ j, NumberField (K j)]
    [∀ j, IsCMField (K j)] (φR : ℝ)
    (hR : Tendsto (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φR)) : φR = 0 := by
  have h0 : (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) = fun _ => (0 : ℝ) := by
    funext j
    rw [IsTotallyComplex.nrRealPlaces_eq_zero (K j)]
    simp
  rw [h0] at hR
  exact tendsto_nhds_unique hR tendsto_const_nhds

/-- Totally real families, specialised to `φ_ℂ = 0` (GRH from the upstream axiom). -/
theorem basic_inequality_family_totallyReal' (K : ℕ → Type) [∀ j, Field (K j)]
    [∀ j, NumberField (K j)] [∀ j, IsTotallyReal (K j)]
    (hd : Tendsto (fun j => Real.log ((|discr (K j)| : ℤ) : ℝ)) atTop atTop)
    (φR : ℝ) (φ : ℕ → ℝ)
    (hR : Tendsto (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φR))
    (hφ : ∀ q : ℕ, Tendsto (fun j => (primeCount (K j) q : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 (φ q))) :
    Summable (fun q : ℕ => φ q * Real.log q / (Real.sqrt q - 1)) ∧
    ∑' q : ℕ, φ q * Real.log q / (Real.sqrt q - 1)
      + φR * (Real.log (2 * Real.sqrt (2 * π)) + π / 4 + eulerMascheroniConstant / 2) ≤ 1 := by
  have hC : Tendsto (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 0) := by
    have h0 : (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) /
        (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) = fun _ => (0 : ℝ) := by
      funext j
      rw [IsTotallyReal.nrComplexPlaces_eq_zero (K j)]
      simp
    rw [h0]
    exact tendsto_const_nhds
  have h := basic_inequality_family_totallyReal K hd φR 0 φ hR hC hφ
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [zero_mul, add_zero] at h2
  exact h2

/-- CM families, specialised to `φ_ℝ = 0` (GRH from the upstream axiom). -/
theorem basic_inequality_family_cm' (K : ℕ → Type) [∀ j, Field (K j)]
    [∀ j, NumberField (K j)] [∀ j, IsCMField (K j)]
    (hd : Tendsto (fun j => Real.log ((|discr (K j)| : ℤ) : ℝ)) atTop atTop)
    (φC : ℝ) (φ : ℕ → ℝ)
    (hC : Tendsto (fun j => (InfinitePlace.nrComplexPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 φC))
    (hφ : ∀ q : ℕ, Tendsto (fun j => (primeCount (K j) q : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 (φ q))) :
    Summable (fun q : ℕ => φ q * Real.log q / (Real.sqrt q - 1)) ∧
    ∑' q : ℕ, φ q * Real.log q / (Real.sqrt q - 1)
      + φC * (Real.log (8 * π) + eulerMascheroniConstant) ≤ 1 := by
  have hR : Tendsto (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) /
      (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) atTop (𝓝 0) := by
    have h0 : (fun j => (InfinitePlace.nrRealPlaces (K j) : ℝ) /
        (Real.log ((|discr (K j)| : ℤ) : ℝ) / 2)) = fun _ => (0 : ℝ) := by
      funext j
      rw [IsTotallyComplex.nrRealPlaces_eq_zero (K j)]
      simp
    rw [h0]
    exact tendsto_const_nhds
  have h := basic_inequality_family_cm K hd 0 φC φ hR hC hφ
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [zero_mul, add_zero] at h2
  exact h2

end Odlyzko

