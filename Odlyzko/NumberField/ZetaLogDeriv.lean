/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib
import DedekindZetaZeroFree.LFunctions.Dedekind.PrimeIdealEulerProduct
import DedekindZetaZeroFree.LFunctions.Dedekind.WeightedIdealEulerProducts
import DedekindZetaZeroFree.LFunctions.Dedekind.DirichletSeriesConvergence

/-!
# The series for the logarithmic derivative of the Dedekind zeta function, real argument > 1

Route: the inverse of the Dedekind zeta function is the product over primes of 1 - N(P)^(-s),
converging locally uniformly on re s > 1, so the logarithmic derivative of the product is the
sum of the logarithmic derivatives of the factors (logDeriv_tendsto); each factor contributes a
geometric series.
-/

namespace Odlyzko

open NumberField

variable (K : Type) [Field K] [NumberField K]

section Helpers

open IsDedekindDomain Filter Topology

private lemma one_lt_absNorm (P : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm P.asIdeal := by
  apply Nat.one_lt_iff_ne_zero_and_ne_one.mpr
  constructor
  · simpa [Ideal.absNorm_eq_zero_iff] using P.ne_bot
  · simpa [Ideal.absNorm_eq_one_iff] using P.isPrime.ne_top

private lemma one_lt_absNorm_real (P : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by
  exact_mod_cast one_lt_absNorm K P

private lemma absNorm_ne_zero (P : HeightOneSpectrum (𝓞 K)) :
    (Ideal.absNorm P.asIdeal : ℂ) ≠ 0 := by
  have h := one_lt_absNorm K P
  exact_mod_cast (by omega : Ideal.absNorm P.asIdeal ≠ 0)

private lemma summable_prime_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm P.asIdeal : ℝ) ^ (-σ)) :=
  (DedekindZetaZeroFree.Odlyzko.summable_ideal_absNorm_rpow K hσ).comp_injective
    (fun _ _ h => HeightOneSpectrum.ext h)

private lemma norm_q (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos (lt_trans Nat.zero_lt_one (one_lt_absNorm K P)),
    Complex.neg_re]

private lemma norm_q_lt_one (P : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_q]
  exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_absNorm_real K P) (by linarith)

/-- The inverse Euler factor, 1 - N(P)^(-z). -/
private noncomputable def gfac (P : HeightOneSpectrum (𝓞 K)) (z : ℂ) : ℂ :=
  1 + -((Ideal.absNorm P.asIdeal : ℂ) ^ (-z))

private lemma gfac_ne_zero (P : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    gfac K P s ≠ 0 := by
  intro h
  have h1 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) = 1 := by
    unfold gfac at h
    linear_combination -h
  have h2 := norm_q_lt_one K P hs
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

private lemma hasDerivAt_q (P : HeightOneSpectrum (𝓞 K)) (z : ℂ) :
    HasDerivAt (fun z : ℂ => (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))
      (-(Complex.log (Ideal.absNorm P.asIdeal : ℂ) * (Ideal.absNorm P.asIdeal : ℂ) ^ (-z))) z := by
  have h := (hasDerivAt_neg' z).const_cpow (c := (Ideal.absNorm P.asIdeal : ℂ))
    (Or.inl (absNorm_ne_zero K P))
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_gfac (P : HeightOneSpectrum (𝓞 K)) (z : ℂ) :
    HasDerivAt (gfac K P)
      (-(-(Complex.log (Ideal.absNorm P.asIdeal : ℂ) * (Ideal.absNorm P.asIdeal : ℂ) ^ (-z)))) z :=
  ((hasDerivAt_q K P z).neg).const_add 1

private lemma hasProd_gfac_inv {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) => (gfac K P s)⁻¹) (dedekindZeta K s) := by
  have h := DedekindZetaZeroFree.AbelianQuotient.dedekindZeta_idealEulerProduct_hasProd K s hs
  simpa only [gfac, sub_eq_add_neg] using h

private lemma cpow_neg_ofReal (P : HeightOneSpectrum (𝓞 K)) (σ : ℝ) :
    (Ideal.absNorm P.asIdeal : ℂ) ^ (-(σ : ℂ)) =
      ((Real.exp (-(σ * Real.log (Ideal.absNorm P.asIdeal))) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) :=
    lt_trans zero_lt_one (one_lt_absNorm_real K P)
  rw [show -(σ * Real.log (Ideal.absNorm P.asIdeal : ℝ)) =
      Real.log (Ideal.absNorm P.asIdeal : ℝ) * (-σ) by ring,
    ← Real.rpow_def_of_pos hpos, Complex.ofReal_cpow hpos.le]
  simp

private lemma logDeriv_gfac (P : HeightOneSpectrum (𝓞 K)) (σ : ℝ) :
    logDeriv (gfac K P) (σ : ℂ) =
      ((Real.log (Ideal.absNorm P.asIdeal) *
        (Real.exp (-(σ * Real.log (Ideal.absNorm P.asIdeal))) /
          (1 - Real.exp (-(σ * Real.log (Ideal.absNorm P.asIdeal))))) : ℝ) : ℂ) := by
  rw [logDeriv_apply, (hasDerivAt_gfac K P (σ : ℂ)).deriv]
  unfold gfac
  rw [cpow_neg_ofReal K P σ, ← Complex.natCast_log]
  push_cast
  ring

private lemma hasSum_fiber_aux {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    HasSum (fun k : ℕ => L * Real.exp (-(σ * (((k + 1 : ℕ) : ℝ) * L))))
      (L * (Real.exp (-(σ * L)) / (1 - Real.exp (-(σ * L))))) := by
  have hr1 : Real.exp (-(σ * L)) < 1 := by
    have h0 : -(σ * L) < 0 := by
      have := mul_pos hσ hL
      linarith
    have h1 := Real.exp_lt_exp.mpr h0
    rwa [Real.exp_zero] at h1
  have hgeo := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left
    (L * Real.exp (-(σ * L)))
  have hval : L * (Real.exp (-(σ * L)) / (1 - Real.exp (-(σ * L)))) =
      L * Real.exp (-(σ * L)) * (1 - Real.exp (-(σ * L)))⁻¹ := by ring
  rw [hval]
  refine hgeo.congr_fun fun k => ?_
  have hk : Real.exp (-(σ * (((k + 1 : ℕ) : ℝ) * L))) =
      Real.exp (-(σ * L)) * Real.exp (-(σ * L)) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hk]
  ring

end Helpers

theorem dedekindZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  have hsum : Summable (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
      -((Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) := by
    refine Summable.neg (Summable.of_norm ?_)
    simpa only [norm_q] using summable_prime_rpow K hs
  have hlog := Complex.summable_log_one_add_of_summable hsum
  have hprod : HasProd (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => gfac K P s)
      (Complex.exp (∑' P : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        Complex.log (gfac K P s))) :=
    Complex.hasProd_of_hasSum_log (fun P => gfac_ne_zero K P (by linarith)) hlog.hasSum
  have hinv := hprod.inv₀ (Complex.exp_ne_zero _)
  rw [(hasProd_gfac_inv K hs).unique hinv]
  exact inv_ne_zero (Complex.exp_ne_zero _)

theorem dedekindZeta_differentiableAt_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (dedekindZeta K) s := by
  have hfun : dedekindZeta K =
      LSeries (fun n ↦ (DedekindZetaZeroFree.Odlyzko.idealNormCount K n : ℂ)) :=
    funext (DedekindZetaZeroFree.Odlyzko.dedekindZeta_eq_LSeries_idealNormCount K)
  rw [hfun]
  have habs : LSeries.abscissaOfAbsConv
      (fun n ↦ (DedekindZetaZeroFree.Odlyzko.idealNormCount K n : ℂ)) ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      DedekindZetaZeroFree.Odlyzko.lSeriesSummable_idealNormCount K (by simpa using hy)
  have hmem : LSeries.abscissaOfAbsConv
      (fun n ↦ (DedekindZetaZeroFree.Odlyzko.idealNormCount K n : ℂ)) < (s.re : EReal) :=
    lt_of_le_of_lt habs (by exact_mod_cast hs)
  exact ((LSeries_differentiableOn _) s hmem).differentiableAt
    ((Complex.isOpen_re_gt_EReal _).mem_nhds hmem)

section Helpers2

open IsDedekindDomain Filter Topology

private lemma hasSum_logDeriv_gfac {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun P : HeightOneSpectrum (𝓞 K) => logDeriv (gfac K P) (σ : ℂ))
      (-(logDeriv (dedekindZeta K) (σ : ℂ))) := by
  obtain ⟨σ₀, hσ₀, hσ₀σ⟩ : ∃ σ₀ : ℝ, 1 < σ₀ ∧ σ₀ < σ :=
    ⟨(1 + σ) / 2, by linarith, by linarith⟩
  have hopen : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hx : (σ : ℂ) ∈ {z : ℂ | σ₀ < z.re} := by
    show σ₀ < (σ : ℂ).re
    rw [Complex.ofReal_re]
    exact hσ₀σ
  have hre : ∀ z ∈ {z : ℂ | σ₀ < z.re}, 1 < z.re := fun z hz => lt_trans hσ₀ hz
  have hσre : 1 < (σ : ℂ).re := hre _ hx
  have hd : ∀ P : HeightOneSpectrum (𝓞 K), DifferentiableOn ℂ (gfac K P) {z : ℂ | σ₀ < z.re} :=
    fun P z _ => (hasDerivAt_gfac K P z).differentiableAt.differentiableWithinAt
  have hζne : dedekindZeta K (σ : ℂ) ≠ 0 := dedekindZeta_ne_zero_of_one_lt_re K hσre
  have hζd : DifferentiableAt ℂ (dedekindZeta K) (σ : ℂ) :=
    dedekindZeta_differentiableAt_of_one_lt_re K hσre
  have hprod : HasProdLocallyUniformlyOn
      (fun (P : HeightOneSpectrum (𝓞 K)) (z : ℂ) =>
        1 + -((Ideal.absNorm P.asIdeal : ℂ) ^ (-z)))
      (fun z => ∏' P : HeightOneSpectrum (𝓞 K),
        (1 + -((Ideal.absNorm P.asIdeal : ℂ) ^ (-z)))) {z : ℂ | σ₀ < z.re} := by
    refine Summable.hasProdLocallyUniformlyOn_one_add hopen (summable_prime_rpow K hσ₀)
      (Filter.Eventually.of_forall fun P z hz => ?_) (fun P => ?_)
    · rw [norm_neg, norm_q]
      exact Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_real K P).le
        (neg_le_neg (le_of_lt hz))
    · exact fun z _ => ((hasDerivAt_q K P z).neg).continuousAt.continuousWithinAt
  have hEq : Set.EqOn
      (fun z => ∏' P : HeightOneSpectrum (𝓞 K),
        (1 + -((Ideal.absNorm P.asIdeal : ℂ) ^ (-z))))
      (fun z => (dedekindZeta K z)⁻¹) {z : ℂ | σ₀ < z.re} := by
    intro z hz
    have h1 := (hasProd_gfac_inv K (hre z hz)).inv₀
      (dedekindZeta_ne_zero_of_one_lt_re K (hre z hz))
    simp only [inv_inv] at h1
    exact h1.tprod_eq
  have htend : TendstoLocallyUniformlyOn
      (fun (I : Finset (HeightOneSpectrum (𝓞 K))) (z : ℂ) => ∏ P ∈ I, gfac K P z)
      (fun z => (dedekindZeta K z)⁻¹) atTop {z : ℂ | σ₀ < z.re} :=
    TendstoLocallyUniformlyOn.congr_right hprod hEq
  have hlim := Complex.logDeriv_tendsto hopen hx htend
    (Filter.Eventually.of_forall fun I => DifferentiableOn.fun_finsetProd fun P _ => hd P)
    (inv_ne_zero hζne)
  have hval : logDeriv (fun z => (dedekindZeta K z)⁻¹) (σ : ℂ) =
      -(logDeriv (dedekindZeta K) (σ : ℂ)) := by
    simp only [logDeriv_apply]
    rw [deriv_fun_inv'' hζd hζne]
    field_simp
  rw [← hval]
  refine hlim.congr fun I => ?_
  rw [logDeriv_fun_prod (fun P _ => gfac_ne_zero K P (by linarith))
    (fun P _ => (hasDerivAt_gfac K P _).differentiableAt)]

private lemma hasSum_prime_real {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun P : HeightOneSpectrum (𝓞 K) =>
        Real.log (Ideal.absNorm P.asIdeal) *
          (Real.exp (-(σ * Real.log (Ideal.absNorm P.asIdeal))) /
            (1 - Real.exp (-(σ * Real.log (Ideal.absNorm P.asIdeal))))))
      (-(logDeriv (dedekindZeta K) (σ : ℂ)).re) := by
  have h := Complex.hasSum_re (hasSum_logDeriv_gfac K hσ)
  simp only [logDeriv_gfac, Complex.ofReal_re, Complex.neg_re] at h
  exact h

end Helpers2

theorem hasSum_neg_logDeriv_dedekindZeta {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ =>
        Real.log (Ideal.absNorm p.1.asIdeal) *
          Real.exp (-(σ * ((p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal)))))
      (-(logDeriv (dedekindZeta K) (σ : ℂ)).re) := by
  have hT := hasSum_prime_real K hσ
  have hfib : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      HasSum (fun k : ℕ => Real.log (Ideal.absNorm P.asIdeal) *
          Real.exp (-(σ * ((k + 1 : ℕ) * Real.log (Ideal.absNorm P.asIdeal)))))
        (Real.log (Ideal.absNorm P.asIdeal) *
          (Real.exp (-(σ * Real.log (Ideal.absNorm P.asIdeal))) /
            (1 - Real.exp (-(σ * Real.log (Ideal.absNorm P.asIdeal)))))) :=
    fun P => hasSum_fiber_aux (by linarith) (Real.log_pos (one_lt_absNorm_real K P))
  have hnn : 0 ≤ (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ =>
        Real.log (Ideal.absNorm p.1.asIdeal) *
          Real.exp (-(σ * ((p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal))))) := by
    intro p
    show (0 : ℝ) ≤ _ * _
    exact mul_nonneg (Real.log_nonneg (one_lt_absNorm_real K p.1).le) (Real.exp_pos _).le
  have hsum : Summable (fun p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) × ℕ =>
        Real.log (Ideal.absNorm p.1.asIdeal) *
          Real.exp (-(σ * ((p.2 + 1 : ℕ) * Real.log (Ideal.absNorm p.1.asIdeal))))) := by
    rw [summable_prod_of_nonneg hnn]
    exact ⟨fun P => (hfib P).summable, hT.summable.congr fun P => (hfib P).tsum_eq.symm⟩
  have h1 := hsum.hasSum
  have h2 := h1.prod_fiberwise hfib
  rw [← hT.unique h2] at h1
  exact h1

end Odlyzko
