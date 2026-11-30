# Odlyzko–Serre GRH lower bounds for discriminants (Lean 4)

A Lean 4 formalization of the lower bounds for discriminants of number fields under the generalized
Riemann hypothesis (Serre, Odlyzko, Poitou) and of the GRH Basic Inequality of Tsfasman–Vlăduţ.

The general theorems take GRH for `ζ_K` as a hypothesis and use only Lean's three standard axioms.
The versions for totally real and CM fields rest on two further axioms, taken from
[AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real); they are **not**
unconditional, see "What is assumed".

Lean 4.36.0, Mathlib `fc4f59e5`, DedekindZetaZeroFree `15f9d0d3`. Main file: `Odlyzko/Main.lean`.
Licence: Apache-2.0.

## Provenance

The Lean code in this repository was written by AI agents (Anthropic's Claude) working under the direction of
Touko Ursin, and checked before release by a separate agent that had no part in writing it. The Lean kernel checks
every proof; no human mathematician has refereed the statements or this write-up. Corrections are welcome as
issues.

## Theorem (plain maths)

Let `K` be a number field of degree `n = r₁ + 2r₂` and discriminant `d_K`, and assume GRH for
`ζ_K` (no zeros with `Re s > 1/2`). Then

* **Explicit inequality (Poitou's form).** For every test function `F` of the class below,

  `log|d_K| ≥ r₁·π/2 + n(γ + log 8π) − n∫₀^∞ (1−F(x))/(2 sinh(x/2)) dx − r₁∫₀^∞ (1−F(x))/(2 cosh(x/2)) dx − 4∫₀^∞ F(x) cosh(x/2) dx`.

* **Asymptotic bounds (Odlyzko–Serre).** For every `ε > 0` there is `C(ε)`, independent of `K`, with
  `log|d_K| ≥ r₁(log 8π + γ + π/2 − ε) + 2r₂(log 8π + γ − ε) − C(ε)`. Hence, for `n ≥ N(ε)`:
  * totally real `K`: `|d_K|^(1/n) ≥ 8π·e^(γ+π/2) − ε` (≈ 215.33);
  * every `K`, in particular CM fields: `|d_K|^(1/n) ≥ 8π·e^γ − ε` (≈ 44.76).

GRH for `ζ_K` is a hypothesis `ZetaGRH K` in the general theorems. For totally real and CM fields
it is supplied by the two upstream theorems, which are axioms here (see "What is assumed").

## Exact Lean statements (`Odlyzko/Main.lean`, namespace `Odlyzko`)

```lean
theorem totallyReal_rootDiscr_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], N ≤ finrank ℚ K →
      8 * π * Real.exp (eulerMascheroniConstant + π / 2) - ε ≤
        ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ))

theorem cm_rootDiscr_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] [IsCMField K], N ≤ finrank ℚ K →
      8 * π * Real.exp eulerMascheroniConstant - ε ≤
        ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ))

theorem poitou_of_zetaGRH (K : Type) [Field K] [NumberField K] (h : ZetaGRH K)
    (g : ExpSum) (adm : Admissible g) :
    poitouBound g (InfinitePlace.nrRealPlaces K) (InfinitePlace.nrComplexPlaces K) ≤
      Real.log ((|discr K| : ℤ) : ℝ)

theorem totallyReal_poitou (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (g : ExpSum) (adm : Admissible g) :
    poitouBound g (finrank ℚ K) 0 ≤ Real.log ((|discr K| : ℤ) : ℝ)

theorem cm_poitou (K : Type) [Field K] [NumberField K] [IsCMField K]
    (g : ExpSum) (adm : Admissible g) :
    poitouBound g 0 (InfinitePlace.nrComplexPlaces K) ≤ Real.log ((|discr K| : ℤ) : ℝ)
```

Same file, with GRH as an explicit hypothesis and no upstream axiom:
`log_discr_asymptotic_of_zetaGRH` (general signature, the log form above),
`totallyReal_rootDiscr_asymptotic_of_zetaGRH`, `rootDiscr_asymptotic_of_zetaGRH` (all number
fields, constant `8πe^γ`). Corollaries: `totallyReal_degree_lt_of_rootDiscr_le`,
`cm_degree_lt_of_rootDiscr_le` (root discriminant `≤ B` below the constant bounds the degree).

## Further results (`Odlyzko/Corollaries/`)

* `Numeric.lean`, `RootDiscrNumeric.lean`: `0.5772 < γ < 0.5773`,
  `215.3 < 8πe^(γ+π/2) < 215.4`, `44.7 < 8πe^γ < 44.8`; hence
  `totallyReal_rootDiscr_gt`: `∃ N, ∀ K` totally real of degree `≥ N`, `215.3 < |d_K|^(1/n)`,
  and `cm_rootDiscr_gt` with `44.7`.
* `Effective.lean`: the `o(1)` made explicit, of the order `(log n)^(-2)` as in Poitou's (10):
  ```lean
  noncomputable def effErr (n : ℝ) : ℝ :=
    165 / (2 * Real.log n - 2 * Real.log (Real.log n)) ^ 2
      + 62 / (Real.log n * (2 * Real.log n - 2 * Real.log (Real.log n))
          * Real.sqrt (2 * Real.log n - 2 * Real.log (Real.log n)))
  theorem log_discr_effective_of_zetaGRH (K : Type) [Field K] [NumberField K] (h : ZetaGRH K)
      (hn : 2 ≤ finrank ℚ K) :
      (InfinitePlace.nrRealPlaces K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant + π / 2)
        + 2 * (InfinitePlace.nrComplexPlaces K : ℝ) * (Real.log (8 * π) + eulerMascheroniConstant)
        - (finrank ℚ K : ℝ) * effErr (finrank ℚ K) ≤ Real.log ((|discr K| : ℤ) : ℝ)
  theorem totallyReal_rootDiscr_effective (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
      (hn : 2 ≤ finrank ℚ K) :
      8 * π * Real.exp (eulerMascheroniConstant + π / 2) * Real.exp (-(effErr (finrank ℚ K)))
        ≤ ((|discr K| : ℤ) : ℝ) ^ (1 / (finrank ℚ K : ℝ))
  ```
  The constants are large: the bound is only useful for very large degree.
* `Explicit.lean`: closed form for `g(y) = e^(-y)`, valid in every degree:
  `log|d_K| ≥ r₁(γ + log 8π − π/2) + 2r₂(γ + log 8π − 2) − 16/3` (`log_discr_ge_of_zetaGRH`).
* `Primes.lean`: Poitou's inequality with the prime terms kept (`poitou_primes_of_zetaGRH`) and
  the finite-level GRH basic inequality (`basic_inequality_of_zetaGRH`).
* `BasicInequality.lean`: the **GRH Basic Inequality of Tsfasman–Vlăduţ** for families
  (`basic_inequality_family`): if `log|d_{K_j}| → ∞` and, with `g_j = log √|d_{K_j}|`,
  `r₁/g_j → φ_ℝ`, `r₂/g_j → φ_ℂ`, `N_q(K_j)/g_j → φ_q`, then
  `∑_q φ_q log q/(√q − 1) + φ_ℝ(log 2√(2π) + π/4 + γ/2) + φ_ℂ(log 8π + γ) ≤ 1`.
* `Unramified.lean`: an extension unramified at all finite primes has
  `|d_L| = |d_K|^[L:K]` (`abs_discr_eq_pow_of_isUnramifiedEverywhere`, no GRH), and
  `totallyReal_unramified_degree_lt`: for `B < 8πe^(γ+π/2)` there is `N` such that every totally
  real `L`, unramified at all finite primes over a field `K` of root discriminant `≤ B`, has
  `[L:ℚ] < N` (informally: such `K` has a finite Hilbert class field tower; the tower itself is
  not formalized).

Definitions (`Odlyzko/Defs.lean`, `Odlyzko/NumberField/XiDef.lean`; the first four are abridged):

```lean
structure ExpSum where n : ℕ; a : Fin n → ℝ; τ : Fin n → ℝ      -- g(y) = ∑ aᵢ e^{-τᵢ y}
def ExpSum.corr (g : ExpSum) (x : ℝ) : ℝ := ∫ y in Set.Ioi (0:ℝ), g.eval y * g.eval (y + |x|)
def ExpSum.F (g : ExpSum) (x : ℝ) : ℝ := g.corr x / g.corr 0
structure Admissible (g : ExpSum) : Prop where
  half_lt : ∀ i, 1 / 2 < g.τ i
  nonneg : ∀ y, 0 ≤ y → 0 ≤ g.eval y
  corr_pos : 0 < g.corr 0
noncomputable def poitouBound (g : ExpSum) (r₁ r₂ : ℕ) : ℝ :=
  (r₁ : ℝ) * (π / 2) + ((r₁ : ℝ) + 2 * (r₂ : ℝ)) * (eulerMascheroniConstant + Real.log (8 * π))
    - ((r₁ : ℝ) + 2 * (r₂ : ℝ)) * (∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.sinh (x / 2)))
    - (r₁ : ℝ) * (∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.cosh (x / 2)))
    - 4 * (∫ x in Set.Ioi (0 : ℝ), g.F x * Real.cosh (x / 2))
def ZetaGRH (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ ρ : ℂ, 1 / 2 < ρ.re →
    New.entireRayHeckeL K (New.normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0
```

## What is assumed

`Odlyzko/Upstream.lean` holds the only axioms. They are the statements of two theorems of Axiom's
[erh-totally-real](https://github.com/AxiomMath/erh-totally-real) (`main.lean`, namespace
`LiteratureERH`, commit `c578e9b1`), copied together with the definitions they mention:

```lean
axiom LiteratureERH.totallyReal_poleRemovedZeta (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL k (normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0
axiom LiteratureERH.cm_poleRemovedZeta (K : Type) [Field K] [NumberField K] [IsCMField K]
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    entireRayHeckeL K (normRayClassChar K (1 : DirichletCharacter ℂ 1)) ρ ≠ 0
```

These say: `(s−1)ζ_K(s)` has no zero with `Re s > 1/2`, for totally real and for CM `K`. They are
GRH itself for those fields (for `K = ℚ`: the Riemann hypothesis). For the `totallyReal_*` and
`cm_*` theorems of this project this means:

* **They are conditional twice over.** Upstream proves the two statements, but only from three
  axioms of its own (`external.lean`), each a published theorem that is stated in Lean and not
  proved there:
  * `External.averagedColmez`: X. Yuan, S.-W. Zhang, *On the averaged Colmez conjecture*,
    Ann. of Math. 187 (2018), Theorem 1.1;
  * `External.dasguptaKakde`: S. Dasgupta, M. Kakde, *On the Brumer–Stark conjecture*,
    Ann. of Math. 197 (2023), Theorem 1.3;
  * `External.dkswDyadicUnits`: S. Dasgupta, M. Kakde, J. Silliman, J. Wang, *The Brumer–Stark
    conjecture over Z*, arXiv:2310.16399v1, Theorem 1.1.
* **Upstream was not rebuilt or re-verified here.** It was published on 2026-11-29 (about
  1.33 million lines of Lean); we know of no independent replay of it. This project does not
  import it. Turning the two axioms into theorems needs a build of upstream.
* **The copy was compared as text, not in the kernel.** The copied definitions
  (`New.normRayClassChar`, `New.IsEntireRayHeckeL`, `New.entireRayHeckeL` and the lemmas they need)
  differ from upstream's `lean/Lib/Analytic/HeckeHalfPlane.lean` only in that the modifiers
  `public` / `@[expose] public` are dropped; the two axiom statements are token-identical to
  upstream's theorems. Upstream compiles that file as a `module` with six DedekindZetaZeroFree
  imports and `maxSynthPendingDepth = 3`; here it is compiled with `import Mathlib`, one of those
  imports and default options. `DedekindZetaZeroFree.RayClassCharacter` is imported, at the revision
  upstream pins.
* **Versions.** This project uses upstream's pins: Lean v4.36.0, Mathlib `fc4f59e5`,
  DedekindZetaZeroFree `15f9d0d3`. The proof of GRH for Dirichlet L-functions,
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean), which upstream's README says its proof
  builds on, is pinned to Lean v4.35.0 and Mathlib `56a00585`. It is not imported here, no
  statement of this project needs it, and it cannot be added to this build as it stands.

`#print axioms` (`Odlyzko/AxiomsCheck.lean`, printed by the build; full output under "Verification"):
* `poitou_of_zetaGRH`, `*_of_zetaGRH`: `propext, Classical.choice, Quot.sound`;
* `totallyReal_*` (not ending in `_of_zetaGRH`): those three plus `LiteratureERH.totallyReal_poleRemovedZeta`;
* `cm_*` (also `basic_inequality_family_cm`): those three plus `LiteratureERH.cm_poleRemovedZeta`.

No `sorry`, no `native_decide`.

## Honest limits

* Test functions: `F` is the normalised autocorrelation of a nonnegative finite exponential sum
  `g(y) = ∑ aᵢ e^{-τᵢ y}` with all `τᵢ > 1/2`. This is a proper subclass of Poitou's class (no
  Gaussians, no compact support), enough for the asymptotic constants but not for reproducing
  the published numerical tables.
* The nonnegative sum over zeros is dropped (Poitou's (7)/(11)); the prime sum is dropped in
  `Main.lean` and kept in `Corollaries/Primes.lean`.
* The effective error term has the order `(log n)^(-2)` of Poitou's (10) but not his constants:
  the leading term here is about `41.25/(log n)²`, which is weaker than Poitou's.
* All theorems are for `K : Type` (universe 0) only, as in the upstream axioms.
* Mathlib's `dedekindZeta` is the Dirichlet series (junk for `Re s ≤ 1`); GRH is therefore stated
  through the entire function `(s−1)ζ_K(s)` of upstream, see `Odlyzko/Sanity.lean`.
* Sanity lemmas: `integrableOn_poitou_sinh`, `integrableOn_poitou_cosh`,
  `integrableOn_poitou_F_cosh` (the three integrals converge), `corr_eq_corrSum`,
  `exists_admissible_small_deriv` (the class is non-empty), `xi_eq_of_one_lt_re`
  (`ξ_K = s(s−1)|d|^{s/2}Γ_ℝ^{r₁}Γ_ℂ^{r₂}ζ_K`), `xi_ne_zero_of_grh`; in `Odlyzko/Sanity.lean`:
  `poitouBound_eq` (notation-free: three separate integrals), `F_zero`, `F_nonneg`,
  `F_le_one`, `F_neg`, `F_le_exp`, `zetaGRH_iff_xi_ne_zero`
  (`ZetaGRH K ↔ ∀ s, 1/2 < Re s → ξ_K(s) ≠ 0`; the entire `(s−1)ζ_K` exists unconditionally);
  `expSumOne_admissible` (`Corollaries/Explicit.lean`).

## Proof route

`ξ_K` entire of order < 2, even about `1/2`, zero-free off the critical line under GRH ⇒
`Re ξ'/ξ(1/2+t)` is a limit of sums `∑ t/(t²+γ²)` (`Analytic/ZeroApprox.lean`, proved from
Borel–Carathéodory, no Hadamard product) ⇒ the quadratic form
`Q[φ] = ∑ᵢⱼ aᵢaⱼ(φ(τᵢ)+φ(τⱼ))/(τᵢ+τⱼ)` is `≥ 0` on it (`QuadPos.lean`). Stark's identity at
real `σ > 1` (`NumberField/XiLogDeriv.lean`, `ZetaLogDeriv.lean`) and the digamma series
(`DigammaSeries.lean`, `ψ(1/4) = −γ − π/2 − 3 log 2` in `DigammaQuarter.lean`) turn `Q ≥ 0` into
Poitou's inequality (`Stark.lean`, `GammaTerm.lean`, `Poitou.lean`). The test functions
`g_N(y) = e^{-y}(1−e^{-y/N})^N` (`Family.lean`) give the asymptotics (`Asymptotic.lean`,
`RootDisc.lean`).

## Sources

J.-P. Serre, *Minorations de discriminants* (1975); A. M. Odlyzko, Tôhoku Math. J. 29 (1977);
G. Poitou, Sém. Delange–Pisot–Poitou, 18e année (1976/77), exp. 6, formulas (7), (10), (11);
A. M. Odlyzko, J. Théor. Nombres Bordeaux 2 (1990), eq. (2.3) and (2.6); M. Tsfasman, S. Vlăduţ,
Moscow Math. J. 2 (2002), arXiv:math/0205129 (GRH Basic Inequality, Thm 3.1).

## Verification

Clean rebuild of exactly this tree on 2026-11-30: every dependency freshly cloned at the revisions
of `lake-manifest.json`, Mathlib's `.olean` files from its cache, everything else compiled from
source (Lean 4.36.0, commit `611c117b`; Lake 5.0.0; x86_64 Linux, 4 cores, 8 GiB):

```sh
lake exe cache get
LEAN_NUM_THREADS=3 lake build Odlyzko
lake env lean Odlyzko/AxiomsCheck.lean
```

`LEAN_NUM_THREADS=3` keeps the build inside 8 GiB of memory; a larger machine does not need it.

Result: `Build completed successfully (18447 jobs).`, exit code 0, about 7 minutes after the cache
download. All 35 modules of this project and 63 modules of DedekindZetaZeroFree were compiled from
source. No errors; 129 warnings, 21 of them from this project (20 notes "consider adding `module`
to the start of this file" and one unused variable), 108 from DedekindZetaZeroFree. `lake-manifest.json` was
not changed by the build.

Output of the third command (the build prints the same lines when it compiles
`Odlyzko/AxiomsCheck.lean`):

```
'Odlyzko.poitou_of_zetaGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.log_discr_asymptotic_of_zetaGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.totallyReal_rootDiscr_asymptotic_of_zetaGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.rootDiscr_asymptotic_of_zetaGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.totallyReal_poitou' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'Odlyzko.cm_poitou' depends on axioms: [propext, Classical.choice, LiteratureERH.cm_poleRemovedZeta, Quot.sound]
'Odlyzko.totallyReal_rootDiscr_asymptotic' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'Odlyzko.cm_rootDiscr_asymptotic' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.cm_poleRemovedZeta,
 Quot.sound]
'Odlyzko.totallyReal_degree_lt_of_rootDiscr_le' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'Odlyzko.cm_degree_lt_of_rootDiscr_le' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.cm_poleRemovedZeta,
 Quot.sound]
'Odlyzko.totallyReal_const_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.cm_const_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.totallyReal_rootDiscr_gt' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'Odlyzko.cm_rootDiscr_gt' depends on axioms: [propext, Classical.choice, LiteratureERH.cm_poleRemovedZeta, Quot.sound]
'Odlyzko.log_discr_ge_of_zetaGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.totallyReal_log_discr_ge' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'Odlyzko.abs_discr_eq_pow_of_isUnramifiedEverywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.totallyReal_unramified_degree_lt' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'Odlyzko.poitou_primes_of_zetaGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.basic_inequality_of_zetaGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.basic_inequality_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.basic_inequality_family_totallyReal' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'Odlyzko.basic_inequality_family_cm' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.cm_poleRemovedZeta,
 Quot.sound]
'Odlyzko.log_discr_effective_of_zetaGRH' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.totallyReal_rootDiscr_effective' depends on axioms: [propext,
 Classical.choice,
 LiteratureERH.totallyReal_poleRemovedZeta,
 Quot.sound]
'Odlyzko.zetaGRH_iff_xi_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Odlyzko.poitouBound_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Status and related work

Complete for the statements above: no `sorry`, no `native_decide`, the build passes (see
"Verification").

What is new, as far as a search on 30 Nov 2026 shows (GitHub repositories and code, Lean Zulip,
arXiv, formal-conjectures; GitHub code search lags by days, so a repository pushed in the last two
days can be missed):

* the first formalization of GRH-conditional lower bounds for discriminants: Poitou's explicit
  inequality under GRH, the Odlyzko–Serre constants `8πe^(γ+π/2)` and `8πe^γ`, and the effective
  form;
* the first formalization of the **GRH form** of the Tsfasman–Vlăduţ Basic Inequality.

What is not new:

* The *unconditional* Odlyzko bound (`|d_K| ≥ 8.25^n` for totally complex `K`, `n ≥ 18`) is an
  axiom `Odlyzko_statement` in ImperialCollegeLondon/FLT (`FLT/Assumptions/Odlyzko.lean`, since
  May 2025). It is proved in LeanPool/lean-pool (`LeanPool/Odlyzko.lean`,
  `NumberField.Odlyzko.odlyzkoBound`, July 2026) and in futarchy-fi/FLT (PR #53, merged
  2026-09-16). It has no GRH content and is a different theorem.
* The *unconditional* Tsfasman–Vlăduţ prime budget for totally complex families is proved in
  enaslund/unit-distance-bound-0.0427 (`lean/UnitDistance/TsfasmanVladutBasicInequality.lean`,
  2026-09-30). So this is not the first formalization of a Tsfasman–Vlăduţ inequality, only of
  its GRH form.
* Stark-type identities for `ζ_K`, an ingredient here, are also in CBirkbeck/AINTLIB
  (`DedekindResidue`).
* nic410/zeta-sharpness-uniqueness (October 2026) has Lean code on the sharpness of the
  Odlyzko–Poitou–Serre method for the Riemann zeta function; it is about `ζ` only.
* GRH for totally real and CM fields is upstream's result (AxiomMath/erh-totally-real, modulo its
  three axioms), not this project's.

## Licence

Apache License 2.0, see `LICENSE`. `NOTICE` lists the third-party code, both sources under
Apache-2.0, and the changes made to it: `Odlyzko/Upstream.lean` (definitions copied from
AxiomMath/erh-totally-real) and `Odlyzko/Sanity.lean` (three lemmas adapted from
AxiomMath/DedekindZetaZeroFree).
