/-
Copyright 2026 Touko Ursin.
Licensed under the Apache License, Version 2.0; see the file LICENSE.
-/
import Mathlib

/-!
# Basic definitions for the Odlyzko–Serre–Poitou discriminant bounds

* `ExpSum`: a finite exponential sum `g(y) = ∑ᵢ aᵢ e^{-τᵢ y}`.
* `ExpSum.corr`: the autocorrelation `x ↦ ∫₀^∞ g(y) g(y+|x|) dy`; `ExpSum.F` is the normalised
  autocorrelation (the "test function" `F` of Poitou/Odlyzko, `F 0 = 1`).
* `ExpSum.quad`: the quadratic functional `Q[φ] = ∑ᵢⱼ aᵢ aⱼ (φ τᵢ + φ τⱼ)/(τᵢ+τⱼ)`.
* `poitouBound`: the right-hand side of Poitou's explicit inequality.
* `ZetaData`: the analytic data of a completed zeta function used by the abstract argument.
-/

namespace Odlyzko

open Real MeasureTheory

/-- A finite real exponential sum `g(y) = ∑ᵢ aᵢ e^{-τᵢ y}`. -/
structure ExpSum where
  n : ℕ
  a : Fin n → ℝ
  τ : Fin n → ℝ

namespace ExpSum

variable (g : ExpSum)

/-- The function `y ↦ ∑ᵢ aᵢ e^{-τᵢ y}`. -/
noncomputable def eval (y : ℝ) : ℝ := ∑ i, g.a i * Real.exp (-(g.τ i * y))

/-- Autocorrelation `x ↦ ∫₀^∞ g(y) g(y+|x|) dy`. -/
noncomputable def corr (x : ℝ) : ℝ := ∫ y in Set.Ioi (0 : ℝ), g.eval y * g.eval (y + |x|)

/-- Closed form of the autocorrelation. -/
noncomputable def corrSum (x : ℝ) : ℝ :=
  ∑ i, ∑ j, g.a i * g.a j * Real.exp (-(g.τ j * |x|)) / (g.τ i + g.τ j)

/-- The quadratic functional `Q[φ] = ∑ᵢⱼ aᵢ aⱼ (φ τᵢ + φ τⱼ)/(τᵢ+τⱼ)`. -/
noncomputable def quad (φ : ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, g.a i * g.a j * (φ (g.τ i) + φ (g.τ j)) / (g.τ i + g.τ j)

/-- The derivative of an exponential sum, as an exponential sum. -/
def derivSum : ExpSum := ⟨g.n, fun i => -(g.τ i) * g.a i, g.τ⟩

/-- Normalised autocorrelation; this is the even test function `F` with `F 0 = 1`. -/
noncomputable def F (x : ℝ) : ℝ := g.corr x / g.corr 0

end ExpSum

/-- Admissible exponential sums: all rates `> 1/2`, `g ≥ 0` on `[0,∞)`, `g ≠ 0`. -/
structure Admissible (g : ExpSum) : Prop where
  half_lt : ∀ i, 1 / 2 < g.τ i
  nonneg : ∀ y : ℝ, 0 ≤ y → 0 ≤ g.eval y
  corr_pos : 0 < g.corr 0

/-- The right-hand side of Poitou's inequality for `log |d_K|`, for signature `(r₁, r₂)`
and test function `F = g.F`:
`r₁ π/2 + n (γ + log 8π) - n ∫₀^∞ (1-F)/(2 sinh(x/2)) - r₁ ∫₀^∞ (1-F)/(2 cosh(x/2))
  - 4 ∫₀^∞ F cosh(x/2)`, `n = r₁ + 2 r₂`. -/
noncomputable def poitouBound (g : ExpSum) (r₁ r₂ : ℕ) : ℝ :=
  (r₁ : ℝ) * (π / 2) + ((r₁ : ℝ) + 2 * (r₂ : ℝ)) * (eulerMascheroniConstant + Real.log (8 * π))
    - ((r₁ : ℝ) + 2 * (r₂ : ℝ)) * (∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.sinh (x / 2)))
    - (r₁ : ℝ) * (∫ x in Set.Ioi (0 : ℝ), (1 - g.F x) / (2 * Real.cosh (x / 2)))
    - 4 * (∫ x in Set.Ioi (0 : ℝ), g.F x * Real.cosh (x / 2))

/-- Abstract analytic data of a completed zeta function `ξ` (entire, `ξ(1-s) = ξ(s)`, no zeros
off the critical line, order `< 2`), with the "Stark identity" for `Re ξ'/ξ` on `(1,∞)`, where
`Z = -ζ'/ζ = ∑ᵢ cᵢ e^{-σ xᵢ}` has non-negative coefficients and exponents. -/
structure ZetaData where
  d : ℝ
  r₁ : ℕ
  r₂ : ℕ
  ξ : ℂ → ℂ
  ι : Type
  c : ι → ℝ
  x : ι → ℝ
  Z : ℝ → ℝ
  diff : Differentiable ℂ ξ
  fe : ∀ s : ℂ, ξ (1 - s) = ξ s
  ne_zero : ∀ s : ℂ, 1 / 2 < s.re → ξ s ≠ 0
  growth : ∃ A B α : ℝ, α < 2 ∧ ∀ s : ℂ, ‖ξ s‖ ≤ A * Real.exp (B * (1 + ‖s‖) ^ α)
  c_nonneg : ∀ i, 0 ≤ c i
  x_nonneg : ∀ i, 0 ≤ x i
  hasSum_Z : ∀ σ : ℝ, 1 < σ → HasSum (fun i => c i * Real.exp (-(σ * x i))) (Z σ)
  logDeriv_eq : ∀ σ : ℝ, 1 < σ →
    (logDeriv ξ (σ : ℂ)).re = 1 / σ + 1 / (σ - 1) + Real.log d / 2
      + r₁ * (logDeriv Complex.Gammaℝ (σ : ℂ)).re
      + r₂ * (logDeriv Complex.Gammaℂ (σ : ℂ)).re - Z σ

end Odlyzko
