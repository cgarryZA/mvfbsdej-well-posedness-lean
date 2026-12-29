/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import LevyStochCalc.Martingale.Lenglart

/-!
# Lenglart's domination argument in integrated form

Let `S, A ≥ 0` be random variables such that for every level `δ > 0` some `S'` agrees with or
dominates `S` on `{A < δ}` and has `𝔼 S'² ≤ c 𝔼 (A ∧ δ)`. Then `𝔼 S ≤ (1 + 2c) 𝔼 A^{1/2}`.
For a martingale `M` with quadratic variation `A`, stopped when `A` reaches `δ`, Doob's `L²`
inequality supplies `S'` with `c = 4`, and this is the Burkholder–Davis–Gundy inequality at
`p = 1` with constant `9` (Lenglart's inequality, integrated over the levels).

The proof integrates the tail bound `P(S ≥ ε) ≤ P(A ≥ ε²) + c 𝔼 (A ∧ ε²) / ε²` over `ε > 0`,
using `∫_0^∞ (a ∧ ε²) / ε² dε ≤ 2 a^{1/2}`.

## Main statements

* `MVFBSDEJ.WellPosedness.Martingale.lintegral_eq_lintegral_meas_ofReal_le` — the layer-cake
  formula for an extended nonnegative function.
* `MVFBSDEJ.WellPosedness.Martingale.lintegral_le_of_good_lambda` — the integrated Lenglart
  bound.
* `MVFBSDEJ.WellPosedness.Martingale.integrable_and_integral_eq_zero_of_cauchy` — a limit
  in probability of mean-zero variables that is Cauchy in `L¹` has mean zero.

## References

* Lenglart, *Relation de domination entre deux processus*, Ann. IHP 13 (1977).
* Revuz–Yor, *Continuous Martingales and Brownian Motion*, Ch. IV, Prop. 4.7.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MVFBSDEJ.WellPosedness.Martingale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The layer-cake formula for an extended nonnegative function.**
`∫ S dP = ∫_0^∞ P(S ≥ t) dt`. -/
theorem lintegral_eq_lintegral_meas_ofReal_le {S : Ω → ℝ≥0∞} (hS : AEMeasurable S P) :
    ∫⁻ ω, S ω ∂P = ∫⁻ t in Ioi 0, P {ω | ENNReal.ofReal t ≤ S ω} :=
  LevyStochCalc.Martingale.lintegral_eq_lintegral_meas_ofReal_le hS

/-- `∫_0^∞ (a ∧ ε²) / ε² dε ≤ 2 a^{1/2}` for `a ∈ [0, ∞]`. -/
theorem lintegral_min_div_sq_le (a : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), min a (ENNReal.ofReal (t ^ 2)) / ENNReal.ofReal (t ^ 2)
      ≤ 2 * a ^ (1 / 2 : ℝ) :=
  LevyStochCalc.Martingale.lintegral_min_div_sq_le a

/-- **Lenglart's domination argument, integrated over the levels.** If for every `δ > 0` some
`S'` dominates `S` on `{A < δ}` almost surely and `𝔼 S'² ≤ c 𝔼 (A ∧ δ)`, then
`𝔼 S ≤ (1 + 2c) 𝔼 A^{1/2}`. -/
theorem lintegral_le_of_good_lambda [IsFiniteMeasure P] {S A : Ω → ℝ≥0∞}
    (hS : AEMeasurable S P) (hA : Measurable A) {c : ℝ≥0∞}
    (h : ∀ δ : ℝ, 0 < δ → ∃ S' : Ω → ℝ≥0∞, AEMeasurable S' P ∧
      (∀ᵐ ω ∂P, A ω < ENNReal.ofReal δ → S ω ≤ S' ω) ∧
      ∫⁻ ω, S' ω ^ 2 ∂P ≤ c * ∫⁻ ω, min (A ω) (ENNReal.ofReal δ) ∂P) :
    ∫⁻ ω, S ω ∂P ≤ (1 + 2 * c) * ∫⁻ ω, A ω ^ (1 / 2 : ℝ) ∂P :=
  LevyStochCalc.Martingale.lintegral_le_of_good_lambda hS hA h

/-- **A limit of mean-zero variables that is Cauchy in `L¹` has mean zero.** If `X_k → Y`
almost surely, each `X_k` is integrable with mean zero, and `𝔼|X_k − X_{k'}| ≤ ε_k` for
`k ≤ k'` with `ε_k → 0`, then `Y` is integrable with mean zero. -/
theorem integrable_and_integral_eq_zero_of_cauchy [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    {Y : Ω → ℝ} (hXi : ∀ k, Integrable (X k) P) (hX0 : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hY : AEStronglyMeasurable Y P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω)))
    {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (hC : ∀ k k', k ≤ k' → ∫⁻ ω, ‖X k ω - X k' ω‖ₑ ∂P ≤ ε k) :
    Integrable Y P ∧ ∫ ω, Y ω ∂P = 0 :=
  LevyStochCalc.Martingale.integrable_and_integral_eq_zero_of_cauchy hXi hX0 hY hlim hε hC

end MVFBSDEJ.WellPosedness.Martingale
