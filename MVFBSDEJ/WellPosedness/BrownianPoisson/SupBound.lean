/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.BrownianPoisson.LegIsometry
import MVFBSDEJ.WellPosedness.BrownianPoisson.Decomposition
import LevyStochCalc.BSDEJ.LinearSupBound

/-!
# The `S²` bound of a solution of the linear backward equation

On one set of full measure a solution of the linear backward equation (4.4) is
`Y_t = Y_0 − A_t + M_t` for every `t ∈ [0, T]`, with `A` the primitive of the drift and `M` the
càdlàg martingale sum of the two stochastic legs. Hence
`sup_{t ≤ T} |Y_t|² ≤ 3 |Y_0|² + 3 sup_{t ≤ T} |A_t|² + 3 sup_{t ≤ T} |M_t|²`. Cauchy–Schwarz
bounds the drift term by `T ∫_0^T φ_s² ds`, and Doob's `L²` maximal inequality together with
the joint isometry bounds the martingale term by `4 (𝔼 ∫_0^T |Z_s|² ds + 𝔼 ∫_0^T ∫_E U_s² dν ds)`:

`𝔼 sup_{t ≤ T} |Y_t|² ≤ 3 𝔼|Y_0|² + 3 T 𝔼 ∫_0^T φ_s² ds
  + 12 (𝔼 ∫_0^T |Z_s|² ds + 𝔼 ∫_0^T ∫_E U_s(e)² ν(de) ds)`.

## Main statements

* `sq_nnnorm_add_add_le` — `|a + b + c|² ≤ 3 (|a|² + |b|² + |c|²)` in `ℝ≥0∞`.
* `lintegral_biSup_sq_driftLeg_le` — the drift primitive's `S²` bound.
* `LinearBSDEJ.lintegral_biSup_sq_le` — the `S²` bound of a solution.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MVFBSDEJ.WellPosedness.BrownianPoisson

open LevyStochCalc.BSDEJ.Solves LevyStochCalc

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T : ℝ} {ξ : Ω → ℝ} {φ : Ω → ℝ → ℝ} {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → (Fin d → ℝ)}
  {U : ℝ → Ω → E → ℝ}

/-- The square of a sum of three reals is at most three times the sum of their squares, in
`ℝ≥0∞`. -/
theorem sq_nnnorm_add_add_le (a b c : ℝ) :
    (‖a + b + c‖₊ : ℝ≥0∞) ^ 2
      ≤ 3 * (‖a‖₊ : ℝ≥0∞) ^ 2 + 3 * (‖b‖₊ : ℝ≥0∞) ^ 2 + 3 * (‖c‖₊ : ℝ≥0∞) ^ 2 :=
  LevyStochCalc.BSDEJ.Linear.sq_nnnorm_add_add_le a b c

omit [IsProbabilityMeasure P] in
/-- The squared running supremum over `[0, T]` of the primitive of a drift is at most `T` times
the energy of the drift on `[0, T]`, in expectation. -/
theorem lintegral_biSup_sq_driftLeg_le {b : Ω → ℝ → ℝ} (hbm : Measurable (Function.uncurry b))
    (T : ℝ) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖driftLeg b T t ω‖₊ : ℝ≥0∞) ^ 2) ∂P
      ≤ ENNReal.ofReal T * Brownian.Ito.energy P T b :=
  LevyStochCalc.BSDEJ.Linear.lintegral_biSup_sq_driftLeg_le hbm T

namespace LinearBSDEJ

/-- **The `S²` bound.** A solution of the linear backward equation satisfies

`𝔼 sup_{t ≤ T} |Y_t|² ≤ 3 𝔼|Y_0|² + 3 T 𝔼 ∫_0^T φ_s² ds
  + 12 (𝔼 ∫_0^T |Z_s|² ds + 𝔼 ∫_0^T ∫_E U_s(e)² ν(de) ds)`. -/
theorem lintegral_biSup_sq_le (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (𝒲 : D.CrossWitness ℱ)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2) ∂P
      ≤ 3 * ∫⁻ ω, (‖Y 0 ω‖₊ : ℝ≥0∞) ^ 2 ∂P
        + 3 * (ENNReal.ofReal T * Brownian.Ito.energy P T φ)
        + 12 * ((∑ j : Fin d, Brownian.Ito.energy P T (fun ω s => Z s ω j))
          + Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e)) :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.lintegral_biSup_sq_le h.toLinear 𝒲 hℱ0 hnull hT

end LinearBSDEJ

end MVFBSDEJ.WellPosedness.BrownianPoisson
