/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.BrownianPoisson.Energy
import MVFBSDEJ.WellPosedness.BrownianPoisson.SupBound
import LevyStochCalc.BSDEJ.LinearEstimate

/-!
# The Brownian–Poisson `L²` estimate

Lemma 4.1 of the well-posedness paper: a solution `(Y, Z, U)` of the linear backward equation
with jumps (4.4) with terminal value `ξ` and drift `φ` satisfies

`𝔼 sup_{t ≤ T} |Y_t|² + 𝔼 ∫_0^T (|Z_s|² + ‖U_s‖²_{L²(ν)}) ds
  ≤ (13 e^T + 3T) (𝔼|ξ|² + 𝔼 ∫_0^T |φ_s|² ds)`,

and in particular `Y ∈ S²(0, T)`. The time-zero energy bound gives
`𝔼|Y_0|² + 𝔼 ∫_0^T (|Z_s|² + ‖U_s‖²) ds ≤ e^T (𝔼|ξ|² + 𝔼 ∫_0^T |φ_s|² ds)`, the `S²` bound gives
`𝔼 sup |Y|² ≤ 3 𝔼|Y_0|² + 3T 𝔼 ∫_0^T |φ_s|² ds + 12 𝔼 ∫_0^T (|Z_s|² + ‖U_s‖²) ds`, and adding
the two yields the constant `13 e^T + 3T`.

The estimate holds over any filtration carrying the driver whose null sets lie in its time-`0`
field, whose right-continuation is constant before `0`, and which admits a cross witness.

## Main statements

* `LinearBSDEJ.brownianPoisson_estimate` — the estimate over a general filtration.
* `LinearBSDEJ.lintegral_biSup_sq_lt_top` — `Y ∈ S²(0, T)`.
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

namespace LinearBSDEJ

/-- **The Brownian–Poisson `L²` estimate** (Lemma 4.1 of the well-posedness paper). A solution of
the linear backward equation with jumps over a filtration carrying the driver satisfies

`𝔼 sup_{t ≤ T} |Y_t|² + 𝔼 ∫_0^T |Z_s|² ds + 𝔼 ∫_0^T ∫_E U_s(e)² ν(de) ds
  ≤ (13 e^T + 3T) (𝔼|ξ|² + 𝔼 ∫_0^T φ_s² ds)`. -/
theorem brownianPoisson_estimate (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2) ∂P
        + (∑ i : Fin d, Brownian.Ito.energy P T (fun ω s => Z s ω i))
        + Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e)
      ≤ ENNReal.ofReal (13 * Real.exp T + 3 * T)
        * (∫⁻ ω, (‖ξ ω‖₊ : ℝ≥0∞) ^ 2 ∂P + Brownian.Ito.energy P T φ) :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.brownianPoisson_estimate h.toLinear 𝒲 hℱ0 hnull hT

/-- A solution of the linear backward equation with square-integrable data lies in `S²(0, T)`:
its squared running supremum over `[0, T]` has finite expectation. -/
theorem lintegral_biSup_sq_lt_top (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U)
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2) ∂P < ⊤ :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.lintegral_biSup_sq_lt_top h.toLinear 𝒲 hℱ0 hnull hT

end LinearBSDEJ

end MVFBSDEJ.WellPosedness.BrownianPoisson
