/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.BrownianPoisson.Hypotheses
import LevyStochCalc.BSDEJ.LinearItoLevy

/-!
# The linear backward equation as a forward Itô–Lévy decomposition

Subtracting the linear backward equation (4.4) at `t` from the same equation at `0` gives the
forward decomposition `Y_t = Y_0 − ∫_0^t φ_s ds + ∫_0^t Z_s dW_s + ∫_0^t ∫_E U_s(e) Ñ(ds, de)`.
Frozen at the horizon, `t ↦ Y (min t T)` is therefore an Itô–Lévy process with initial value
`Y_0`, drift `−φ`, diffusion vector `Z` and jump integrand `U`. The initial value is square
integrable and measurable at time `0`, and the terminal value is `ξ` almost surely.

## Main statements

* `LinearBSDEJ.isItoLevyProcess_clampT` — the frozen solution is an Itô–Lévy process.
* `LinearBSDEJ.ae_eq_terminal` — `Y_T = ξ` almost surely.
* `LinearBSDEJ.memLp_initial` — `Y_0` is square integrable.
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

/-- A solution of the linear backward equation is jointly measurable in time and sample
point. -/
theorem measurable_uncurry (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) :
    Measurable (Function.uncurry Y) :=
  Probability.measurable_uncurry_of_rightContinuous h.Y_adapted h.Y_rightCont

/-- The initial value of a solution of the linear backward equation is measurable at time
`0`. -/
theorem stronglyMeasurable_initial (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) :
    StronglyMeasurable[ℱ 0] (Y 0) :=
  (h.Y_adapted 0).stronglyMeasurable

/-- The multidimensional Itô integral of a square-integrable progressive integrand is square
integrable at every time. -/
theorem memLp_brownianIntegral (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (t : ℝ) :
    MemLp (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z h.Z_meas
      h.Z_prog (sq_int_global_of_vanishing h.Z_vanish h.Z_sq) t) 2 P :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.memLp_brownianIntegral h.toLinear t

/-- The value of a solution of the linear backward equation at the horizon is its terminal value,
almost surely. -/
theorem ae_eq_terminal (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (hT : 0 ≤ T) :
    Y T =ᵐ[P] ξ :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.ae_eq_terminal h.toLinear hT

/-- The initial value of a solution of the linear backward equation is square integrable. -/
theorem memLp_initial (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (hT : 0 ≤ T) :
    MemLp (Y 0) 2 P :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.memLp_initial h.toLinear hT

/-- **The frozen solution of the linear backward equation is an Itô–Lévy process**, with initial
value `Y_0`, drift `−φ`, diffusion vector `Z` and jump integrand `U`. -/
theorem isItoLevyProcess_clampT (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (hT : 0 < T) :
    Ito.Setting.IsItoLevyProcess D.W D.N ℱ hℱW hℱN (clampT T Y) (Y 0)
      (fun s ω => -φ ω s) Z (fun ω s e => U s ω e) :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.isItoLevyProcess_clampT h.toLinear hT

end LinearBSDEJ

end MVFBSDEJ.WellPosedness.BrownianPoisson
