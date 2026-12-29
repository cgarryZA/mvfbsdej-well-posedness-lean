/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.BrownianPoisson.ItoLevy
import LevyStochCalc.BSDEJ.LinearEnergy

/-!
# The time-zero energy bound of an Itô–Lévy process with drift `−φ`

For an Itô–Lévy process `X` with initial value `X₀`, drift `−φ`, diffusion vector `σ` and jump
integrand `γ`, the exponentially weighted second-moment identity at weight `e^s` reads

`e^T 𝔼[X_T²] = 𝔼[X₀²] + ∫_0^T e^s (𝔼[X_s²] − 2 𝔼[X_s φ_s] + ∑_j 𝔼[σ_j(s)²]
  + 𝔼 ∫_E γ(s, e)² ν(de)) ds`,

which for a solution of the linear backward equation is the expectation of the Itô identity (4.5)
of the well-posedness paper at `t = 0`. Young's inequality `𝔼[X_s²] − 2 𝔼[X_s φ_s] ≥ −𝔼[φ_s²]`
and `1 ≤ e^s ≤ e^T` on `[0, T]` turn it into

`𝔼[X₀²] + ∑_j 𝔼 ∫_0^T σ_j² ds + 𝔼 ∫_0^T ∫_E γ² dν ds ≤ e^T (𝔼[X_T²] + 𝔼 ∫_0^T φ² ds)`.

## Main statements

* `lintegral_sq_initial_add_energy_le` — the bound above, over a filtration carrying the driver
  with a cross witness.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MVFBSDEJ.WellPosedness.BrownianPoisson

open LevyStochCalc LevyStochCalc.Ito.SecondMoment

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T : ℝ} {X : ℝ → Ω → ℝ} {X₀ : Ω → ℝ} {φ : Ω → ℝ → ℝ} {σ : ℝ → Ω → Fin d → ℝ}
  {γ : Ω → ℝ → E → ℝ}

omit [IsProbabilityMeasure P] in
/-- Young's inequality under the expectation: `−𝔼[f²] ≤ 𝔼[x²] + 2 𝔼[x (−f)]`. -/
theorem neg_integral_mul_self_le {x f : Ω → ℝ} (hx : MemLp x 2 P) (hf : MemLp f 2 P) :
    -∫ ω, f ω * f ω ∂P ≤ ∫ ω, x ω * x ω ∂P + 2 * ∫ ω, x ω * -f ω ∂P :=
  LevyStochCalc.BSDEJ.Linear.neg_integral_mul_self_le hx hf

/-- **The time-zero energy bound.** For an Itô–Lévy process with initial value `X₀` measurable at
time `0` and square integrable, drift `−φ` with `φ` progressive, of finite energy on `[0, T]` and
vanishing off it, diffusion vector `σ` and jump integrand `γ`,

`𝔼[X₀²] + ∑_j 𝔼 ∫_0^T σ_j² ds + 𝔼 ∫_0^T ∫_E γ² dν ds ≤ e^T (𝔼[X_T²] + 𝔼 ∫_0^T φ² ds)`. -/
theorem lintegral_sq_initial_add_energy_le
    (h : Ito.Setting.IsItoLevyProcess D.W D.N ℱ hℱW hℱN X X₀ (fun s ω => -φ ω s) σ γ)
    (𝒲 : D.CrossWitness ℱ) (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀2 : MemLp X₀ 2 P)
    (hφm : Measurable (Function.uncurry φ)) (hφp : Probability.ProgressivelyMeasurable ℱ φ)
    (hφv : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → φ ω s = 0)
    (hφq : Brownian.Ito.energy P T φ ≠ ⊤) (hT : 0 < T) :
    ∫⁻ ω, (‖X₀ ω‖₊ : ℝ≥0∞) ^ 2 ∂P
        + (∑ j : Fin d, Brownian.Ito.energy P T (fun ω s => σ s ω j))
        + Poisson.Compensated.markedEnergy P ν T γ
      ≤ ENNReal.ofReal (Real.exp T)
        * (∫⁻ ω, (‖X T ω‖₊ : ℝ≥0∞) ^ 2 ∂P + Brownian.Ito.energy P T φ) :=
  LevyStochCalc.BSDEJ.Linear.lintegral_sq_initial_add_energy_le h 𝒲 hX₀ hX₀2 hφm hφp hφv hφq hT

end MVFBSDEJ.WellPosedness.BrownianPoisson
