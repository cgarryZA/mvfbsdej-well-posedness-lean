/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.BrownianPoisson.ItoLevy
import LevyStochCalc.BSDEJ.LinearLegIsometry

/-!
# The càdlàg martingale sum of the two stochastic legs and its isometry

For the integrands `Z`, `U` of a solution of the linear backward equation (4.4), the sum
`M_t = ∫_0^t Z_s dW_s + ∫_0^t ∫_E U_s(e) Ñ(ds, de)` of the two canonical stochastic integrals has,
over a filtration whose null sets lie in its time-`0` field and whose right-continuation is
constant before `0`, a version that is jointly measurable, right-continuous at every sample point
and a martingale for the right-continuous filtration. The Brownian and the compensated Poisson
legs are orthogonal, so its second moment at the horizon is the joint isometry

`𝔼[M_T²] = ∑_j 𝔼 ∫_0^T Z_j(s)² ds + 𝔼 ∫_0^T ∫_E U_s(e)² ν(de) ds`.

## Main statements

* `LinearBSDEJ.exists_cadlag_legSum` — the version of the leg sum and its isometry.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MVFBSDEJ.WellPosedness.BrownianPoisson

open LevyStochCalc.BSDEJ.Solves LevyStochCalc LevyStochCalc.Ito.SecondMoment

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T : ℝ} {ξ : Ω → ℝ} {φ : Ω → ℝ → ℝ} {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → (Fin d → ℝ)}
  {U : ℝ → Ω → E → ℝ}

namespace LinearBSDEJ

/-- **The càdlàg leg sum and its isometry.** The sum of the two canonical stochastic integrals of
the integrands of a solution of the linear backward equation has a version that is jointly
measurable, right-continuous at every sample point and a martingale for the right-continuous
filtration, whose second moment at the horizon is the sum of the energies of `Z` and `U`. -/
theorem exists_cadlag_legSum (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) (𝒲 : D.CrossWitness ℱ)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T) :
    ∃ M : ℝ → Ω → ℝ, Measurable (Function.uncurry M) ∧
      (∀ t : ℝ, M t =ᵐ[P] fun ω =>
        Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z h.Z_meas
            h.Z_prog (sq_int_global_of_vanishing h.Z_vanish h.Z_sq) t ω
          + Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) h.U_meas
            h.U_prog (marked_sq_int_global_of_vanishing h.U_vanish h.U_sq) t ω) ∧
      (∀ (ω : Ω) (t : ℝ), Tendsto (fun s => M s ω) (𝓝[>] t) (𝓝 (M t ω))) ∧
      Martingale M ℱ.rightCont P ∧
      ∫⁻ ω, (‖M T ω‖₊ : ℝ≥0∞) ^ 2 ∂P
        = (∑ j : Fin d, Brownian.Ito.energy P T (fun ω s => Z s ω j))
          + Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e) :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.exists_cadlag_legSum h.toLinear 𝒲 hℱ0 hnull hT

end LinearBSDEJ

end MVFBSDEJ.WellPosedness.BrownianPoisson
