/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.BrownianPoisson.Compensation
import MVFBSDEJ.WellPosedness.Martingale.LocalIntegral
import LevyStochCalc.Ito.JumpCoefficientPredictableCriteria
import LevyStochCalc.Poisson.CompensatedPathwise

/-!
# The compensated integral of an integrable predictable integrand is pathwise

For a marked predictable integrand `ψ` of finite energy, vanishing at the nonpositive times, with
`𝔼 ∫_0^t ∫_E |ψ_s(e)| ν(de) ds < ∞`, the compensated integral at `t > 0` is almost surely

`∫_0^t ∫_E ψ dÑ = ∫_{(0, t] × E} ψ dN − ∫_0^t ∫_E ψ ν(de) ds`.

The library gives this on windows `(0, t] × E_k` of finite mark measure. On the windows the
integrals converge in `L²` by the isometry, and the pathwise forms converge in `L¹` by the
compensation formula and dominated convergence, so the two limits agree.

## Main statements

* `MVFBSDEJ.WellPosedness.Martingale.lintegral_count_eq_lintegral_ref` — the compensation
  formula (2.1) with the reference intensity.
* `MVFBSDEJ.WellPosedness.Martingale.stochasticIntegral_ae_eq_pathwise_of_integrable` — the
  pathwise form.
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace MVFBSDEJ.WellPosedness.Martingale

open LevyStochCalc LevyStochCalc.Probability

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  (N : Poisson.PoissonRandomMeasure.{u, v, w} P ν) {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

/-- **The compensation formula (2.1) against the reference intensity.** For a nonnegative marked
predictable `Ψ`, the integral against `N` over `(0, T] × E` is almost everywhere measurable and
has the mean of the integral against the reference intensity. -/
theorem lintegral_count_eq_lintegral_ref (hℱ : Poisson.IsPoissonFiltration N ℱ) (T : ℝ)
    {Ψ : Ω × ℝ × E → ℝ≥0∞} (hΨ : Measurable[markedPredictableSigma ℱ ν] Ψ) :
    AEMeasurable (fun ω => ∫⁻ q in Ioc (0 : ℝ) T ×ˢ (univ : Set E), Ψ (ω, q) ∂(N.N ω)) P
      ∧ ∫⁻ ω, ∫⁻ q in Ioc (0 : ℝ) T ×ˢ (univ : Set E), Ψ (ω, q) ∂(N.N ω) ∂P
        = ∫⁻ ω, ∫⁻ q in Ioc (0 : ℝ) T ×ˢ (univ : Set E), Ψ (ω, q)
            ∂(Poisson.referenceIntensity ν) ∂P :=
  LevyStochCalc.Poisson.Compensated.lintegral_count_eq_lintegral_ref N hℱ T hΨ

variable (hℱ : Poisson.IsPoissonFiltration N ℱ)

/-- **The `L²` compensated integral of an integrable predictable integrand is pathwise.** For a
marked predictable `ψ` of finite energy, vanishing at the nonpositive times, with
`𝔼 ∫_{(0, t] × E} |ψ| d(ds ν) < ∞` and `t > 0`, almost surely
`∫_0^t ∫_E ψ dÑ = ∫_{(0, t] × E} ψ dN − ∫_{(0, t] × E} ψ d(ds ν)`. -/
theorem stochasticIntegral_ae_eq_pathwise_of_integrable {ψ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => ψ p.1 p.2.1 p.2.2)
    (hp : MarkedProgressivelyMeasurable ℱ ψ)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, ∫⁻ e,
      (‖ψ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (hpred : MarkedPredictable ℱ ν ψ) (h0 : ∀ ω s e, s ≤ 0 → ψ ω s e = 0) {t : ℝ} (ht : 0 < t)
    (hL1 : ∫⁻ ω, ∫⁻ q in Ioc (0 : ℝ) t ×ˢ (univ : Set E), ‖ψ ω q.1 q.2‖ₑ
      ∂(Poisson.referenceIntensity ν) ∂P ≠ ⊤) :
    Poisson.Compensated.stochasticIntegral N ℱ hℱ ψ hm hp hq t =ᵐ[P] fun ω =>
      (∫ q in Ioc (0 : ℝ) t ×ˢ (univ : Set E), ψ ω q.1 q.2 ∂(N.N ω))
        - ∫ q in Ioc (0 : ℝ) t ×ˢ (univ : Set E), ψ ω q.1 q.2
            ∂(Poisson.referenceIntensity ν) :=
  LevyStochCalc.Poisson.Compensated.stochasticIntegral_ae_eq_pathwise_of_integrable N hℱ hm hp hq
    hpred h0 ht hL1

end MVFBSDEJ.WellPosedness.Martingale
