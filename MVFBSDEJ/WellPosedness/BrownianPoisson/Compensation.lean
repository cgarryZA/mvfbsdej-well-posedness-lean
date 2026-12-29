/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Poisson.Compensator
import LevyStochCalc.Poisson.CompensationFormula

/-!
# The compensation formula and the mean of a compensated integral

For a Poisson random measure `N` with intensity `dt ⊗ ν(de)`, `ν` σ-finite, carried by a
filtration `ℱ`, and a function `ψ` measurable for the marked predictable σ-algebra of `ℱ`:

* if `ψ ≥ 0`, `𝔼 ∫_{(0, T] × E} ψ dN = 𝔼 ∫_0^T ∫_E ψ ν(de) ds` in `[0, ∞]`, (2.1) of the
  well-posedness paper; the library proves it on `(0, T] × A` for `ν(A) < ∞`, and monotone
  convergence along an exhaustion of `E` by sets of finite measure extends it to `E`;
* if `𝔼 ∫_0^T ∫_E |ψ| ν(de) ds < ∞`, the pathwise compensated integral
  `∫_{(0, T] × E} ψ dN − ∫_0^T ∫_E ψ ν(de) ds` has mean zero, (2.2), by (2.1) for the positive and
  negative parts of `ψ`.

## Main statements

* `aemeasurable_and_lintegral_compensation` — (2.1).
* `integrable_and_integral_compensated_eq_zero`, `integral_compensated_eq_zero` — (2.2).
-/

open MeasureTheory Filter
open scoped ENNReal

namespace MVFBSDEJ.WellPosedness.BrownianPoisson

open LevyStochCalc

universe u' v' w'

variable {Ω : Type u'} [MeasurableSpace Ω] {E : Type v'} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {N : Poisson.PoissonRandomMeasure.{u', v', w'} P ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

/-- **The compensation formula (2.1).** For a filtration carrying the Poisson random measure `N`
and a nonnegative function `ψ` measurable for the marked predictable σ-algebra, the mean lower
integral of `ψ` against `N` on `(0, T] × E` equals its mean iterated integral against
`ds ⊗ ν(de)` on `(0, T] × E`; both inner integrals are almost everywhere measurable in the sample
point. -/
theorem aemeasurable_and_lintegral_compensation (hℱN : Poisson.IsPoissonFiltration N ℱ) (T : ℝ)
    {ψ : Ω × ℝ × E → ℝ≥0∞} (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ) :
    AEMeasurable (fun ω => ∫⁻ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, ψ (ω, p) ∂(N.N ω)) P
      ∧ AEMeasurable (fun ω => ∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ e, ψ (ω, s, e) ∂ν) P
      ∧ ∫⁻ ω, ∫⁻ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, ψ (ω, p) ∂(N.N ω) ∂P
        = ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ e, ψ (ω, s, e) ∂ν) ∂P :=
  LevyStochCalc.Poisson.aemeasurable_and_lintegral_compensation hℱN T hψ

/-- The extended norm of a real number is the sum of its positive and negative parts. -/
theorem enorm_eq_ofReal_add_ofReal_neg (x : ℝ) :
    ‖x‖ₑ = ENNReal.ofReal x + ENNReal.ofReal (-x) :=
  LevyStochCalc.Poisson.enorm_eq_ofReal_add_ofReal_neg x

/-- The integral of a measurable real function of finite lower integral of the norm is the
difference of the lower integrals of its positive and negative parts. -/
theorem integral_eq_toReal_sub_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Measurable f) (hfin : ∫⁻ a, ‖f a‖ₑ ∂μ ≠ ⊤) :
    ∫ a, f a ∂μ = (∫⁻ a, ENNReal.ofReal (f a) ∂μ).toReal
      - (∫⁻ a, ENNReal.ofReal (-f a) ∂μ).toReal :=
  integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    ⟨hf.aestronglyMeasurable, lt_top_iff_ne_top.mpr hfin⟩

/-- For a filtration carrying `N` and a real function `ψ` measurable for the marked predictable
σ-algebra with `𝔼 ∫_0^T ∫_E |ψ| ν(de) ds < ∞`, the pathwise compensated integral
`∫_{(0, T] × E} ψ dN − ∫_0^T ∫_E ψ ν(de) ds` is integrable and has mean zero. -/
theorem integrable_and_integral_compensated_eq_zero (hℱN : Poisson.IsPoissonFiltration N ℱ)
    (T : ℝ) {ψ : Ω × ℝ × E → ℝ} (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ)
    (hfin : ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ e, ‖ψ (ω, s, e)‖ₑ ∂ν) ∂P < ⊤) :
    Integrable (fun ω => (∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, ψ (ω, p) ∂(N.N ω))
      - ∫ s in Set.Ioc (0 : ℝ) T, ∫ e, ψ (ω, s, e) ∂ν) P
    ∧ ∫ ω, ((∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, ψ (ω, p) ∂(N.N ω))
      - ∫ s in Set.Ioc (0 : ℝ) T, ∫ e, ψ (ω, s, e) ∂ν) ∂P = 0 :=
  LevyStochCalc.Poisson.integrable_and_integral_compensated_eq_zero hℱN T hψ hfin

/-- **The compensated integral has mean zero (2.2).** For a filtration carrying `N` and a real
function `ψ` measurable for the marked predictable σ-algebra with
`𝔼 ∫_0^T ∫_E |ψ| ν(de) ds < ∞`, the pathwise compensated integral
`∫_{(0, T] × E} ψ dN − ∫_0^T ∫_E ψ ν(de) ds` has mean zero. -/
theorem integral_compensated_eq_zero (hℱN : Poisson.IsPoissonFiltration N ℱ) (T : ℝ)
    {ψ : Ω × ℝ × E → ℝ} (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ)
    (hfin : ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ e, ‖ψ (ω, s, e)‖ₑ ∂ν) ∂P < ⊤) :
    ∫ ω, ((∫ p in Set.Ioc (0 : ℝ) T ×ˢ Set.univ, ψ (ω, p) ∂(N.N ω))
      - ∫ s in Set.Ioc (0 : ℝ) T, ∫ e, ψ (ω, s, e) ∂ν) ∂P = 0 :=
  (integrable_and_integral_compensated_eq_zero hℱN T hψ hfin).2

end MVFBSDEJ.WellPosedness.BrownianPoisson
