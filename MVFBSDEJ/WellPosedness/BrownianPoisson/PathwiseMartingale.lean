/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.BrownianPoisson.Compensation
import LevyStochCalc.Ito.JumpCoefficientPredictableCriteria
import LevyStochCalc.Poisson.PathwiseMartingale

/-!
# The pathwise compensated integral of an integrable predictable integrand is a martingale

For a Poisson random measure `N` with intensity `dt ⊗ ν(de)` carried by a filtration `ℱ`, and a
nonnegative function `ψ` measurable for the marked predictable σ-algebra with
`𝔼 ∫_0^T ∫_E ψ ν(de) ds < ∞`, the pathwise compensated integral

`M_t = ∫_{(0, t] × E} ψ dN − ∫_0^t ∫_E ψ ν(de) ds`

is a martingale on `[0, T]`: `M_t` is integrable, almost surely equal to an `ℱ_t`-measurable
random variable, and `𝔼[M_t | ℱ_s] = M_s` almost surely for `0 ≤ s ≤ t ≤ T`.

* **Measurability.** Cut to the times up to `t`, `ψ` is measurable for `ℱ_t ⊗ 𝓑 ⊗ 𝓔`, and the
  random measure restricted to `(0, t] × A`, for `ν(A) < ∞`, is an `ℱ_t`-measurable random
  measure; it is finite almost surely, and the restrictions on the events `{N((0, t] × A) ≤ n}`
  are finite kernels, so the lower integral of `ψ` against it is `ℱ_t`-measurable off a null
  set. Exhausting `E` by sets of finite measure gives the integral against `N` on `(0, t] × E`.
* **Martingale property.** For `A ∈ ℱ_s` the integrand `1_A 1_{(s, t]} ψ` is marked
  predictable, so the compensated integral (2.2) gives `𝔼[1_A (M_t − M_s)] = 0`.

## Main definitions

* `pathwiseCompensated` — `t ↦ ∫_{(0, t] × E} ψ dN − ∫_0^t ∫_E ψ ν(de) ds`.

## Main statements

* `aestronglyMeasurable_pathwiseCompensated` — `M_t` is `ℱ_t`-measurable up to a null set.
* `integrable_pathwiseCompensated` — `M_t` is integrable.
* `condExp_pathwiseCompensated` — `𝔼[M_t | ℱ_s] = M_s` almost surely.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

namespace MVFBSDEJ.WellPosedness.BrownianPoisson

open LevyStochCalc

universe u' v' w'

variable {Ω : Type u'} [MeasurableSpace Ω] {E : Type v'} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {N : Poisson.PoissonRandomMeasure.{u', v', w'} P ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

/-- The pathwise compensated integral `∫_{(0, t] × E} ψ dN − ∫_0^t ∫_E ψ ν(de) ds`. -/
noncomputable def pathwiseCompensated (N : Poisson.PoissonRandomMeasure.{u', v', w'} P ν)
    (ψ : Ω × ℝ × E → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  (∫ p in Set.Ioc (0 : ℝ) t ×ˢ Set.univ, ψ (ω, p) ∂(N.N ω))
    - ∫ s in Set.Ioc (0 : ℝ) t, ∫ e, ψ (ω, s, e) ∂ν

/-- The compensator part `ω ↦ ∫_I ∫_E f(ω, s, e) ν(de) ds` of a jointly measurable integrand is
strongly measurable. -/
theorem stronglyMeasurable_compensatorPart {Ω' : Type*} {m : MeasurableSpace Ω'} {E' : Type*}
    [MeasurableSpace E'] {ν' : Measure E'} [SFinite ν'] {f : Ω' × ℝ × E' → ℝ} (hf : Measurable f)
    (I : Set ℝ) : StronglyMeasurable fun ω => ∫ s in I, ∫ e, f (ω, s, e) ∂ν' :=
  LevyStochCalc.Poisson.stronglyMeasurable_compensatorPart hf I

/-! ### Measurability at time `t` -/

omit [SigmaFinite ν] in
/-- **A marked predictable function cut to the times up to `t` is measurable for
`ℱ_t ⊗ 𝓑 ⊗ 𝓔`.** -/
theorem measurable_cut_of_markedPredictable {ψ : Ω × ℝ × E → ℝ}
    (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ) (t : ℝ) :
    Measurable[@Prod.instMeasurableSpace Ω (ℝ × E) (ℱ t) inferInstance]
      fun p : Ω × ℝ × E => if p.2.1 ≤ t then ψ p else 0 :=
  LevyStochCalc.Poisson.measurable_cut_of_markedPredictable hψ t

/-- **The lower integral against the random measure on `(0, t] × E` is `ℱ_t`-measurable off a
null set**, for an integrand measurable for `ℱ_t ⊗ 𝓑 ⊗ 𝓔`. -/
theorem exists_measurable_ae_eq_lintegral_N (hℱN : Poisson.IsPoissonFiltration N ℱ) {t : ℝ}
    {G : Ω × ℝ × E → ℝ≥0∞}
    (hG : Measurable[@Prod.instMeasurableSpace Ω (ℝ × E) (ℱ t) inferInstance] G) :
    ∃ g : Ω → ℝ≥0∞, Measurable[ℱ t] g
      ∧ (fun ω => ∫⁻ p in Set.Ioc (0 : ℝ) t ×ˢ Set.univ, G (ω, p) ∂(N.N ω)) =ᵐ[P] g :=
  LevyStochCalc.Poisson.exists_measurable_ae_eq_lintegral_N hℱN hG

/-! ### Integrability and the martingale property -/

section Martingale

variable {ψ : Ω × ℝ × E → ℝ} {T : ℝ}

omit [SigmaFinite ν] in
/-- Every section of a marked predictable integrand is measurable. -/
theorem measurable_section_of_markedPredictable
    (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ) (ω : Ω) :
    Measurable fun p : ℝ × E => ψ (ω, p) :=
  (hψ.mono (Probability.markedPredictableSigma_le ℱ ν) le_rfl).comp measurable_prodMk_left

/-- The integral of a nonnegative integrand against the random measure is the real part of its
lower integral. -/
theorem integral_N_eq_toReal (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ)
    (hψ0 : ∀ p, 0 ≤ ψ p) (S : Set (ℝ × E)) (ω : Ω) :
    ∫ p in S, ψ (ω, p) ∂(N.N ω) = (∫⁻ p in S, ENNReal.ofReal (ψ (ω, p)) ∂(N.N ω)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => hψ0 _)
    (measurable_section_of_markedPredictable hψ ω).aestronglyMeasurable

/-- **The integral against the random measure on `(0, t] × E` has finite expectation**, equal to
that of the compensator. -/
theorem lintegral_N_eq_compensator (hℱN : Poisson.IsPoissonFiltration N ℱ)
    (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ) (t : ℝ) :
    ∫⁻ ω, ∫⁻ p in Set.Ioc (0 : ℝ) t ×ˢ Set.univ, ENNReal.ofReal (ψ (ω, p)) ∂(N.N ω) ∂P
      = ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) t, ∫⁻ e, ENNReal.ofReal (ψ (ω, s, e)) ∂ν ∂volume ∂P :=
  (aemeasurable_and_lintegral_compensation hℱN t (ψ := fun x => ENNReal.ofReal (ψ x))
    (ENNReal.measurable_ofReal.comp hψ)).2.2

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- The compensator over `(0, t]` is at most that over `(0, T]`, for `t ≤ T`. -/
theorem lintegral_compensator_mono {t : ℝ} (htT : t ≤ T) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) t, ∫⁻ e, ENNReal.ofReal (ψ (ω, s, e)) ∂ν ∂volume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ e, ENNReal.ofReal (ψ (ω, s, e)) ∂ν ∂volume ∂P :=
  lintegral_mono fun _ => lintegral_mono_set (Set.Ioc_subset_Ioc_right htT)

/-- **The pathwise compensated integral is integrable** on `[0, T]`. -/
theorem integrable_pathwiseCompensated (hℱN : Poisson.IsPoissonFiltration N ℱ)
    (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hfin : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ e, ENNReal.ofReal (ψ (ω, s, e)) ∂ν ∂volume ∂P
      < ⊤) {t : ℝ} (htT : t ≤ T) :
    Integrable (pathwiseCompensated N ψ t) P :=
  LevyStochCalc.Poisson.integrable_pathwiseCompensated hℱN hψ hψ0 hfin htT

/-- **The pathwise compensated integral at time `t` is `ℱ_t`-measurable off a null set.** -/
theorem aestronglyMeasurable_pathwiseCompensated (hℱN : Poisson.IsPoissonFiltration N ℱ)
    (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ) (hψ0 : ∀ p, 0 ≤ ψ p) (t : ℝ) :
    AEStronglyMeasurable[ℱ t] (pathwiseCompensated N ψ t) P :=
  LevyStochCalc.Poisson.aestronglyMeasurable_pathwiseCompensated hℱN hψ hψ0 t

/-- An integral over `(0, t] × E` minus that over `(0, s] × E` is the integral over `(s, t] × E`,
for `0 ≤ s ≤ t` and an integrand integrable on `(0, t] × E`. -/
theorem setIntegral_Ioc_prod_sub {μ : Measure (ℝ × E)} {f : ℝ × E → ℝ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hf : IntegrableOn f (Set.Ioc (0 : ℝ) t ×ˢ Set.univ) μ) :
    ∫ p in Set.Ioc (0 : ℝ) t ×ˢ Set.univ, f p ∂μ - ∫ p in Set.Ioc (0 : ℝ) s ×ˢ Set.univ, f p ∂μ
      = ∫ p in Set.Ioc s t ×ˢ Set.univ, f p ∂μ :=
  LevyStochCalc.Poisson.setIntegral_Ioc_prod_sub hs hst hf

/-- An integral over `(0, t]` minus that over `(0, s]` is the integral over `(s, t]`, for
`0 ≤ s ≤ t` and an integrand integrable on `(0, t]`. -/
theorem setIntegral_Ioc_sub {g : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hg : IntegrableOn g (Set.Ioc (0 : ℝ) t)) :
    (∫ r in Set.Ioc (0 : ℝ) t, g r) - ∫ r in Set.Ioc (0 : ℝ) s, g r = ∫ r in Set.Ioc s t, g r :=
  LevyStochCalc.Poisson.setIntegral_Ioc_sub hs hst hg

/-- **The increments of the pathwise compensated integral are orthogonal to the past**: for
`0 ≤ s ≤ t ≤ T` and `A ∈ ℱ_s`, `𝔼[1_A M_t] = 𝔼[1_A M_s]`. -/
theorem setIntegral_pathwiseCompensated_eq (hℱN : Poisson.IsPoissonFiltration N ℱ)
    (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hfin : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ e, ENNReal.ofReal (ψ (ω, s, e)) ∂ν ∂volume ∂P
      < ⊤) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, pathwiseCompensated N ψ t ω ∂P = ∫ ω in A, pathwiseCompensated N ψ s ω ∂P :=
  LevyStochCalc.Poisson.setIntegral_pathwiseCompensated_eq hℱN hψ hψ0 hfin hs hst htT hA

/-- **The pathwise compensated integral is a martingale** on `[0, T]`: `𝔼[M_t | ℱ_s] = M_s`
almost surely for `0 ≤ s ≤ t ≤ T`. -/
theorem condExp_pathwiseCompensated (hℱN : Poisson.IsPoissonFiltration N ℱ)
    (hψ : Measurable[Probability.markedPredictableSigma ℱ ν] ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hfin : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T, ∫⁻ e, ENNReal.ofReal (ψ (ω, s, e)) ∂ν ∂volume ∂P
      < ⊤) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
    P[pathwiseCompensated N ψ t | ℱ s] =ᵐ[P] pathwiseCompensated N ψ s :=
  LevyStochCalc.Poisson.condExp_pathwiseCompensated hℱN hψ hψ0 hfin hs hst htT

end Martingale

end MVFBSDEJ.WellPosedness.BrownianPoisson
