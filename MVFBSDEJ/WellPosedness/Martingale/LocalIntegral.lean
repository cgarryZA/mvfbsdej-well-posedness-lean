/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Martingale.BDGOne
import LevyStochCalc.Martingale.LocalIntegral

/-!
# Local stochastic integrals

An integrand `H` that is square integrable only locally — along stopping times `τ_k` increasing
to `T` whose cut-offs `H 1_{[0, τ_k]}` have finite energy — has a local stochastic integral: a
càdlàg adapted process `M` that agrees, up to each `τ_k`, with the `L²` integral of the cut-off
integrand. This is the integral of the paper's local martingales `∫ e^s ⟨δY_{s−}, δZ_s dW_s⟩`
and their analogues, whose integrands carry a factor `δY_{s−}` with no moment beyond the second.

For a local integral, the Burkholder–Davis–Gundy inequality at `p = 1` of the `L²` integrals
passes to the limit (monotone convergence), and the increments `M_T − M_t` have mean zero as soon
as `𝔼 (∫_0^T |H|²)^{1/2} < ∞`: the increments of the integrals of the cut-off integrands have mean
zero, converge almost surely to `M_T − M_t`, and form a Cauchy sequence in `L¹` by the same
inequality.

## Main definitions

* `MVFBSDEJ.WellPosedness.Martingale.IsLocalBrownianIntegral` — `M` is a local Itô integral
  of `H` against a multidimensional Brownian motion.
* `MVFBSDEJ.WellPosedness.Martingale.IsLocalCompensatedIntegral` — `M` is a local integral of
  `φ` against a compensated Poisson random measure.

## Main statements

* `exists_isLocalBrownianIntegral`, `exists_isLocalCompensatedIntegral` — existence along a
  localising sequence.
* `IsLocalBrownianIntegral.lintegral_biSup_le` — `𝔼 sup_{t ≤ T} |M_t| ≤ 9 𝔼 (∫_0^T |H|²)^{1/2}`.
* `IsLocalBrownianIntegral.integral_sub_eq_zero`,
  `IsLocalCompensatedIntegral.integral_sub_eq_zero` — `𝔼[M_T − M_t] = 0`.
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MVFBSDEJ.WellPosedness.Martingale

open LevyStochCalc LevyStochCalc.Brownian.Multidim

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The pairs `(ω, s)` with `τ(ω) < s` form a measurable set. -/
theorem measurableSet_lt_coe {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {τ : Ω → WithTop ℝ}
    (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet {p : Ω × ℝ | τ p.1 < ((p.2 : ℝ) : WithTop ℝ)} := by
  have hset : {p : Ω × ℝ | τ p.1 < ((p.2 : ℝ) : WithTop ℝ)}
      = ⋃ q : ℚ, {ω | τ ω < (((q : ℝ) : ℝ) : WithTop ℝ)} ×ˢ Ioi (q : ℝ) := by
    ext ⟨ω, s⟩
    simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_Ioi]
    constructor
    · intro h
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
      rw [← hr] at h
      obtain ⟨q, hrq, hqs⟩ := exists_rat_btwn (WithTop.coe_lt_coe.mp h)
      exact ⟨q, by rw [← hr]; exact WithTop.coe_lt_coe.mpr hrq, hqs⟩
    · rintro ⟨q, h1, h2⟩
      exact h1.trans (WithTop.coe_lt_coe.mpr h2)
  rw [hset]
  exact MeasurableSet.iUnion fun q =>
    (ℱ.le _ _ (hτ.measurableSet_lt (q : ℝ))).prod measurableSet_Ioi

section Brownian

variable (W : MultidimBrownianMotion P d) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
  (hℱ : ∀ i, Brownian.IsBrownianFiltration (W.W i) ℱ)

/-- **A local Itô integral.** `M` is a local Itô integral on `[0, T]` of the integrand
`H : ℝ → Ω → ℝ^d` against the multidimensional Brownian motion `W`: `M` is adapted on `[0, T]`
with càdlàg paths there (right-continuous on `[0, T)`, left limits on `(0, T]`), and there are
stopping times `τ_k`, nondecreasing in `k` and almost surely eventually at least `T`, such that
each cut-off integrand `H_s 1_{s ≤ τ_k}` meets the conditions of the Itô integral (jointly
measurable, progressively measurable, of finite energy on every horizon) and `M` agrees with its
integral up to `τ_k`: for every `t ∈ [0, T]`, almost surely on `{t ≤ τ_k}`,
`M_t = ∫_0^t H_s 1_{s ≤ τ_k} dW_s`. -/
def IsLocalBrownianIntegral (T : ℝ) (H : ℝ → Ω → Fin d → ℝ) (M : ℝ → Ω → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, Measurable[ℱ t] (M t))
    ∧ (∀ ω, ∀ t ∈ Ico (0 : ℝ) T, Tendsto (fun s => M s ω) (𝓝[>] t) (𝓝 (M t ω)))
    ∧ (∀ ω, ∀ t ∈ Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto (fun s => M s ω) (𝓝[<] t) (𝓝 l))
    ∧ ∃ τ : ℕ → Ω → WithTop ℝ, (∀ k, IsStoppingTime ℱ (τ k))
      ∧ (∀ ω, Monotone fun k => τ k ω)
      ∧ (∀ᵐ ω ∂P, ∃ k, ((T : ℝ) : WithTop ℝ) ≤ τ k ω)
      ∧ ∀ k, ∃ (hm : ∀ j : Fin d, Measurable (Function.uncurry fun ω s =>
            if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then H s ω j else 0))
          (hp : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s =>
            if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then H s ω j else 0)
          (hq : ∀ (j : Fin d) (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T',
            (‖if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then H s ω j else 0‖₊ : ℝ≥0∞) ^ 2
              ∂volume ∂P < ⊤),
          ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ ω ∂P, ((t : ℝ) : WithTop ℝ) ≤ τ k ω →
            M t ω = MultidimBrownianMotion.stochasticIntegral W ℱ hℱ
              (fun s ω j => if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then H s ω j else 0) hm hp hq t ω

/-- **Existence of the local Itô integral.** Along stopping times `τ_k`, nondecreasing in `k` and
almost surely eventually at least `T`, whose cut-off integrands meet the conditions of the Itô
integral, the integrand `H` has a local Itô integral on `[0, T]`. -/
theorem exists_isLocalBrownianIntegral [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {T : ℝ} (hT : 0 < T) (H : ℝ → Ω → Fin d → ℝ) (τ : ℕ → Ω → WithTop ℝ)
    (hτ : ∀ k, IsStoppingTime ℱ (τ k)) (hmono : ∀ ω, Monotone fun k => τ k ω)
    (hex : ∀ᵐ ω ∂P, ∃ k, ((T : ℝ) : WithTop ℝ) ≤ τ k ω)
    (hm : ∀ k (j : Fin d), Measurable (Function.uncurry fun ω s =>
      if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then H s ω j else 0))
    (hp : ∀ k (j : Fin d), Probability.ProgressivelyMeasurable ℱ fun ω s =>
      if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then H s ω j else 0)
    (hq : ∀ k (j : Fin d) (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T',
      (‖if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then H s ω j else 0‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) :
    ∃ M, IsLocalBrownianIntegral W ℱ hℱ T H M :=
  LevyStochCalc.Martingale.exists_isLocalBrownianIntegral W ℱ hℱ hℱ0 hnull hT H τ hτ hmono hex hm hp
    hq

/-- **Linearity of the multidimensional Itô integral** at a positive time. -/
theorem multidim_sub {Z₁ Z₂ : ℝ → Ω → Fin d → ℝ}
    (hm₁ : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => Z₁ s ω j))
    (hp₁ : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z₁ s ω j)
    (hq₁ : ∀ (j : Fin d) (T : ℝ), 0 < T →
      ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, (‖Z₁ s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hm₂ : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => Z₂ s ω j))
    (hp₂ : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z₂ s ω j)
    (hq₂ : ∀ (j : Fin d) (T : ℝ), 0 < T →
      ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, (‖Z₂ s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hmS : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => Z₁ s ω j - Z₂ s ω j))
    (hpS : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z₁ s ω j - Z₂ s ω j)
    (hqS : ∀ (j : Fin d) (T : ℝ), 0 < T →
      ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, (‖Z₁ s ω j - Z₂ s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {t : ℝ} (ht : 0 < t) :
    MultidimBrownianMotion.stochasticIntegral W ℱ hℱ (fun s ω j => Z₁ s ω j - Z₂ s ω j)
        hmS hpS hqS t
      =ᵐ[P] fun ω => MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z₁ hm₁ hp₁ hq₁ t ω
        - MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z₂ hm₂ hp₂ hq₂ t ω :=
  LevyStochCalc.Martingale.multidim_sub W ℱ hℱ hm₁ hp₁ hq₁ hm₂ hp₂ hq₂ hmS hpS hqS ht

/-- **The Burkholder–Davis–Gundy inequality at `p = 1` for a local Itô integral.** Over a
right-continuous filtration whose null sets lie in its time-`0` field,
`𝔼 sup_{t ≤ T} |M_t| ≤ 9 𝔼 (∑_j ∫_0^T H_j(s)² ds)^{1/2}`. -/
theorem IsLocalBrownianIntegral.lintegral_biSup_le [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {T : ℝ} (hT : 0 < T) {H : ℝ → Ω → Fin d → ℝ} {M : ℝ → Ω → ℝ}
    (hM : IsLocalBrownianIntegral W ℱ hℱ T H M) :
    ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T, (‖M t ω‖₊ : ℝ≥0∞) ∂P
      ≤ 9 * ∫⁻ ω, (∑ j, ∫⁻ s in Icc (0 : ℝ) T, (‖H s ω j‖₊ : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) ∂P :=
  LevyStochCalc.Martingale.IsLocalBrownianIntegral.lintegral_biSup_le W ℱ hℱ hℱ0 hnull hT hM

/-- **The increments of a local Itô integral have mean zero** when
`𝔼 (∑_j ∫_0^T H_j(s)² ds)^{1/2} < ∞`: for `t ∈ [0, T]`, `M_T − M_t` is integrable with mean
zero. -/
theorem IsLocalBrownianIntegral.integral_sub_eq_zero [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {T : ℝ} (hT : 0 < T) {H : ℝ → Ω → Fin d → ℝ} {M : ℝ → Ω → ℝ}
    (hM : IsLocalBrownianIntegral W ℱ hℱ T H M)
    (hHm : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => H s ω j))
    (hfin : ∫⁻ ω, (∑ j, ∫⁻ s in Icc (0 : ℝ) T, (‖H s ω j‖₊ : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) ∂P < ⊤)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Integrable (fun ω => M T ω - M t ω) P ∧ ∫ ω, (M T ω - M t ω) ∂P = 0 :=
  LevyStochCalc.Martingale.IsLocalBrownianIntegral.integral_sub_eq_zero W ℱ hℱ hℱ0 hnull hT hM hHm
    hfin ht

end Brownian

section Compensated

variable {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  (N : Poisson.PoissonRandomMeasure P ν) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
  (hℱ : Poisson.IsPoissonFiltration N ℱ)

/-- **A local compensated Poisson integral.** `M` is a local integral on `[0, T]` of the marked
integrand `φ : Ω → ℝ → E → ℝ` against the compensated Poisson random measure `Ñ` of `N`: `M` is
adapted on `[0, T]` with càdlàg paths there (right-continuous on `[0, T)`, left limits on
`(0, T]`), and there are stopping times `τ_k`, nondecreasing in `k` and almost surely eventually
at least `T`, such that each cut-off integrand `φ_s(e) 1_{s ≤ τ_k}` meets the conditions of the
compensated integral (jointly measurable, marked progressively measurable, of finite energy on
every horizon) and `M` agrees with its integral up to `τ_k`: for every `t ∈ [0, T]`, almost surely
on `{t ≤ τ_k}`, `M_t = ∫_0^t ∫_E φ_s(e) 1_{s ≤ τ_k} Ñ(ds, de)`. -/
def IsLocalCompensatedIntegral (T : ℝ) (φ : Ω → ℝ → E → ℝ) (M : ℝ → Ω → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) T, Measurable[ℱ t] (M t))
    ∧ (∀ ω, ∀ t ∈ Ico (0 : ℝ) T, Tendsto (fun s => M s ω) (𝓝[>] t) (𝓝 (M t ω)))
    ∧ (∀ ω, ∀ t ∈ Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto (fun s => M s ω) (𝓝[<] t) (𝓝 l))
    ∧ ∃ τ : ℕ → Ω → WithTop ℝ, (∀ k, IsStoppingTime ℱ (τ k))
      ∧ (∀ ω, Monotone fun k => τ k ω)
      ∧ (∀ᵐ ω ∂P, ∃ k, ((T : ℝ) : WithTop ℝ) ≤ τ k ω)
      ∧ ∀ k, ∃ (hm : Measurable fun p : Ω × ℝ × E =>
            if ((p.2.1 : ℝ) : WithTop ℝ) ≤ τ k p.1 then φ p.1 p.2.1 p.2.2 else 0)
          (hp : Probability.MarkedProgressivelyMeasurable ℱ fun ω s e =>
            if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then φ ω s e else 0)
          (hq : ∀ T' : ℝ, 0 < T' → ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T', ∫⁻ e,
            (‖if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then φ ω s e else 0‖₊ : ℝ≥0∞) ^ 2
              ∂ν ∂volume ∂P < ⊤),
          ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ ω ∂P, ((t : ℝ) : WithTop ℝ) ≤ τ k ω →
            M t ω = Poisson.Compensated.stochasticIntegral N ℱ hℱ
              (fun ω s e => if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then φ ω s e else 0) hm hp hq t ω

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
/-- Finite energy passes to a pointwise smaller marked integrand. -/
theorem markedEnergy_lt_top_of_abs_le {ψ φ : Ω → ℝ → E → ℝ}
    (h : ∀ ω s e, |ψ ω s e| ≤ |φ ω s e|)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) :
    ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, ∫⁻ e,
      (‖ψ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤ := by
  intro T hT
  refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun s =>
    lintegral_mono fun e => ?_) (hq T hT)
  gcongr
  have := h ω s e
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs] at this
  exact_mod_cast this

/-- **Existence of the local compensated integral.** Along stopping times `τ_k`, nondecreasing in
`k` and almost surely eventually at least `T`, whose cut-off integrands meet the conditions of the
compensated integral, the marked integrand `φ` has a local compensated integral on `[0, T]`. -/
theorem exists_isLocalCompensatedIntegral [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {T : ℝ} (hT : 0 < T) (φ : Ω → ℝ → E → ℝ) (τ : ℕ → Ω → WithTop ℝ)
    (hτ : ∀ k, IsStoppingTime ℱ (τ k)) (hmono : ∀ ω, Monotone fun k => τ k ω)
    (hex : ∀ᵐ ω ∂P, ∃ k, ((T : ℝ) : WithTop ℝ) ≤ τ k ω)
    (hm : ∀ k, Measurable fun p : Ω × ℝ × E =>
      if ((p.2.1 : ℝ) : WithTop ℝ) ≤ τ k p.1 then φ p.1 p.2.1 p.2.2 else 0)
    (hp : ∀ k, Probability.MarkedProgressivelyMeasurable ℱ fun ω s e =>
      if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then φ ω s e else 0)
    (hq : ∀ k (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T', ∫⁻ e,
      (‖if ((s : ℝ) : WithTop ℝ) ≤ τ k ω then φ ω s e else 0‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) :
    ∃ M, IsLocalCompensatedIntegral N ℱ hℱ T φ M :=
  LevyStochCalc.Martingale.exists_isLocalCompensatedIntegral N ℱ hℱ hℱ0 hnull hT φ τ hτ hmono hex hm
    hp hq

/-- **The increments of a local compensated integral have mean zero** when
`𝔼 (∫_0^T ∫_E φ_s(e)² ν(de) ds)^{1/2} < ∞`: for `t ∈ [0, T]`, `M_T − M_t` is integrable with mean
zero. -/
theorem IsLocalCompensatedIntegral.integral_sub_eq_zero [ℱ.IsRightContinuous]
    {T : ℝ} (hT : 0 < T) {φ : Ω → ℝ → E → ℝ} {M : ℝ → Ω → ℝ}
    (hM : IsLocalCompensatedIntegral N ℱ hℱ T φ M)
    (hφm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hfin : ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) T, ∫⁻ e, (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν) ^ (1 / 2 : ℝ)
      ∂P < ⊤)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Integrable (fun ω => M T ω - M t ω) P ∧ ∫ ω, (M T ω - M t ω) ∂P = 0 :=
  LevyStochCalc.Martingale.IsLocalCompensatedIntegral.integral_sub_eq_zero N ℱ hℱ hT hM hφm hfin ht

end Compensated

end MVFBSDEJ.WellPosedness.Martingale
