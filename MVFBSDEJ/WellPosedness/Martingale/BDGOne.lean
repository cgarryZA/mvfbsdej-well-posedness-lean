/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.BSDEJ.CadlagLegs
import LevyStochCalc.Ito.CompensatedLocalityStopping
import LevyStochCalc.Martingale.BDGTwo
import MVFBSDEJ.WellPosedness.Martingale.Lenglart
import MVFBSDEJ.WellPosedness.Martingale.EnergyHitting
import MVFBSDEJ.WellPosedness.Martingale.PathSup
import LevyStochCalc.Martingale.BDGOne

/-!
# The Burkholder–Davis–Gundy inequality at `p = 1` for the stochastic integrals

For the multidimensional Brownian integral `M = ∫ Z dW` and the compensated Poisson integral
`M = ∫∫ φ dÑ` of integrands of finite energy, and any version of `M` with paths
right-continuous on `[0, T)`,

`𝔼 sup_{t ≤ T} |M_t| ≤ 9 𝔼 (∫_0^T |Z_s|² ds)^{1/2}`, resp.
`𝔼 sup_{t ≤ T} |M_t| ≤ 9 𝔼 (∫_0^T ∫_E φ_s(e)² ν(de) ds)^{1/2}`.

The integral of the integrand stopped when its energy reaches `δ` agrees with `M` up to that
time, and Doob's `L²` inequality bounds its squared supremum by `4 𝔼 (A_T ∧ δ)`, `A` the energy;
Lenglart's argument (`lintegral_le_of_good_lambda`) integrates these bounds over `δ`.

## Main statements

* `MVFBSDEJ.WellPosedness.Martingale.multidim_congr_of_le` — integrands agreeing up to a
  stopping time have the same multidimensional integral where it has not been reached.
* `MVFBSDEJ.WellPosedness.Martingale.lintegral_sq_multidim` — the isometry of the
  multidimensional integral.
* `MVFBSDEJ.WellPosedness.Martingale.lintegral_biSup_le_brownian` — BDG at `p = 1` for the
  Brownian integral.
* `MVFBSDEJ.WellPosedness.Martingale.lintegral_biSup_le_compensated` — BDG at `p = 1` for the
  compensated Poisson integral.
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MVFBSDEJ.WellPosedness.Martingale

open LevyStochCalc LevyStochCalc.Brownian.Multidim

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- `(‖x‖₊)² = (x²)⁺` in `[0, ∞]`. -/
theorem nnnorm_sq_eq_ofReal (x : ℝ) : ((‖x‖₊ : ℝ≥0∞)) ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [← enorm_eq_nnnorm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
    sq_abs]

section Brownian

variable (W : MultidimBrownianMotion P d) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
  (hℱ : ∀ i, Brownian.IsBrownianFiltration (W.W i) ℱ)

/-- **Locality of the multidimensional Itô integral.** Integrands agreeing at the positive times
up to a stopping time have almost surely the same integral at a time it has not reached. -/
theorem multidim_congr_of_le {τ : Ω → WithTop ℝ} (hτ : IsStoppingTime ℱ τ)
    {Z₁ Z₂ : ℝ → Ω → Fin d → ℝ}
    (hm₁ : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => Z₁ s ω j))
    (hp₁ : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z₁ s ω j)
    (hq₁ : ∀ (j : Fin d) (T : ℝ), 0 < T →
      ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, (‖Z₁ s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hm₂ : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => Z₂ s ω j))
    (hp₂ : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z₂ s ω j)
    (hq₂ : ∀ (j : Fin d) (T : ℝ), 0 < T →
      ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, (‖Z₂ s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hagree : ∀ ω s, 0 < s → ((s : ℝ) : WithTop ℝ) ≤ τ ω → Z₁ s ω = Z₂ s ω) {t : ℝ}
    (ht : 0 < t) :
    ∀ᵐ ω ∂P, ((t : ℝ) : WithTop ℝ) ≤ τ ω →
      MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z₁ hm₁ hp₁ hq₁ t ω
        = MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z₂ hm₂ hp₂ hq₂ t ω :=
  LevyStochCalc.Martingale.multidim_congr_of_le W ℱ hℱ hτ hm₁ hp₁ hq₁ hm₂ hp₂ hq₂ hagree ht

/-- **The isometry of the multidimensional Itô integral.**
`𝔼 |∫_0^T Z dW|² = ∑_j 𝔼 ∫_0^T Z_j(s)² ds`. -/
theorem lintegral_sq_multidim {Z : ℝ → Ω → Fin d → ℝ}
    (hm : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => Z s ω j))
    (hp : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z s ω j)
    (hq : ∀ (j : Fin d) (T : ℝ), 0 < T →
      ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, (‖Z s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) {T : ℝ}
    (hT : 0 < T) :
    ∫⁻ ω, (‖MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z hm hp hq T ω‖₊ : ℝ≥0∞) ^ 2 ∂P
      = ∑ j, ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, (‖Z s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P :=
  LevyStochCalc.Martingale.lintegral_sq_multidim W ℱ hℱ hm hp hq hT

/-- **The Burkholder–Davis–Gundy inequality at `p = 1` for the multidimensional Itô integral.**
Over a right-continuous filtration whose null sets lie in its time-`0` field, every version `M`
of `∫ Z dW` with paths right-continuous on `[0, T)` almost surely satisfies
`𝔼 sup_{t ≤ T} |M_t| ≤ 9 𝔼 (∑_j ∫_0^T Z_j(s)² ds)^{1/2}`. -/
theorem lintegral_biSup_le_brownian [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {Z : ℝ → Ω → Fin d → ℝ}
    (hm : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => Z s ω j))
    (hp : ∀ j : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z s ω j)
    (hq : ∀ (j : Fin d) (T : ℝ), 0 < T →
      ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, (‖Z s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) {T : ℝ}
    (hT : 0 < T) {M : ℝ → Ω → ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) T,
      M t =ᵐ[P] MultidimBrownianMotion.stochasticIntegral W ℱ hℱ Z hm hp hq t)
    (hMr : ∀ᵐ ω ∂P, ∀ t ∈ Ico (0 : ℝ) T, Tendsto (fun s => M s ω) (𝓝[>] t) (𝓝 (M t ω))) :
    ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T, (‖M t ω‖₊ : ℝ≥0∞) ∂P
      ≤ 9 * ∫⁻ ω, (∑ j, ∫⁻ s in Icc (0 : ℝ) T, (‖Z s ω j‖₊ : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) ∂P :=
  LevyStochCalc.Martingale.lintegral_biSup_le_brownian W ℱ hℱ hℱ0 hnull hm hp hq hT hM hMr

end Brownian

section Compensated

variable {E : Type v} [MeasurableSpace E] {ν : Measure E} [SigmaFinite ν]
  (N : Poisson.PoissonRandomMeasure P ν) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
  (hℱ : Poisson.IsPoissonFiltration N ℱ)

/-- **The Burkholder–Davis–Gundy inequality at `p = 1` for the compensated Poisson integral.**
Over a right-continuous filtration, every version `M` of `∫∫ φ dÑ` with paths right-continuous on
`[0, T)` almost surely satisfies
`𝔼 sup_{t ≤ T} |M_t| ≤ 9 𝔼 (∫_0^T ∫_E φ_s(e)² ν(de) ds)^{1/2}`. -/
theorem lintegral_biSup_le_compensated [ℱ.IsRightContinuous] {φ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hq : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤) {T : ℝ} (hT : 0 < T) {M : ℝ → Ω → ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) T,
      M t =ᵐ[P] Poisson.Compensated.stochasticIntegral N ℱ hℱ φ hm hp hq t)
    (hMr : ∀ᵐ ω ∂P, ∀ t ∈ Ico (0 : ℝ) T, Tendsto (fun s => M s ω) (𝓝[>] t) (𝓝 (M t ω))) :
    ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T, (‖M t ω‖₊ : ℝ≥0∞) ∂P
      ≤ 9 * ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) T, ∫⁻ e, (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν) ^ (1 / 2 : ℝ)
        ∂P :=
  LevyStochCalc.Martingale.lintegral_biSup_le_compensated N ℱ hℱ hm hp hq hT hM hMr

end Compensated

end MVFBSDEJ.WellPosedness.Martingale
