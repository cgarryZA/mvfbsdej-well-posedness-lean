/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.Probability.Process.Stopping
import LevyStochCalc.Probability.Progressive
import LevyStochCalc.Probability.EnergyHitting

/-!
# The time at which an accumulated energy reaches a level

For a density `a(ω, s) ≥ 0`, the energy `A_t(ω) = ∫_0^t a(ω, s) ds` is nondecreasing and left
continuous in `t`. Its first passage time `σ_δ = inf {t ≥ 0 : A_t ≥ δ}` (`⊤` if there is none) is
a stopping time of a right-continuous filtration for which each `A_t` is `ℱ_t`-measurable, the
energy accumulated up to `σ_δ` is at most `δ`, and `σ_δ ≥ T` whenever `A_T < δ`. For the
quadratic variation of a stochastic integral these are the stopping times of Lenglart's
argument.

## Main definitions

* `MVFBSDEJ.WellPosedness.Martingale.energyHit` — the first passage time `σ_δ`.

## Main statements

* `MVFBSDEJ.WellPosedness.Martingale.isStoppingTime_energyHit` — `σ_δ` is a stopping time.
* `MVFBSDEJ.WellPosedness.Martingale.le_energyHit_of_lt` — `A_T < δ` gives `T ≤ σ_δ`.
* `MVFBSDEJ.WellPosedness.Martingale.setLIntegral_ite_energyHit_le` — the energy up to
  `σ_δ ∧ T` is at most `A_T ∧ δ`.
* `MVFBSDEJ.WellPosedness.Martingale.measurable_energy_of_progressive`,
  `MVFBSDEJ.WellPosedness.Martingale.measurable_markedEnergy_of_progressive` — the energy of
  a (marked) progressively measurable integrand up to `t` is `ℱ_t`-measurable.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MVFBSDEJ.WellPosedness.Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The nonnegative times by which the energy `∫_0^t a(ω, s) ds` has reached `δ`. -/
def energyHitSet (a : Ω → ℝ → ℝ≥0∞) (δ : ℝ≥0∞) (ω : Ω) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ δ ≤ ∫⁻ s in Icc 0 t, a ω s}

open scoped Classical in
/-- The first time at which the energy `∫_0^t a(ω, s) ds` reaches `δ`, and `⊤` if it never
does. -/
noncomputable def energyHit (a : Ω → ℝ → ℝ≥0∞) (δ : ℝ≥0∞) (ω : Ω) : WithTop ℝ :=
  if (energyHitSet a δ ω).Nonempty then ((sInf (energyHitSet a δ ω) : ℝ) : WithTop ℝ) else ⊤

variable {a : Ω → ℝ → ℝ≥0∞} {δ : ℝ≥0∞}

theorem bddBelow_energyHitSet (a : Ω → ℝ → ℝ≥0∞) (δ : ℝ≥0∞) (ω : Ω) :
    BddBelow (energyHitSet a δ ω) := ⟨0, fun _ ht => ht.1⟩

/-- The energy is nondecreasing in the horizon. -/
theorem energy_mono (a : Ω → ℝ → ℝ≥0∞) (ω : Ω) {t t' : ℝ} (h : t ≤ t') :
    ∫⁻ s in Icc 0 t, a ω s ≤ ∫⁻ s in Icc 0 t', a ω s :=
  lintegral_mono_set (Icc_subset_Icc_right h)

/-- Strictly before the passage time the energy is below the level. -/
theorem energy_lt_of_lt_energyHit {ω : Ω} {s : ℝ} (hs : 0 ≤ s)
    (h : ((s : ℝ) : WithTop ℝ) < energyHit a δ ω) : ∫⁻ r in Icc 0 s, a ω r < δ :=
  LevyStochCalc.Probability.energy_lt_of_lt_energyHit hs h

/-- **A horizon whose energy is below the level comes no later than the passage time.** -/
theorem le_energyHit_of_lt {ω : Ω} {T : ℝ} (h : ∫⁻ s in Icc 0 T, a ω s < δ) :
    ((T : ℝ) : WithTop ℝ) ≤ energyHit a δ ω :=
  LevyStochCalc.Probability.le_energyHit_of_lt h

/-- The energy accumulated up to a finite passage time is at most the level. -/
theorem setLIntegral_Icc_energyHit_le {ω : Ω} {σ : ℝ}
    (hσ : energyHit a δ ω = ((σ : ℝ) : WithTop ℝ)) : ∫⁻ s in Icc 0 σ, a ω s ≤ δ :=
  LevyStochCalc.Probability.setLIntegral_Icc_energyHit_le hσ

/-- **The energy up to the passage time.** On `[0, T]`, the density cut off after `σ_δ` has
energy at most `A_T ∧ δ`. -/
theorem setLIntegral_ite_energyHit_le (ω : Ω) (T : ℝ) :
    ∫⁻ s in Icc 0 T, (if ((s : ℝ) : WithTop ℝ) ≤ energyHit a δ ω then a ω s else 0)
      ≤ min (∫⁻ s in Icc 0 T, a ω s) δ :=
  LevyStochCalc.Probability.setLIntegral_ite_energyHit_le ω T

/-- **The passage time is a stopping time** of a right-continuous filtration for which the
energy up to each time `t` is `ℱ_t`-measurable. -/
theorem isStoppingTime_energyHit {ℱ : Filtration ℝ mΩ} [ℱ.IsRightContinuous]
    (ha : ∀ t : ℝ, Measurable[ℱ t] fun ω => ∫⁻ s in Icc 0 t, a ω s) (δ : ℝ≥0∞) :
    IsStoppingTime ℱ (energyHit a δ) :=
  LevyStochCalc.Probability.isStoppingTime_energyHit ha δ

/-- **The energy of a progressively measurable integrand up to `t` is `ℱ_t`-measurable.** -/
theorem measurable_energy_of_progressive {ℱ : Filtration ℝ mΩ} {H : Ω → ℝ → ℝ}
    (hp : LevyStochCalc.Probability.ProgressivelyMeasurable ℱ H) (t : ℝ) :
    Measurable[ℱ t] fun ω => ∫⁻ s in Icc 0 t, (‖H ω s‖₊ : ℝ≥0∞) ^ 2 :=
  LevyStochCalc.Probability.measurable_energy_of_progressive hp t

/-- **The energy of a marked progressively measurable integrand up to `t` is
`ℱ_t`-measurable.** -/
theorem measurable_markedEnergy_of_progressive {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [SFinite ν] {ℱ : Filtration ℝ mΩ} {φ : Ω → ℝ → E → ℝ}
    (hp : LevyStochCalc.Probability.MarkedProgressivelyMeasurable ℱ φ) (t : ℝ) :
    Measurable[ℱ t] fun ω => ∫⁻ s in Icc 0 t, ∫⁻ e, (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν :=
  LevyStochCalc.Probability.measurable_markedEnergy_of_progressive hp t

end MVFBSDEJ.WellPosedness.Martingale
