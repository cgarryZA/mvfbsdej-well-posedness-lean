/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import LevyStochCalc.Probability.PathSup

/-!
# Suprema of right-continuous paths over a horizon

A path that is right-continuous on `[0, T)` is determined on `[0, T]` by its values at the
rational times of `[0, T)` and at `T`. Two such paths that agree there agree on `[0, T]`, and the
supremum of the norm over `[0, T]` is the supremum over those countably many times, so it is
measurable for a process whose values are measurable.

## Main statements

* `MVFBSDEJ.WellPosedness.Martingale.eq_of_rightCont_of_eq_rat` — agreement on the rationals
  to the right of `t` gives agreement at `t`.
* `MVFBSDEJ.WellPosedness.Martingale.biSup_Icc_eq_of_rightCont` — the supremum over `[0, T]`
  as a countable supremum.
* `MVFBSDEJ.WellPosedness.Martingale.aemeasurable_biSup_Icc` — its measurability.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace MVFBSDEJ.WellPosedness.Martingale

/-- Rational times decreasing to `t` from inside `(t, T)`. -/
theorem exists_seq_rat_tendsto_nhdsGT {t T : ℝ} (htT : t < T) :
    ∃ q : ℕ → ℚ, (∀ n, t < q n ∧ (q n : ℝ) < T)
      ∧ Tendsto (fun n => (q n : ℝ)) atTop (𝓝[>] t) :=
  LevyStochCalc.Probability.exists_seq_rat_tendsto_nhdsGT htT

/-- **Two paths right-continuous at `t` that agree at the rationals of `(t, T)` agree at `t`.** -/
theorem eq_of_rightCont_of_eq_rat {f g : ℝ → ℝ} {t T : ℝ} (htT : t < T)
    (hf : Tendsto f (𝓝[>] t) (𝓝 (f t))) (hg : Tendsto g (𝓝[>] t) (𝓝 (g t)))
    (h : ∀ q : ℚ, t < q → (q : ℝ) < T → f q = g q) : f t = g t :=
  LevyStochCalc.Probability.eq_of_rightCont_of_eq_rat htT hf hg h

/-- **The supremum over `[0, T]` of a path right-continuous on `[0, T)`** is the supremum over the
rational times of `[0, T)` and the time `T`. -/
theorem biSup_Icc_eq_of_rightCont {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Ico 0 T, Tendsto f (𝓝[>] t) (𝓝 (f t))) :
    ⨆ t ∈ Icc 0 T, (‖f t‖₊ : ℝ≥0∞)
      = (⨆ (q : ℚ) (_ : (q : ℝ) ∈ Ico 0 T), (‖f q‖₊ : ℝ≥0∞)) ⊔ (‖f T‖₊ : ℝ≥0∞) :=
  LevyStochCalc.Probability.biSup_Icc_eq_of_rightCont hT hf

/-- **The supremum over `[0, T]` of a process almost surely right-continuous on `[0, T)`, whose
values are almost everywhere measurable, is almost everywhere measurable.** -/
theorem aemeasurable_biSup_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℝ → Ω → ℝ} {T : ℝ} (hT : 0 ≤ T) (hM : ∀ t ∈ Icc 0 T, AEMeasurable (M t) P)
    (hr : ∀ᵐ ω ∂P, ∀ t ∈ Ico 0 T, Tendsto (fun s => M s ω) (𝓝[>] t) (𝓝 (M t ω))) :
    AEMeasurable (fun ω => ⨆ t ∈ Icc 0 T, (‖M t ω‖₊ : ℝ≥0∞)) P :=
  LevyStochCalc.Probability.aemeasurable_biSup_Icc hT hM hr

/-- **The supremum over `[0, T]` of an extended-real path right-continuous on `[0, T)`** is the
supremum over the rational times of `[0, T)` and the time `T`. -/
theorem biSup_Icc_eq_of_rightCont_ennreal {F : ℝ → ℝ≥0∞} {T : ℝ} (hT : 0 ≤ T)
    (hF : ∀ t ∈ Ico 0 T, Tendsto F (𝓝[>] t) (𝓝 (F t))) :
    ⨆ t ∈ Icc 0 T, F t = (⨆ (q : ℚ) (_ : (q : ℝ) ∈ Ico 0 T), F q) ⊔ F T :=
  LevyStochCalc.Probability.biSup_Icc_eq_of_rightCont_ennreal hT hF

/-- **The supremum over `[0, T]` of an extended-real process right-continuous on `[0, T)`, whose
values are measurable, is measurable.** -/
theorem measurable_biSup_Icc_ennreal {Ω : Type*} [MeasurableSpace Ω] {F : ℝ → Ω → ℝ≥0∞}
    {T : ℝ} (hT : 0 ≤ T) (hF : ∀ t ∈ Icc 0 T, Measurable (F t))
    (hr : ∀ ω, ∀ t ∈ Ico 0 T, Tendsto (fun s => F s ω) (𝓝[>] t) (𝓝 (F t ω))) :
    Measurable fun ω => ⨆ t ∈ Icc 0 T, F t ω :=
  LevyStochCalc.Probability.measurable_biSup_Icc_ennreal hT hF hr

end MVFBSDEJ.WellPosedness.Martingale
