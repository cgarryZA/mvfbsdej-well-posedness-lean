/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Martingale.LocalIntegral
import LevyStochCalc.Probability.OpenExitTime
import LevyStochCalc.Ito.JumpCoefficientPredictableCriteria
import LevyStochCalc.Martingale.LocalWeight

/-!
# Local integrals of integrands weighted by left limits

Let `Y` be an `ℝᵐ`-valued process, adapted on `[0, T]` with càdlàg paths there and
`𝔼 sup_{t ≤ T} |Y_t|² < ∞`, and let `w_s` be a progressively measurable weight controlled by the
left limits of `Y` (as `e^s Y_{s−}` or `G Y_{s−}` are). For an integrand `Z` of finite energy the
product `∑_k w_k Z_k` need not have finite energy, but it does up to the exit times of `Y` from
balls, which localise it: it has a local stochastic integral `M`, and the increments of `M` have
mean zero. For the Itô integral, when `|w_s|² ≤ C² sup_{t ≤ T} |Y_t|²` and the
Burkholder–Davis–Gundy inequality at `p = 1` holds for `M` with a constant `c`,

`𝔼 sup_{t ≤ T} |M_t| ≤ c C (𝔼 sup_{t ≤ T} |Y_t|²)^{1/2} (𝔼 ∫_0^T |Z_s|² ds)^{1/2}`

by the Cauchy–Schwarz inequality.

## Main statements

* `MVFBSDEJ.WellPosedness.Martingale.predictable_leftLim_Ioc` — the left limits of an adapted
  path on `(0, T]` are predictable.
* `MVFBSDEJ.WellPosedness.Martingale.localBrownian_weight` — the Brownian case.
* `MVFBSDEJ.WellPosedness.Martingale.localCompensated_weight` — the compensated Poisson case.
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MVFBSDEJ.WellPosedness.Martingale

open LevyStochCalc LevyStochCalc.Brownian.Multidim LevyStochCalc.Probability

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

section LeftLimit

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}

/-- **The left limits of an adapted path on `(0, T]` are predictable.** For `Y` adapted on
`[0, T]` with left limits on `(0, T]`, the process equal to `Y_{s−}` for `s ∈ (0, T]` and to `0`
elsewhere is predictable. -/
theorem predictable_leftLim_Ioc {Y : ℝ → Ω → ℝ}
    (hYad : ∀ t ∈ Icc (0 : ℝ) T, Measurable[ℱ t] (Y t))
    (hYl : ∀ ω, ∀ t ∈ Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto (fun s => Y s ω) (𝓝[<] t) (𝓝 l)) :
    Predictable ℱ fun ω s =>
      if s ∈ Ioc (0 : ℝ) T then Function.leftLim (fun r => Y r ω) s else 0 :=
  LevyStochCalc.Martingale.predictable_leftLim_Ioc hYad hYl

end LeftLimit

section LeftLimitBounds

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} {m : ℕ}

/-- **The left limits on `(0, T]` of an adapted process with left limits there** are jointly and
progressively measurable. -/
theorem progressive_leftLim_Ioc (hℱneg : ∀ r : ℝ, r ≤ 0 → ℱ 0 ≤ ℱ r) {Y : ℝ → Ω → ℝ}
    (hYad : ∀ t ∈ Icc (0 : ℝ) T, Measurable[ℱ t] (Y t))
    (hYl : ∀ ω, ∀ t ∈ Ioc (0 : ℝ) T, ∃ l : ℝ, Tendsto (fun s => Y s ω) (𝓝[<] t) (𝓝 l)) :
    Measurable (Function.uncurry fun ω s =>
        if s ∈ Ioc (0 : ℝ) T then Function.leftLim (fun r => Y r ω) s else 0)
      ∧ ProgressivelyMeasurable ℱ fun ω s =>
        if s ∈ Ioc (0 : ℝ) T then Function.leftLim (fun r => Y r ω) s else 0 :=
  LevyStochCalc.Martingale.progressive_leftLim_Ioc hℱneg hYad hYl

/-- A left limit at `s > 0` of a path bounded by `R` on `[0, s)` is bounded by `R`. -/
theorem abs_leftLim_le {f : ℝ → ℝ} {s R : ℝ} (hs : 0 < s) {l : ℝ}
    (hl : Tendsto f (𝓝[<] s) (𝓝 l)) (hb : ∀ u, 0 ≤ u → u < s → |f u| ≤ R) :
    |Function.leftLim f s| ≤ R :=
  LevyStochCalc.Martingale.abs_leftLim_le hs hl hb

omit [MeasurableSpace Ω] in
/-- The squared length of the left limit at `s ∈ (0, T]` of a path is at most the supremum of
its squared length over `[0, T]`. -/
theorem ofReal_sum_leftLim_sq_le {Y : Fin m → ℝ → Ω → ℝ} {ω : Ω} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) T)
    (hYl : ∀ k, ∃ l : ℝ, Tendsto (fun r => Y k r ω) (𝓝[<] s) (𝓝 l)) :
    ENNReal.ofReal (∑ k, Function.leftLim (fun r => Y k r ω) s ^ 2)
      ≤ ⨆ t ∈ Icc (0 : ℝ) T, ∑ i, (‖Y i t ω‖₊ : ℝ≥0∞) ^ 2 :=
  LevyStochCalc.Martingale.ofReal_sum_leftLim_sq_le hs hYl

end LeftLimitBounds

section Exit

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ} {m : ℕ}

/-- The path of `Y`, frozen at `Y_0` before `0` and at `Y_T` after `T`. -/
noncomputable def frozenPath (Y : Fin m → ℝ → Ω → ℝ) (T : ℝ) : Ω → ℝ → (Fin m → ℝ) :=
  fun ω r i => Y i (max 0 (min r T)) ω

/-- The exit times of the frozen path from the closed balls of radius `N`. -/
noncomputable def exitSeq (Y : Fin m → ℝ → Ω → ℝ) (T : ℝ) : ℕ → Ω → WithTop ℝ :=
  fun N => openExitTime (frozenPath Y T) (N : ℝ)

omit [MeasurableSpace Ω] in
theorem frozenPath_of_mem {Y : Fin m → ℝ → Ω → ℝ} {ω : Ω} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T)
    (i : Fin m) : frozenPath Y T ω r i = Y i r ω := by
  simp only [frozenPath, min_eq_left hr.2, max_eq_right hr.1]

theorem adapted_frozenPath (hT : 0 ≤ T) (hℱneg : ∀ r : ℝ, r ≤ 0 → ℱ 0 ≤ ℱ r)
    {Y : Fin m → ℝ → Ω → ℝ} (hYad : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, Measurable[ℱ t] (Y i t)) :
    Adapted ℱ fun r ω => frozenPath Y T ω r :=
  LevyStochCalc.Martingale.adapted_frozenPath hT hℱneg hYad

omit [MeasurableSpace Ω] in
theorem rightCont_frozenPath (_hT : 0 ≤ T) {Y : Fin m → ℝ → Ω → ℝ}
    (hYr : ∀ i ω, ∀ t ∈ Ico (0 : ℝ) T, Tendsto (fun s => Y i s ω) (𝓝[>] t) (𝓝 (Y i t ω)))
    (ω : Ω) (s : ℝ) : Tendsto (frozenPath Y T ω) (𝓝[>] s) (𝓝 (frozenPath Y T ω s)) :=
  LevyStochCalc.Martingale.rightCont_frozenPath _hT hYr ω s

/-- The exit times are stopping times of a right-continuous filtration. -/
theorem isStoppingTime_exitSeq [ℱ.IsRightContinuous] (hT : 0 ≤ T)
    (hℱneg : ∀ r : ℝ, r ≤ 0 → ℱ 0 ≤ ℱ r) {Y : Fin m → ℝ → Ω → ℝ}
    (hYad : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, Measurable[ℱ t] (Y i t))
    (hYr : ∀ i ω, ∀ t ∈ Ico (0 : ℝ) T, Tendsto (fun s => Y i s ω) (𝓝[>] t) (𝓝 (Y i t ω)))
    (N : ℕ) : IsStoppingTime ℱ (exitSeq Y T N) :=
  LevyStochCalc.Martingale.isStoppingTime_exitSeq hT hℱneg hYad hYr N

omit [MeasurableSpace Ω] in
theorem monotone_exitSeq (Y : Fin m → ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    Monotone fun N => exitSeq Y T N ω := fun _ _ h =>
  openExitTime_mono _ ω (by exact_mod_cast h)

omit [MeasurableSpace Ω] in
/-- Strictly before a time `s ≤ T` that the exit time has not passed, the path stays in the
ball. -/
theorem abs_le_of_le_exitSeq {Y : Fin m → ℝ → Ω → ℝ} {N : ℕ} {ω : Ω} {s u : ℝ} (hsT : s ≤ T)
    (hu : 0 ≤ u) (hus : u < s) (hs : ((s : ℝ) : WithTop ℝ) ≤ exitSeq Y T N ω) (i : Fin m) :
    |Y i u ω| ≤ N :=
  LevyStochCalc.Martingale.abs_le_of_le_exitSeq hsT hu hus hs i

omit [MeasurableSpace Ω] in
/-- A path with finite supremum of `|Y_t|²` on `[0, T]` has not exited a large ball by `T`. -/
theorem exists_le_exitSeq {Y : Fin m → ℝ → Ω → ℝ} {ω : Ω}
    (h : ⨆ t ∈ Icc (0 : ℝ) T, ∑ i, (‖Y i t ω‖₊ : ℝ≥0∞) ^ 2 < ⊤) :
    ∃ N : ℕ, ((T : ℝ) : WithTop ℝ) ≤ exitSeq Y T N ω :=
  LevyStochCalc.Martingale.exists_le_exitSeq h

end Exit

section Helpers

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

/-- A finite sum of progressively measurable processes is progressively measurable. -/
theorem progressivelyMeasurable_finset_sum {ι : Type*} (s : Finset ι) {A : ι → Ω → ℝ → ℝ}
    (h : ∀ i ∈ s, ProgressivelyMeasurable ℱ (A i)) :
    ProgressivelyMeasurable ℱ fun ω t => ∑ i ∈ s, A i ω t := by
  intro t
  have key : (fun p : Ω × ℝ => (Iic t).indicator (fun r => ∑ i ∈ s, A i p.1 r) p.2)
      = ∑ i ∈ s, fun p : Ω × ℝ => (Iic t).indicator (A i p.1) p.2 := by
    funext p
    rw [Finset.sum_apply]
    by_cases hp : p.2 ∈ Iic t
    · simp only [indicator_of_mem hp]
    · simp only [indicator_of_notMem hp, Finset.sum_const_zero]
  rw [key]
  exact Finset.stronglyMeasurable_sum s fun i hi => h i hi t

/-- `(∑_k |a_k|)² ≤ n ∑_k a_k²`, in `[0, ∞]`. -/
theorem nnnorm_sum_abs_sq_le {n : ℕ} (c : ℝ) (a : Fin n → ℝ) :
    (‖c * ∑ k, |a k|‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (c ^ 2 * n) * ∑ k, (‖a k‖₊ : ℝ≥0∞) ^ 2 :=
  LevyStochCalc.Martingale.nnnorm_sum_abs_sq_le c a

end Helpers

section Bounds

variable {P : Measure Ω}

/-- `(c²)^{1/2} = c` in `[0, ∞]` for `c ≥ 0`. -/
theorem ofReal_sq_rpow_half {C : ℝ} (hC : 0 ≤ C) :
    ENNReal.ofReal (C ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal C :=
  LevyStochCalc.Martingale.ofReal_sq_rpow_half hC

/-- **Cauchy–Schwarz for the expectation of a product of square roots.**
`𝔼 [C S^{1/2} B^{1/2}] ≤ C (𝔼 S)^{1/2} (𝔼 B)^{1/2}`. -/
theorem lintegral_mul_sqrt_le {S B : Ω → ℝ≥0∞} (hS : AEMeasurable S P) (hB : AEMeasurable B P)
    (c : ℝ≥0∞) :
    ∫⁻ ω, c * S ω ^ (1 / 2 : ℝ) * B ω ^ (1 / 2 : ℝ) ∂P
      ≤ c * (∫⁻ ω, S ω ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, B ω ∂P) ^ (1 / 2 : ℝ) :=
  LevyStochCalc.Martingale.lintegral_mul_sqrt_le hS hB c

end Bounds

section BrownianWeight

variable {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  (W : MultidimBrownianMotion P d) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
  (hℱ : ∀ i, Brownian.IsBrownianFiltration (W.W i) ℱ)

/-- **Local Itô integrals of integrands weighted by left limits.** Let `Y` be adapted on `[0, T]`
with paths right-continuous on `[0, T)` and `𝔼 sup_{t ≤ T} |Y_t|² < ∞`; let the weight `w` be
progressively measurable, bounded by `C₁ R` at a time `s ≤ T` before which `|Y| ≤ R`, with
`|w_s|² ≤ C² sup_{t ≤ T} |Y_t|²` on `[0, T]`; and let `Z` be of finite energy, with `w_k` or
`Z_k` vanishing at each time off `[0, T]`. Then `H = ∑_k w_k Z_k` has a local Itô integral `M`
on `[0, T]`; if every such `M` satisfies
`𝔼 sup_{t ≤ T} |M_t| ≤ c 𝔼 (∑_j ∫_0^T H_j(s)² ds)^{1/2}`, every such `M` has
`𝔼 sup_{t ≤ T} |M_t| ≤ c C (𝔼 sup_{t ≤ T} |Y_t|²)^{1/2} (𝔼 ∫_0^T |Z_s|² ds)^{1/2}`, and its
increments `M_T − M_t` are integrable with mean zero. -/
theorem localBrownian_weight [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    (hℱneg : ∀ r : ℝ, r ≤ 0 → ℱ 0 ≤ ℱ r)
    {T : ℝ} (hT : 0 < T) {m n : ℕ} {Y : Fin m → ℝ → Ω → ℝ}
    (hYad : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, Measurable[ℱ t] (Y i t))
    (hYr : ∀ i ω, ∀ t ∈ Ico (0 : ℝ) T, Tendsto (fun s => Y i s ω) (𝓝[>] t) (𝓝 (Y i t ω)))
    (hYS : ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T, ∑ i, (‖Y i t ω‖₊ : ℝ≥0∞) ^ 2 ∂P < ⊤)
    {w : Fin n → ℝ → Ω → ℝ}
    (hwm : ∀ k, Measurable (Function.uncurry fun ω s => w k s ω))
    (hwp : ∀ k, ProgressivelyMeasurable ℱ fun ω s => w k s ω)
    {C₁ : ℝ} (hwb : ∀ (R : ℝ), 0 ≤ R → ∀ k ω s, 0 ≤ s → s ≤ T →
      (∀ u, 0 ≤ u → u < s → ∀ i, |Y i u ω| ≤ R) → |w k s ω| ≤ C₁ * R)
    {C : ℝ} (hC : 0 ≤ C)
    (hwsq : ∀ ω, ∀ s ∈ Icc (0 : ℝ) T, ENNReal.ofReal (∑ k, w k s ω ^ 2)
      ≤ ENNReal.ofReal (C ^ 2) * ⨆ t ∈ Icc (0 : ℝ) T, ∑ i, (‖Y i t ω‖₊ : ℝ≥0∞) ^ 2)
    {Z : Fin n → ℝ → Ω → Fin d → ℝ}
    (hZm : ∀ k j, Measurable (Function.uncurry fun ω s => Z k s ω j))
    (hZp : ∀ k j, ProgressivelyMeasurable ℱ fun ω s => Z k s ω j)
    (hZq : ∀ k j (T' : ℝ), 0 < T' →
      ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T', (‖Z k s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hZv : ∀ k ω s, s ∉ Icc (0 : ℝ) T → w k s ω = 0 ∨ Z k s ω = 0) {c : ℝ≥0∞}
    (hc : ∀ M, IsLocalBrownianIntegral W ℱ hℱ T (fun s ω j => ∑ k, w k s ω * Z k s ω j) M →
      ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T, (‖M t ω‖₊ : ℝ≥0∞) ∂P
        ≤ c * ∫⁻ ω, (∑ j, ∫⁻ s in Icc (0 : ℝ) T, (‖∑ k, w k s ω * Z k s ω j‖₊ : ℝ≥0∞) ^ 2)
          ^ (1 / 2 : ℝ) ∂P) :
    (∃ M, IsLocalBrownianIntegral W ℱ hℱ T (fun s ω j => ∑ k, w k s ω * Z k s ω j) M)
    ∧ ∀ M, IsLocalBrownianIntegral W ℱ hℱ T (fun s ω j => ∑ k, w k s ω * Z k s ω j) M →
      ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T, (‖M t ω‖₊ : ℝ≥0∞) ∂P
          ≤ c * ENNReal.ofReal C
            * (∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T, ∑ i, (‖Y i t ω‖₊ : ℝ≥0∞) ^ 2 ∂P) ^ (1 / 2 : ℝ)
            * (∑ k, ∑ j, ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T, (‖Z k s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P)
              ^ (1 / 2 : ℝ)
        ∧ ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω => M T ω - M t ω) P
          ∧ ∫ ω, (M T ω - M t ω) ∂P = 0 :=
  LevyStochCalc.Martingale.localBrownian_weight W ℱ hℱ hℱ0 hnull hℱneg hT hYad hYr hYS hwm hwp hwb
    hC hwsq hZm hZp hZq hZv hc

end BrownianWeight

section CompensatedWeight

variable {P : Measure Ω} [IsProbabilityMeasure P] {E : Type v} [MeasurableSpace E]
  {ν : Measure E} [SigmaFinite ν]

/-- The product of a progressively measurable process and a marked progressively measurable
process is marked progressively measurable. -/
theorem markedProgressivelyMeasurable_mul_left {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    {A : Ω → ℝ → ℝ} {φ : Ω → ℝ → E → ℝ} (hA : ProgressivelyMeasurable ℱ A)
    (hφ : MarkedProgressivelyMeasurable ℱ φ) :
    MarkedProgressivelyMeasurable ℱ fun ω s e => A ω s * φ ω s e :=
  LevyStochCalc.Martingale.markedProgressivelyMeasurable_mul_left hA hφ

/-- A finite sum of marked progressively measurable processes is marked progressively
measurable. -/
theorem markedProgressivelyMeasurable_finset_sum {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    {ι : Type*} (s : Finset ι) {φ : ι → Ω → ℝ → E → ℝ}
    (h : ∀ i ∈ s, MarkedProgressivelyMeasurable ℱ (φ i)) :
    MarkedProgressivelyMeasurable ℱ fun ω r e => ∑ i ∈ s, φ i ω r e :=
  LevyStochCalc.Martingale.markedProgressivelyMeasurable_finset_sum s h

variable (N : Poisson.PoissonRandomMeasure P ν) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
  (hℱ : Poisson.IsPoissonFiltration N ℱ)

/-- **Local compensated integrals of marked integrands weighted by left limits.** With `Y` and the
weight `w` as in `localBrownian_weight`, and a marked integrand `U` of finite energy, with `w_k` or
`U_k` vanishing at each time off `[0, T]`, `φ = ∑_k w_k U_k` has a local compensated integral `M`
on `[0, T]`, and the increments `M_T − M_t` of every such `M` are integrable with mean zero. -/
theorem localCompensated_weight [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    (hℱneg : ∀ r : ℝ, r ≤ 0 → ℱ 0 ≤ ℱ r)
    {T : ℝ} (hT : 0 < T) {m n : ℕ} {Y : Fin m → ℝ → Ω → ℝ}
    (hYad : ∀ i, ∀ t ∈ Icc (0 : ℝ) T, Measurable[ℱ t] (Y i t))
    (hYr : ∀ i ω, ∀ t ∈ Ico (0 : ℝ) T, Tendsto (fun s => Y i s ω) (𝓝[>] t) (𝓝 (Y i t ω)))
    (hYS : ∫⁻ ω, ⨆ t ∈ Icc (0 : ℝ) T, ∑ i, (‖Y i t ω‖₊ : ℝ≥0∞) ^ 2 ∂P < ⊤)
    {w : Fin n → ℝ → Ω → ℝ}
    (hwm : ∀ k, Measurable (Function.uncurry fun ω s => w k s ω))
    (hwp : ∀ k, ProgressivelyMeasurable ℱ fun ω s => w k s ω)
    {C₁ : ℝ} (hwb : ∀ (R : ℝ), 0 ≤ R → ∀ k ω s, 0 ≤ s → s ≤ T →
      (∀ u, 0 ≤ u → u < s → ∀ i, |Y i u ω| ≤ R) → |w k s ω| ≤ C₁ * R)
    {C : ℝ} (hC : 0 ≤ C)
    (hwsq : ∀ ω, ∀ s ∈ Icc (0 : ℝ) T, ENNReal.ofReal (∑ k, w k s ω ^ 2)
      ≤ ENNReal.ofReal (C ^ 2) * ⨆ t ∈ Icc (0 : ℝ) T, ∑ i, (‖Y i t ω‖₊ : ℝ≥0∞) ^ 2)
    {U : Fin n → ℝ → Ω → E → ℝ}
    (hUm : ∀ k, Measurable fun p : Ω × ℝ × E => U k p.2.1 p.1 p.2.2)
    (hUp : ∀ k, MarkedProgressivelyMeasurable ℱ fun ω s e => U k s ω e)
    (hUq : ∀ k (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) T', ∫⁻ e,
      (‖U k s ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (hUv : ∀ k ω s, s ∉ Icc (0 : ℝ) T → w k s ω = 0 ∨ ∀ e, U k s ω e = 0) :
    (∃ M, IsLocalCompensatedIntegral N ℱ hℱ T
      (fun ω s e => ∑ k, w k s ω * U k s ω e) M)
    ∧ ∀ M, IsLocalCompensatedIntegral N ℱ hℱ T (fun ω s e => ∑ k, w k s ω * U k s ω e) M →
      ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω => M T ω - M t ω) P
        ∧ ∫ ω, (M T ω - M t ω) ∂P = 0 :=
  LevyStochCalc.Martingale.localCompensated_weight N ℱ hℱ hℱ0 hnull hℱneg hT hYad hYr hYS hwm hwp
    hwb hC hwsq hUm hUp hUq hUv

end CompensatedWeight

end MVFBSDEJ.WellPosedness.Martingale
