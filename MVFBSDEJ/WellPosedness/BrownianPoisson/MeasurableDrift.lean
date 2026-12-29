/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.System.TupleLeft
import LevyStochCalc.Ito.JumpDiffusionAdapted
import MVFBSDEJ.WellPosedness.Stability.PairDiff
import LevyStochCalc.BSDEJ.LinearMeasurableDrift

/-!
# The Brownian–Poisson `L²` estimate for a jointly measurable drift

Lemma 4.1 of the well-posedness paper takes the drift `φ` of the linear backward equation

`Y_t = ξ + ∫_t^T φ_s ds − ∫_t^T Z_s dW_s − ∫_t^T ∫_E U_s(e) Ñ(ds, de)`

in `L²(Ω × [0, T])`, jointly measurable and square integrable, not necessarily progressive. The
equation makes the primitive `A_t = ∫_0^t φ_s ds` adapted: it is `Y_0 − Y_t` plus increments of
the two stochastic integrals, almost surely, and the filtration contains the null sets. The left
difference quotients `(n + 1)(A_t − A_{t − 1/(n+1)})` of the continuous adapted process `A` are
progressive, and by the Lebesgue differentiation theorem their `limsup` equals `φ_t` at almost
every time, on every path. This `limsup`, cut to `[0, T]`, is a progressive drift with the same
integrals and the same energy, so the estimate for a progressive drift applies.

## Main statements

* `progressivelyMeasurable_indicator_of_measurableSet` — cutting a progressive process to a Borel
  set of times keeps it progressive.
* `exists_progressive_ae_eq` — a jointly measurable density with integrable paths and adapted
  primitive has a progressive version, equal to it at almost every time on every path.
* `exists_linearBSDEJ_of_measurable` — a solution `Y` given on `[0, T]` only, of the equation
  with a jointly measurable square-integrable drift, solves the linear backward equation with a
  progressive drift of the same energy, equal to it almost everywhere.
* `brownianPoisson_estimate_of_measurable` — the estimate of Lemma 4.1 for a jointly measurable
  square-integrable drift and a solution `Y` given on `[0, T]` only.
* `brownianPoisson_estimate_vec_of_measurable` — the same for `ℝᵐ`-valued `Y`, coordinatewise.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MVFBSDEJ.WellPosedness.BrownianPoisson

open LevyStochCalc.BSDEJ.Solves LevyStochCalc

/-! ### A progressive version of a density with adapted primitive -/

section Progressive

variable {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

/-- Cutting a progressively measurable process to a Borel set of times keeps it progressively
measurable. -/
theorem progressivelyMeasurable_indicator_of_measurableSet
    {H : Ω → ℝ → ℝ} (h : Probability.ProgressivelyMeasurable ℱ H) {S : Set ℝ}
    (hS : MeasurableSet S) :
    Probability.ProgressivelyMeasurable ℱ fun ω r => S.indicator (H ω) r := by
  intro t
  letI : MeasurableSpace Ω := ℱ t
  have heq : (fun p : Ω × ℝ => (Set.Iic t).indicator (fun r => S.indicator (H p.1) r) p.2)
      = (Prod.snd ⁻¹' S).indicator fun p : Ω × ℝ => (Set.Iic t).indicator (H p.1) p.2 := by
    funext p
    by_cases h1 : p.2 ∈ Set.Iic t <;> by_cases h2 : p.2 ∈ S <;>
      simp [Set.indicator, h1, h2]
  rw [heq]
  exact (h t).indicator (measurable_snd hS)

/-- **A density with adapted primitive has a progressive version.** Let `φ : Ω → ℝ → ℝ` be
jointly measurable with every path integrable, and let the primitive `t ↦ ∫_0^t φ(ω, s) ds` be
adapted. Then some jointly and progressively measurable `ψ` has every path almost everywhere equal
to that of `φ`: the `limsup` of the left difference quotients of the primitive. -/
theorem exists_progressive_ae_eq {φ : Ω → ℝ → ℝ} (hφi : ∀ ω, Integrable (φ ω))
    (hA : ∀ t, Measurable[ℱ t] fun ω => ∫ s in (0 : ℝ)..t, φ ω s) :
    ∃ ψ : Ω → ℝ → ℝ, Measurable (Function.uncurry ψ)
      ∧ Probability.ProgressivelyMeasurable ℱ ψ ∧ ∀ ω, ψ ω =ᵐ[volume] φ ω := by
  set A : Ω → ℝ → ℝ := fun ω t => ∫ s in (0 : ℝ)..t, φ ω s with hAdef
  have hAc : ∀ ω, Continuous (A ω) := fun ω =>
    intervalIntegral.continuous_primitive (fun _ _ => (hφi ω).intervalIntegrable) 0
  set q : ℕ → Ω → ℝ → ℝ := fun n ω t => ((n : ℝ) + 1) * (A ω t - A ω (t - 1 / ((n : ℝ) + 1)))
    with hqdef
  have hqa : ∀ n t, Measurable[ℱ t] fun ω => q n ω t := by
    intro n t
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h2 : Measurable[ℱ t] fun ω => A ω (t - 1 / ((n : ℝ) + 1)) :=
      (hA _).mono (ℱ.mono (by linarith)) le_rfl
    exact measurable_const.mul ((hA t).sub h2)
  have hqc : ∀ n ω, Continuous (q n ω) := fun n ω =>
    continuous_const.mul ((hAc ω).sub ((hAc ω).comp (continuous_id.sub continuous_const)))
  have hqp : ∀ n, Probability.ProgressivelyMeasurable ℱ (q n) := fun n =>
    Probability.progressivelyMeasurable_of_rightContinuous (X := fun t ω => q n ω t) (hqa n)
      fun ω t => ((hqc n ω).tendsto t).mono_left nhdsWithin_le_nhds
  have hψp := Probability.ProgressivelyMeasurable.limsup hqp
  refine ⟨fun ω s => Filter.limsup (fun n => q n ω s) atTop, hψp.measurable_uncurry, hψp,
    fun ω => ?_⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (hφi ω).locallyIntegrable] with s hs
  have hd : HasDerivAt (A ω) (φ ω s) s := hs 0
  have hu : Tendsto (fun n : ℕ => s - 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] s) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => ?_)
    · simpa using (tendsto_const_nhds (x := s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
  have hlim : Tendsto (fun n => q n ω s) atTop (𝓝 (φ ω s)) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hd).comp hu).congr fun n => ?_
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Function.comp_apply, slope_def_field, hqdef]
    field_simp
    ring
  exact hlim.limsup_eq

end Progressive

/-! ### The estimate for a jointly measurable drift -/

/-- A path right-continuous on `[0, T)`, frozen outside `[0, T]`, is right-continuous
everywhere. -/
theorem tendsto_comp_clamp_nhdsGT_of_Ico {f : ℝ → ℝ} {T : ℝ}
    (hf : ∀ t ∈ Set.Ico (0 : ℝ) T, Tendsto f (𝓝[>] t) (𝓝 (f t))) (t : ℝ) :
    Tendsto (fun s => f (max 0 (min s T))) (𝓝[>] t) (𝓝 (f (max 0 (min t T)))) :=
  LevyStochCalc.BSDEJ.Linear.tendsto_comp_clamp_nhdsGT_of_Ico hf t

/-- The squared supremum over `[0, T]` of a process with measurable slices on `[0, T]` and paths
right-continuous on `[0, T)` is measurable. -/
theorem measurable_biSup_sq_of_Ico {Ω : Type*} [MeasurableSpace Ω] {Y : ℝ → Ω → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hm : ∀ t ∈ Set.Icc (0 : ℝ) T, Measurable (Y t))
    (hrc : ∀ ω, ∀ t ∈ Set.Ico (0 : ℝ) T, Tendsto (fun s => Y s ω) (𝓝[>] t) (𝓝 (Y t ω))) :
    Measurable fun ω => ⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2 :=
  LevyStochCalc.BSDEJ.Linear.measurable_biSup_sq_of_Ico hT hm hrc

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T : ℝ} {ξ : Ω → ℝ} {φ : Ω → ℝ → ℝ} {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → (Fin d → ℝ)}
  {U : ℝ → Ω → E → ℝ}

/-- **A progressive version of a jointly measurable drift.** Over a right-continuous filtration
carrying the driver, whose null sets lie in its time-`0` field and whose time-`0` field lies in
its fields at negative times, let `Y` be adapted on `[0, T]` with right-continuous paths on
`[0, T)`, `Z, U` progressive of finite energy and vanishing off `[0, T]`, `ξ` square integrable and
`φ` jointly measurable of finite energy on `[0, T]`, and let the linear backward equation hold at
every `t ∈ [0, T]` almost surely. Then a progressive drift `ψ` with the energy of `φ`, equal to
`φ` at almost every time of `[0, T]` on almost every path, and a process `Y'` equal to `Y` at every
time of `[0, T]`, solve the linear backward equation. -/
theorem exists_linearBSDEJ_of_measurable [ℱ.IsRightContinuous]
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hZm : ∀ i : Fin d, Measurable (Function.uncurry fun ω s => Z s ω i))
    (hZp : ∀ i : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z s ω i)
    (hZv : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → Z s ω = 0)
    (hZs : ∀ i : Fin d, Brownian.Ito.energy P T (fun ω s => Z s ω i) ≠ ⊤)
    (hUm : Measurable fun p : Ω × ℝ × E => U p.2.1 p.1 p.2.2)
    (hUp : Probability.MarkedProgressivelyMeasurable ℱ fun ω s e => U s ω e)
    (hUv : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → U s ω e = 0)
    (hUs : Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e) ≠ ⊤)
    (hφm : Measurable (Function.uncurry φ)) (hφs : Brownian.Ito.energy P T φ ≠ ⊤)
    (hξ : MemLp ξ 2 P) (hYa : ∀ t ∈ Set.Icc (0 : ℝ) T, Measurable[ℱ t] (Y t))
    (hYr : ∀ ω, ∀ t ∈ Set.Ico (0 : ℝ) T, Tendsto (fun s => Y s ω) (𝓝[>] t) (𝓝 (Y t ω)))
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
      Y t ω = ξ ω + (∫ s in Set.Icc t T, φ ω s)
        - (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z hZm hZp
              (sq_int_global_of_vanishing hZv hZs) T ω
            - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z hZm hZp
              (sq_int_global_of_vanishing hZv hZs) t ω)
        - (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) hUm hUp
              (marked_sq_int_global_of_vanishing hUv hUs) T ω
            - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) hUm hUp
              (marked_sq_int_global_of_vanishing hUv hUs) t ω)) :
    ∃ (ψ : Ω → ℝ → ℝ) (Y' : ℝ → Ω → ℝ), LinearBSDEJ D ℱ hℱW hℱN T ξ ψ Y' Z U
      ∧ Brownian.Ito.energy P T ψ = Brownian.Ito.energy P T φ
      ∧ (∀ᵐ ω ∂P, ψ ω =ᵐ[volume.restrict (Set.Icc (0 : ℝ) T)] φ ω)
      ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, Y' t = Y t := by
  obtain ⟨ψ, Y', h, hψ⟩ := LevyStochCalc.BSDEJ.Linear.exists_linearBSDEJ_of_measurable hℱ0 hnull hT
    hZm hZp hZv hZs hUm hUp hUv hUs hφm hφs hξ hYa hYr heq
  exact ⟨ψ, Y', .ofLinear h, hψ⟩

/-- **The Brownian–Poisson `L²` estimate for a jointly measurable drift** (Lemma 4.1). Over a
right-continuous filtration carrying the driver, whose null sets lie in its time-`0` field, whose
time-`0` field lies in its fields at negative times, and which admits a cross witness, let `Y` be
adapted on `[0, T]` with right-continuous paths on `[0, T)`, `Z, U` progressive of finite energy
and vanishing off `[0, T]`, `ξ` square integrable and `φ` jointly measurable of finite energy on
`[0, T]`, and let the linear backward equation hold at every `t ∈ [0, T]` almost surely. Then
`𝔼 sup_{t ≤ T} |Y_t|² + 𝔼 ∫_0^T |Z_s|² ds + 𝔼 ∫_0^T ∫_E U_s(e)² ν(de) ds
  ≤ (13 e^T + 3T) (𝔼|ξ|² + 𝔼 ∫_0^T φ_s² ds)`. -/
theorem brownianPoisson_estimate_of_measurable [ℱ.IsRightContinuous] (𝒲 : D.CrossWitness ℱ)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    (hZm : ∀ i : Fin d, Measurable (Function.uncurry fun ω s => Z s ω i))
    (hZp : ∀ i : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z s ω i)
    (hZv : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → Z s ω = 0)
    (hZs : ∀ i : Fin d, Brownian.Ito.energy P T (fun ω s => Z s ω i) ≠ ⊤)
    (hUm : Measurable fun p : Ω × ℝ × E => U p.2.1 p.1 p.2.2)
    (hUp : Probability.MarkedProgressivelyMeasurable ℱ fun ω s e => U s ω e)
    (hUv : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → U s ω e = 0)
    (hUs : Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e) ≠ ⊤)
    (hφm : Measurable (Function.uncurry φ)) (hφs : Brownian.Ito.energy P T φ ≠ ⊤)
    (hξ : MemLp ξ 2 P) (hYa : ∀ t ∈ Set.Icc (0 : ℝ) T, Measurable[ℱ t] (Y t))
    (hYr : ∀ ω, ∀ t ∈ Set.Ico (0 : ℝ) T, Tendsto (fun s => Y s ω) (𝓝[>] t) (𝓝 (Y t ω)))
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
      Y t ω = ξ ω + (∫ s in Set.Icc t T, φ ω s)
        - (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z hZm hZp
              (sq_int_global_of_vanishing hZv hZs) T ω
            - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z hZm hZp
              (sq_int_global_of_vanishing hZv hZs) t ω)
        - (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) hUm hUp
              (marked_sq_int_global_of_vanishing hUv hUs) T ω
            - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U s ω' e) hUm hUp
              (marked_sq_int_global_of_vanishing hUv hUs) t ω)) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2) ∂P
        + (∑ i : Fin d, Brownian.Ito.energy P T (fun ω s => Z s ω i))
        + Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e)
      ≤ ENNReal.ofReal (13 * Real.exp T + 3 * T)
        * (∫⁻ ω, (‖ξ ω‖₊ : ℝ≥0∞) ^ 2 ∂P + Brownian.Ito.energy P T φ) :=
  LevyStochCalc.BSDEJ.Linear.brownianPoisson_estimate_of_measurable 𝒲 hℱ0 hnull hT hZm hZp hZv hZs
    hUm hUp hUv hUs hφm hφs hξ hYa hYr heq

/-- **The Brownian–Poisson `L²` estimate in `ℝᵐ`, for a jointly measurable drift** (Lemma 4.1),
under the hypotheses of `brownianPoisson_estimate_of_measurable` for each coordinate `k`:
`𝔼 sup_{t ≤ T} |Y_t|² + 𝔼 ∫_0^T (|Z_s|²_F + ‖U_s‖²_{L²(ν)}) ds
  ≤ (13 e^T + 3T) (𝔼|ξ|² + 𝔼 ∫_0^T |φ_s|² ds)`. -/
theorem brownianPoisson_estimate_vec_of_measurable [ℱ.IsRightContinuous] (𝒲 : D.CrossWitness ℱ)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) (hT : 0 < T)
    {m : ℕ} {ξ : Fin m → Ω → ℝ} {φ : Fin m → Ω → ℝ → ℝ} {Y : Fin m → ℝ → Ω → ℝ}
    {Z : Fin m → ℝ → Ω → (Fin d → ℝ)} {U : Fin m → ℝ → Ω → E → ℝ}
    (hZm : ∀ k (i : Fin d), Measurable (Function.uncurry fun ω s => Z k s ω i))
    (hZp : ∀ k (i : Fin d), Probability.ProgressivelyMeasurable ℱ fun ω s => Z k s ω i)
    (hZv : ∀ k ω s, s ∉ Set.Icc (0 : ℝ) T → Z k s ω = 0)
    (hZs : ∀ k (i : Fin d), Brownian.Ito.energy P T (fun ω s => Z k s ω i) ≠ ⊤)
    (hUm : ∀ k, Measurable fun p : Ω × ℝ × E => U k p.2.1 p.1 p.2.2)
    (hUp : ∀ k, Probability.MarkedProgressivelyMeasurable ℱ fun ω s e => U k s ω e)
    (hUv : ∀ k ω s e, s ∉ Set.Icc (0 : ℝ) T → U k s ω e = 0)
    (hUs : ∀ k, Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e) ≠ ⊤)
    (hφm : ∀ k, Measurable (Function.uncurry (φ k)))
    (hφs : ∀ k, Brownian.Ito.energy P T (φ k) ≠ ⊤) (hξ : ∀ k, MemLp (ξ k) 2 P)
    (hYa : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T, Measurable[ℱ t] (Y k t))
    (hYr : ∀ k ω, ∀ t ∈ Set.Ico (0 : ℝ) T, Tendsto (fun s => Y k s ω) (𝓝[>] t) (𝓝 (Y k t ω)))
    (heq : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
      Y k t ω = ξ k ω + (∫ s in Set.Icc t T, φ k ω s)
        - (Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW (Z k) (hZm k)
              (hZp k) (sq_int_global_of_vanishing (hZv k) (hZs k)) T ω
            - Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW (Z k)
              (hZm k) (hZp k) (sq_int_global_of_vanishing (hZv k) (hZs k)) t ω)
        - (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U k s ω' e) (hUm k)
              (hUp k) (marked_sq_int_global_of_vanishing (hUv k) (hUs k)) T ω
            - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (fun ω' s e => U k s ω' e)
              (hUm k) (hUp k) (marked_sq_int_global_of_vanishing (hUv k) (hUs k)) t ω)) :
    ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ) T, Stability.esq fun k => Y k t ω) ∂P
        + (∑ k, ∑ i : Fin d, Brownian.Ito.energy P T (fun ω s => Z k s ω i))
        + ∑ k, Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e)
      ≤ ENNReal.ofReal (13 * Real.exp T + 3 * T)
        * (∫⁻ ω, (Stability.esq fun k => ξ k ω) ∂P + ∑ k, Brownian.Ito.energy P T (φ k)) :=
  LevyStochCalc.BSDEJ.Linear.brownianPoisson_estimate_vec_of_measurable 𝒲 hℱ0 hnull hT hZm hZp hZv
    hZs hUm hUp hUv hUs hφm hφs hξ hYa hYr heq

end MVFBSDEJ.WellPosedness.BrownianPoisson
