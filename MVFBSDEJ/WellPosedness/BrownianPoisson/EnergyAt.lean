/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.BrownianPoisson.MeasurableDrift
import MVFBSDEJ.WellPosedness.Stability.WeightedEnergy
import LevyStochCalc.BSDEJ.LinearEnergyAt

/-!
# The energy bound of a linear backward equation at every time

For a solution `(Y, Z, U)` of the linear backward equation with drift `φ` over a filtration
carrying the driver with a cross witness, the weighted second-moment identities at weight `e^s`
at the horizons `t` and `T` differ by the integral of their rate over `(t, T]`. Young's inequality
`𝔼[Y_s²] − 2 𝔼[Y_s φ_s] ≥ −𝔼[φ_s²]` and `1 ≤ e^s ≤ e^T` on `[t, T]` then give, for every
`t ∈ [0, T]`,

`𝔼[Y_t²] + 𝔼 ∫_t^T (|Z_s|² + ∫_E U_s(e)² ν(de)) ds ≤ e^T (𝔼[ξ²] + 𝔼 ∫_0^T φ_s² ds)`,

the bound at every time in the proof of Lemma 4.1 of the well-posedness paper.

## Main statements

* `toReal_lintegral_setLIntegral_eq` — a window energy is the time integral of the sample
  energies.
* `LinearBSDEJ.exp_mul_integral_mul_self_eq_at` — the weighted identity at a time of `[0, T]`.
* `LinearBSDEJ.lintegral_sq_at_add_energy_le` — the bound at every time.
* `brownianPoisson_energy_at_vec_of_measurable` — the same in `ℝᵐ`, for a jointly measurable
  drift and a solution given on `[0, T]` only.
* `brownianPoisson_supE_vec_of_measurable` — the bound on
  `sup_{t ≤ T} 𝔼|Y_t|² + 𝔼 ∫_0^T (|Z_s|²_F + ‖U_s‖²) ds` by `2 e^T (𝔼|ξ|² + 𝔼 ∫_0^T |φ_s|² ds)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MVFBSDEJ.WellPosedness.BrownianPoisson

open LevyStochCalc.BSDEJ.Solves LevyStochCalc

universe u v w

section Window

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- A window energy over a measurable set of times `S` is the time integral over `S` of the
sample energies. -/
theorem toReal_lintegral_setLIntegral_eq [SFinite P] {F : Ω → ℝ → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) {S : Set ℝ}
    (hfin : ∫⁻ ω, ∫⁻ s in S, F ω s ∂volume ∂P < ⊤) :
    (∫⁻ ω, ∫⁻ s in S, F ω s ∂volume ∂P).toReal = ∫ s in S, (∫⁻ ω, F ω s ∂P).toReal :=
  LevyStochCalc.BSDEJ.Linear.toReal_lintegral_setLIntegral_eq hF hfin

/-- A double lower integral over the sample point and a set of times is the lower integral over
the product measure. -/
theorem lintegral_setLIntegral_eq_prod [SFinite P] {F : Ω × ℝ → ℝ≥0∞} (hF : Measurable F)
    (S : Set ℝ) :
    ∫⁻ ω, ∫⁻ s in S, F (ω, s) ∂volume ∂P = ∫⁻ p, F p ∂(P.prod (volume.restrict S)) :=
  (lintegral_prod _ hF.aemeasurable).symm

end Window

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
  {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ}
  {T : ℝ} {ξ : Ω → ℝ} {φ : Ω → ℝ → ℝ} {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → (Fin d → ℝ)}
  {U : ℝ → Ω → E → ℝ}

namespace LinearBSDEJ

/-- **The weighted second-moment identity at a time `t ∈ [0, T]`** of a solution of the linear
backward equation, over a filtration with a cross witness. -/
theorem exp_mul_integral_mul_self_eq_at (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U)
    (𝒲 : D.CrossWitness ℱ) (β : ℝ) (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    Real.exp (β * t) * ∫ ω, Y t ω * Y t ω ∂P
      = ∫ ω, Y 0 ω * Y 0 ω ∂P + ∫ s in Set.Icc (0 : ℝ) t, Real.exp (β * s)
          * (β * ∫ ω, Y s ω * Y s ω ∂P + 2 * ∫ ω, Y s ω * -φ ω s ∂P
            + (∑ j : Fin d, (∫⁻ ω, (‖Z s ω j‖₊ : ℝ≥0∞) ^ 2 ∂P).toReal)
            + (∫⁻ ω, ∫⁻ e, (‖U s ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂P).toReal) :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.exp_mul_integral_mul_self_eq_at h.toLinear 𝒲 β hT ht htT

/-- **The bound at every time**, in the separated form: for a solution of the linear backward
equation over a filtration with a cross witness and every `t ∈ [0, T]`,
`𝔼[Y_t²] + (∑_j 𝔼 ∫_{(t, T]} Z_j(s)² ds + 𝔼 ∫_{(t, T]} ∫_E U_s(e)² ν(de) ds)
  ≤ e^T (𝔼[ξ²] + 𝔼 ∫_0^T φ_s² ds)`. -/
theorem lintegral_sq_at_add_energy_le_Ioc (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U)
    (𝒲 : D.CrossWitness ℱ) (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2 ∂P
        + ((∑ j : Fin d, ∫⁻ ω, ∫⁻ s in Set.Ioc t T, (‖Z s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P)
          + ∫⁻ ω, ∫⁻ s in Set.Ioc t T, ∫⁻ e, (‖U s ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P)
      ≤ ENNReal.ofReal (Real.exp T)
        * (∫⁻ ω, (‖ξ ω‖₊ : ℝ≥0∞) ^ 2 ∂P + Brownian.Ito.energy P T φ) :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.lintegral_sq_at_add_energy_le_Ioc h.toLinear 𝒲 hT ht

/-- **The bound at every time**: for a solution of the linear backward equation over a filtration
with a cross witness and every `t ∈ [0, T]`,
`𝔼[Y_t²] + 𝔼 ∫_t^T (|Z_s|² + ∫_E U_s(e)² ν(de)) ds ≤ e^T (𝔼[ξ²] + 𝔼 ∫_0^T φ_s² ds)`. -/
theorem lintegral_sq_at_add_energy_le (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U)
    (𝒲 : D.CrossWitness ℱ) (hT : 0 < T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, (‖Y t ω‖₊ : ℝ≥0∞) ^ 2 ∂P
        + ∫⁻ ω, ∫⁻ s in Set.Icc t T, (Stability.esq (Z s ω)
          + ∫⁻ e, (‖U s ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν) ∂volume ∂P
      ≤ ENNReal.ofReal (Real.exp T)
        * (∫⁻ ω, (‖ξ ω‖₊ : ℝ≥0∞) ^ 2 ∂P + Brownian.Ito.energy P T φ) :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.lintegral_sq_at_add_energy_le h.toLinear 𝒲 hT ht

end LinearBSDEJ

/-- **The bound at every time in `ℝᵐ`, for a jointly measurable drift** (the proof of Lemma 4.1),
under the hypotheses of `brownianPoisson_estimate_vec_of_measurable`: for every `t ∈ [0, T]`,
`𝔼|Y_t|² + 𝔼 ∫_t^T (|Z_s|²_F + ‖U_s‖²_{L²(ν)}) ds ≤ e^T (𝔼|ξ|² + 𝔼 ∫_0^T |φ_s|² ds)`. -/
theorem brownianPoisson_energy_at_vec_of_measurable [ℱ.IsRightContinuous]
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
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
              (hUm k) (hUp k) (marked_sq_int_global_of_vanishing (hUv k) (hUs k)) t ω))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, Stability.esq (fun k => Y k t ω) ∂P
        + ∫⁻ ω, ∫⁻ s in Set.Icc t T, (∑ k, Stability.esq (Z k s ω)
          + ∑ k, ∫⁻ e, (‖U k s ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν) ∂volume ∂P
      ≤ ENNReal.ofReal (Real.exp T)
        * (∫⁻ ω, Stability.esq (fun k => ξ k ω) ∂P + ∑ k, Brownian.Ito.energy P T (φ k)) :=
  LevyStochCalc.BSDEJ.Linear.brownianPoisson_energy_at_vec_of_measurable 𝒲 hℱ0 hnull hT hZm hZp hZv
    hZs hUm hUp hUv hUs hφm hφs hξ hYa hYr heq ht

/-- The energies of `Z` and `U` on `[0, T]`, summed over the coordinates, as one double integral. -/
theorem lintegral_setLIntegral_energy_eq {m : ℕ} {Z : Fin m → ℝ → Ω → (Fin d → ℝ)}
    {U : Fin m → ℝ → Ω → E → ℝ}
    (hZm : ∀ k (i : Fin d), Measurable (Function.uncurry fun ω s => Z k s ω i))
    (hUm : ∀ k, Measurable fun p : Ω × ℝ × E => U k p.2.1 p.1 p.2.2) :
    ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, (∑ k, Stability.esq (Z k s ω)
        + ∑ k, ∫⁻ e, (‖U k s ω e‖₊ : ℝ≥0∞) ^ 2 ∂ν) ∂volume ∂P
      = (∑ k, ∑ j : Fin d, Brownian.Ito.energy P T (fun ω s => Z k s ω j))
        + ∑ k, Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e) :=
  LevyStochCalc.BSDEJ.Linear.lintegral_setLIntegral_energy_eq hZm hUm

/-- **The bound (4.6) in `ℝᵐ`, for a jointly measurable drift** (the proof of Lemma 4.1), under
the hypotheses of `brownianPoisson_estimate_vec_of_measurable`:
`sup_{t ≤ T} 𝔼|Y_t|² + 𝔼 ∫_0^T (|Z_s|²_F + ‖U_s‖²_{L²(ν)}) ds
  ≤ 2 e^T (𝔼|ξ|² + 𝔼 ∫_0^T |φ_s|² ds)`. -/
theorem brownianPoisson_supE_vec_of_measurable [ℱ.IsRightContinuous]
    (𝒲 : D.CrossWitness ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ.rightCont 0 ≤ ℱ.rightCont t)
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
    (⨆ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ ω, Stability.esq (fun k => Y k t ω) ∂P)
        + ((∑ k, ∑ j : Fin d, Brownian.Ito.energy P T (fun ω s => Z k s ω j))
          + ∑ k, Poisson.Compensated.markedEnergy P ν T (fun ω s e => U k s ω e))
      ≤ ENNReal.ofReal (2 * Real.exp T)
        * (∫⁻ ω, Stability.esq (fun k => ξ k ω) ∂P + ∑ k, Brownian.Ito.energy P T (φ k)) :=
  LevyStochCalc.BSDEJ.Linear.brownianPoisson_supE_vec_of_measurable 𝒲 hℱ0 hnull hT hZm hZp hZv hZs
    hUm hUp hUv hUs hφm hφs hξ hYa hYr heq

end MVFBSDEJ.WellPosedness.BrownianPoisson
