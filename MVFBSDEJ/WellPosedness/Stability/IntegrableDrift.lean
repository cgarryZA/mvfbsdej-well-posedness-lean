/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEJ.WellPosedness.Stability.Sub
import LevyStochCalc.BSDEJ.LinearIntegrableDrift

/-!
# The linear equations with jumps with an integrable drift

The drift integral `∫_0^t b_s ds` of the linear forward equation

`X_t = ξ₀ + ∫_0^t b_s ds + ∫_0^t σ_s dW_s + ∫_0^t ∫_E γ_s(e) Ñ(ds, de)`

is a pathwise Lebesgue integral: it needs only that almost every path of `b` be integrable on
`[0, T]`. The two stochastic integrals are the `L²` ones, so they need `σ` and `γ` of finite energy
on `[0, T]`. `LinearFSDEJInt` records the forward equation with these hypotheses: it is
`LinearFSDEJ` with the finite energy of the drift replaced by almost sure integrability of its
paths on `[0, T]`, and with no integrability condition on the initial value. `LinearBSDEJInt` is
`LinearBSDEJ` with the same change for its drift and no integrability condition on its terminal
value.

The equations stay linear in their data. The difference of two solutions solves the equation with
the differenced data, and when that difference has a drift of finite energy and a square-integrable
initial (respectively terminal) value, it solves the equation of `LinearFSDEJ` (respectively
`LinearBSDEJ`). For the forward equation the initial difference is square integrable as soon as the
difference at the horizon and the drift difference are, by the equation at `T`.

## Main definitions

* `LinearFSDEJInt` — the linear forward equation with an almost surely integrable drift.
* `LinearBSDEJInt` — the linear backward equation with an almost surely integrable drift.

## Main statements

* `LinearBSDEJ.toInt` — a drift of finite energy is almost surely integrable.
* `LinearFSDEJInt.linComb`, `LinearFSDEJInt.sub` — linear combinations and differences of forward
  solutions, given a drift of finite energy and a square-integrable initial value.
* `LinearFSDEJInt.memLp_initial_sub` — the initial difference is square integrable when the drift
  difference and the difference at the horizon are.
* `LinearBSDEJInt.linComb`, `LinearBSDEJInt.sub` — the same for backward solutions, given a
  square-integrable terminal value.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MVFBSDEJ.WellPosedness.Stability

open LevyStochCalc.BSDEJ.Solves LevyStochCalc MVFBSDEJ.WellPosedness.BrownianPoisson

universe u v w

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}

/-- `X` solves the linear forward equation with jumps

`X_t = ξ₀ + ∫_0^t b_s ds + ∫_0^t σ_s dW_s + ∫_0^t ∫_E γ_s(e) Ñ(ds, de)`

driven by `D` over the filtration `ℱ`, almost surely at each `t ∈ [0, T]`, with the two
stochastic integrals the canonical ones for `ℱ`; `σ` and `γ` are progressive, of finite energy on
`[0, T]` and vanish off it, `b` is progressive, vanishes off `[0, T]` and almost every path of `b`
is integrable on `[0, T]`, and `X` is adapted with right-continuous paths. -/
structure LinearFSDEJInt (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ)
    (hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ)
    (T : ℝ) (ξ₀ : Ω → ℝ) (b : Ω → ℝ → ℝ)
    (X : ℝ → Ω → ℝ) (σ : ℝ → Ω → (Fin d → ℝ)) (γ : ℝ → Ω → E → ℝ) : Prop where
  /-- Each coordinate of `σ` is jointly measurable. -/
  σ_meas : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => σ s ω j)
  /-- Each coordinate of `σ` is progressively measurable. -/
  σ_prog : ∀ j : Fin d, LevyStochCalc.Probability.ProgressivelyMeasurable ℱ fun ω s => σ s ω j
  /-- `σ` vanishes off the horizon. -/
  σ_vanish : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → σ s ω = 0
  /-- Each coordinate of `σ` has finite energy on the horizon. -/
  σ_sq : ∀ j : Fin d, LevyStochCalc.Brownian.Ito.energy P T (fun ω s => σ s ω j) ≠ ⊤
  /-- `γ` is jointly measurable in the sample point, the time and the mark. -/
  γ_meas : Measurable fun p : Ω × ℝ × E => γ p.2.1 p.1 p.2.2
  /-- `γ` is marked progressively measurable. -/
  γ_prog : LevyStochCalc.Probability.MarkedProgressivelyMeasurable ℱ fun ω s e => γ s ω e
  /-- `γ` vanishes off the horizon. -/
  γ_vanish : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → γ s ω e = 0
  /-- `γ` has finite marked energy on the horizon. -/
  γ_sq : LevyStochCalc.Poisson.Compensated.markedEnergy P ν T (fun ω s e => γ s ω e) ≠ ⊤
  /-- The drift is jointly measurable. -/
  b_meas : Measurable (Function.uncurry b)
  /-- The drift is progressively measurable. -/
  b_prog : LevyStochCalc.Probability.ProgressivelyMeasurable ℱ b
  /-- The drift vanishes off the horizon. -/
  b_vanish : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → b ω s = 0
  /-- Almost every path of the drift is integrable on the horizon. -/
  b_int : ∀ᵐ ω ∂P, IntegrableOn (b ω) (Set.Icc (0 : ℝ) T)
  /-- `X` is adapted. -/
  X_adapted : MeasureTheory.Adapted ℱ X
  /-- Every path of `X` is right-continuous. -/
  X_rightCont : ∀ (ω : Ω) (t : ℝ), Tendsto (fun s => X s ω) (𝓝[>] t) (𝓝 (X t ω))
  /-- The forward equation, almost surely at each time of the horizon. -/
  eqn : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
    X t ω = ξ₀ ω + (∫ s in Set.Icc (0 : ℝ) t, b ω s)
      + LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW σ
          σ_meas σ_prog (sq_int_global_of_vanishing σ_vanish σ_sq) t ω
      + LevyStochCalc.Poisson.Compensated.stochasticIntegral D.N ℱ hℱN
          (fun ω' s e => γ s ω' e) γ_meas γ_prog (marked_sq_int_global_of_vanishing γ_vanish γ_sq)
          t ω

/-- `(Y, Z, U)` solves the linear backward equation with jumps

`Y_t = ξ + ∫_t^T φ_s ds − ∫_t^T Z_s dW_s − ∫_t^T ∫_E U_s(e) Ñ(ds, de)`

driven by `D` over the filtration `ℱ`, almost surely at each `t ∈ [0, T]`, with the two
stochastic integrals the canonical ones for `ℱ`; `Z` and `U` are progressive, of finite energy on
`[0, T]` and vanish off it, `φ` is progressive, vanishes off `[0, T]` and almost every path of `φ`
is integrable on `[0, T]`, and `Y` is adapted with right-continuous paths. -/
structure LinearBSDEJInt (D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ)
    (hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ)
    (T : ℝ) (ξ : Ω → ℝ) (φ : Ω → ℝ → ℝ)
    (Y : ℝ → Ω → ℝ) (Z : ℝ → Ω → (Fin d → ℝ)) (U : ℝ → Ω → E → ℝ) : Prop where
  /-- Each coordinate of `Z` is jointly measurable. -/
  Z_meas : ∀ i : Fin d, Measurable (Function.uncurry fun ω s => Z s ω i)
  /-- Each coordinate of `Z` is progressively measurable. -/
  Z_prog : ∀ i : Fin d, LevyStochCalc.Probability.ProgressivelyMeasurable ℱ fun ω s => Z s ω i
  /-- `Z` vanishes off the horizon. -/
  Z_vanish : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → Z s ω = 0
  /-- Each coordinate of `Z` has finite energy on the horizon. -/
  Z_sq : ∀ i : Fin d, LevyStochCalc.Brownian.Ito.energy P T (fun ω s => Z s ω i) ≠ ⊤
  /-- `U` is jointly measurable in the sample point, the time and the mark. -/
  U_meas : Measurable fun p : Ω × ℝ × E => U p.2.1 p.1 p.2.2
  /-- `U` is marked progressively measurable. -/
  U_prog : LevyStochCalc.Probability.MarkedProgressivelyMeasurable ℱ fun ω s e => U s ω e
  /-- `U` vanishes off the horizon. -/
  U_vanish : ∀ ω s e, s ∉ Set.Icc (0 : ℝ) T → U s ω e = 0
  /-- `U` has finite marked energy on the horizon. -/
  U_sq : LevyStochCalc.Poisson.Compensated.markedEnergy P ν T (fun ω s e => U s ω e) ≠ ⊤
  /-- The drift is jointly measurable. -/
  φ_meas : Measurable (Function.uncurry φ)
  /-- The drift is progressively measurable. -/
  φ_prog : LevyStochCalc.Probability.ProgressivelyMeasurable ℱ φ
  /-- The drift vanishes off the horizon. -/
  φ_vanish : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → φ ω s = 0
  /-- Almost every path of the drift is integrable on the horizon. -/
  φ_int : ∀ᵐ ω ∂P, IntegrableOn (φ ω) (Set.Icc (0 : ℝ) T)
  /-- `Y` is adapted. -/
  Y_adapted : MeasureTheory.Adapted ℱ Y
  /-- Every path of `Y` is right-continuous. -/
  Y_rightCont : ∀ (ω : Ω) (t : ℝ), Tendsto (fun s => Y s ω) (𝓝[>] t) (𝓝 (Y t ω))
  /-- The backward equation, almost surely at each time of the horizon. -/
  eqn : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ᵐ ω ∂P,
    Y t ω = ξ ω + (∫ s in Set.Icc t T, φ ω s)
      - (LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z
            Z_meas Z_prog (sq_int_global_of_vanishing Z_vanish Z_sq) T ω
          - LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral D.W ℱ hℱW Z
            Z_meas Z_prog (sq_int_global_of_vanishing Z_vanish Z_sq) t ω)
      - (LevyStochCalc.Poisson.Compensated.stochasticIntegral D.N ℱ hℱN
            (fun ω' s e => U s ω' e) U_meas U_prog (marked_sq_int_global_of_vanishing U_vanish U_sq)
            T ω
          - LevyStochCalc.Poisson.Compensated.stochasticIntegral D.N ℱ hℱN
            (fun ω' s e => U s ω' e) U_meas U_prog (marked_sq_int_global_of_vanishing U_vanish U_sq)
            t ω)

variable {D : LevyStochCalc.Driver.LevyDriver.{u, v, w} P d ν}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hℱW : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (D.W.W j) ℱ}
  {hℱN : LevyStochCalc.Poisson.IsPoissonFiltration D.N ℱ} {T : ℝ}

section Linear

variable {ξ₀ ξ : Ω → ℝ} {b φ : Ω → ℝ → ℝ} {X Y : ℝ → Ω → ℝ} {σ Z : ℝ → Ω → (Fin d → ℝ)}
  {γ U : ℝ → Ω → E → ℝ}

/-- A solution of the linear forward equation is one in the sense of
`LevyStochCalc.BSDEJ.Linear.LinearFSDEJInt`. -/
theorem LinearFSDEJInt.toLinear (h : LinearFSDEJInt D ℱ hℱW hℱN T ξ₀ b X σ γ) :
    LevyStochCalc.BSDEJ.Linear.LinearFSDEJInt D ℱ hℱW hℱN T ξ₀ b X σ γ :=
  ⟨h.σ_meas, h.σ_prog, h.σ_vanish, h.σ_sq, h.γ_meas, h.γ_prog, h.γ_vanish, h.γ_sq, h.b_meas,
    h.b_prog, h.b_vanish, h.b_int, h.X_adapted, h.X_rightCont, h.eqn⟩

/-- A solution in the sense of `LevyStochCalc.BSDEJ.Linear.LinearFSDEJInt` solves the linear
forward equation. -/
theorem LinearFSDEJInt.ofLinear
    (h : LevyStochCalc.BSDEJ.Linear.LinearFSDEJInt D ℱ hℱW hℱN T ξ₀ b X σ γ) :
    LinearFSDEJInt D ℱ hℱW hℱN T ξ₀ b X σ γ :=
  ⟨h.σ_meas, h.σ_prog, h.σ_vanish, h.σ_sq, h.γ_meas, h.γ_prog, h.γ_vanish, h.γ_sq, h.b_meas,
    h.b_prog, h.b_vanish, h.b_int, h.X_adapted, h.X_rightCont, h.eqn⟩

/-- A solution of the linear backward equation is one in the sense of
`LevyStochCalc.BSDEJ.Linear.LinearBSDEJInt`. -/
theorem LinearBSDEJInt.toLinear (h : LinearBSDEJInt D ℱ hℱW hℱN T ξ φ Y Z U) :
    LevyStochCalc.BSDEJ.Linear.LinearBSDEJInt D ℱ hℱW hℱN T ξ φ Y Z U :=
  ⟨h.Z_meas, h.Z_prog, h.Z_vanish, h.Z_sq, h.U_meas, h.U_prog, h.U_vanish, h.U_sq, h.φ_meas,
    h.φ_prog, h.φ_vanish, h.φ_int, h.Y_adapted, h.Y_rightCont, h.eqn⟩

/-- A solution in the sense of `LevyStochCalc.BSDEJ.Linear.LinearBSDEJInt` solves the linear
backward equation. -/
theorem LinearBSDEJInt.ofLinear
    (h : LevyStochCalc.BSDEJ.Linear.LinearBSDEJInt D ℱ hℱW hℱN T ξ φ Y Z U) :
    LinearBSDEJInt D ℱ hℱW hℱN T ξ φ Y Z U :=
  ⟨h.Z_meas, h.Z_prog, h.Z_vanish, h.Z_sq, h.U_meas, h.U_prog, h.U_vanish, h.U_sq, h.φ_meas,
    h.φ_prog, h.φ_vanish, h.φ_int, h.Y_adapted, h.Y_rightCont, h.eqn⟩

end Linear

/-! ### From finite energy to integrable paths -/

/-- **A solution of the linear backward equation with a drift of finite energy has an almost
surely integrable drift.** -/
theorem _root_.MVFBSDEJ.WellPosedness.BrownianPoisson.LinearBSDEJ.toInt {ξ : Ω → ℝ}
    {φ : Ω → ℝ → ℝ} {Y : ℝ → Ω → ℝ} {Z : ℝ → Ω → (Fin d → ℝ)} {U : ℝ → Ω → E → ℝ}
    (h : LinearBSDEJ D ℱ hℱW hℱN T ξ φ Y Z U) : LinearBSDEJInt D ℱ hℱW hℱN T ξ φ Y Z U :=
  .ofLinear (LevyStochCalc.BSDEJ.Linear.LinearBSDEJ.toInt h.toLinear)

/-! ### The forward equation -/

namespace LinearFSDEJInt

variable {ξ₀ ξ₀₁ ξ₀₂ : Ω → ℝ} {b b₁ b₂ : Ω → ℝ → ℝ} {X X₁ X₂ : ℝ → Ω → ℝ}
  {σ σ₁ σ₂ : ℝ → Ω → (Fin d → ℝ)} {γ γ₁ γ₂ : ℝ → Ω → E → ℝ}

/-- A solution of the linear forward equation is jointly measurable in time and sample point. -/
theorem measurable_uncurry (h : LinearFSDEJInt D ℱ hℱW hℱN T ξ₀ b X σ γ) :
    Measurable (Function.uncurry X) :=
  Probability.measurable_uncurry_of_rightContinuous h.X_adapted h.X_rightCont

/-- **Linear combinations of solutions of the linear forward equation**: for real `a, c`,
`aX¹ + cX²` solves the linear forward equation of `LinearFSDEJ` with initial value
`aξ₀¹ + cξ₀²`, drift `ab¹ + cb²`, diffusion vector `aσ¹ + cσ²` and jump integrand `aγ¹ + cγ²`,
when that drift has finite energy on `[0, T]` and that initial value is square integrable. -/
theorem linComb (h₁ : LinearFSDEJInt D ℱ hℱW hℱN T ξ₀₁ b₁ X₁ σ₁ γ₁)
    (h₂ : LinearFSDEJInt D ℱ hℱW hℱN T ξ₀₂ b₂ X₂ σ₂ γ₂) (a c : ℝ)
    (hb : Brownian.Ito.energy P T (fun ω s => a * b₁ ω s + c * b₂ ω s) ≠ ⊤)
    (hξ : MemLp (fun ω => a * ξ₀₁ ω + c * ξ₀₂ ω) 2 P) :
    LinearFSDEJ D ℱ hℱW hℱN T (fun ω => a * ξ₀₁ ω + c * ξ₀₂ ω)
      (fun ω s => a * b₁ ω s + c * b₂ ω s) (fun t ω => a * X₁ t ω + c * X₂ t ω)
      (fun s ω j => a * σ₁ s ω j + c * σ₂ s ω j) (fun s ω e => a * γ₁ s ω e + c * γ₂ s ω e) :=
  .ofLinear (LevyStochCalc.BSDEJ.Linear.LinearFSDEJInt.linComb h₁.toLinear h₂.toLinear a c hb hξ)

/-- **The difference of two solutions of the linear forward equation** solves the linear forward
equation of `LinearFSDEJ` with the differenced initial value, drift, diffusion vector and jump
integrand, when the drift difference has finite energy on `[0, T]` and the initial difference is
square integrable. -/
theorem sub (h₁ : LinearFSDEJInt D ℱ hℱW hℱN T ξ₀₁ b₁ X₁ σ₁ γ₁)
    (h₂ : LinearFSDEJInt D ℱ hℱW hℱN T ξ₀₂ b₂ X₂ σ₂ γ₂)
    (hb : Brownian.Ito.energy P T (fun ω s => b₁ ω s - b₂ ω s) ≠ ⊤)
    (hξ : MemLp (fun ω => ξ₀₁ ω - ξ₀₂ ω) 2 P) :
    LinearFSDEJ D ℱ hℱW hℱN T (fun ω => ξ₀₁ ω - ξ₀₂ ω) (fun ω s => b₁ ω s - b₂ ω s)
      (fun t ω => X₁ t ω - X₂ t ω) (fun s ω j => σ₁ s ω j - σ₂ s ω j)
      (fun s ω e => γ₁ s ω e - γ₂ s ω e) :=
  .ofLinear (LevyStochCalc.BSDEJ.Linear.LinearFSDEJInt.sub h₁.toLinear h₂.toLinear hb hξ)

/-- **The initial difference of two solutions of the linear forward equation is square
integrable** when the drift difference has finite energy on `[0, T]` and the difference at the
horizon is square integrable: by the equation at `T`,
`δξ₀ = δX_T − ∫_0^T δb_s ds − ∫_0^T δσ_s dW_s − ∫_0^T ∫_E δγ_s(e) Ñ(ds, de)`. -/
theorem memLp_initial_sub (h₁ : LinearFSDEJInt D ℱ hℱW hℱN T ξ₀₁ b₁ X₁ σ₁ γ₁)
    (h₂ : LinearFSDEJInt D ℱ hℱW hℱN T ξ₀₂ b₂ X₂ σ₂ γ₂) (hT : 0 ≤ T)
    (hb : Brownian.Ito.energy P T (fun ω s => b₁ ω s - b₂ ω s) ≠ ⊤)
    (hX : MemLp (fun ω => X₁ T ω - X₂ T ω) 2 P) :
    MemLp (fun ω => ξ₀₁ ω - ξ₀₂ ω) 2 P :=
  LevyStochCalc.BSDEJ.Linear.LinearFSDEJInt.memLp_initial_sub h₁.toLinear h₂.toLinear hT hb hX

end LinearFSDEJInt

/-! ### The backward equation -/

namespace LinearBSDEJInt

variable {ξ ξ₁ ξ₂ : Ω → ℝ} {φ φ₁ φ₂ : Ω → ℝ → ℝ} {Y Y₁ Y₂ : ℝ → Ω → ℝ}
  {Z Z₁ Z₂ : ℝ → Ω → (Fin d → ℝ)} {U U₁ U₂ : ℝ → Ω → E → ℝ}

/-- A solution of the linear backward equation is jointly measurable in time and sample point. -/
theorem measurable_uncurry (h : LinearBSDEJInt D ℱ hℱW hℱN T ξ φ Y Z U) :
    Measurable (Function.uncurry Y) :=
  Probability.measurable_uncurry_of_rightContinuous h.Y_adapted h.Y_rightCont

/-- The value of a solution of the linear backward equation at the horizon is its terminal value,
almost surely. -/
theorem ae_eq_terminal (h : LinearBSDEJInt D ℱ hℱW hℱN T ξ φ Y Z U) (hT : 0 ≤ T) :
    Y T =ᵐ[P] ξ :=
  LevyStochCalc.BSDEJ.Linear.LinearBSDEJInt.ae_eq_terminal h.toLinear hT

/-- **Linear combinations of solutions of the linear backward equation**: for real `a, c`,
`(aY¹ + cY², aZ¹ + cZ², aU¹ + cU²)` solves the linear backward equation of `LinearBSDEJ` with
terminal value `aξ¹ + cξ²` and drift `aφ¹ + cφ²`, when that drift has finite energy on `[0, T]`
and that terminal value is square integrable. -/
theorem linComb (h₁ : LinearBSDEJInt D ℱ hℱW hℱN T ξ₁ φ₁ Y₁ Z₁ U₁)
    (h₂ : LinearBSDEJInt D ℱ hℱW hℱN T ξ₂ φ₂ Y₂ Z₂ U₂) (a c : ℝ)
    (hφ : Brownian.Ito.energy P T (fun ω s => a * φ₁ ω s + c * φ₂ ω s) ≠ ⊤)
    (hξ : MemLp (fun ω => a * ξ₁ ω + c * ξ₂ ω) 2 P) :
    LinearBSDEJ D ℱ hℱW hℱN T (fun ω => a * ξ₁ ω + c * ξ₂ ω)
      (fun ω s => a * φ₁ ω s + c * φ₂ ω s) (fun t ω => a * Y₁ t ω + c * Y₂ t ω)
      (fun s ω j => a * Z₁ s ω j + c * Z₂ s ω j) (fun s ω e => a * U₁ s ω e + c * U₂ s ω e) :=
  .ofLinear (LevyStochCalc.BSDEJ.Linear.LinearBSDEJInt.linComb h₁.toLinear h₂.toLinear a c hφ hξ)

/-- **The difference of two solutions of the linear backward equation** solves the linear
backward equation of `LinearBSDEJ` with the differenced terminal value and drift, when the drift
difference has finite energy on `[0, T]` and the terminal difference is square integrable. -/
theorem sub (h₁ : LinearBSDEJInt D ℱ hℱW hℱN T ξ₁ φ₁ Y₁ Z₁ U₁)
    (h₂ : LinearBSDEJInt D ℱ hℱW hℱN T ξ₂ φ₂ Y₂ Z₂ U₂)
    (hφ : Brownian.Ito.energy P T (fun ω s => φ₁ ω s - φ₂ ω s) ≠ ⊤)
    (hξ : MemLp (fun ω => ξ₁ ω - ξ₂ ω) 2 P) :
    LinearBSDEJ D ℱ hℱW hℱN T (fun ω => ξ₁ ω - ξ₂ ω) (fun ω s => φ₁ ω s - φ₂ ω s)
      (fun t ω => Y₁ t ω - Y₂ t ω) (fun s ω j => Z₁ s ω j - Z₂ s ω j)
      (fun s ω e => U₁ s ω e - U₂ s ω e) :=
  .ofLinear (LevyStochCalc.BSDEJ.Linear.LinearBSDEJInt.sub h₁.toLinear h₂.toLinear hφ hξ)

end LinearBSDEJInt

end MVFBSDEJ.WellPosedness.Stability
