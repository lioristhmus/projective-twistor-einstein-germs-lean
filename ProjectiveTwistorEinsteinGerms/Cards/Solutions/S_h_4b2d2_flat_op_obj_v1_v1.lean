module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2d2_flat_op_obj_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2d1_flat_cal_aff_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2c_flat_ops_and_flattener_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block B2d2 (`S_h_4b2d2_flat_op_obj_v1_v1`)

Constructs the flat `Λ = 0` independent operator object `O_flat` from `T_h_4b2d1` (`flatCalAff`),
`T_h_4b2a` (sheaf-local/module toolkit and master intertwiner), and `T_h_4b2c` (`flatPhiOp` and
`flatStraightOp`), proving `IsIndependentOperatorObjectV2 0 O_flat`, `h4HasOrder0SymbolLaw O_flat`,
`h4IsDarbouxCalibratedAffine`, and global `OpIsLocallyStandardModuleAtV2 O_flat x` /
`h4HasOrder0SymbolLawAt O_flat x` for all `x : MPt`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Concrete Flat Definitions (Matching `T_h_4b2d1`, `T_h_4b2c`, `T_h_4b2d2`) -/

private abbrev d2P9Proj (k : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k

private def d2FlatUY (_ : P1P1Chart) : Set P9Pt :=
  {y : P9Pt | ‖y 1‖ < 2 ∧ ‖y 4‖ < 2}

private def d2FlatOY (σ τ : P1P1Chart) : Set P9Pt :=
  {y ∈ d2FlatUY σ |
    (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖y 1‖) ∧
    (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖y 4‖)}

private def d2FlatPhi1 (y : P9Pt) : P9Pt :=
  ![(y 1)⁻¹ * y 0, (y 1)⁻¹, -(y 0) - y 1 * y 2, (y 1)⁻¹ * y 3, y 4]

private def d2FlatPhi2 (y : P9Pt) : P9Pt :=
  ![(y 4)⁻¹ * y 0, y 1, (y 4)⁻¹ * y 2, -(y 0) - y 4 * y 3, (y 4)⁻¹]

private def d2FlatPhiY (σ τ : P1P1Chart) (y : P9Pt) : P9Pt :=
  (if σ.2 = τ.2 then id else d2FlatPhi2) ((if σ.1 = τ.1 then id else d2FlatPhi1) y)

private def d2FlatCY (σ τ : P1P1Chart) (y : P9Pt) : ℂ :=
  (if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹)

private def d2FlatAlphaY (_ : P1P1Chart) (y : P9Pt) : P9Pt →L[ℂ] ℂ :=
  d2P9Proj 0 + y 2 • d2P9Proj 1 + y 3 • d2P9Proj 4

private def d2FlatSgn (σ : P1P1Chart) : ℂ :=
  (if σ.1 then -1 else 1) * (if σ.2 then -1 else 1)

private def d2FlatA (σ τ : P1P1Chart) (y : P9Pt) : ℂ :=
  if σ.1 = τ.1 then
    if σ.2 = τ.2 then 0 else d2FlatSgn σ * y 2
  else
    if σ.2 = τ.2 then d2FlatSgn σ * y 3 else d2FlatSgn σ * (y 0 + y 1 * y 2 + y 4 * y 3)

private def d2FlatSpin (a : Bool) (z : ℂ) : Fin 2 → ℂ :=
  if a then ![z, 1] else ![1, z]

private def d2FlatSpinDeriv (a : Bool) : Fin 2 → ℂ :=
  if a then ![1, 0] else ![0, 1]

private def d2FlatSkyF (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (d2FlatSpin σ.1 q.1) (d2FlatSpin σ.2 q.2) x

private def d2FlatSkyD1 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (d2FlatSpinDeriv σ.1) (d2FlatSpin σ.2 q.2) x

private def d2FlatSkyD2 (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  rayKodModel (d2FlatSpin σ.1 q.1) (d2FlatSpinDeriv σ.2) x

private def d2FlatSkyPt (x : MPt) (σ : P1P1Chart) (q : ℂ × ℂ) : P9Pt :=
  ![d2FlatSkyF x σ q, q.1, -d2FlatSkyD1 x σ q, -d2FlatSkyD2 x σ q, q.2]

private def d2FlatQ (x : MPt) (a b : Bool) (z : ℂ × ℂ) : P1P1Chart × P9Pt :=
  let a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
  let b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
  let q1 : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
  let q2 : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
  ((a', b'), d2FlatSkyPt x (a', b') (q1, q2))

private def d2FlatTau (x : MPt) (_ _ : Bool) (_ : ℂ × ℂ) (σ : P1P1Chart) : ℂ :=
  x (if σ.1 then 1 else 0, if σ.2 then 1 else 0)

private def d2FlatPhiPhase (σ τ : P1P1Chart) : F1PhasePt → F1PhasePt :=
  f1ContactSymplect (d2FlatPhiY σ τ) (d2FlatCY σ τ)

private def d2FlatPhaseDom (σ τ : P1P1Chart) : Set F1PhasePt :=
  {q ∈ f1ConicSector |
    (σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
    (σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))}

private def d2FlatStraightPhase (x : MPt) (σ : P1P1Chart) (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0 + d2FlatSkyF x σ (q.1 1, q.1 2), q.1 1, q.1 2],
   ![q.2 0, q.2 1 - d2FlatSkyD1 x σ (q.1 1, q.1 2) * q.2 0,
     q.2 2 - d2FlatSkyD2 x σ (q.1 1, q.1 2) * q.2 0])

private def d2FlatPhase1 (a : Bool) : ℂ := if a then Complex.I else 1
private def d2FlatPhase2 (b : Bool) : ℂ := if b then -Complex.I else 1

private def d2FlatRootZero (σ τ : P1P1Chart) (q : ℂ × ℂ) : ℂ :=
  (if σ.1 = τ.1 then 1 else (d2FlatPhase1 σ.1 / d2FlatPhase1 τ.1) * (q.1)⁻¹) *
  (if σ.2 = τ.2 then 1 else (d2FlatPhase2 σ.2 / d2FlatPhase2 τ.2) * (q.2)⁻¹)

private def d2FlatUOp (σ : P1P1Chart) : Set F1PhasePt :=
  {q ∈ f1ConicSector | f1PhaseToContact q ∈ d2FlatUY σ}

private def d2FlatOOp (σ τ : P1P1Chart) : Set F1PhasePt :=
  {q ∈ f1ConicSector | f1PhaseToContact q ∈ d2FlatOY σ τ}

private def d2FlatO3Op (i j k : P1P1Chart) : Set F1PhasePt :=
  {q ∈ f1ConicSector | f1PhaseToContact q ∈ d2FlatOY i j ∧
    d2FlatPhiY i j (f1PhaseToContact q) ∈ d2FlatOY j k ∧
    f1PhaseToContact q ∈ d2FlatOY i k}

private def d2FlatO4Op (i j k l : P1P1Chart) : Set F1PhasePt :=
  {q ∈ d2FlatO3Op i j k | q ∈ d2FlatO3Op i k l ∧ q ∈ d2FlatO3Op i j l ∧
    f1ContactSymplect (d2FlatPhiY i j) (d2FlatCY i j) q ∈ d2FlatO3Op j k l}

private def d2FlatU1Log (i j : P1P1Chart) (q : F1PhasePt) : ℂ :=
  d2FlatCY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * d2FlatA i j (f1PhaseToContact q)

private def d2FlatModDom : Set ((ℂ × ℂ) × ℂ) :=
  {pt : (ℂ × ℂ) × ℂ | ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0}

private def d2FlatModOvDom (σ τ : P1P1Chart) : Set ((ℂ × ℂ) × ℂ) :=
  {pt ∈ d2FlatModDom |
    (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖pt.1.1‖) ∧ (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖pt.1.2‖)}

private def d2FlatRootSec (σ τ : P1P1Chart) : OpModSec :=
  fun d q _ => if d = 0 then d2FlatRootZero σ τ q else 0

private def d2FlatPhi1Dq0 : F1ZSym :=
  fun d y p =>
    if d = 1 then -y 0 * y 1 * p 0 + (-(y 1) ^ 2 * p 1)
    else if d = 0 then -(3 / 2 : ℂ) * y 1
    else 0

private def d2FlatPhi2Dq1 : F1ZSym :=
  fun d y p =>
    if d = 1 then -y 0 * y 2 * p 0 + (-(y 2) ^ 2 * p 2)
    else if d = 0 then -(3 / 2 : ℂ) * y 2
    else 0

private def d2BuildFlatObj
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym) :
    IndependentOperatorTuple P1P1Chart where
  UOp := d2FlatUOp
  OOp := d2FlatOOp
  O3Op := d2FlatO3Op
  O4Op := d2FlatO4Op
  phiOp := flatPhiOp
  COp := fun _ _ _ => f1ZOne
  UY := d2FlatUY
  OY := d2FlatOY
  phiY := d2FlatPhiY
  alphaY := d2FlatAlphaY
  cY := d2FlatCY
  u1Torsor := fun i j => f1UnitOfNeg1 (d2FlatU1Log i j)
  u1Shift := d2FlatA
  Q := d2FlatQ
  tau := d2FlatTau
  e0 := 1
  beta0 := 1
  modPatch := id
  modDom := fun _ _ => d2FlatModDom
  modAct := fun x σ P v => h4GermStdModAct (flatStraightOp x σ P) v
  tauMod := fun _ σ τ v =>
    h4GermStdModAct (flatPhiOp σ τ (fun d y p => v d (y 1, y 2) (p 0))) (d2FlatRootSec σ τ)
  rootTrans := fun σ τ _ a b p => d2FlatRootZero σ τ (p1p1Coord (a, b) σ p)
  rootSquareId := fun σ τ _ a b p => (d2FlatRootZero σ τ (p1p1Coord (a, b) σ p)) ^ 2
  baseCanonFactor := fun _ _ _ => 1
  totalCanonCocycle := fun σ τ _ a b p => (d2FlatRootZero σ τ (p1p1Coord (a, b) σ p)) ^ 2
  coneLocSys := fun _ => f1TrivialConeLocalSystem
  coneFrame := fun _ => 1
  skyFrame := fun _ σ _ => d2FlatPhase1 σ.1 * d2FlatPhase2 σ.2

/-! ### Section 2: Basic Phase-Space, Overlap, and Contact Geometry Helpers -/

private lemma d2_f1PhaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext k; fin_cases k <;> simp [f1PhaseToContact, f1ContactToPhase, ht]

private lemma d2_f1PhaseToContact_smul {q : F1PhasePt} (_ : q.2 0 ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext k; fin_cases k <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma d2_f1PhaseToContact_cont : ContinuousOn f1PhaseToContact f1ConicSector := by
  refine continuousOn_pi.mpr fun k => ?_
  fin_cases k
  · exact ((continuous_apply (0 : Fin 3)).comp continuous_fst).continuousOn
  · exact ((continuous_apply (1 : Fin 3)).comp continuous_fst).continuousOn
  · exact ((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousOn.div
      ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn.div
      ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply (2 : Fin 3)).comp continuous_fst).continuousOn

private lemma d2_f1ConicSector_open : IsOpen f1ConicSector :=
  isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)

private lemma d2_flatCY_ne_zero {σ τ : P1P1Chart} {y : P9Pt} (hy : y ∈ d2FlatOY σ τ) :
    d2FlatCY σ τ y ≠ 0 := by
  simp only [d2FlatCY]
  refine mul_ne_zero ?_ ?_
  · split_ifs with h1
    · exact one_ne_zero
    · exact inv_ne_zero fun h => by have := hy.2.1 h1; rw [h, norm_zero] at this; linarith
  · split_ifs with h2
    · exact one_ne_zero
    · exact inv_ne_zero fun h => by have := hy.2.2 h2; rw [h, norm_zero] at this; linarith

private lemma d2_flatPhiPhase_mem_conic {σ τ : P1P1Chart} {q : F1PhasePt}
    (hq : q ∈ d2FlatOOp σ τ) : d2FlatPhiPhase σ τ q ∈ f1ConicSector := by
  change ((d2FlatCY σ τ (f1PhaseToContact q))⁻¹ * q.2 0) ≠ 0
  exact mul_ne_zero (inv_ne_zero (d2_flatCY_ne_zero hq.2)) hq.1

private lemma d2_f1PhaseToContact_flatPhiPhase {σ τ : P1P1Chart} {q : F1PhasePt}
    (hq : q ∈ d2FlatOOp σ τ) :
    f1PhaseToContact (d2FlatPhiPhase σ τ q) = d2FlatPhiY σ τ (f1PhaseToContact q) :=
  d2_f1PhaseToContact_contactToPhase _ (d2_flatPhiPhase_mem_conic hq)

private lemma d2_flatPhiPhase_hom {σ τ : P1P1Chart} {q : F1PhasePt} (hp0 : q.2 0 ≠ 0)
    {c : ℂ} (hc : c ≠ 0) :
    d2FlatPhiPhase σ τ (q.1, c • q.2) = ((d2FlatPhiPhase σ τ q).1, c • (d2FlatPhiPhase σ τ q).2) := by
  simp only [d2FlatPhiPhase, f1ContactSymplect, d2_f1PhaseToContact_smul hp0 hc,
    f1ContactToPhase, Pi.smul_apply, smul_eq_mul]
  ext i <;> fin_cases i <;> simp <;> ring

private lemma d2_flatPhiPhase_cont (σ τ : P1P1Chart) :
    ContinuousOn (d2FlatPhiPhase σ τ) (d2FlatOOp σ τ) := by
  have h1ne : ∀ q ∈ d2FlatOOp σ τ, σ.1 ≠ τ.1 → q.1 1 ≠ 0 := fun q hq h1 h => by
    have := hq.2.2.1 h1; simp [f1PhaseToContact, h] at this; linarith
  have h2ne : ∀ q ∈ d2FlatOOp σ τ, σ.2 ≠ τ.2 → q.1 2 ≠ 0 := fun q hq h2 h => by
    have := hq.2.2.2 h2; simp [f1PhaseToContact, h] at this; linarith
  have hPhi1Cont : ContinuousOn d2FlatPhi1 {y : P9Pt | y 1 ≠ 0} := by
    refine continuousOn_pi.mpr fun k => ?_
    fin_cases k
    · exact (((continuous_apply 1).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 0).continuousOn)
    · exact (continuous_apply 1).continuousOn.inv₀ fun _ h => h
    · exact ((continuous_apply 0).neg.sub ((continuous_apply 1).mul (continuous_apply 2))).continuousOn
    · exact (((continuous_apply 1).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 3).continuousOn)
    · exact (continuous_apply 4).continuousOn
  have hPhi2Cont : ContinuousOn d2FlatPhi2 {y : P9Pt | y 4 ≠ 0} := by
    refine continuousOn_pi.mpr fun k => ?_
    fin_cases k
    · exact (((continuous_apply 4).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 0).continuousOn)
    · exact (continuous_apply 1).continuousOn
    · exact (((continuous_apply 4).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 2).continuousOn)
    · exact ((continuous_apply 0).neg.sub ((continuous_apply 4).mul (continuous_apply 3))).continuousOn
    · exact (continuous_apply 4).continuousOn.inv₀ fun _ h => h
  have hPhiYCont : ContinuousOn (fun q => d2FlatPhiY σ τ (f1PhaseToContact q)) (d2FlatOOp σ τ) := by
    have hstep1 : ContinuousOn (fun q => (if σ.1 = τ.1 then id else d2FlatPhi1) (f1PhaseToContact q))
        (d2FlatOOp σ τ) := by
      by_cases h1 : σ.1 = τ.1
      · simp only [h1, ↓reduceIte, id_eq]; exact d2_f1PhaseToContact_cont.mono fun _ h => h.1
      · simp only [h1, ↓reduceIte]
        exact hPhi1Cont.comp (d2_f1PhaseToContact_cont.mono fun _ h => h.1)
          fun q hq => by simpa [f1PhaseToContact] using h1ne q hq h1
    by_cases h2 : σ.2 = τ.2
    · simpa [d2FlatPhiY, h2] using hstep1
    · simp only [d2FlatPhiY, h2, ↓reduceIte]
      refine hPhi2Cont.comp hstep1 fun q hq => ?_
      by_cases h1 : σ.1 = τ.1 <;> simpa [h1, d2FlatPhi1, f1PhaseToContact] using h2ne q hq h2
  have hCYCont : ContinuousOn (fun q => d2FlatCY σ τ (f1PhaseToContact q)) (d2FlatOOp σ τ) := by
    have hc1 : ContinuousOn (fun q : F1PhasePt => if σ.1 = τ.1 then (1 : ℂ) else (q.1 1)⁻¹) (d2FlatOOp σ τ) := by
      by_cases h1 : σ.1 = τ.1
      · simp only [h1, ↓reduceIte]; exact continuousOn_const
      · simp only [h1, ↓reduceIte]
        exact ((continuous_apply 1).comp continuous_fst).continuousOn.inv₀ fun q hq => h1ne q hq h1
    have hc2 : ContinuousOn (fun q : F1PhasePt => if σ.2 = τ.2 then (1 : ℂ) else (q.1 2)⁻¹) (d2FlatOOp σ τ) := by
      by_cases h2 : σ.2 = τ.2
      · simp only [h2, ↓reduceIte]; exact continuousOn_const
      · simp only [h2, ↓reduceIte]
        exact ((continuous_apply 2).comp continuous_fst).continuousOn.inv₀ fun q hq => h2ne q hq h2
    have hCYeq : (fun q => d2FlatCY σ τ (f1PhaseToContact q)) =
        (fun q => (if σ.1 = τ.1 then (1 : ℂ) else (q.1 1)⁻¹) * (if σ.2 = τ.2 then (1 : ℂ) else (q.1 2)⁻¹)) := by
      funext q; simp [d2FlatCY, f1PhaseToContact]
    rw [hCYeq]; exact hc1.mul hc2
  have htCont : ContinuousOn (fun q => (d2FlatCY σ τ (f1PhaseToContact q))⁻¹ * q.2 0) (d2FlatOOp σ τ) :=
    (hCYCont.inv₀ fun q hq => d2_flatCY_ne_zero hq.2).mul ((continuous_apply 0).comp continuous_snd).continuousOn
  refine (continuousOn_pi.mpr fun k => ?_).prodMk (continuousOn_pi.mpr fun k => ?_)
  · fin_cases k
    · exact (continuous_apply (0 : Fin 5)).comp_continuousOn hPhiYCont
    · exact (continuous_apply (1 : Fin 5)).comp_continuousOn hPhiYCont
    · exact (continuous_apply (4 : Fin 5)).comp_continuousOn hPhiYCont
  · fin_cases k
    · exact htCont
    · exact htCont.mul ((continuous_apply (2 : Fin 5)).comp_continuousOn hPhiYCont)
    · exact htCont.mul ((continuous_apply (3 : Fin 5)).comp_continuousOn hPhiYCont)

private lemma d2_flatPhiPhase_lift_zero (σ τ : P1P1Chart) (q : ℂ × ℂ) (t : ℂ) :
    d2FlatPhiPhase σ τ (![0, q.1, q.2], ![t, 0, 0]) =
      (![0, (p1p1Coord σ τ q).1, (p1p1Coord σ τ q).2],
       ![((if σ.1 = τ.1 then (1 : ℂ) else q.1) * (if σ.2 = τ.2 then (1 : ℂ) else q.2)) * t, 0, 0]) := by
  ext idx <;> fin_cases idx <;>
    by_cases h1 : σ.1 = τ.1 <;> by_cases h2 : σ.2 = τ.2 <;>
    simp [d2FlatPhiPhase, f1ContactSymplect, f1ContactToPhase, f1PhaseToContact,
      d2FlatPhiY, d2FlatPhi1, d2FlatPhi2, d2FlatCY, p1p1Coord, p1FactorCoord, h1, h2,
      inv_inv, mul_assoc, mul_left_comm]

private lemma d2_h3Tube_open_conic {V : Set H3ModQ} {rZ rTh : ℝ} (hVo : IsOpen V) :
    IsOpen (h3Tube V rZ rTh) ∧ f1IsConic (h3Tube V rZ rTh) := by
  have hBaseCont : Continuous h3BaseQ := continuous_pi fun i => by
    fin_cases i
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst
  have hDiv1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) f1ConicSector :=
    (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousOn.div
      ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)).norm
  have hDiv2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) f1ConicSector :=
    (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn.div
      ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousOn (fun _ h => h)).norm
  have hOpen1 : IsOpen (f1ConicSector ∩ {q : F1PhasePt | ‖q.2 1 / q.2 0‖ < rTh}) :=
    hDiv1.isOpen_inter_preimage d2_f1ConicSector_open isOpen_Iio
  have hOpen2 : IsOpen (f1ConicSector ∩ {q : F1PhasePt | ‖q.2 2 / q.2 0‖ < rTh}) :=
    hDiv2.isOpen_inter_preimage d2_f1ConicSector_open isOpen_Iio
  have hEq : h3Tube V rZ rTh =
      ((f1ConicSector ∩ {q : F1PhasePt | ‖q.2 1 / q.2 0‖ < rTh}) ∩
       (f1ConicSector ∩ {q : F1PhasePt | ‖q.2 2 / q.2 0‖ < rTh})) ∩
      (h3BaseQ ⁻¹' V ∩ {q : F1PhasePt | ‖q.1 0‖ < rZ}) := by
    ext q; simp [h3Tube]; tauto
  refine ⟨?_, fun q hq c hc => ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
      by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1,
      by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2⟩⟩
  rw [hEq]
  exact (hOpen1.inter hOpen2).inter
    ((hVo.preimage hBaseCont).inter
      (isOpen_lt ((continuous_apply (0 : Fin 3)).comp continuous_fst).norm continuous_const))

private lemma d2_flatPhaseDom_open (σ τ : P1P1Chart) : IsOpen (d2FlatPhaseDom σ τ) := by
  have h1 : IsOpen {q : F1PhasePt | σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)} := by
    by_cases hc : σ.1 = τ.1
    · simp [hc]
    · simp only [hc, false_or]
      exact (isOpen_lt continuous_const ((continuous_apply (1 : Fin 3)).comp continuous_fst).norm).inter
        (isOpen_lt ((continuous_apply (1 : Fin 3)).comp continuous_fst).norm continuous_const)
  have h2 : IsOpen {q : F1PhasePt | σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2)} := by
    by_cases hc : σ.2 = τ.2
    · simp [hc]
    · simp only [hc, false_or]
      exact (isOpen_lt continuous_const ((continuous_apply (2 : Fin 3)).comp continuous_fst).norm).inter
        (isOpen_lt ((continuous_apply (2 : Fin 3)).comp continuous_fst).norm continuous_const)
  exact d2_f1ConicSector_open.inter (h1.inter h2)

private lemma d2_flatModOvDom_open (σ τ : P1P1Chart) : IsOpen (d2FlatModOvDom σ τ) := by
  have h1 : IsOpen {pt : (ℂ × ℂ) × ℂ | σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖pt.1.1‖} := by
    by_cases hc : σ.1 = τ.1
    · simp [hc]
    · simp [hc]; exact isOpen_lt continuous_const (continuous_fst.comp continuous_fst).norm
  have h2 : IsOpen {pt : (ℂ × ℂ) × ℂ | σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖pt.1.2‖} := by
    by_cases hc : σ.2 = τ.2
    · simp [hc]
    · simp [hc]; exact isOpen_lt continuous_const (continuous_snd.comp continuous_fst).norm
  exact ((isOpen_lt (continuous_fst.comp continuous_fst).norm continuous_const).inter
    ((isOpen_lt (continuous_snd.comp continuous_fst).norm continuous_const).inter
     (isOpen_ne.preimage continuous_snd))).inter (h1.inter h2)

private lemma d2_flatDomains_open_conic (hD1 : T_h_4b2d1_flat_cal_aff_v1) :
    (∀ i, IsOpen (d2FlatUOp i) ∧ f1IsConic (d2FlatUOp i)) ∧
    (∀ i j, IsOpen (d2FlatOOp i j) ∧ f1IsConic (d2FlatOOp i j) ∧ d2FlatOOp i j ⊆ d2FlatUOp i ∧
      d2FlatOOp i j ⊆ d2FlatPhaseDom i j) ∧
    (∀ i j k, IsOpen (d2FlatO3Op i j k) ∧ f1IsConic (d2FlatO3Op i j k) ∧
      d2FlatO3Op i j k ⊆ d2FlatOOp i j ∧ d2FlatO3Op i j k ⊆ d2FlatOOp i k) ∧
    (∀ i j k l, IsOpen (d2FlatO4Op i j k l) ∧ f1IsConic (d2FlatO4Op i j k l) ∧
      d2FlatO4Op i j k l ⊆ d2FlatO3Op i j k ∧ d2FlatO4Op i j k l ⊆ d2FlatO3Op i k l ∧
      d2FlatO4Op i j k l ⊆ d2FlatO3Op i j l) := by
  have hAt := hD1.1.1.1
  have hU_o : ∀ i, IsOpen (d2FlatUOp i) := fun i =>
    d2_f1PhaseToContact_cont.isOpen_inter_preimage d2_f1ConicSector_open (hAt.1 i)
  have hU_c : ∀ i, f1IsConic (d2FlatUOp i) := fun i q hq c hc =>
    ⟨mul_ne_zero hc hq.1, by rw [d2_f1PhaseToContact_smul hq.1 hc]; exact hq.2⟩
  have hO_o : ∀ i j, IsOpen (d2FlatOOp i j) := fun i j =>
    d2_f1PhaseToContact_cont.isOpen_inter_preimage d2_f1ConicSector_open (hAt.2.1 i j).1
  have hO_c : ∀ i j, f1IsConic (d2FlatOOp i j) := fun i j q hq c hc =>
    ⟨mul_ne_zero hc hq.1, by rw [d2_f1PhaseToContact_smul hq.1 hc]; exact hq.2⟩
  have hO3_o : ∀ i j k, IsOpen (d2FlatO3Op i j k) := fun i j k => by
    have h1 : d2FlatO3Op i j k =
        (d2FlatOOp i j ∩ d2FlatOOp i k) ∩ (d2FlatPhiPhase i j ⁻¹' d2FlatOOp j k) := by
      ext q; constructor
      · rintro ⟨hp0, hij, hjk, hik⟩
        refine ⟨⟨⟨hp0, hij⟩, ⟨hp0, hik⟩⟩, ?_⟩
        exact ⟨d2_flatPhiPhase_mem_conic ⟨hp0, hij⟩,
          by rwa [d2_f1PhaseToContact_flatPhiPhase ⟨hp0, hij⟩]⟩
      · rintro ⟨⟨⟨hp0, hij⟩, ⟨_, hik⟩⟩, hmem⟩
        refine ⟨hp0, hij, ?_, hik⟩
        simpa [d2_f1PhaseToContact_flatPhiPhase ⟨hp0, hij⟩] using hmem.2
    rw [h1]
    exact (d2_flatPhiPhase_cont i j |>.mono Set.inter_subset_left).isOpen_inter_preimage
      ((hO_o i j).inter (hO_o i k)) (hO_o j k)
  have hO3_c : ∀ i j k, f1IsConic (d2FlatO3Op i j k) := fun i j k q hq c hc =>
    ⟨mul_ne_zero hc hq.1, by rw [d2_f1PhaseToContact_smul hq.1 hc]; exact hq.2.1,
      by rw [d2_f1PhaseToContact_smul hq.1 hc]; exact hq.2.2.1,
      by rw [d2_f1PhaseToContact_smul hq.1 hc]; exact hq.2.2.2⟩
  have hO4_o : ∀ i j k l, IsOpen (d2FlatO4Op i j k l) := fun i j k l => by
    have h1 : d2FlatO4Op i j k l =
        ((d2FlatO3Op i j k ∩ d2FlatO3Op i k l) ∩ d2FlatO3Op i j l) ∩
          (d2FlatPhiPhase i j ⁻¹' d2FlatO3Op j k l) := by
      ext q; simp [d2FlatO4Op, d2FlatPhiPhase]; tauto
    rw [h1]
    have hsub : (d2FlatO3Op i j k ∩ d2FlatO3Op i k l) ∩ d2FlatO3Op i j l ⊆ d2FlatOOp i j :=
      fun _ h => ⟨h.1.1.1, h.1.1.2.1⟩
    exact (d2_flatPhiPhase_cont i j |>.mono hsub).isOpen_inter_preimage
      (((hO3_o i j k).inter (hO3_o i k l)).inter (hO3_o i j l)) (hO3_o j k l)
  have hO4_c : ∀ i j k l, f1IsConic (d2FlatO4Op i j k l) := fun i j k l q hq c hc =>
    ⟨hO3_c i j k q hq.1 c hc, hO3_c i k l q hq.2.1 c hc, hO3_c i j l q hq.2.2.1 c hc, by
      change d2FlatPhiPhase i j (q.1, c • q.2) ∈ d2FlatO3Op j k l
      rw [d2_flatPhiPhase_hom hq.1.1 hc]
      exact hO3_c j k l _ hq.2.2.2 c hc⟩
  refine ⟨fun i => ⟨hU_o i, hU_c i⟩, fun i j => ⟨hO_o i j, hO_c i j,
    fun q hq => ⟨hq.1, hq.2.1⟩, fun q hq => ⟨hq.1, ?_, ?_⟩⟩,
    fun i j k => ⟨hO3_o i j k, hO3_c i j k, fun _ h => ⟨h.1, h.2.1⟩, fun _ h => ⟨h.1, h.2.2.2⟩⟩,
    fun i j k l => ⟨hO4_o i j k l, hO4_c i j k l, fun _ h => h.1, fun _ h => h.2.1, fun _ h => h.2.2.1⟩⟩
  · by_cases h1 : i.1 = j.1
    · exact Or.inl h1
    · exact Or.inr ⟨by simpa [f1PhaseToContact] using hq.2.2.1 h1, by simpa [f1PhaseToContact] using hq.2.1.1⟩
  · by_cases h2 : i.2 = j.2
    · exact Or.inl h2
    · exact Or.inr ⟨by simpa [f1PhaseToContact] using hq.2.2.2 h2, by simpa [f1PhaseToContact] using hq.2.1.2⟩

/-! ### Section 3: `u1Torsor` Analyticity and `f1ModFNeg2` Cocycle -/

private lemma d2_f1ZProd_firstUnit_modFNeg2 {U : Set F1PhasePt} (hUo : IsOpen U)
    {P Q : F1ZSym} (hP0 : ∀ q ∈ U, P 0 q.1 q.2 = 1) (hQ0 : ∀ q ∈ U, Q 0 q.1 q.2 = 1) :
    ∀ q ∈ U, f1ZProd 0 0 P Q 0 q.1 q.2 = 1 ∧
      f1ZProd 0 0 P Q (-1) q.1 q.2 = P (-1) q.1 q.2 + Q (-1) q.1 q.2 := by
  intro q hq
  have hDP0 : ∀ i : Fin 3, f1DP i (f1Piece (f1ToDrop 0 P) 0) q = 0 := fun i => by
    have hev : f1Piece (f1ToDrop 0 P) 0 =ᶠ[𝓝 q] (fun _ => (1 : ℂ)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, fun w hw => by
        simpa [f1Piece, f1ToDrop] using hP0 w hw⟩
    simp [f1DP, hev.fderiv_eq]
  constructor
  · simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece,
      f1ToDrop, hP0 q hq, hQ0 q hq]
  · have h1 : f1ZProd 0 0 P Q (-1) q.1 q.2 = f1DropProd (f1ToDrop 0 P) (f1ToDrop 0 Q) 1 q.1 q.2 := by
      simp [f1ZProd, f1OfDrop]
    rw [h1]
    have h0 := hDP0 0; have h1' := hDP0 1; have h2 := hDP0 2
    simp only [f1DropProd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, show 1 - 0 = 1 by rfl, f1MultiSum, f1MultiFact,
      f1IterP, f1IterY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Function.iterate_zero, Function.iterate_one, id_eq,
      Prod.mk.eta, Nat.factorial_zero, Nat.factorial_one, mul_one, one_mul, h0, h1', h2]
    simp only [f1Piece, f1ToDrop, Nat.cast_zero, sub_zero, Nat.cast_one, zero_sub, inv_one,
      hP0 q hq, hQ0 q hq]
    ring

private lemma d2_flatU1Log_ana (i j : P1P1Chart) :
    AnalyticOnNhd ℂ (d2FlatU1Log i j) (d2FlatOOp i j) ∧
    f1IsHomog (-1) (d2FlatOOp i j) (d2FlatU1Log i j) := by
  have h1ne : ∀ q ∈ d2FlatOOp i j, i.1 ≠ j.1 → q.1 1 ≠ 0 := fun q hq h1 h => by
    have := hq.2.2.1 h1; simp [f1PhaseToContact, h] at this; linarith
  have h2ne : ∀ q ∈ d2FlatOOp i j, i.2 ≠ j.2 → q.1 2 ≠ 0 := fun q hq h2 h => by
    have := hq.2.2.2 h2; simp [f1PhaseToContact, h] at this; linarith
  refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
  · have hy0 : AnalyticAt ℂ (fun w : F1PhasePt => w.1 0) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    have hy1 : AnalyticAt ℂ (fun w : F1PhasePt => w.1 1) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    have hy2 : AnalyticAt ℂ (fun w : F1PhasePt => w.1 2) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    have hp0 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 0) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have hp1 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 1) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have hp2 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 2) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have hc1 : AnalyticAt ℂ (fun w : F1PhasePt => if i.1 = j.1 then (1 : ℂ) else (w.1 1)⁻¹) q := by
      by_cases h1 : i.1 = j.1
      · simp only [h1, ↓reduceIte]; exact analyticAt_const
      · simp only [h1, ↓reduceIte]; exact hy1.inv (h1ne q hq h1)
    have hc2 : AnalyticAt ℂ (fun w : F1PhasePt => if i.2 = j.2 then (1 : ℂ) else (w.1 2)⁻¹) q := by
      by_cases h2 : i.2 = j.2
      · simp only [h2, ↓reduceIte]; exact analyticAt_const
      · simp only [h2, ↓reduceIte]; exact hy2.inv (h2ne q hq h2)
    have hA : AnalyticAt ℂ (fun w : F1PhasePt => d2FlatA i j (f1PhaseToContact w)) q := by
      unfold d2FlatA f1PhaseToContact
      split_ifs
      · exact analyticAt_const
      · exact analyticAt_const.mul (hp1.div hp0 hq.1)
      · exact analyticAt_const.mul (hp2.div hp0 hq.1)
      · exact analyticAt_const.mul ((hy0.add (hy1.mul (hp1.div hp0 hq.1))).add (hy2.mul (hp2.div hp0 hq.1)))
    have hfun : d2FlatU1Log i j = fun w : F1PhasePt =>
        ((if i.1 = j.1 then (1 : ℂ) else (w.1 1)⁻¹) * (if i.2 = j.2 then (1 : ℂ) else (w.1 2)⁻¹)) *
          (w.2 0)⁻¹ * d2FlatA i j (f1PhaseToContact w) := by
      funext w; simp [d2FlatU1Log, d2FlatCY, f1PhaseToContact]
    rw [hfun]
    exact ((hc1.mul hc2).mul (hp0.inv hq.1)).mul hA
  · simp only [d2FlatU1Log, d2_f1PhaseToContact_smul hq.1 hc, Pi.smul_apply, smul_eq_mul,
      zpow_neg_one, mul_inv]
    ring

private lemma d2_flatU1Torsor_spec (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    {flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym}
    (hPhiSheaf : ∀ σ τ, f1IsSheafLocalOpMap f1ConicSector (d2FlatPhaseDom σ τ) (flatPhiOp σ τ) (d2FlatPhiPhase σ τ)) :
    (∀ i j,
      f1ZIsAnalytic 0 (d2FlatOOp i j) (f1UnitOfNeg1 (d2FlatU1Log i j)) ∧
      f1FirstUnitClass (d2FlatOOp i j) (f1UnitOfNeg1 (d2FlatU1Log i j)) ∧
      ∀ q ∈ d2FlatOOp i j,
        f1UnitLog (f1UnitOfNeg1 (d2FlatU1Log i j)) q =
          d2FlatCY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * d2FlatA i j (f1PhaseToContact q)) ∧
    (∀ i, f1ModFNeg2 (d2FlatOOp i i) (f1UnitOfNeg1 (d2FlatU1Log i i)) f1ZOne) ∧
    (∀ i j k,
      f1ModFNeg2 (d2FlatO3Op i j k) (f1UnitOfNeg1 (d2FlatU1Log i k))
        (f1ZProd 0 0 (flatPhiOp i j (f1UnitOfNeg1 (d2FlatU1Log j k))) (f1UnitOfNeg1 (d2FlatU1Log i j)))) := by
  have hDom := d2_flatDomains_open_conic hD1
  have hNeg1Ana : ∀ i j,
      let N : F1ZSym := fun d y p => if d = -1 then d2FlatU1Log i j (y, p) else 0
      f1ZIsAnalytic (-1) (d2FlatOOp i j) N := fun i j => by
    have hlog := d2_flatU1Log_ana i j
    refine ⟨fun d hd _ _ => by simp [show d ≠ -1 by omega],
      (hDom.2.1 i j).1, (hDom.2.1 i j).2.1, fun r => ?_, fun K hK hKs => ?_⟩
    · cases r with
      | zero =>
          have h0 : f1Piece (f1ToDrop (-1) (fun d y p => if d = -1 then d2FlatU1Log i j (y, p) else 0)) 0 =
              d2FlatU1Log i j := by funext w; simp [f1Piece, f1ToDrop]
          rw [h0]; exact hlog
      | succ r =>
          have hz : f1Piece (f1ToDrop (-1) (fun d y p => if d = -1 then d2FlatU1Log i j (y, p) else 0)) (r + 1) =
              fun _ => 0 := by
            funext w
            simp only [f1Piece, f1ToDrop, Nat.cast_add, Nat.cast_one,
              show (-1 : ℤ) - ((r : ℤ) + 1) ≠ -1 by omega, ↓reduceIte]
          rw [hz]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hlog.1.continuousOn.mono hKs)
      refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
      cases r with
      | zero => simpa [f1ToDrop] using le_trans (hM q hq) (le_max_left M 0)
      | succ r =>
          have hz : f1ToDrop (-1) (fun d y p => if d = -1 then d2FlatU1Log i j (y, p) else 0) (r + 1) q.1 q.2 = 0 := by
            simp only [f1ToDrop, Nat.cast_add, Nat.cast_one,
              show (-1 : ℤ) - ((r : ℤ) + 1) ≠ -1 by omega, ↓reduceIte]
          rw [hz, norm_zero]; positivity
  have hU1Ana : ∀ i j, f1ZIsAnalytic 0 (d2FlatOOp i j) (f1UnitOfNeg1 (d2FlatU1Log i j)) := fun i j => by
    have hlog := d2_flatU1Log_ana i j
    refine ⟨fun d hd _ _ => by simp [f1UnitOfNeg1, show d ≠ 0 by omega, show d ≠ -1 by omega],
      (hDom.2.1 i j).1, (hDom.2.1 i j).2.1, fun r => ?_, fun K hK hKs => ?_⟩
    · match r with
      | 0 =>
          have h0 : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 (d2FlatU1Log i j))) 0 = fun _ => 1 := by
            funext w; simp [f1Piece, f1ToDrop, f1UnitOfNeg1]
          rw [h0]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
      | 1 =>
          have h1 : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 (d2FlatU1Log i j))) 1 = d2FlatU1Log i j := by
            funext w; simp [f1Piece, f1ToDrop, f1UnitOfNeg1]
          rw [h1]; exact hlog
      | r + 2 =>
          have hz : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 (d2FlatU1Log i j))) (r + 2) = fun _ => 0 := by
            funext w
            simp only [f1Piece, f1ToDrop, f1UnitOfNeg1, Nat.cast_add, Nat.cast_ofNat,
              show (0 : ℤ) - ((r : ℤ) + 2) ≠ 0 by omega,
              show (0 : ℤ) - ((r : ℤ) + 2) ≠ -1 by omega, ↓reduceIte]
          rw [hz]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
    · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hlog.1.continuousOn.mono hKs)
      refine ⟨max M 1, 1, by positivity, zero_lt_one, fun r q hq => ?_⟩
      match r with
      | 0 => simp [f1ToDrop, f1UnitOfNeg1]
      | 1 => simpa [f1ToDrop, f1UnitOfNeg1] using le_trans (hM q hq) (le_max_left M 1)
      | r + 2 =>
          have hz : f1ToDrop 0 (f1UnitOfNeg1 (d2FlatU1Log i j)) (r + 2) q.1 q.2 = 0 := by
            simp only [f1ToDrop, f1UnitOfNeg1, Nat.cast_add, Nat.cast_ofNat,
              show (0 : ℤ) - ((r : ℤ) + 2) ≠ 0 by omega,
              show (0 : ℤ) - ((r : ℤ) + 2) ≠ -1 by omega, ↓reduceIte]
          rw [hz, norm_zero]; positivity
  refine ⟨fun i j => ⟨hU1Ana i j,
      ⟨fun d hd _ _ => by simp [f1UnitOfNeg1, show d ≠ 0 by omega, show d ≠ -1 by omega],
       fun _ _ => by simp [f1UnitOfNeg1]⟩,
      fun _ _ => by simp [f1UnitLog, f1Principal, f1UnitOfNeg1, d2FlatU1Log]⟩,
    fun i => ⟨fun _ _ => by simp [f1UnitOfNeg1, f1ZOne, f1OfDrop, f1DropOne],
      fun q _ => by simp [f1UnitOfNeg1, d2FlatU1Log, d2FlatA, f1ZOne, f1OfDrop, f1DropOne]⟩,
    fun i j k => ?_⟩
  set Njk : F1ZSym := fun d y p => if d = -1 then d2FlatU1Log j k (y, p) else 0
  have hSplit : f1ZEqOn (d2FlatOOp j k) (f1UnitOfNeg1 (d2FlatU1Log j k)) (f1ZAdd f1ZOne Njk) := by
    intro d q _
    by_cases h0 : d = 0
    · subst h0; simp [f1UnitOfNeg1, f1ZAdd, f1ZOne, f1OfDrop, f1DropOne, Njk]
    · by_cases h1 : d = -1
      · subst h1; simp [f1UnitOfNeg1, f1ZAdd, f1ZOne, f1OfDrop, f1DropOne, Njk]
      · simp [f1UnitOfNeg1, f1ZAdd, f1ZOne, f1OfDrop, f1DropOne, Njk, h0, h1]
        intro hle; omega
  have hMaps : Set.MapsTo (d2FlatPhiPhase i j) (d2FlatO3Op i j k) (d2FlatOOp j k) := fun q hq =>
    ⟨d2_flatPhiPhase_mem_conic ⟨hq.1, hq.2.1⟩,
      by rw [d2_f1PhaseToContact_flatPhiPhase ⟨hq.1, hq.2.1⟩]; exact hq.2.2.1⟩
  have hLoc := hPhiSheaf i j (d2FlatOOp j k) (d2FlatO3Op i j k)
    (hDom.2.1 j k).1 (hDom.2.1 j k).2.1 (fun _ h => h.1)
    (hDom.2.2.1 i j k).1 (hDom.2.2.1 i j k).2.1 ((hDom.2.2.1 i j k).2.2.1.trans (hDom.2.1 i j).2.2.2) hMaps
  have hNjk_img := hLoc.2.2.2.2.1 (-1) Njk (hNeg1Ana j k)
  have hPhiU1_eq : f1ZEqOn (d2FlatO3Op i j k) (flatPhiOp i j (f1UnitOfNeg1 (d2FlatU1Log j k)))
      (f1ZAdd f1ZOne (flatPhiOp i j Njk)) := by
    intro d q hq
    have h1 := hLoc.1 _ _ hSplit d q hq
    have h2 := hLoc.2.2.1 f1ZOne Njk d q hq
    have h3 := hLoc.2.1 d q hq
    exact h1.trans (h2.trans (by simp [f1ZAdd, h3]))
  have hP0 : ∀ q ∈ d2FlatO3Op i j k, flatPhiOp i j (f1UnitOfNeg1 (d2FlatU1Log j k)) 0 q.1 q.2 = 1 := fun q hq => by
    rw [hPhiU1_eq 0 q hq]
    have hzero : flatPhiOp i j Njk 0 q.1 q.2 = 0 := hNjk_img.1.1 0 (by omega) q hq
    simp [f1ZAdd, f1ZOne, f1OfDrop, f1DropOne, hzero]
  have hPneg1 : ∀ q ∈ d2FlatO3Op i j k,
      flatPhiOp i j (f1UnitOfNeg1 (d2FlatU1Log j k)) (-1) q.1 q.2 =
        d2FlatU1Log j k (d2FlatPhiPhase i j q) := fun q hq => by
    rw [hPhiU1_eq (-1) q hq]
    have hprin : flatPhiOp i j Njk (-1) q.1 q.2 = d2FlatU1Log j k (d2FlatPhiPhase i j q) := by
      simpa [f1Principal, Njk] using hNjk_img.2 q hq
    simp [f1ZAdd, f1ZOne, f1OfDrop, f1DropOne, hprin]
  have hQ0 : ∀ q ∈ d2FlatO3Op i j k, f1UnitOfNeg1 (d2FlatU1Log i j) 0 q.1 q.2 = 1 := fun _ _ => by
    simp [f1UnitOfNeg1]
  have hProd := d2_f1ZProd_firstUnit_modFNeg2 (hDom.2.2.1 i j k).1 hP0 hQ0
  refine ⟨fun q hq => by rw [(hProd q hq).1]; simp [f1UnitOfNeg1], fun q hq => ?_⟩
  rw [(hProd q hq).2, hPneg1 q hq]
  simp only [f1UnitOfNeg1, show (-1 : ℤ) ≠ 0 by omega, ↓reduceIte]
  have hy := f1PhaseToContact q
  have hTo : d2FlatA i k (f1PhaseToContact q) =
      d2FlatA j k (d2FlatPhiY i j (f1PhaseToContact q)) +
        (d2FlatCY j k (d2FlatPhiY i j (f1PhaseToContact q)))⁻¹ * d2FlatA i j (f1PhaseToContact q) :=
    hD1.1.2.2.2.1.2.2 i j k (f1PhaseToContact q) hq.2.1 hq.2.2.1
  have hCyc : d2FlatCY j k (d2FlatPhiY i j (f1PhaseToContact q)) * d2FlatCY i j (f1PhaseToContact q) =
      d2FlatCY i k (f1PhaseToContact q) :=
    hD1.1.1.2.1.1.2.2 i j k (f1PhaseToContact q) hq.2.1 hq.2.2.1
  have hcjk_ne : d2FlatCY j k (d2FlatPhiY i j (f1PhaseToContact q)) ≠ 0 := d2_flatCY_ne_zero hq.2.2.1
  have hcij_ne : d2FlatCY i j (f1PhaseToContact q) ≠ 0 := d2_flatCY_ne_zero hq.2.1
  have hphi_c : f1PhaseToContact (d2FlatPhiPhase i j q) = d2FlatPhiY i j (f1PhaseToContact q) :=
    d2_f1PhaseToContact_flatPhiPhase ⟨hq.1, hq.2.1⟩
  have hphi_p0 : (d2FlatPhiPhase i j q).2 0 = (d2FlatCY i j (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
  simp only [d2FlatU1Log, Prod.mk.eta, hphi_c, hphi_p0]
  rw [← hCyc, hTo]
  field_simp [hcjk_ne, hcij_ne, hq.1]

/-! ### Section 4: Universal 5-Operator `h3Act` Annihilation Engine -/

private def d2SimpleOp (c0 c1 c2 b : ℂ × ℂ → ℂ) : F1ZSym :=
  fun d y p =>
    if d = 1 then c0 (y 1, y 2) * y 0 * p 0 + c1 (y 1, y 2) * p 1 + c2 (y 1, y 2) * p 2
    else if d = 0 then b (y 1, y 2)
    else 0

private lemma d2SimpleOp_isAnalytic {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    {c0 c1 c2 b : ℂ × ℂ → ℂ}
    (hc0 : AnalyticOnNhd ℂ c0 Set.univ) (hc1 : AnalyticOnNhd ℂ c1 Set.univ)
    (hc2 : AnalyticOnNhd ℂ c2 Set.univ) (hb : AnalyticOnNhd ℂ b Set.univ) :
    f1ZIsAnalytic 1 U (d2SimpleOp c0 c1 c2 b) := by
  have hpair : ∀ q : F1PhasePt, AnalyticAt ℂ (fun w : F1PhasePt => (w.1 1, w.1 2)) q := fun q =>
    (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
     ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord))).analyticAt q
  have h0_ana : AnalyticOnNhd ℂ (f1Piece (f1ToDrop 1 (d2SimpleOp c0 c1 c2 b)) 0) U := fun q _ => by
    have hfun : f1Piece (f1ToDrop 1 (d2SimpleOp c0 c1 c2 b)) 0 =
        fun w : F1PhasePt => c0 (w.1 1, w.1 2) * w.1 0 * w.2 0 + c1 (w.1 1, w.1 2) * w.2 1 +
          c2 (w.1 1, w.1 2) * w.2 2 := by funext w; simp [f1Piece, f1ToDrop, d2SimpleOp]
    rw [hfun]
    have hy0 : AnalyticAt ℂ (fun w : F1PhasePt => w.1 0) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    have hp0 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 0) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have hp1 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 1) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    have hp2 : AnalyticAt ℂ (fun w : F1PhasePt => w.2 2) q :=
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
    exact (((hc0 _ trivial).comp (hpair q) |>.mul hy0 |>.mul hp0).add
      (((hc1 _ trivial).comp (hpair q)).mul hp1)).add
      (((hc2 _ trivial).comp (hpair q)).mul hp2)
  have h1_ana : AnalyticOnNhd ℂ (f1Piece (f1ToDrop 1 (d2SimpleOp c0 c1 c2 b)) 1) U := fun q _ => by
    have hfun : f1Piece (f1ToDrop 1 (d2SimpleOp c0 c1 c2 b)) 1 = fun w : F1PhasePt => b (w.1 1, w.1 2) := by
      funext w; simp [f1Piece, f1ToDrop, d2SimpleOp]
    rw [hfun]; exact (hb _ trivial).comp (hpair q)
  refine ⟨fun d hd _ _ => by simp [d2SimpleOp, show d ≠ 1 by omega, show d ≠ 0 by omega],
    hUo, hUc, fun r => ?_, fun K hK hKs => ?_⟩
  · match r with
    | 0 =>
        refine ⟨h0_ana, fun q _ c _ => ?_⟩
        simp only [f1Piece, f1ToDrop, d2SimpleOp, Nat.cast_zero, sub_zero, ↓reduceIte,
          Pi.smul_apply, smul_eq_mul, zpow_one]; ring
    | 1 =>
        refine ⟨h1_ana, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, d2SimpleOp]⟩
    | r + 2 =>
        have hz : f1Piece (f1ToDrop 1 (d2SimpleOp c0 c1 c2 b)) (r + 2) = fun _ => 0 := by
          funext w
          simp only [f1Piece, f1ToDrop, d2SimpleOp, Nat.cast_add, Nat.cast_ofNat,
            show (1 : ℤ) - ((r : ℤ) + 2) ≠ 1 by omega,
            show (1 : ℤ) - ((r : ℤ) + 2) ≠ 0 by omega, ↓reduceIte]
        rw [hz]; exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (h0_ana.continuousOn.mono hKs)
    obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (h1_ana.continuousOn.mono hKs)
    refine ⟨max (max M0 M1) 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    match r with
    | 0 => simpa [f1Piece] using le_trans (hM0 q hq) (le_trans (le_max_left M0 M1) (le_max_left _ 0))
    | 1 => simpa [f1Piece] using le_trans (hM1 q hq) (le_trans (le_max_right M0 M1) (le_max_left _ 0))
    | r + 2 =>
        have hz : f1ToDrop 1 (d2SimpleOp c0 c1 c2 b) (r + 2) q.1 q.2 = 0 := by
          simp only [f1ToDrop, d2SimpleOp, Nat.cast_add, Nat.cast_ofNat,
            show (1 : ℤ) - ((r : ℤ) + 2) ≠ 1 by omega,
            show (1 : ℤ) - ((r : ℤ) + 2) ≠ 0 by omega, ↓reduceIte]
        rw [hz, norm_zero]; positivity

private lemma d2_f1DP_of_y12 {c : ℂ × ℂ → ℂ} (hc : Differentiable ℂ c) (i : Fin 3) :
    f1DP i (fun w : F1PhasePt => c (w.1 1, w.1 2)) = fun _ => 0 := by
  funext w
  let hpair : F1PhasePt →L[ℂ] (ℂ × ℂ) :=
    ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
    ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord))
  have hd : HasFDerivAt (fun z : F1PhasePt => c (z.1 1, z.1 2)) ((fderiv ℂ c (w.1 1, w.1 2)).comp hpair) w :=
    (hc (w.1 1, w.1 2)).hasFDerivAt.comp w hpair.hasFDerivAt
  simp only [f1DP, hd.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℂ c (w.1 1, w.1 2)) 0 = 0
  exact map_zero _

private lemma d2_f1DY0_of_y12 {c : ℂ × ℂ → ℂ} (hc : Differentiable ℂ c) :
    f1DY 0 (fun w : F1PhasePt => c (w.1 1, w.1 2)) = fun _ => 0 := by
  funext w
  let hpair : F1PhasePt →L[ℂ] (ℂ × ℂ) :=
    ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
    ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord))
  have hd : HasFDerivAt (fun z : F1PhasePt => c (z.1 1, z.1 2)) ((fderiv ℂ c (w.1 1, w.1 2)).comp hpair) w :=
    (hc (w.1 1, w.1 2)).hasFDerivAt.comp w hpair.hasFDerivAt
  simp only [f1DY, hd.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℂ c (w.1 1, w.1 2))
    ((Pi.single (0 : Fin 3) (1 : ℂ) : F1Coord) 1, (Pi.single (0 : Fin 3) (1 : ℂ) : F1Coord) 2) = 0
  simp only [Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
  change (fderiv ℂ c (w.1 1, w.1 2)) 0 = 0
  exact map_zero _

private lemma d2_iter_zero {X : Type*} {D : (X → ℂ) → (X → ℂ)}
    (hD0 : D (fun _ => 0) = fun _ => 0) (n : ℕ) :
    D^[n] (fun _ => 0) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hD0]

private lemma d2SimpleOp_taylor {c0 c1 c2 b : ℂ × ℂ → ℂ}
    (hc0 : Differentiable ℂ c0) (hc1 : Differentiable ℂ c1)
    (hc2 : Differentiable ℂ c2) (hb : Differentiable ℂ b)
    (l h b0 b1 : ℕ) (q : H3ModQ) :
    h3SymTaylorCoeff 1 (d2SimpleOp c0 c1 c2 b) l h ![b0, b1] q =
      if l = 0 ∧ h = 1 ∧ b0 = 0 ∧ b1 = 0 then c0 (q 0, q 1)
      else if l = 0 ∧ h = 0 ∧ b0 = 1 ∧ b1 = 0 then c1 (q 0, q 1)
      else if l = 0 ∧ h = 0 ∧ b0 = 0 ∧ b1 = 1 then c2 (q 0, q 1)
      else if l = 1 ∧ h = 0 ∧ b0 = 0 ∧ b1 = 0 then b (q 0, q 1)
      else 0 := by
  have hDY0_0 : f1DY 0 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by funext w; simp [f1DY]
  have hDP1_0 : f1DP 1 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by funext w; simp [f1DP]
  have hDP2_0 : f1DP 2 (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by funext w; simp [f1DP]
  have hD_f1 : ∀ (g : F1PhasePt → ℂ), g = (fun w => c0 (w.1 1, w.1 2) * w.1 0 * w.2 0 +
      c1 (w.1 1, w.1 2) * w.2 1 + c2 (w.1 1, w.1 2) * w.2 2) →
      f1DP 2 g = (fun w => c2 (w.1 1, w.1 2)) ∧
      f1DP 1 g = (fun w => c1 (w.1 1, w.1 2)) ∧
      f1DY 0 g = (fun w => c0 (w.1 1, w.1 2) * w.2 0) := by
    intro g hg; subst hg
    let hpair : F1PhasePt →L[ℂ] (ℂ × ℂ) :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord))
    have hfd_c : ∀ {f : ℂ × ℂ → ℂ}, Differentiable ℂ f → ∀ w : F1PhasePt,
        HasFDerivAt (fun z : F1PhasePt => f (z.1 1, z.1 2)) ((fderiv ℂ f (w.1 1, w.1 2)).comp hpair) w :=
      fun hf w => (hf (w.1 1, w.1 2)).hasFDerivAt.comp w hpair.hasFDerivAt
    have hfd : ∀ w : F1PhasePt, HasFDerivAt
        (fun z : F1PhasePt => c0 (z.1 1, z.1 2) * z.1 0 * z.2 0 +
          c1 (z.1 1, z.1 2) * z.2 1 + c2 (z.1 1, z.1 2) * z.2 2) _ w := fun w =>
      (((hfd_c hc0 w).fun_mul
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt).fun_mul
        ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt).fun_add
      ((hfd_c hc1 w).fun_mul
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt) |>.fun_add
      ((hfd_c hc2 w).fun_mul
        ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt)
    have hp0_p2 : hpair (0, Pi.single (2 : Fin 3) (1 : ℂ)) = 0 := rfl
    have hp0_p1 : hpair (0, Pi.single (1 : Fin 3) (1 : ℂ)) = 0 := rfl
    have hp0_y0 : hpair (Pi.single (0 : Fin 3) (1 : ℂ), 0) = 0 := by ext <;> simp [hpair]
    refine ⟨funext fun w => ?_, funext fun w => ?_, funext fun w => ?_⟩
    · simp only [f1DP, (hfd w).fderiv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        hp0_p2, map_zero, Pi.single_apply, smul_eq_mul,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
        mul_zero, add_zero, zero_add, mul_one]
    · simp only [f1DP, (hfd w).fderiv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        hp0_p1, map_zero, Pi.single_apply, smul_eq_mul,
        show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
        mul_zero, add_zero, zero_add, mul_one]
    · simp only [f1DY, (hfd w).fderiv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        hp0_y0, map_zero, Pi.single_apply, smul_eq_mul,
        ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
      exact mul_comm _ _
  have hDY0_c0p0 : f1DY 0 (fun w : F1PhasePt => c0 (w.1 1, w.1 2) * w.2 0) = fun _ => 0 := by
    funext w
    let hpair : F1PhasePt →L[ℂ] (ℂ × ℂ) :=
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
      ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord))
    have hc0' : HasFDerivAt (fun z : F1PhasePt => c0 (z.1 1, z.1 2)) ((fderiv ℂ c0 (w.1 1, w.1 2)).comp hpair) w :=
      (hc0 (w.1 1, w.1 2)).hasFDerivAt.comp w hpair.hasFDerivAt
    have hd : HasFDerivAt (fun z : F1PhasePt => c0 (z.1 1, z.1 2) * z.2 0) _ w := hc0'.fun_mul
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt
    have hpair0 : hpair (Pi.single (0 : Fin 3) (1 : ℂ), 0) = 0 := by ext <;> simp [hpair]
    simp only [f1DY, hd.fderiv, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', hpair0, map_zero, smul_eq_mul, mul_zero, add_zero]
  unfold h3SymTaylorCoeff
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  match l with
  | 0 =>
      have hpiece : f1ZPiece (d2SimpleOp c0 c1 c2 b) (1 - ((0 : ℕ) : ℤ)) =
          fun w => c0 (w.1 1, w.1 2) * w.1 0 * w.2 0 + c1 (w.1 1, w.1 2) * w.2 1 +
            c2 (w.1 1, w.1 2) * w.2 2 := by funext w; simp [f1ZPiece, d2SimpleOp]
      rw [hpiece]
      obtain ⟨hP2, hP1, hY0⟩ := hD_f1 _ rfl
      match b1 with
      | 0 =>
          match b0 with
          | 0 =>
              match h with
              | 0 => simp
              | 1 => simp [hY0]
              | h + 2 =>
                  rw [Function.iterate_zero, id_eq, Function.iterate_zero, id_eq,
                    show h + 2 = (h + 1) + 1 by omega, Function.iterate_succ_apply, hY0,
                    Function.iterate_succ_apply, hDY0_c0p0, d2_iter_zero hDY0_0]; simp
          | 1 =>
              rw [Function.iterate_zero, id_eq, Function.iterate_one, hP1]
              match h with
              | 0 => simp
              | h + 1 =>
                  rw [Function.iterate_succ_apply, d2_f1DY0_of_y12 hc1, d2_iter_zero hDY0_0]; simp
          | b0 + 2 =>
              rw [Function.iterate_zero, id_eq, show b0 + 2 = (b0 + 1) + 1 by omega,
                Function.iterate_succ_apply, hP1, Function.iterate_succ_apply,
                d2_f1DP_of_y12 hc1 1, d2_iter_zero hDP1_0, d2_iter_zero hDY0_0]; simp
      | 1 =>
          rw [Function.iterate_one, hP2]
          match b0, h with
          | 0, 0 => simp
          | 0, h + 1 =>
              rw [Function.iterate_zero, id_eq, Function.iterate_succ_apply,
                d2_f1DY0_of_y12 hc2, d2_iter_zero hDY0_0]; simp
          | b0 + 1, h =>
              rw [Function.iterate_succ_apply, d2_f1DP_of_y12 hc2 1,
                d2_iter_zero hDP1_0, d2_iter_zero hDY0_0]; simp
      | b1 + 2 =>
          rw [show b1 + 2 = (b1 + 1) + 1 by omega, Function.iterate_succ_apply, hP2,
            Function.iterate_succ_apply, d2_f1DP_of_y12 hc2 2,
            d2_iter_zero hDP2_0, d2_iter_zero hDP1_0, d2_iter_zero hDY0_0]; simp
  | 1 =>
      have hpiece : f1ZPiece (d2SimpleOp c0 c1 c2 b) (1 - ((1 : ℕ) : ℤ)) =
          fun w => b (w.1 1, w.1 2) := by funext w; simp [f1ZPiece, d2SimpleOp]
      rw [hpiece]
      match b1, b0, h with
      | 0, 0, 0 => simp
      | 0, 0, h + 1 =>
          rw [Function.iterate_zero, id_eq, Function.iterate_zero, id_eq,
            Function.iterate_succ_apply, d2_f1DY0_of_y12 hb, d2_iter_zero hDY0_0]; simp
      | 0, b0 + 1, h =>
          rw [Function.iterate_zero, id_eq, Function.iterate_succ_apply,
            d2_f1DP_of_y12 hb 1, d2_iter_zero hDP1_0, d2_iter_zero hDY0_0]; simp
      | b1 + 1, b0, h =>
          rw [Function.iterate_succ_apply, d2_f1DP_of_y12 hb 2,
            d2_iter_zero hDP2_0, d2_iter_zero hDP1_0, d2_iter_zero hDY0_0]; simp
  | l + 2 =>
      have hpiece : f1ZPiece (d2SimpleOp c0 c1 c2 b) (1 - ((l + 2 : ℕ) : ℤ)) = fun _ => 0 := by
        funext w
        simp only [f1ZPiece, d2SimpleOp, Nat.cast_add, Nat.cast_ofNat,
          show (1 : ℤ) - ((l : ℤ) + 2) ≠ 1 by omega,
          show (1 : ℤ) - ((l : ℤ) + 2) ≠ 0 by omega, ↓reduceIte]
      rw [hpiece, d2_iter_zero hDP2_0, d2_iter_zero hDP1_0, d2_iter_zero hDY0_0]; simp

private lemma d2SimpleOp_h3Act_zeroDrop {c0 c1 c2 b : ℂ × ℂ → ℂ}
    (hc0 : Differentiable ℂ c0) (hc1 : Differentiable ℂ c1)
    (hc2 : Differentiable ℂ c2) (hb : Differentiable ℂ b)
    {g : H3ModQ → ℂ} {q : H3ModQ} {t : ℂ} (hg : DifferentiableAt ℂ g q) (ht : t ≠ 0)
    (hvan : (-(1 / 2 : ℂ) * c0 (q 0, q 1) + b (q 0, q 1)) * g q +
        c1 (q 0, q 1) * fderiv ℂ g q (Pi.single 0 1) +
        c2 (q 0, q 1) * fderiv ℂ g q (Pi.single 1 1) = 0) :
    ∀ r : ℕ, h3Act 1 (d2SimpleOp c0 c1 c2 b) (fun r' q' _ => if r' = 0 then g q' else 0) r q t = 0 := by
  intro r
  set f : H3ModForm := fun r' q' _ => if r' = 0 then g q' else 0
  have hf_zero : ∀ r0 : ℕ, r0 ≠ 0 → h3ModPiece f r0 = fun _ => 0 := fun r0 hr0 => by
    funext qt; simp [h3ModPiece, f, hr0]
  have hIterQ0 : ∀ β : Fin 2 → ℕ, h3ModIterQ β (fun _ : H3ModPt => (0 : ℂ)) = fun _ => 0 := fun β => by
    have h0 : ∀ i : Fin 2, h3ModDq i (fun _ : H3ModPt => (0 : ℂ)) = fun _ => 0 := fun i => by
      funext qt; simp [h3ModDq]
    simp [h3ModIterQ, d2_iter_zero (h0 0), d2_iter_zero (h0 1)]
  have hWeyl0 : h3WeylZ (fun _ : H3ModPt => (0 : ℂ)) = fun _ => 0 := by
    funext qt; simp [h3WeylZ, h3ModDt]
  -- Every summand with r0 > 0 vanishes, and for r0 = 0 only l + h + b0 + b1 = 1 can be nonzero!
  have hterm0 : ∀ r0 l h b0 : ℕ, r0 + l + h + b0 ≤ r →
      (r0 ≠ 0 ∨ r ≠ 1) →
      h3SymTaylorCoeff 1 (d2SimpleOp c0 c1 c2 b) l h ![b0, r - r0 - l - h - b0] q *
        (h3WeylZ^[h] (fun qt => qt.2 ^ ((1 : ℤ) - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
          h3ModIterQ ![b0, r - r0 - l - h - b0] (h3ModPiece f r0) qt)) (q, t) = 0 := by
    intro r0 l h b0 hle hcase
    rcases hcase with hr0 | hr1
    · rw [hf_zero r0 hr0, hIterQ0]
      have hmul0 : (fun qt : H3ModPt => qt.2 ^ ((1 : ℤ) - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) * (0 : ℂ)) =
          fun _ => 0 := by funext qt; simp
      rw [hmul0, d2_iter_zero hWeyl0]; simp
    · rw [d2SimpleOp_taylor hc0 hc1 hc2 hb]
      by_cases hr0 : r0 = 0
      · subst hr0
        split_ifs with h1 h2 h3 h4
        · omega
        · omega
        · omega
        · omega
        · simp
      · rw [hf_zero r0 hr0, hIterQ0]
        have hmul0 : (fun qt : H3ModPt => qt.2 ^ ((1 : ℤ) - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) * (0 : ℂ)) =
            fun _ => 0 := by funext qt; simp
        rw [hmul0, d2_iter_zero hWeyl0]; simp
  by_cases hr1 : r = 1
  · subst hr1
    have hDq : ∀ i : Fin 2, h3ModDq i (h3ModPiece f 0) (q, t) = fderiv ℂ g q (Pi.single i 1) := fun i => by
      have hfun : h3ModPiece f 0 = fun qt : H3ModPt => g qt.1 := by funext qt; simp [h3ModPiece, f]
      rw [hfun]
      have hd : HasFDerivAt (fun qt : H3ModPt => g qt.1)
          ((fderiv ℂ g q).comp (ContinuousLinearMap.fst ℂ H3ModQ ℂ)) (q, t) :=
        hg.hasFDerivAt.comp (q, t) (ContinuousLinearMap.fst ℂ H3ModQ ℂ).hasFDerivAt
      simp [h3ModDq, hd.fderiv]
    have hWeyl_tg : h3WeylZ (fun qt : H3ModPt => qt.2 * h3ModPiece f 0 qt) (q, t) = -(1 / 2 : ℂ) * g q := by
      have hfun : (fun qt : H3ModPt => qt.2 * h3ModPiece f 0 qt) = fun qt => qt.2 * g qt.1 := by
        funext qt; simp [h3ModPiece, f]
      rw [hfun]
      have hd : HasFDerivAt (fun qt : H3ModPt => qt.2 * g qt.1)
          (t • ((fderiv ℂ g q).comp (ContinuousLinearMap.fst ℂ H3ModQ ℂ)) +
            g q • ContinuousLinearMap.snd ℂ H3ModQ ℂ) (q, t) :=
        (ContinuousLinearMap.snd ℂ H3ModQ ℂ).hasFDerivAt.fun_mul
          (hg.hasFDerivAt.comp (q, t) (ContinuousLinearMap.fst ℂ H3ModQ ℂ).hasFDerivAt)
      simp only [h3WeylZ, h3ModDt, hd.fderiv, add_apply, smul_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_zero, smul_eq_mul,
        mul_zero, zero_add, mul_one]
      field_simp [ht]; ring
    simp only [h3Act, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, show 2 - 1 = 1 by rfl, show 1 - 1 = 0 by rfl,
      d2SimpleOp_taylor hc0 hc1 hc2 hb, h3ModIterQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_ne_one, one_ne_zero]
    simp only [and_self, and_true, and_false, ↓reduceIte,
      zero_mul, add_zero, Nat.cast_zero, Nat.cast_one, sub_zero, sub_self,
      zpow_one, zpow_zero, one_mul, Function.iterate_zero, Function.iterate_one, id_eq,
      hDq, hWeyl_tg]
    have h0 : h3ModPiece f 0 (q, t) = g q := rfl
    rw [h0]
    linear_combination hvan
  · unfold h3Act
    refine Finset.sum_eq_zero fun r0 hr0 => Finset.sum_eq_zero fun l hl =>
      Finset.sum_eq_zero fun h hh => Finset.sum_eq_zero fun b0 hb0 => ?_
    have hle : r0 + l + h + b0 ≤ r := by
      have := Finset.mem_range.mp hr0; have := Finset.mem_range.mp hl
      have := Finset.mem_range.mp hh; have := Finset.mem_range.mp hb0; omega
    exact hterm0 r0 l h b0 hle (Or.inr hr1)

private lemma d2_g1OpP0_eq_simple :
    g1OpP0 = d2SimpleOp (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1 / 2) := by
  funext d y p
  simp only [g1OpP0, f1ZAdd, f1ZProd, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne, g1OpZ, g1OpDz,
    f1ZCoordY, f1ZCoordP, d2SimpleOp]
  by_cases hd1 : d = 1
  · subst hd1
    simp [f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, f1OfDrop,
      f1DropQ0]
  · have hDP0 : ∀ (i : Fin 3) (n : ℕ) (k : Fin 3), n ≠ 0 →
        (f1DP i)^[n] (fun w : F1PhasePt => w.1 k) = fun _ => 0 := by
      intro i n k hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [Function.iterate_succ_apply]
      have h1 : f1DP i (fun w : F1PhasePt => w.1 k) = fun _ => 0 := by
        funext w
        have hd : HasFDerivAt (fun z : F1PhasePt => z.1 k)
            ((ContinuousLinearMap.proj (R := ℂ) k).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) w :=
          ((ContinuousLinearMap.proj (R := ℂ) k).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
        simp [f1DP, hd.fderiv]
      rw [h1]
      exact d2_iter_zero (by funext w; simp [f1DP]) m
    have hP0_zero : (if d ≤ 0 + 1 then f1DropProd (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => q.1 0)))
        (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 fun q => q.2 0))) (0 + 1 - d).toNat y p else 0) = 0 := by
      split_ifs with hle
      · have hpos : 1 ≤ (0 + 1 - d).toNat := by omega
        simp only [f1DropProd]
        refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
        have hrs : r + s ≤ (0 + 1 - d).toNat := by
          have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs; omega
        simp only [f1MultiSum]
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha : a0 + a1 ≤ (0 + 1 - d).toNat - r - s := by
          have := Finset.mem_range.mp ha0; have := Finset.mem_range.mp ha1; omega
        by_cases hr0 : r = 0
        · subst hr0
          by_cases hs0 : s = 0
          · subst hs0
            have h0eq : f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => q.1 0))) 0 = fun w => w.1 0 := by
              funext w; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0]
            rw [h0eq]
            set a2 := (0 + 1 - d).toNat - 0 - 0 - a0 - a1
            have hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by omega
            have hkill : f1IterP ![a0, a1, a2] (fun w : F1PhasePt => w.1 0) (y, p) = 0 := by
              unfold f1IterP
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons]
              rcases hne with h0 | h1 | h2
              · rw [hDP0 0 a0 0 h0, d2_iter_zero (by funext w; simp [f1DP]), d2_iter_zero (by funext w; simp [f1DP])]
              · by_cases ha0' : a0 = 0
                · rw [ha0', Function.iterate_zero, id_eq, hDP0 1 a1 0 h1, d2_iter_zero (by funext w; simp [f1DP])]
                · rw [hDP0 0 a0 0 ha0', d2_iter_zero (by funext w; simp [f1DP]), d2_iter_zero (by funext w; simp [f1DP])]
              · by_cases ha0' : a0 = 0
                · by_cases ha1' : a1 = 0
                  · rw [ha0', ha1', Function.iterate_zero, id_eq, Function.iterate_zero, id_eq, hDP0 2 a2 0 h2]
                  · rw [ha0', Function.iterate_zero, id_eq, hDP0 1 a1 0 ha1', d2_iter_zero (by funext w; simp [f1DP])]
                · rw [hDP0 0 a0 0 ha0', d2_iter_zero (by funext w; simp [f1DP]), d2_iter_zero (by funext w; simp [f1DP])]
            change _ * f1IterP ![a0, a1, a2] (fun w : F1PhasePt => w.1 0) (y, p) * _ = 0
            rw [hkill]; simp
          · have h0eq : f1Piece (f1ToDrop 1 (f1OfDrop 1 (f1DropQ0 fun q => q.2 0))) s = fun _ => 0 := by
              funext w; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0, hs0]
            rw [h0eq]
            have hY0 : ∀ α, f1IterY α (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := fun α => by
              unfold f1IterY
              rw [d2_iter_zero (by funext w; simp [f1DY]), d2_iter_zero (by funext w; simp [f1DY]),
                d2_iter_zero (by funext w; simp [f1DY])]
            rw [hY0]; simp
        · have h0eq : f1Piece (f1ToDrop 0 (f1OfDrop 0 (f1DropQ0 fun q => q.1 0))) r = fun _ => 0 := by
            funext w; simp [f1Piece, f1ToDrop, f1OfDrop, f1DropQ0, hr0]
          rw [h0eq]
          have hP0 : ∀ α, f1IterP α (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := fun α => by
            unfold f1IterP
            rw [d2_iter_zero (by funext w; simp [f1DP]), d2_iter_zero (by funext w; simp [f1DP]),
              d2_iter_zero (by funext w; simp [f1DP])]
          rw [hP0]; simp
      · rfl
    rw [hP0_zero, zero_add]
    by_cases hd0 : d = 0
    · subst hd0; simp [hd1]
    · simp only [hd1, hd0, ↓reduceIte]; split_ifs <;> first | omega | simp

private lemma d2_g1OpDq0_eq_simple :
    g1OpDq 0 = d2SimpleOp (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
  funext d y p
  simp only [g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0, d2SimpleOp]
  by_cases hd1 : d = 1
  · subst hd1; simp
  · by_cases hd0 : d = 0
    · subst hd0; simp [hd1]
    · split_ifs <;> first | omega | rfl

private lemma d2_g1OpDq1_eq_simple :
    g1OpDq 1 = d2SimpleOp (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) := by
  funext d y p
  simp only [g1OpDq, f1ZCoordP, f1OfDrop, f1DropQ0, d2SimpleOp]
  by_cases hd1 : d = 1
  · subst hd1; simp
  · by_cases hd0 : d = 0
    · subst hd0; simp [hd1]
    · split_ifs <;> first | omega | rfl

private lemma d2_flatPhi1Dq0_eq_simple :
    d2FlatPhi1Dq0 = d2SimpleOp (fun z => -z.1) (fun z => -(z.1) ^ 2) (fun _ => 0) (fun z => -(3 / 2 : ℂ) * z.1) := by
  funext d y p
  simp only [d2FlatPhi1Dq0, d2SimpleOp]
  split_ifs <;> ring

private lemma d2_flatPhi2Dq1_eq_simple :
    d2FlatPhi2Dq1 = d2SimpleOp (fun z => -z.2) (fun _ => 0) (fun z => -(z.2) ^ 2) (fun z => -(3 / 2 : ℂ) * z.2) := by
  funext d y p
  simp only [d2FlatPhi2Dq1, d2SimpleOp]
  split_ifs <;> ring

private lemma d2_flatRootSec_annihilated
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym}
    (hGen : ∀ σ τ : P1P1Chart,
      f1ZEqOn (d2FlatPhaseDom σ τ) (flatPhiOp σ τ g1OpP0) g1OpP0 ∧
      f1ZEqOn (d2FlatPhaseDom σ τ) (flatPhiOp σ τ (g1OpDq 0))
        (if σ.1 = τ.1 then g1OpDq 0 else d2FlatPhi1Dq0) ∧
      f1ZEqOn (d2FlatPhaseDom σ τ) (flatPhiOp σ τ (g1OpDq 1))
        (if σ.2 = τ.2 then g1OpDq 1 else d2FlatPhi2Dq1))
    (σ τ : P1P1Chart) :
    opModIsAnalytic 0 (d2FlatModOvDom σ τ) (d2FlatRootSec σ τ) ∧
    opModEqOn (d2FlatModOvDom σ τ) (h4GermStdModAct (flatPhiOp σ τ g1OpP0) (d2FlatRootSec σ τ)) (fun _ _ _ => 0) ∧
    (∀ i : Fin 2, opModEqOn (d2FlatModOvDom σ τ)
      (h4GermStdModAct (flatPhiOp σ τ (g1OpDq i)) (d2FlatRootSec σ τ)) (fun _ _ _ => 0)) := by
  set V : Set H3ModQ := {q : H3ModQ | ‖q 0‖ < 2 ∧ ‖q 1‖ < 2 ∧
    (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖q 0‖) ∧ (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖q 1‖)}
  have hVo : IsOpen V := by
    have h1 : IsOpen {q : H3ModQ | σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖q 0‖} := by
      by_cases hc : σ.1 = τ.1; · simp [hc]
      · simp [hc]; exact isOpen_lt continuous_const (continuous_apply (0 : Fin 2)).norm
    have h2 : IsOpen {q : H3ModQ | σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖q 1‖} := by
      by_cases hc : σ.2 = τ.2; · simp [hc]
      · simp [hc]; exact isOpen_lt continuous_const (continuous_apply (1 : Fin 2)).norm
    exact (isOpen_lt (continuous_apply (0 : Fin 2)).norm continuous_const).inter <|
      (isOpen_lt (continuous_apply (1 : Fin 2)).norm continuous_const).inter (h1.inter h2)
  have hWo : IsOpen (d2FlatModOvDom σ τ) := d2_flatModOvDom_open σ τ
  have hWc : ∀ pt ∈ d2FlatModOvDom σ τ, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ d2FlatModOvDom σ τ :=
    fun pt hpt => ⟨hpt.1.2.2, fun c hc => ⟨⟨hpt.1.1, hpt.1.2.1, mul_ne_zero hc hpt.1.2.2⟩, hpt.2⟩⟩
  have hW_in_V : ∀ pt ∈ d2FlatModOvDom σ τ, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V :=
    fun pt hpt => ⟨hpt.1.2.2, hpt.1.1, hpt.1.2.1, hpt.2.1, hpt.2.2⟩
  have hTubeSub : h3Tube V 1 1 ⊆ d2FlatPhaseDom σ τ := fun q hq => by
    refine ⟨hq.1, ?_, ?_⟩
    · by_cases h1 : σ.1 = τ.1
      · exact Or.inl h1
      · exact Or.inr ⟨hq.2.1.2.2.1 h1, hq.2.1.1⟩
    · by_cases h2 : σ.2 = τ.2
      · exact Or.inl h2
      · exact Or.inr ⟨hq.2.1.2.2.2 h2, hq.2.1.2.1⟩
  have hTube_oc := d2_h3Tube_open_conic (rZ := 1) (rTh := 1) hVo
  have hTube_o : IsOpen (h3Tube V 1 1) := hTube_oc.1
  have hTube_c : f1IsConic (h3Tube V 1 1) := hTube_oc.2
  have hRootAna : ∀ pt ∈ d2FlatModOvDom σ τ, AnalyticAt ℂ (d2FlatRootZero σ τ) pt.1 := fun pt hpt => by
    have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if σ.1 = τ.1 then (1 : ℂ) else
        (d2FlatPhase1 σ.1 / d2FlatPhase1 τ.1) * (q.1)⁻¹) pt.1 := by
      by_cases h1 : σ.1 = τ.1
      · simp only [h1, ↓reduceIte]; exact analyticAt_const
      · simp only [h1, ↓reduceIte]
        have hne : pt.1.1 ≠ 0 := fun h => by have := hpt.2.1 h1; rw [h, norm_zero] at this; linarith
        exact analyticAt_const.mul (analyticAt_fst.inv hne)
    have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if σ.2 = τ.2 then (1 : ℂ) else
        (d2FlatPhase2 σ.2 / d2FlatPhase2 τ.2) * (q.2)⁻¹) pt.1 := by
      by_cases h2 : σ.2 = τ.2
      · simp only [h2, ↓reduceIte]; exact analyticAt_const
      · simp only [h2, ↓reduceIte]
        have hne : pt.1.2 ≠ 0 := fun h => by have := hpt.2.2 h2; rw [h, norm_zero] at this; linarith
        exact analyticAt_const.mul (analyticAt_snd.inv hne)
    exact h1.mul h2
  have huAna : opModIsAnalytic 0 (d2FlatModOvDom σ τ) (d2FlatRootSec σ τ) :=
    hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (d2FlatModOvDom σ τ) (d2FlatRootZero σ τ) hWo hWc hRootAna
  have hLift : ∀ pt ∈ d2FlatModOvDom σ τ, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ h3Tube V 1 1 :=
    fun pt hpt => ⟨hpt.1.2.2, ⟨hpt.1.1, hpt.1.2.1, hpt.2.1, hpt.2.2⟩, by norm_num, by simp, by simp⟩
  have hStdLaws := hA.2.2.1 (h3Tube V 1 1) (d2FlatModOvDom σ τ) hTube_o hTube_c hWo hWc hLift
  -- Derivative of g q := d2FlatRootZero σ τ (q 0, q 1) at q ∈ V
  set g : H3ModQ → ℂ := fun q => d2FlatRootZero σ τ (q 0, q 1)
  have hg_fderiv : ∀ q ∈ V, DifferentiableAt ℂ g q ∧
      fderiv ℂ g q (Pi.single 0 1) = (if σ.1 = τ.1 then 0 else -(q 0)⁻¹ * g q) ∧
      fderiv ℂ g q (Pi.single 1 1) = (if σ.2 = τ.2 then 0 else -(q 1)⁻¹ * g q) := by
    intro q hq
    have h1 : HasFDerivAt (fun w : H3ModQ => if σ.1 = τ.1 then (1 : ℂ) else
        (d2FlatPhase1 σ.1 / d2FlatPhase1 τ.1) * (w 0)⁻¹)
        (if σ.1 = τ.1 then 0 else (-(d2FlatPhase1 σ.1 / d2FlatPhase1 τ.1) * ((q 0) ^ 2)⁻¹) •
          ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)) q := by
      by_cases h1 : σ.1 = τ.1
      · simp only [h1, ↓reduceIte]; exact hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) q
      · simp only [h1, ↓reduceIte]
        have hne : q 0 ≠ 0 := fun h => by have := hq.2.2.1 h1; rw [h, norm_zero] at this; linarith
        have hinv : HasFDerivAt (fun w : H3ModQ => (w 0)⁻¹)
            ((-(q 0 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)) q := by
          have h := (hasFDerivAt_inv hne).comp q (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).hasFDerivAt
          change HasFDerivAt (fun w : H3ModQ => (w 0)⁻¹) _ q at h
          convert h using 1
          ext v; simp; ring
        have hmul := hinv.const_mul (d2FlatPhase1 σ.1 / d2FlatPhase1 τ.1)
        convert hmul using 1
        ext v; simp; ring
    have h2 : HasFDerivAt (fun w : H3ModQ => if σ.2 = τ.2 then (1 : ℂ) else
        (d2FlatPhase2 σ.2 / d2FlatPhase2 τ.2) * (w 1)⁻¹)
        (if σ.2 = τ.2 then 0 else (-(d2FlatPhase2 σ.2 / d2FlatPhase2 τ.2) * ((q 1) ^ 2)⁻¹) •
          ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) q := by
      by_cases h2 : σ.2 = τ.2
      · simp only [h2, ↓reduceIte]; exact hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) q
      · simp only [h2, ↓reduceIte]
        have hne : q 1 ≠ 0 := fun h => by have := hq.2.2.2 h2; rw [h, norm_zero] at this; linarith
        have hinv : HasFDerivAt (fun w : H3ModQ => (w 1)⁻¹)
            ((-(q 1 ^ 2)⁻¹) • ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) q := by
          have h := (hasFDerivAt_inv hne).comp q (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).hasFDerivAt
          change HasFDerivAt (fun w : H3ModQ => (w 1)⁻¹) _ q at h
          convert h using 1
          ext v; simp; ring
        have hmul := hinv.const_mul (d2FlatPhase2 σ.2 / d2FlatPhase2 τ.2)
        convert hmul using 1
        ext v; simp; ring
    have hprod : HasFDerivAt g _ q := h1.fun_mul h2
    refine ⟨hprod.differentiableAt, ?_, ?_⟩
    · rw [hprod.fderiv]
      by_cases h1 : σ.1 = τ.1
      · by_cases h2 : σ.2 = τ.2 <;> simp [h1, h2]
      · by_cases h2 : σ.2 = τ.2 <;>
          simp only [h1, h2, ↓reduceIte, add_apply, smul_apply, zero_apply,
            ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, g, d2FlatRootZero,
            show (1 : Fin 2) ≠ 0 by decide,
            mul_zero, zero_add, mul_one, one_mul, pow_two, mul_inv] <;>
          ring
    · rw [hprod.fderiv]
      by_cases h2 : σ.2 = τ.2
      · by_cases h1 : σ.1 = τ.1 <;> simp [h1, h2]
      · by_cases h1 : σ.1 = τ.1 <;>
          simp only [h1, h2, ↓reduceIte, add_apply, smul_apply, zero_apply,
            ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, g, d2FlatRootZero,
            show (0 : Fin 2) ≠ 1 by decide,
            mul_zero, add_zero, mul_one, one_mul, pow_two, mul_inv] <;>
          ring
  -- Helper: from simple op annihilation on h3Act to h4GermStdModAct = 0
  have hAnn_of_simple : ∀ (P : F1ZSym) (c0 c1 c2 b : ℂ × ℂ → ℂ),
      AnalyticOnNhd ℂ c0 Set.univ → AnalyticOnNhd ℂ c1 Set.univ →
      AnalyticOnNhd ℂ c2 Set.univ → AnalyticOnNhd ℂ b Set.univ →
      f1ZEqOn (d2FlatPhaseDom σ τ) P (d2SimpleOp c0 c1 c2 b) →
      (∀ q ∈ V, (-(1 / 2 : ℂ) * c0 (q 0, q 1) + b (q 0, q 1)) * g q +
        c1 (q 0, q 1) * (if σ.1 = τ.1 then 0 else -(q 0)⁻¹ * g q) +
        c2 (q 0, q 1) * (if σ.2 = τ.2 then 0 else -(q 1)⁻¹ * g q) = 0) →
      opModEqOn (d2FlatModOvDom σ τ) (h4GermStdModAct P (d2FlatRootSec σ τ)) (fun _ _ _ => 0) := by
    intro P c0 c1 c2 b hc0 hc1 hc2 hb hEq hvan
    have hSAna : f1ZIsAnalytic 1 (h3Tube V 1 1) (d2SimpleOp c0 c1 c2 b) :=
      d2SimpleOp_isAnalytic hTube_o hTube_c hc0 hc1 hc2 hb
    have hPAna : f1ZIsAnalytic 1 (h3Tube V 1 1) P :=
      hA.2.2.2.2.2.2.2.2.2.2.2.1 1 (h3Tube V 1 1) (d2SimpleOp c0 c1 c2 b) P hSAna
        (fun d q hq => (hEq d q (hTubeSub hq)).symm)
    have hEqAct := hStdLaws.1 1 0 P (d2SimpleOp c0 c1 c2 b) (d2FlatRootSec σ τ) (d2FlatRootSec σ τ)
      hPAna hSAna huAna huAna (fun d q hq => hEq d q (hTubeSub hq)) (fun _ _ _ => rfl)
    have hOrd := hA.1.2.2 V 1 1 (d2FlatModOvDom σ τ) 1 0 (d2SimpleOp c0 c1 c2 b) (d2FlatRootSec σ τ)
      hVo zero_lt_one zero_lt_one hWo hW_in_V hSAna huAna
    have hToForm : opModToH3Form 0 (d2FlatRootSec σ τ) = fun r q _ => if r = 0 then g q else 0 := by
      funext r q t; simp only [opModToH3Form, d2FlatRootSec, g]
      by_cases hr : r = 0
      · subst hr; simp
      · simp [hr]
    intro d pt hpt
    rw [hEqAct d pt hpt, hOrd d pt hpt]
    simp only [opStdModAct, opModOfH3Form, hToForm]
    split_ifs with hle
    · obtain ⟨hdiff, hd0, hd1⟩ := hg_fderiv ![pt.1.1, pt.1.2] (hW_in_V pt hpt).2
      have hvan' := hvan ![pt.1.1, pt.1.2] (hW_in_V pt hpt).2
      rw [← hd0, ← hd1] at hvan'
      exact d2SimpleOp_h3Act_zeroDrop (fun z => (hc0 z trivial).differentiableAt)
        (fun z => (hc1 z trivial).differentiableAt) (fun z => (hc2 z trivial).differentiableAt)
        (fun z => (hb z trivial).differentiableAt) hdiff hpt.1.2.2 hvan' _
    · rfl
  refine ⟨huAna, ?_, fun i => ?_⟩
  · refine hAnn_of_simple (flatPhiOp σ τ g1OpP0) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1 / 2)
      analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const
      (fun d q hq => (hGen σ τ).1 d q hq |>.trans (by rw [d2_g1OpP0_eq_simple]))
      (fun q _ => by ring)
  · fin_cases i
    · by_cases h1 : σ.1 = τ.1
      · refine hAnn_of_simple (flatPhiOp σ τ (g1OpDq 0)) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0)
          analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const
          (fun d q hq => (hGen σ τ).2.1 d q hq |>.trans (by simp [h1, d2_g1OpDq0_eq_simple]))
          (fun q _ => by simp [h1])
      · refine hAnn_of_simple (flatPhiOp σ τ (g1OpDq 0)) (fun z => -z.1) (fun z => -(z.1) ^ 2)
          (fun _ => 0) (fun z => -(3 / 2 : ℂ) * z.1)
          (fun z _ => analyticAt_fst.neg) (fun z _ => (analyticAt_fst.pow 2).neg)
          analyticOnNhd_const (fun z _ => analyticAt_const.mul analyticAt_fst)
          (fun d q hq => (hGen σ τ).2.1 d q hq |>.trans (by simp [h1, d2_flatPhi1Dq0_eq_simple]))
          (fun q hq => by
            have hne : q 0 ≠ 0 := fun h => by have := hq.2.2.1 h1; rw [h, norm_zero] at this; linarith
            simp only [h1, ↓reduceIte, zero_mul, add_zero]
            field_simp [hne]; ring)
    · by_cases h2 : σ.2 = τ.2
      · refine hAnn_of_simple (flatPhiOp σ τ (g1OpDq 1)) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0)
          analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const
          (fun d q hq => (hGen σ τ).2.2 d q hq |>.trans (by simp [h2, d2_g1OpDq1_eq_simple]))
          (fun q _ => by simp [h2])
      · refine hAnn_of_simple (flatPhiOp σ τ (g1OpDq 1)) (fun z => -z.2) (fun _ => 0)
          (fun z => -(z.2) ^ 2) (fun z => -(3 / 2 : ℂ) * z.2)
          (fun z _ => analyticAt_snd.neg) analyticOnNhd_const
          (fun z _ => (analyticAt_snd.pow 2).neg) (fun z _ => analyticAt_const.mul analyticAt_snd)
          (fun d q hq => (hGen σ τ).2.2 d q hq |>.trans (by simp [h2, d2_flatPhi2Dq1_eq_simple]))
          (fun q hq => by
            have hne : q 1 ≠ 0 := fun h => by have := hq.2.2.2 h2; rw [h, norm_zero] at this; linarith
            simp only [h2, ↓reduceIte, zero_mul, add_zero]
            field_simp [hne]; ring)

/-! ### Section 5: `d2FlatStraightPhase` Smoothness, Contact Lift, and `O_flat` Module Laws -/

private lemma d2_flatStraightPhase_basic (x : MPt) (σ : P1P1Chart) :
    AnalyticOnNhd ℂ (d2FlatStraightPhase x σ) Set.univ ∧
    (∀ q : F1PhasePt, ∀ c : ℂ,
      d2FlatStraightPhase x σ (q.1, c • q.2) =
        ((d2FlatStraightPhase x σ q).1, c • (d2FlatStraightPhase x σ q).2)) ∧
    (∀ q : F1PhasePt, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (d2FlatStraightPhase x σ q).2 a * (fderiv ℂ (d2FlatStraightPhase x σ) q v).1 a =
        ∑ a : Fin 3, q.2 a * v.1 a) ∧
    (∀ (q : ℂ × ℂ) (t : ℂ),
      d2FlatStraightPhase x σ (![0, q.1, q.2], ![t, 0, 0]) = f1ContactToPhase (d2FlatSkyPt x σ q) t) := by
  have hSpinAna : ∀ (b : Bool) (k : Fin 2) (i : Fin 3),
      AnalyticOnNhd ℂ (fun q : F1PhasePt => d2FlatSpin b (q.1 i) k) Set.univ := fun b k i q _ => by
    cases b <;> fin_cases k
    · change AnalyticAt ℂ (fun _ : F1PhasePt => (1 : ℂ)) q; exact analyticAt_const
    · change AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q
      exact ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    · change AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q
      exact ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    · change AnalyticAt ℂ (fun _ : F1PhasePt => (1 : ℂ)) q; exact analyticAt_const
  have hSpinFDeriv : ∀ (b : Bool) (k : Fin 2) (i : Fin 3) (q : F1PhasePt),
      HasFDerivAt (fun w : F1PhasePt => d2FlatSpin b (w.1 i) k)
        (d2FlatSpinDeriv b k • ((ContinuousLinearMap.proj (R := ℂ) i).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord))) q := fun b k i q => by
    have hz : (0 : ℂ) • ((ContinuousLinearMap.proj (R := ℂ) i).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) = 0 := by
      apply ContinuousLinearMap.ext; intro w; simp
    cases b <;> fin_cases k
    · change HasFDerivAt (fun _ : F1PhasePt => (1 : ℂ)) ((0 : ℂ) • _) q
      rw [hz]; exact hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) q
    · change HasFDerivAt (fun w : F1PhasePt => w.1 i) ((1 : ℂ) • _) q
      rw [one_smul]; exact ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    · change HasFDerivAt (fun w : F1PhasePt => w.1 i) ((1 : ℂ) • _) q
      rw [one_smul]; exact ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    · change HasFDerivAt (fun _ : F1PhasePt => (1 : ℂ)) ((0 : ℂ) • _) q
      rw [hz]; exact hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) q
  have hF_ana : AnalyticOnNhd ℂ (fun q : F1PhasePt => d2FlatSkyF x σ (q.1 1, q.1 2)) Set.univ := fun q _ => by
    dsimp only [d2FlatSkyF, rayKodModel]
    exact Finset.analyticAt_fun_sum Finset.univ fun (p : FixedTangent.Index) _ =>
      Finset.analyticAt_fun_sum Finset.univ fun (r : FixedTangent.Index) _ =>
        ((analyticAt_const (v := FixedTangent.metric p r)).mul
          ((hSpinAna σ.1 r.1 1 q trivial).mul (hSpinAna σ.2 r.2 2 q trivial))).mul
          (analyticAt_const (v := x p))
  have hD1_ana : AnalyticOnNhd ℂ (fun q : F1PhasePt => d2FlatSkyD1 x σ (q.1 1, q.1 2)) Set.univ := fun q _ => by
    dsimp only [d2FlatSkyD1, rayKodModel]
    exact Finset.analyticAt_fun_sum Finset.univ fun (p : FixedTangent.Index) _ =>
      Finset.analyticAt_fun_sum Finset.univ fun (r : FixedTangent.Index) _ =>
        ((analyticAt_const (v := FixedTangent.metric p r)).mul
          ((analyticAt_const (v := d2FlatSpinDeriv σ.1 r.1)).mul (hSpinAna σ.2 r.2 2 q trivial))).mul
          (analyticAt_const (v := x p))
  have hD2_ana : AnalyticOnNhd ℂ (fun q : F1PhasePt => d2FlatSkyD2 x σ (q.1 1, q.1 2)) Set.univ := fun q _ => by
    dsimp only [d2FlatSkyD2, rayKodModel]
    exact Finset.analyticAt_fun_sum Finset.univ fun (p : FixedTangent.Index) _ =>
      Finset.analyticAt_fun_sum Finset.univ fun (r : FixedTangent.Index) _ =>
        ((analyticAt_const (v := FixedTangent.metric p r)).mul
          ((hSpinAna σ.1 r.1 1 q trivial).mul (analyticAt_const (v := d2FlatSpinDeriv σ.2 r.2)))).mul
          (analyticAt_const (v := x p))
  have hAna : AnalyticOnNhd ℂ (d2FlatStraightPhase x σ) Set.univ := fun q _ => by
    refine (AnalyticAt.pi fun k => ?_).prod (AnalyticAt.pi fun k => ?_)
    · fin_cases k
      · exact (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q).add (hF_ana q trivial)
      · exact ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
      · exact ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
    · fin_cases k
      · exact ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
      · exact (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q).sub
          ((hD1_ana q trivial).mul (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q))
      · exact (((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q).sub
          ((hD2_ana q trivial).mul (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
            (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q))
  refine ⟨hAna, fun q c => by ext i <;> fin_cases i <;> simp [d2FlatStraightPhase] <;> ring, ?_, ?_⟩
  · intro q v
    have hDiff : DifferentiableAt ℂ (d2FlatStraightPhase x σ) q := (hAna q trivial).differentiableAt
    have hF_fd : HasFDerivAt (fun w : F1PhasePt => d2FlatSkyF x σ (w.1 1, w.1 2))
        (d2FlatSkyD1 x σ (q.1 1, q.1 2) • ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp
            (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) +
         d2FlatSkyD2 x σ (q.1 1, q.1 2) • ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp
            (ContinuousLinearMap.fst ℂ F1Coord F1Coord))) q := by
      have hsum : HasFDerivAt (fun w : F1PhasePt => d2FlatSkyF x σ (w.1 1, w.1 2))
          (∑ p : FixedTangent.Index, ∑ r : FixedTangent.Index,
            (FixedTangent.metric p r * x p) •
              ((d2FlatSpinDeriv σ.1 r.1 * d2FlatSpin σ.2 (q.1 2) r.2) •
                ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) +
               (d2FlatSpin σ.1 (q.1 1) r.1 * d2FlatSpinDeriv σ.2 r.2) •
                ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)))) q := by
        dsimp only [d2FlatSkyF, rayKodModel]
        refine HasFDerivAt.fun_sum fun p _ => HasFDerivAt.fun_sum fun r _ => ?_
        have h1 := ((hSpinFDeriv σ.1 r.1 1 q).fun_mul (hSpinFDeriv σ.2 r.2 2 q)).const_mul
          (FixedTangent.metric p r) |>.mul_const (x p)
        convert h1 using 1
        apply ContinuousLinearMap.ext; intro w; simp; ring
      convert hsum using 1
      apply ContinuousLinearMap.ext; intro w
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
        d2FlatSkyD1, d2FlatSkyD2, rayKodModel, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have h0_fd := (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt (x := q)).fun_add hF_fd
    have hproj0 : (fderiv ℂ (d2FlatStraightPhase x σ) q v).1 0 =
        v.1 0 + d2FlatSkyD1 x σ (q.1 1, q.1 2) * v.1 1 + d2FlatSkyD2 x σ (q.1 1, q.1 2) * v.1 2 := by
      have heq := (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hDiff.hasFDerivAt).unique h0_fd
      simpa [add_assoc] using congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) heq
    have hproj1 : (fderiv ℂ (d2FlatStraightPhase x σ) q v).1 1 = v.1 1 := by
      have heq := (((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hDiff.hasFDerivAt).unique
        ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) heq
    have hproj2 : (fderiv ℂ (d2FlatStraightPhase x σ) q v).1 2 = v.1 2 := by
      have heq := (((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hDiff.hasFDerivAt).unique
        ((ContinuousLinearMap.proj (R := ℂ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) heq
    simp only [Fin.sum_univ_three, d2FlatStraightPhase, hproj0, hproj1, hproj2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · intro q t
    ext i <;> fin_cases i <;> simp [d2FlatStraightPhase, f1ContactToPhase, d2FlatSkyPt, mul_comm]

private lemma d2_flatRootZero_cocycle (σ τ υ : P1P1Chart) {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    d2FlatRootZero σ τ q * d2FlatRootZero τ υ (p1p1Coord σ τ q) = d2FlatRootZero σ υ q := by
  have hfac : ∀ (ph : Bool → ℂ), (∀ b, ph b ≠ 0) →
      ∀ (a b c : Bool) (z : ℂ), (a ≠ b → z ≠ 0) →
        (if a = b then (1 : ℂ) else (ph a / ph b) * z⁻¹) *
        (if b = c then (1 : ℂ) else (ph b / ph c) * (p1FactorCoord a b z)⁻¹) =
        (if a = c then (1 : ℂ) else (ph a / ph c) * z⁻¹) := by
    intro ph hph a b c z hz
    cases a <;> cases b <;> cases c <;>
      simp [p1FactorCoord] <;> field_simp [hph false, hph true, hz]
  have hph1 : ∀ b, d2FlatPhase1 b ≠ 0 := fun b => by cases b <;> simp [d2FlatPhase1, Complex.I_ne_zero]
  have hph2 : ∀ b, d2FlatPhase2 b ≠ 0 := fun b => by cases b <;> simp [d2FlatPhase2, Complex.I_ne_zero]
  simp only [d2FlatRootZero, p1p1Coord]
  have hf1 := hfac d2FlatPhase1 hph1 σ.1 τ.1 υ.1 q.1 h1
  have hf2 := hfac d2FlatPhase2 hph2 σ.2 τ.2 υ.2 q.2 h2
  calc ((if σ.1 = τ.1 then 1 else d2FlatPhase1 σ.1 / d2FlatPhase1 τ.1 * q.1⁻¹) *
        (if σ.2 = τ.2 then 1 else d2FlatPhase2 σ.2 / d2FlatPhase2 τ.2 * q.2⁻¹)) *
       ((if τ.1 = υ.1 then 1 else d2FlatPhase1 τ.1 / d2FlatPhase1 υ.1 * (p1FactorCoord σ.1 τ.1 q.1)⁻¹) *
        (if τ.2 = υ.2 then 1 else d2FlatPhase2 τ.2 / d2FlatPhase2 υ.2 * (p1FactorCoord σ.2 τ.2 q.2)⁻¹))
      = ((if σ.1 = τ.1 then 1 else d2FlatPhase1 σ.1 / d2FlatPhase1 τ.1 * q.1⁻¹) *
          (if τ.1 = υ.1 then 1 else d2FlatPhase1 τ.1 / d2FlatPhase1 υ.1 * (p1FactorCoord σ.1 τ.1 q.1)⁻¹)) *
        ((if σ.2 = τ.2 then 1 else d2FlatPhase2 σ.2 / d2FlatPhase2 τ.2 * q.2⁻¹) *
          (if τ.2 = υ.2 then 1 else d2FlatPhase2 τ.2 / d2FlatPhase2 υ.2 * (p1FactorCoord σ.2 τ.2 q.2)⁻¹)) := by ring
    _ = _ := by rw [hf1, hf2]

private lemma d2_p1p1Coord_comp (σ τ υ : P1P1Chart) {q : ℂ × ℂ} :
    p1p1Coord τ υ (p1p1Coord σ τ q) = p1p1Coord σ υ q := by
  have hf : ∀ (a b c : Bool) (z : ℂ), p1FactorCoord b c (p1FactorCoord a b z) = p1FactorCoord a c z :=
    fun a b c z => by cases a <;> cases b <;> cases c <;> simp [p1FactorCoord]
  exact Prod.ext (hf σ.1 τ.1 υ.1 q.1) (hf σ.2 τ.2 υ.2 q.2)

/-! ### Section 6: Full Verification of `O_flat` and Main Theorem `S_h_4b2d2` -/

private lemma d2_flatModDom_open_conic :
    IsOpen d2FlatModDom ∧
    (∀ pt ∈ d2FlatModDom, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ d2FlatModDom) := by
  refine ⟨(isOpen_lt (continuous_fst.comp continuous_fst).norm continuous_const).inter
      ((isOpen_lt (continuous_snd.comp continuous_fst).norm continuous_const).inter
       (isOpen_ne.preimage continuous_snd)),
    fun pt hpt => ⟨hpt.2.2, fun c hc => ⟨hpt.1, hpt.2.1, mul_ne_zero hc hpt.2.2⟩⟩⟩

private lemma d2_flatObj_opModDomOv_eq (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (x : MPt) (σ τ : P1P1Chart) :
    opModDomOv (d2BuildFlatObj flatPhiOp flatStraightOp) x σ τ = d2FlatModOvDom σ τ := by
  ext pt
  simp only [opModDomOv, d2BuildFlatObj, d2FlatModOvDom, d2FlatModDom, id_eq, Set.mem_ofPred_eq]
  have hQIn : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart d2FlatOY (d2FlatQ x a b z) σ ↔
        (a ≠ σ.1 → (1 / 2 : ℝ) < ‖z.1‖) ∧ (a = σ.1 → ‖z.1‖ < 2) ∧
        (b ≠ σ.2 → (1 / 2 : ℝ) < ‖z.2‖) ∧ (b = σ.2 → ‖z.2‖ < 2) :=
    hD1.2.2.2.2.2.1
  have hQCoord : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart d2FlatOY (d2FlatQ x a b z) σ →
      atlasCoord d2FlatPhiY (d2FlatQ x a b z) σ = d2FlatSkyPt x σ (p1p1Coord (a, b) σ z) :=
    hD1.2.2.2.2.2.2.1
  have hIn1 : AtlasInChart d2FlatOY (d2FlatQ x σ.1 σ.2 pt.1) σ ↔ ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 := by
    rw [hQIn]; simp
  have hIn2 : AtlasInChart d2FlatOY (d2FlatQ x σ.1 σ.2 pt.1) τ ↔
      (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖pt.1.1‖) ∧ (σ.1 = τ.1 → ‖pt.1.1‖ < 2) ∧
      (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖pt.1.2‖) ∧ (σ.2 = τ.2 → ‖pt.1.2‖ < 2) :=
    hQIn x σ.1 σ.2 pt.1 τ
  constructor
  · rintro ⟨⟨h1, h2, ht⟩, _, _, _, hin2, _, _⟩
    have h2' := hIn2.mp hin2
    exact ⟨⟨h1, h2, ht⟩, h2'.1, h2'.2.2.1⟩
  · rintro ⟨⟨h1, h2, ht⟩, hlo1, hlo2⟩
    have hin1 : AtlasInChart d2FlatOY (d2FlatQ x σ.1 σ.2 pt.1) σ := hIn1.mpr ⟨h1, h2⟩
    have hin2 : AtlasInChart d2FlatOY (d2FlatQ x σ.1 σ.2 pt.1) τ :=
      hIn2.mpr ⟨hlo1, fun _ => h1, hlo2, fun _ => h2⟩
    have hcoord : atlasCoord d2FlatPhiY (d2FlatQ x σ.1 σ.2 pt.1) σ = d2FlatSkyPt x σ pt.1 := by
      rw [hQCoord x σ.1 σ.2 pt.1 σ hin1]; simp [p1p1Coord, p1FactorCoord]
    have hne1 : σ.1 ≠ τ.1 → pt.1.1 ≠ 0 := fun h h0 => by have := hlo1 h; rw [h0, norm_zero] at this; linarith
    have hne2 : σ.2 ≠ τ.2 → pt.1.2 ≠ 0 := fun h h0 => by have := hlo2 h; rw [h0, norm_zero] at this; linarith
    refine ⟨⟨h1, h2, ht⟩, hne1, hne2, hin1, hin2, ?_, ?_, ?_, ht⟩
    · refine ⟨ht, ?_⟩
      rw [hcoord, d2_f1PhaseToContact_contactToPhase _ ht]
      exact ⟨⟨h1, h2⟩, hlo1, hlo2⟩
    · by_cases hs1 : σ.1 = τ.1
      · simpa [p1p1Coord, p1FactorCoord, hs1] using h1
      · simp only [p1p1Coord, p1FactorCoord, hs1, ↓reduceIte, norm_inv]
        rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
        exact inv_strictAnti₀ (by norm_num) (hlo1 hs1)
    · by_cases hs2 : σ.2 = τ.2
      · simpa [p1p1Coord, p1FactorCoord, hs2] using h2
      · simp only [p1p1Coord, p1FactorCoord, hs2, ↓reduceIte, norm_inv]
        rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
        exact inv_strictAnti₀ (by norm_num) (hlo2 hs2)

private def D2FlatCProps
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym) : Prop :=
  (∀ σ τ : P1P1Chart,
    f1IsSheafLocalOpMap f1ConicSector (d2FlatPhaseDom σ τ)
      (flatPhiOp σ τ) (d2FlatPhiPhase σ τ)) ∧
  (∀ σ : P1P1Chart, flatPhiOp σ σ = id) ∧
  (∀ (σ τ υ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
    IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ d2FlatPhaseDom σ τ ∩ d2FlatPhaseDom σ υ →
    Set.MapsTo (d2FlatPhiPhase σ τ) V_tgt (d2FlatPhaseDom τ υ) →
    Set.MapsTo (d2FlatPhiPhase σ υ) V_tgt V_src →
    f1ZIsAnalytic m V_src P →
    f1ZEqOn V_tgt (flatPhiOp σ τ (flatPhiOp τ υ P)) (flatPhiOp σ υ P)) ∧
  (∀ (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
    IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ d2FlatPhaseDom σ τ →
    Set.MapsTo (fun q => h4LinearBasePhase (Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]) (d2FlatPhiPhase σ τ q)) V_tgt V_src →
    f1ZIsAnalytic m V_src P →
    f1ZEqOn V_tgt (flatPhiOp σ τ (h4LinearBaseOp (Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]) P))
      (h4LinearBaseOp (Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]) (flatPhiOp (σ.2, σ.1) (τ.2, τ.1) P))) ∧
  (∀ (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
    IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ d2FlatPhaseDom σ τ →
    Set.MapsTo (d2FlatPhiPhase σ τ) V_tgt V_src →
    f1ZIsAnalytic m V_src P →
    f1ZEqOn V_tgt (f1ZConj (flatPhiOp σ τ (f1ZConj P))) (flatPhiOp σ τ P)) ∧
  (∀ σ τ : P1P1Chart,
    f1ZEqOn (d2FlatPhaseDom σ τ) (flatPhiOp σ τ g1OpP0) g1OpP0 ∧
    f1ZEqOn (d2FlatPhaseDom σ τ) (flatPhiOp σ τ (g1OpDq 0))
      (if σ.1 = τ.1 then g1OpDq 0 else d2FlatPhi1Dq0) ∧
    f1ZEqOn (d2FlatPhaseDom σ τ) (flatPhiOp σ τ (g1OpDq 1))
      (if σ.2 = τ.2 then g1OpDq 1 else d2FlatPhi2Dq1)) ∧
  (∀ (x : MPt) (σ : P1P1Chart),
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector
      (flatStraightOp x σ) (d2FlatStraightPhase x σ)) ∧
  (∀ (σ : P1P1Chart) (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
    IsOpen V → f1IsConic V → V ⊆ f1ConicSector → f1ZIsAnalytic m V P →
    f1ZEqOn V (flatStraightOp 0 σ P) P) ∧
  (∀ (x y : MPt) (σ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
    IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ f1ConicSector →
    Set.MapsTo (d2FlatStraightPhase (x + y) σ) V_tgt V_src →
    f1ZIsAnalytic m V_src P →
    f1ZEqOn V_tgt (flatStraightOp x σ (flatStraightOp y σ P)) (flatStraightOp (x + y) σ P)) ∧
  (∀ (x : MPt) (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
    IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
    IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ d2FlatPhaseDom σ τ →
    Set.MapsTo (fun q => d2FlatPhiPhase σ τ (d2FlatStraightPhase x σ q)) V_tgt V_src →
    f1ZIsAnalytic m V_src P →
    f1ZEqOn V_tgt (flatStraightOp x σ (flatPhiOp σ τ P))
      (flatPhiOp σ τ (flatStraightOp x τ P)))

private lemma d2_flatTauHelpers
    (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hProps : D2FlatCProps flatPhiOp flatStraightOp) :
    let O := d2BuildFlatObj flatPhiOp flatStraightOp
    (∀ σ τ : P1P1Chart,
      h4IsOpModSemiOn f1ConicSector (d2FlatModOvDom τ σ) (d2FlatModOvDom σ τ)
        h4GermStdModAct h4GermStdModAct (flatPhiOp σ τ) (O.tauMod 0 σ τ) ∧
      opModEqOn (d2FlatModOvDom σ τ) (O.tauMod 0 σ τ opModGen0) (d2FlatRootSec σ τ)) ∧
    (∀ (σ τ : P1P1Chart) (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)),
      IsOpen W_src → (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ d2FlatModOvDom τ σ →
      IsOpen W_tgt → (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
      W_tgt ⊆ d2FlatModOvDom σ τ →
      (∀ pt ∈ W_tgt, (p1p1Coord σ τ pt.1, pt.2) ∈ W_src) →
      h4IsOpModSemiOn f1ConicSector W_src W_tgt h4GermStdModAct h4GermStdModAct (flatPhiOp σ τ) (O.tauMod 0 σ τ)) ∧
    (∀ (σ τ : P1P1Chart) (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)) (v : OpModSec),
      IsOpen W_src → (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ d2FlatModOvDom τ σ →
      IsOpen W_tgt → (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
      W_tgt ⊆ d2FlatModOvDom σ τ →
      (∀ pt ∈ W_tgt, (p1p1Coord σ τ pt.1, pt.2) ∈ W_src) →
      opModIsAnalytic 0 W_src v →
      ∀ pt ∈ W_tgt,
        opModPrincipal 0 (O.tauMod 0 σ τ v) pt.1 pt.2 =
          opModPrincipal 0 v (p1p1Coord σ τ pt.1) pt.2 * d2FlatRootZero σ τ pt.1) := by
  rcases hProps with ⟨hPhiSheaf, _, _, _, _, hPhiGen, _, _, _, _⟩
  set O := d2BuildFlatObj flatPhiOp flatStraightOp
  have hDom := d2_flatDomains_open_conic hD1
  have hOvOC : ∀ σ τ, IsOpen (d2FlatModOvDom σ τ) ∧
      (∀ pt ∈ d2FlatModOvDom σ τ, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ d2FlatModOvDom σ τ) :=
    fun σ τ => ⟨d2_flatModOvDom_open σ τ,
      fun pt hpt => ⟨hpt.1.2.2, fun c hc => ⟨⟨hpt.1.1, hpt.1.2.1, mul_ne_zero hc hpt.1.2.2⟩, hpt.2⟩⟩⟩
  have hTauSemi : ∀ σ τ : P1P1Chart,
      h4IsOpModSemiOn f1ConicSector (d2FlatModOvDom τ σ) (d2FlatModOvDom σ τ)
        h4GermStdModAct h4GermStdModAct (flatPhiOp σ τ) (O.tauMod 0 σ τ) ∧
      opModEqOn (d2FlatModOvDom σ τ) (O.tauMod 0 σ τ opModGen0) (d2FlatRootSec σ τ) := by
    intro σ τ
    have hAnn := d2_flatRootSec_annihilated hA hPhiGen σ τ
    have hDom_o : IsOpen (d2FlatPhaseDom σ τ) := d2_flatPhaseDom_open σ τ
    have hDom_c : f1IsConic (d2FlatPhaseDom σ τ) := fun q hq c hc => ⟨mul_ne_zero hc hq.1, hq.2⟩
    have hPhiCont_dom : ContinuousOn (d2FlatPhiPhase σ τ) (d2FlatPhaseDom σ τ) := by
      have h1ne : ∀ q ∈ d2FlatPhaseDom σ τ, σ.1 ≠ τ.1 → q.1 1 ≠ 0 := fun q hq h1 h => by
        rcases hq.2.1 with h' | h'; · exact h1 h'
        · rw [h, norm_zero] at h'; linarith
      have h2ne : ∀ q ∈ d2FlatPhaseDom σ τ, σ.2 ≠ τ.2 → q.1 2 ≠ 0 := fun q hq h2 h => by
        rcases hq.2.2 with h' | h'; · exact h2 h'
        · rw [h, norm_zero] at h'; linarith
      have hPhi1Cont : ContinuousOn d2FlatPhi1 {y : P9Pt | y 1 ≠ 0} := by
        refine continuousOn_pi.mpr fun k => ?_
        fin_cases k
        · exact (((continuous_apply 1).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 0).continuousOn)
        · exact (continuous_apply 1).continuousOn.inv₀ fun _ h => h
        · exact ((continuous_apply 0).neg.sub ((continuous_apply 1).mul (continuous_apply 2))).continuousOn
        · exact (((continuous_apply 1).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 3).continuousOn)
        · exact (continuous_apply 4).continuousOn
      have hPhi2Cont : ContinuousOn d2FlatPhi2 {y : P9Pt | y 4 ≠ 0} := by
        refine continuousOn_pi.mpr fun k => ?_
        fin_cases k
        · exact (((continuous_apply 4).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 0).continuousOn)
        · exact (continuous_apply 1).continuousOn
        · exact (((continuous_apply 4).continuousOn.inv₀ fun _ h => h).mul (continuous_apply 2).continuousOn)
        · exact ((continuous_apply 0).neg.sub ((continuous_apply 4).mul (continuous_apply 3))).continuousOn
        · exact (continuous_apply 4).continuousOn.inv₀ fun _ h => h
      have hPhiYCont : ContinuousOn (fun q => d2FlatPhiY σ τ (f1PhaseToContact q)) (d2FlatPhaseDom σ τ) := by
        have hstep1 : ContinuousOn (fun q => (if σ.1 = τ.1 then id else d2FlatPhi1) (f1PhaseToContact q))
            (d2FlatPhaseDom σ τ) := by
          by_cases h1 : σ.1 = τ.1
          · simp only [h1, ↓reduceIte, id_eq]; exact d2_f1PhaseToContact_cont.mono fun _ h => h.1
          · simp only [h1, ↓reduceIte]
            exact hPhi1Cont.comp (d2_f1PhaseToContact_cont.mono fun _ h => h.1)
              fun q hq => by simpa [f1PhaseToContact] using h1ne q hq h1
        by_cases h2 : σ.2 = τ.2
        · simpa [d2FlatPhiY, h2] using hstep1
        · simp only [d2FlatPhiY, h2, ↓reduceIte]
          refine hPhi2Cont.comp hstep1 fun q hq => ?_
          by_cases h1 : σ.1 = τ.1 <;> simpa [h1, d2FlatPhi1, f1PhaseToContact] using h2ne q hq h2
      have hCYCont : ContinuousOn (fun q => d2FlatCY σ τ (f1PhaseToContact q)) (d2FlatPhaseDom σ τ) := by
        have hc1 : ContinuousOn (fun q : F1PhasePt => if σ.1 = τ.1 then (1 : ℂ) else (q.1 1)⁻¹) (d2FlatPhaseDom σ τ) := by
          by_cases h1 : σ.1 = τ.1; · simp only [h1, ↓reduceIte]; exact continuousOn_const
          · simp only [h1, ↓reduceIte]
            exact ((continuous_apply 1).comp continuous_fst).continuousOn.inv₀ fun q hq => h1ne q hq h1
        have hc2 : ContinuousOn (fun q : F1PhasePt => if σ.2 = τ.2 then (1 : ℂ) else (q.1 2)⁻¹) (d2FlatPhaseDom σ τ) := by
          by_cases h2 : σ.2 = τ.2; · simp only [h2, ↓reduceIte]; exact continuousOn_const
          · simp only [h2, ↓reduceIte]
            exact ((continuous_apply 2).comp continuous_fst).continuousOn.inv₀ fun q hq => h2ne q hq h2
        have hCYeq : (fun q => d2FlatCY σ τ (f1PhaseToContact q)) =
            (fun q => (if σ.1 = τ.1 then (1 : ℂ) else (q.1 1)⁻¹) * (if σ.2 = τ.2 then (1 : ℂ) else (q.1 2)⁻¹)) := by
          funext q; simp [d2FlatCY, f1PhaseToContact]
        rw [hCYeq]; exact hc1.mul hc2
      have hCYne : ∀ q ∈ d2FlatPhaseDom σ τ, d2FlatCY σ τ (f1PhaseToContact q) ≠ 0 := fun q hq => by
        simp only [d2FlatCY, f1PhaseToContact]
        refine mul_ne_zero ?_ ?_
        · split_ifs with h1; · exact one_ne_zero
          · exact inv_ne_zero (h1ne q hq h1)
        · split_ifs with h2; · exact one_ne_zero
          · exact inv_ne_zero (h2ne q hq h2)
      have htCont : ContinuousOn (fun q => (d2FlatCY σ τ (f1PhaseToContact q))⁻¹ * q.2 0) (d2FlatPhaseDom σ τ) :=
        (hCYCont.inv₀ hCYne).mul ((continuous_apply 0).comp continuous_snd).continuousOn
      refine (continuousOn_pi.mpr fun k => ?_).prodMk (continuousOn_pi.mpr fun k => ?_)
      · fin_cases k
        · exact (continuous_apply (0 : Fin 5)).comp_continuousOn hPhiYCont
        · exact (continuous_apply (1 : Fin 5)).comp_continuousOn hPhiYCont
        · exact (continuous_apply (4 : Fin 5)).comp_continuousOn hPhiYCont
      · fin_cases k
        · exact htCont
        · exact htCont.mul ((continuous_apply (2 : Fin 5)).comp_continuousOn hPhiYCont)
        · exact htCont.mul ((continuous_apply (3 : Fin 5)).comp_continuousOn hPhiYCont)
    refine hA.2.2.2.1.1 f1ConicSector (d2FlatPhaseDom σ τ) (d2FlatModOvDom τ σ) (d2FlatModOvDom σ τ)
      (d2FlatPhiPhase σ τ) (flatPhiOp σ τ) (d2FlatRootSec σ τ)
      d2_f1ConicSector_open (fun _ h _ hc => mul_ne_zero hc h) subset_rfl
      hDom_o hDom_c (hOvOC τ σ).1 (hOvOC τ σ).2 (hOvOC σ τ).1 (hOvOC σ τ).2
      hPhiCont_dom (fun q hq c hc => d2_flatPhiPhase_hom hq.1 hc)
      (fun q hq => by
        change (d2FlatCY σ τ (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0
        refine mul_ne_zero (inv_ne_zero ?_) hq.1
        simp only [d2FlatCY, f1PhaseToContact]
        refine mul_ne_zero ?_ ?_
        · split_ifs with h1; · exact one_ne_zero
          · intro h; rcases hq.2.1 with h' | h'; · exact h1 h'
            · rw [inv_eq_zero] at h; change q.1 1 = 0 at h; rw [h, norm_zero] at h'; linarith
        · split_ifs with h2; · exact one_ne_zero
          · intro h; rcases hq.2.2 with h' | h'; · exact h2 h'
            · rw [inv_eq_zero] at h; change q.1 2 = 0 at h; rw [h, norm_zero] at h'; linarith)
      (hPhiSheaf σ τ)
      (fun pt hpt => hpt.1.2.2)
      (fun pt hpt => ⟨hpt.1.2.2,
        if h1 : σ.1 = τ.1 then Or.inl h1 else Or.inr ⟨by simpa using hpt.2.1 h1, by simpa using hpt.1.1⟩,
        if h2 : σ.2 = τ.2 then Or.inl h2 else Or.inr ⟨by simpa using hpt.2.2 h2, by simpa using hpt.1.2.1⟩⟩)
      (fun pt hpt => by
        set t' : ℂ := (if σ.1 = τ.1 then 1 else pt.1.1) * (if σ.2 = τ.2 then 1 else pt.1.2) * pt.2
        have ht' : t' ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero ?_ ?_) hpt.1.2.2
          · split_ifs with h1; · exact one_ne_zero
            · intro h; have := hpt.2.1 h1; rw [h, norm_zero] at this; linarith
          · split_ifs with h2; · exact one_ne_zero
            · intro h; have := hpt.2.2 h2; rw [h, norm_zero] at this; linarith
        refine ⟨p1p1Coord σ τ pt.1, t', ⟨⟨?_, ?_, ht'⟩, ?_, ?_⟩, ?_⟩
        · by_cases h1 : σ.1 = τ.1
          · simpa [p1p1Coord, p1FactorCoord, h1] using hpt.1.1
          · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte, norm_inv]
            rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hpt.2.1 h1)
        · by_cases h2 : σ.2 = τ.2
          · simpa [p1p1Coord, p1FactorCoord, h2] using hpt.1.2.1
          · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte, norm_inv]
            rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hpt.2.2 h2)
        · intro h1; have h1' : σ.1 ≠ τ.1 := Ne.symm h1
          simp only [p1p1Coord, p1FactorCoord, h1', ↓reduceIte, norm_inv]
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact inv_strictAnti₀ (by linarith [hpt.2.1 h1']) hpt.1.1
        · intro h2; have h2' : σ.2 ≠ τ.2 := Ne.symm h2
          simp only [p1p1Coord, p1FactorCoord, h2', ↓reduceIte, norm_inv]
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact inv_strictAnti₀ (by linarith [hpt.2.2 h2']) hpt.1.2.1
        · exact d2_flatPhiPhase_lift_zero σ τ pt.1 pt.2)
      hAnn.1 hAnn.2.1 hAnn.2.2
  -- Shrinkable `tauMod` semilinearity on arbitrary `OpModOvPair`
  have hTauSemiSub : ∀ (σ τ : P1P1Chart) (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)),
      IsOpen W_src → (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ d2FlatModOvDom τ σ →
      IsOpen W_tgt → (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
      W_tgt ⊆ d2FlatModOvDom σ τ →
      (∀ pt ∈ W_tgt, (p1p1Coord σ τ pt.1, pt.2) ∈ W_src) →
      h4IsOpModSemiOn f1ConicSector W_src W_tgt h4GermStdModAct h4GermStdModAct (flatPhiOp σ τ) (O.tauMod 0 σ τ) := by
    intro σ τ W_src W_tgt hWso hWsc hWss hWto hWtc hWts hMapsW
    have hAnn := d2_flatRootSec_annihilated hA hPhiGen σ τ
    have hRoot_sub : opModIsAnalytic 0 W_tgt (d2FlatRootSec σ τ) :=
      hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_tgt (d2FlatRootZero σ τ) hWto hWtc
        (fun pt hpt => by
          have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if σ.1 = τ.1 then (1 : ℂ) else
              (d2FlatPhase1 σ.1 / d2FlatPhase1 τ.1) * (q.1)⁻¹) pt.1 := by
            by_cases h1 : σ.1 = τ.1; · simp only [h1, ↓reduceIte]; exact analyticAt_const
            · simp only [h1, ↓reduceIte]
              exact analyticAt_const.mul (analyticAt_fst.inv fun h => by
                have := (hWts hpt).2.1 h1; rw [h, norm_zero] at this; linarith)
          have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if σ.2 = τ.2 then (1 : ℂ) else
              (d2FlatPhase2 σ.2 / d2FlatPhase2 τ.2) * (q.2)⁻¹) pt.1 := by
            by_cases h2 : σ.2 = τ.2; · simp only [h2, ↓reduceIte]; exact analyticAt_const
            · simp only [h2, ↓reduceIte]
              exact analyticAt_const.mul (analyticAt_snd.inv fun h => by
                have := (hWts hpt).2.2 h2; rw [h, norm_zero] at this; linarith)
          exact h1.mul h2)
    have hPhiCont_dom : ContinuousOn (d2FlatPhiPhase σ τ) (d2FlatOOp σ τ) := d2_flatPhiPhase_cont σ τ
    refine (hA.2.2.2.1.1 f1ConicSector (d2FlatOOp σ τ) W_src W_tgt
      (d2FlatPhiPhase σ τ) (flatPhiOp σ τ) (d2FlatRootSec σ τ)
      d2_f1ConicSector_open (fun _ h _ hc => mul_ne_zero hc h) subset_rfl
      (hDom.2.1 σ τ).1 (hDom.2.1 σ τ).2.1 hWso hWsc hWto hWtc
      hPhiCont_dom (fun q hq c hc => d2_flatPhiPhase_hom hq.1 hc)
      (fun q hq => d2_flatPhiPhase_mem_conic hq)
      (fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hPhiSheaf σ τ V1 V2 h1o h1c h1s h2o h2c (h2s.trans (hDom.2.1 σ τ).2.2.2) hM)
      (fun pt hpt => (hWsc pt hpt).1)
      (fun pt hpt => ⟨(hWtc pt hpt).1, by
        have h := hWts hpt
        simp only [d2FlatOY, d2FlatUY, f1PhaseToContact, Set.mem_ofPred_eq]
        exact ⟨⟨h.1.1, h.1.2.1⟩, h.2.1, h.2.2⟩⟩)
      (fun pt hpt => by
        set cfac : ℂ := (if σ.1 = τ.1 then 1 else pt.1.1) * (if σ.2 = τ.2 then 1 else pt.1.2)
        have hcfac : cfac ≠ 0 := mul_ne_zero
          (by split_ifs with h1; · exact one_ne_zero
              · intro h; have := (hWts hpt).2.1 h1; rw [h, norm_zero] at this; linarith)
          (by split_ifs with h2; · exact one_ne_zero
              · intro h; have := (hWts hpt).2.2 h2; rw [h, norm_zero] at this; linarith)
        refine ⟨p1p1Coord σ τ pt.1, cfac * pt.2, (hWsc _ (hMapsW pt hpt)).2 cfac hcfac,
          d2_flatPhiPhase_lift_zero σ τ pt.1 pt.2⟩)
      hRoot_sub
      (fun d pt hpt => hAnn.2.1 d pt (hWts hpt))
      (fun i d pt hpt => hAnn.2.2 i d pt (hWts hpt))).1
  -- Principal symbol of `O.tauMod 0 σ τ v` at order 0 when `v` is analytic of order 0
  have hTauPrin : ∀ (σ τ : P1P1Chart) (W_src W_tgt : Set ((ℂ × ℂ) × ℂ)) (v : OpModSec),
      IsOpen W_src → (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ d2FlatModOvDom τ σ →
      IsOpen W_tgt → (∀ pt ∈ W_tgt, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_tgt) →
      W_tgt ⊆ d2FlatModOvDom σ τ →
      (∀ pt ∈ W_tgt, (p1p1Coord σ τ pt.1, pt.2) ∈ W_src) →
      opModIsAnalytic 0 W_src v →
      ∀ pt ∈ W_tgt,
        opModPrincipal 0 (O.tauMod 0 σ τ v) pt.1 pt.2 =
          opModPrincipal 0 v (p1p1Coord σ τ pt.1) pt.2 * d2FlatRootZero σ τ pt.1 := by
    intro σ τ W_src W_tgt v hWso hWsc hWss hWto hWtc hWts hMapsW hv pt hpt
    -- Use `hTauSemiSub` on `P := fun d y p => v d (y 1, y 2) (p 0)`? Better: directly from order-0 symbol law!
    set U_src : Set F1PhasePt := {q ∈ f1ConicSector | ((q.1 1, q.1 2), q.2 0) ∈ W_src}
    have hUsrc_o : IsOpen U_src := d2_f1ConicSector_open.inter <| hWso.preimage <|
      (((continuous_apply (1 : Fin 3)).comp continuous_fst).prodMk
       ((continuous_apply (2 : Fin 3)).comp continuous_fst)).prodMk
      ((continuous_apply (0 : Fin 3)).comp continuous_snd)
    have hUsrc_c : f1IsConic U_src := fun q hq c hc =>
      ⟨mul_ne_zero hc hq.1, (hWsc _ hq.2).2 c hc⟩
    set Pv : F1ZSym := fun d y p => v d (y 1, y 2) (p 0)
    have hPv_ana : f1ZIsAnalytic 0 U_src Pv := by
      refine ⟨fun d hd q hq => hv.1 d hd _ hq.2, hUsrc_o, hUsrc_c, fun r => ?_, fun K hK hKs => ?_⟩
      · let hmap : ContinuousLinearMap (RingHom.id ℂ) F1PhasePt H3ModPt :=
          (ContinuousLinearMap.pi fun i : Fin 2 =>
            (ContinuousLinearMap.proj (R := ℂ) i.succ).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
          ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
        refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
        · have hfun : f1Piece (f1ToDrop 0 Pv) r = fun w : F1PhasePt => h3ModPiece (opModToH3Form 0 v) r (hmap w) := by
            funext w; simp [f1Piece, f1ToDrop, Pv, h3ModPiece, opModToH3Form, hmap]
          have hmem : hmap q ∈ opModToH3Set W_src := by simpa [opModToH3Set, hmap] using hq.2
          rw [hfun]
          exact ((hv.2.2.2.2.1 r).1 (hmap q) hmem).comp (hmap.analyticAt q)
        · have hmem : hmap q ∈ opModToH3Set W_src := by simpa [opModToH3Set, hmap] using hq.2
          simpa [f1Piece, f1ToDrop, Pv, h3ModPiece, opModToH3Form, hmap] using
            (hv.2.2.2.2.1 r).2 (hmap q) hmem c hc
      · set hmap : F1PhasePt → H3ModPt := fun q => (![q.1 1, q.1 2], q.2 0)
        have hcont : Continuous hmap :=
          (continuous_pi fun i : Fin 2 => by
            fin_cases i
            · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
            · exact (continuous_apply (2 : Fin 3)).comp continuous_fst).prodMk
            ((continuous_apply (0 : Fin 3)).comp continuous_snd)
        obtain ⟨M, A, hM, hA', hbd⟩ := hv.2.2.2.2.2 (hmap '' K) (hK.image hcont)
          (Set.image_subset_iff.mpr fun q hq => (hKs hq).2)
        exact ⟨M, A, hM, hA', fun r q hq => hbd r (hmap q) ⟨q, hq, rfl⟩⟩
    set U_tgt : Set F1PhasePt := d2FlatOOp σ τ ∩ d2FlatPhiPhase σ τ ⁻¹' U_src
    have hUtgt_o : IsOpen U_tgt := (d2_flatPhiPhase_cont σ τ).isOpen_inter_preimage (hDom.2.1 σ τ).1 hUsrc_o
    have hUtgt_c : f1IsConic U_tgt := fun q hq c hc =>
      ⟨(hDom.2.1 σ τ).2.1 q hq.1 c hc, by
        change d2FlatPhiPhase σ τ (q.1, c • q.2) ∈ U_src
        rw [d2_flatPhiPhase_hom hq.1.1 hc]; exact hUsrc_c _ hq.2 c hc⟩
    have hLoc := hPhiSheaf σ τ U_src U_tgt hUsrc_o hUsrc_c (fun _ h => h.1)
      hUtgt_o hUtgt_c (Set.inter_subset_left.trans (hDom.2.1 σ τ).2.2.2) (fun _ h => h.2)
    have hPhiPv := hLoc.2.2.2.2.1 0 Pv hPv_ana
    have hLiftTgt : ∀ x0 ∈ W_tgt, ((![0, x0.1.1, x0.1.2], ![x0.2, 0, 0]) : F1PhasePt) ∈ U_tgt := fun x0 hx0 => by
      have hmemO : ((![0, x0.1.1, x0.1.2], ![x0.2, 0, 0]) : F1PhasePt) ∈ d2FlatOOp σ τ :=
        ⟨(hWtc x0 hx0).1, ⟨(hWts hx0).1.1, (hWts hx0).1.2.1⟩, (hWts hx0).2.1, (hWts hx0).2.2⟩
      refine ⟨hmemO, d2_flatPhiPhase_mem_conic hmemO, ?_⟩
      set cfac : ℂ := (if σ.1 = τ.1 then 1 else x0.1.1) * (if σ.2 = τ.2 then 1 else x0.1.2)
      have hcfac : cfac ≠ 0 := mul_ne_zero
        (by split_ifs with h1; · exact one_ne_zero
            · intro h; have := (hWts hx0).2.1 h1; rw [h, norm_zero] at this; linarith)
        (by split_ifs with h2; · exact one_ne_zero
            · intro h; have := (hWts hx0).2.2 h2; rw [h, norm_zero] at this; linarith)
      have heq : (((d2FlatPhiPhase σ τ (![0, x0.1.1, x0.1.2], ![x0.2, 0, 0])).1 1,
          (d2FlatPhiPhase σ τ (![0, x0.1.1, x0.1.2], ![x0.2, 0, 0])).1 2),
          (d2FlatPhiPhase σ τ (![0, x0.1.1, x0.1.2], ![x0.2, 0, 0])).2 0) =
          (p1p1Coord σ τ x0.1, cfac * x0.2) := by
        rw [d2_flatPhiPhase_lift_zero]; rfl
      rw [heq]; exact (hWsc _ (hMapsW x0 hx0)).2 cfac hcfac
    have hStd := hA.2.2.1 U_tgt W_tgt hUtgt_o hUtgt_c hWto hWtc hLiftTgt
    have hRootAna_t : opModIsAnalytic 0 W_tgt (d2FlatRootSec σ τ) :=
      hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_tgt (d2FlatRootZero σ τ) hWto hWtc
        (fun x0 hx0 => by
          have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if σ.1 = τ.1 then (1 : ℂ) else
              (d2FlatPhase1 σ.1 / d2FlatPhase1 τ.1) * (q.1)⁻¹) x0.1 := by
            by_cases h1 : σ.1 = τ.1; · simp only [h1, ↓reduceIte]; exact analyticAt_const
            · simp only [h1, ↓reduceIte]
              exact analyticAt_const.mul (analyticAt_fst.inv fun h => by
                have := (hWts hx0).2.1 h1; rw [h, norm_zero] at this; linarith)
          have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if σ.2 = τ.2 then (1 : ℂ) else
              (d2FlatPhase2 σ.2 / d2FlatPhase2 τ.2) * (q.2)⁻¹) x0.1 := by
            by_cases h2 : σ.2 = τ.2; · simp only [h2, ↓reduceIte]; exact analyticAt_const
            · simp only [h2, ↓reduceIte]
              exact analyticAt_const.mul (analyticAt_snd.inv fun h => by
                have := (hWts hx0).2.2 h2; rw [h, norm_zero] at this; linarith)
          exact h1.mul h2)
    have hlaw := hStd.2.2.2.2.2.2.2.2 (flatPhiOp σ τ Pv) (d2FlatRootSec σ τ) hPhiPv.1 hRootAna_t pt hpt
    dsimp only [O, d2BuildFlatObj]
    rw [hlaw, hPhiPv.2 _ (hLiftTgt pt hpt)]
    set cfac : ℂ := (if σ.1 = τ.1 then 1 else pt.1.1) * (if σ.2 = τ.2 then 1 else pt.1.2)
    have hcfac : cfac ≠ 0 := mul_ne_zero
      (by split_ifs with h1; · exact one_ne_zero
          · intro h; have := (hWts hpt).2.1 h1; rw [h, norm_zero] at this; linarith)
      (by split_ifs with h2; · exact one_ne_zero
          · intro h; have := (hWts hpt).2.2 h2; rw [h, norm_zero] at this; linarith)
    have heq : f1Principal 0 Pv (d2FlatPhiPhase σ τ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0])) =
        v 0 (p1p1Coord σ τ pt.1) (cfac * pt.2) := by
      rw [d2_flatPhiPhase_lift_zero]; rfl
    have hhom0 : v 0 (p1p1Coord σ τ pt.1) (cfac * pt.2) = v 0 (p1p1Coord σ τ pt.1) pt.2 := by
      have h := (hv.2.2.2.2.1 0).2 (![(p1p1Coord σ τ pt.1).1, (p1p1Coord σ τ pt.1).2], pt.2)
        (hMapsW pt hpt) cfac hcfac
      simpa [h3ModPiece, opModToH3Form] using h
    change f1Principal 0 Pv (d2FlatPhiPhase σ τ (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0])) *
        opModPrincipal 0 (d2FlatRootSec σ τ) pt.1 pt.2 = _
    rw [heq, hhom0]
    simp [opModPrincipal, d2FlatRootSec]
  exact ⟨hTauSemi, hTauSemiSub, hTauPrin⟩

private lemma d2_flatModCore
    (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hProps : D2FlatCProps flatPhiOp flatStraightOp)
    (x : MPt) :
    let O := d2BuildFlatObj flatPhiOp flatStraightOp
    (∀ (i : P1P1Chart) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)),
      OpModDomLiftsInto O x i U W →
      ∃ U' : Set F1PhasePt, IsOpen U' ∧ f1IsConic U' ∧ U' ⊆ f1ConicSector ∧
        Set.MapsTo (d2FlatStraightPhase x i) U' U ∧
        (∀ pt ∈ W, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U')) ∧
    h4HasOrder0SymbolLawAt O x ∧
    (∀ (a b : P1P1Chart) (Wa Wb : Set ((ℂ × ℂ) × ℂ)),
      OpModOvPair O x a b Wb Wa → OpModOvPair O x b a Wa Wb →
      ∀ d v, opModIsAnalytic d Wa v → opModEqOn Wa (O.tauMod 0 a b (O.tauMod 0 b a v)) v) := by
  have ⟨hTauSemi, hTauSemiSub, hTauPrin⟩ := d2_flatTauHelpers hD1 hA flatPhiOp flatStraightOp hProps
  rcases hProps with ⟨hPhiSheaf, hPhiDiag, hPhiCoc, _, _, hPhiGen, hStrSheaf, _, _, _⟩
  set O := d2BuildFlatObj flatPhiOp flatStraightOp
  have hDom := d2_flatDomains_open_conic hD1
  have hQCoord : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart d2FlatOY (d2FlatQ x a b z) σ →
      atlasCoord d2FlatPhiY (d2FlatQ x a b z) σ = d2FlatSkyPt x σ (p1p1Coord (a, b) σ z) :=
    hD1.2.2.2.2.2.2.1
  have hOv_eq : ∀ x σ τ, opModDomOv O x σ τ = d2FlatModOvDom σ τ :=
    fun x σ τ => d2_flatObj_opModDomOv_eq hD1 flatPhiOp flatStraightOp x σ τ
  have hActHelp : ∀ (i : P1P1Chart) (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)),
      OpModDomLiftsInto O x i U W →
      ∃ U' : Set F1PhasePt, IsOpen U' ∧ f1IsConic U' ∧ U' ⊆ f1ConicSector ∧
        Set.MapsTo (d2FlatStraightPhase x i) U' U ∧
        (∀ pt ∈ W, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U') := by
    intro i U W hL
    set U' : Set F1PhasePt := f1ConicSector ∩ d2FlatStraightPhase x i ⁻¹' U
    have hStr := d2_flatStraightPhase_basic x i
    refine ⟨U', d2_f1ConicSector_open.inter (hL.1.preimage (continuousOn_univ.mp hStr.1.continuousOn)),
      fun q hq c hc => ⟨mul_ne_zero hc hq.1, by
        change d2FlatStraightPhase x i (q.1, c • q.2) ∈ U
        rw [hStr.2.1 q c]; exact hL.2.1 _ hq.2 c hc⟩,
      Set.inter_subset_left, fun _ h => h.2, fun pt hpt => ⟨(hL.2.2.2.2.1 pt hpt).1, ?_⟩⟩
    change d2FlatStraightPhase x i (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) ∈ U
    rw [hStr.2.2.2 pt.1 pt.2]
    have hin := (hL.2.2.2.2.2.2 pt hpt).1
    have hcoord : atlasCoord d2FlatPhiY (d2FlatQ x i.1 i.2 pt.1) i = d2FlatSkyPt x i pt.1 := by
      rw [hQCoord x i.1 i.2 pt.1 i hin]; simp [p1p1Coord, p1FactorCoord]
    simpa [O, d2BuildFlatObj, hcoord] using (hL.2.2.2.2.2.2 pt hpt).2
  have hSymLaw : h4HasOrder0SymbolLawAt O x := by
    intro i U W P v hL hP hv pt hpt
    obtain ⟨U', hU'o, hU'c, hU's, hMaps, hLift⟩ := hActHelp i U W hL
    have hLoc := hStrSheaf x i U U' hL.1 hL.2.1 (hL.2.2.1.trans fun _ h => h.1)
      hU'o hU'c hU's hMaps
    have hSP := hLoc.2.2.2.2.1 0 P hP
    have hStd := hA.2.2.1 U' W hU'o hU'c hL.2.2.2.1 hL.2.2.2.2.1 hLift
    dsimp only [O, d2BuildFlatObj]
    rw [hStd.2.2.2.2.2.2.2.2 _ v hSP.1 hv pt hpt, hSP.2 _ (hLift pt hpt)]
    have hStr := d2_flatStraightPhase_basic x i
    have hin := (hL.2.2.2.2.2.2 pt hpt).1
    have hcoord : atlasCoord d2FlatPhiY (d2FlatQ x i.1 i.2 pt.1) i = d2FlatSkyPt x i pt.1 := by
      rw [hQCoord x i.1 i.2 pt.1 i hin]; simp [p1p1Coord, p1FactorCoord]
    change f1Principal 0 P (d2FlatStraightPhase x i (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0])) *
      opModPrincipal 0 v pt.1 pt.2 = _
    rw [hStr.2.2.2 pt.1 pt.2]
    simp [hcoord]
  have hCompId : ∀ (a b : P1P1Chart) (Wa Wb : Set ((ℂ × ℂ) × ℂ)),
      OpModOvPair O x a b Wb Wa → OpModOvPair O x b a Wa Wb →
      ∀ d v, opModIsAnalytic d Wa v → opModEqOn Wa (O.tauMod 0 a b (O.tauMod 0 b a v)) v := by
    intro a b Wa Wb hPa hPb d v hv
    have hSa := hTauSemiSub a b Wb Wa hPa.1 hPa.2.1 (hOv_eq x b a ▸ hPa.2.2.1)
      hPa.2.2.2.1 hPa.2.2.2.2.1 (hOv_eq x a b ▸ hPa.2.2.2.2.2.1) hPa.2.2.2.2.2.2
    have hSb := hTauSemiSub b a Wa Wb hPb.1 hPb.2.1 (hOv_eq x a b ▸ hPb.2.2.1)
      hPb.2.2.2.1 hPb.2.2.2.2.1 (hOv_eq x b a ▸ hPb.2.2.2.2.2.1) hPb.2.2.2.2.2.2
    refine hA.2.2.2.1.2 Wa (fun w => O.tauMod 0 a b (O.tauMod 0 b a w)) hPb.1 hPb.2.1
      (fun V rZ rTh hVo hrZ hrTh hW0sub => ?_) (fun pt hpt => ?_) d v hv
    · set W0 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
      set W0' : Set ((ℂ × ℂ) × ℂ) := {pt | (p1p1Coord b a pt.1, pt.2) ∈ W0}
      have hW0o : IsOpen W0 := (hVo.preimage (continuous_pi fun k => by
        fin_cases k; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter
        (isOpen_ne.preimage continuous_snd)
      have hW0c : ∀ pt ∈ W0, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W0 :=
        fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
      have hW0's : W0' ⊆ Wb := fun pt hpt => by
        have h1 := hPa.2.2.2.2.2.2 _ (hW0sub hpt)
        dsimp only [O, d2BuildFlatObj, id_eq] at h1
        rw [d2_p1p1Coord_comp] at h1
        simpa [p1p1Coord, p1FactorCoord] using h1
      have hW0'o : IsOpen W0' := by
        have hW0'_eq : W0' = Wb ∩ {pt | (p1p1Coord b a pt.1, pt.2) ∈ W0} := by
          ext pt; constructor
          · intro h; exact ⟨hW0's h, h⟩
          · exact fun h => h.2
        rw [hW0'_eq]
        have hcont : ContinuousOn (fun pt : (ℂ × ℂ) × ℂ => (p1p1Coord b a pt.1, pt.2)) Wb := by
          have hne1 : ∀ pt ∈ Wb, b.1 ≠ a.1 → pt.1.1 ≠ 0 := fun pt hpt h1 h => by
            have := (hOv_eq x b a ▸ hPb.2.2.2.2.2.1 hpt).2.1 h1; rw [h, norm_zero] at this; linarith
          have hne2 : ∀ pt ∈ Wb, b.2 ≠ a.2 → pt.1.2 ≠ 0 := fun pt hpt h2 h => by
            have := (hOv_eq x b a ▸ hPb.2.2.2.2.2.1 hpt).2.2 h2; rw [h, norm_zero] at this; linarith
          refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) continuousOn_snd
          · by_cases h1 : b.1 = a.1
            · simp [p1FactorCoord, h1]; exact (continuous_fst.comp continuous_fst).continuousOn
            · simp [p1FactorCoord, h1]
              exact (continuous_fst.comp continuous_fst).continuousOn.inv₀ fun pt hpt => hne1 pt hpt h1
          · by_cases h2 : b.2 = a.2
            · simp [p1FactorCoord, h2]; exact (continuous_snd.comp continuous_fst).continuousOn
            · simp [p1FactorCoord, h2]
              exact (continuous_snd.comp continuous_fst).continuousOn.inv₀ fun pt hpt => hne2 pt hpt h2
        exact hcont.isOpen_inter_preimage hPb.2.2.2.1 hW0o
      have hW0'c : ∀ pt ∈ W0', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W0' :=
        fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
      have hS0b := hTauSemiSub b a W0 W0' hW0o hW0c (hW0sub.trans (hOv_eq x a b ▸ hPb.2.2.1))
        hW0'o hW0'c (hW0's.trans (hOv_eq x b a ▸ hPb.2.2.2.2.2.1)) (fun _ h => h)
      have hS0a := hTauSemiSub a b W0' W0 hW0'o hW0'c (hW0's.trans (hOv_eq x b a ▸ hPa.2.2.1))
        hW0o hW0c (hW0sub.trans (hOv_eq x a b ▸ hPa.2.2.2.2.2.1))
        (fun pt hpt => by
          change (p1p1Coord b a (p1p1Coord a b pt.1), pt.2) ∈ W0
          rw [d2_p1p1Coord_comp]; simpa [p1p1Coord, p1FactorCoord] using hpt)
      refine ⟨fun d m1 m2 h1 h2 heq => hS0a.1 d _ _ (hS0b.2.2.2.1 d m1 h1) (hS0b.2.2.2.1 d m2 h2) (hS0b.1 d m1 m2 h1 h2 heq),
        fun d m1 m2 h1 h2 k pt hpt => by
          have hAddM : ∀ {S : Set ((ℂ × ℂ) × ℂ)} {u1 u2 : OpModSec}, opModIsAnalytic d S u1 → opModIsAnalytic d S u2 →
              opModIsAnalytic d S (opModAdd u1 u2) := fun {S u1 u2} hu1 hu2 =>
            ⟨fun d' hd' w hw => by simp [opModAdd, hu1.1 d' hd' w hw, hu2.1 d' hd' w hw],
             hu1.2.1, hu1.2.2.1, hu1.2.2.2.1,
             fun r => ⟨(hu1.2.2.2.2.1 r).1.add (hu2.2.2.2.2.1 r).1, fun qt hqt c hc => by
               have e1 := (hu1.2.2.2.2.1 r).2 qt hqt c hc; have e2 := (hu2.2.2.2.2.1 r).2 qt hqt c hc
               simp only [h3ModPiece, opModToH3Form, opModAdd] at e1 e2 ⊢; rw [e1, e2]; ring⟩,
             fun K hK hKs => by
               obtain ⟨M1, A1, _, hA1, hb1⟩ := hu1.2.2.2.2.2 K hK hKs
               obtain ⟨M2, A2, _, hA2, hb2⟩ := hu2.2.2.2.2.2 K hK hKs
               refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun r qt hqt => ?_⟩
               have e1 := hb1 r qt hqt; have e2 := hb2 r qt hqt
               have h1' : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
               have h2' : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
               calc ‖opModToH3Form d (opModAdd u1 u2) r qt.1 qt.2‖
                   ≤ ‖opModToH3Form d u1 r qt.1 qt.2‖ + ‖opModToH3Form d u2 r qt.1 qt.2‖ := norm_add_le _ _
                 _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add e1 e2
                 _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
                 _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩
          exact (hS0a.1 d _ _ (hS0b.2.2.2.1 d _ (hAddM h1 h2))
            (hAddM (hS0b.2.2.2.1 d m1 h1) (hS0b.2.2.2.1 d m2 h2)) (hS0b.2.1 d m1 m2 h1 h2) k pt hpt).trans
            (hS0a.2.1 d _ _ (hS0b.2.2.2.1 d m1 h1) (hS0b.2.2.2.1 d m2 h2) k pt hpt),
        fun d c w hw k pt hpt => by
          have hSmM : ∀ {S : Set ((ℂ × ℂ) × ℂ)} {u : OpModSec}, opModIsAnalytic d S u →
              opModIsAnalytic d S (opModSmul c u) := fun {S u} hu =>
            ⟨fun d' hd' z hz => by simp [opModSmul, hu.1 d' hd' z hz], hu.2.1, hu.2.2.1, hu.2.2.2.1,
             fun r => ⟨analyticOnNhd_const.mul (hu.2.2.2.2.1 r).1, fun qt hqt s hs => by
               have e := (hu.2.2.2.2.1 r).2 qt hqt s hs
               simp only [h3ModPiece, opModToH3Form, opModSmul] at e ⊢; rw [e]; ring⟩,
             fun K hK hKs => by
               obtain ⟨M1, A1, _, hA1, hb1⟩ := hu.2.2.2.2.2 K hK hKs
               refine ⟨‖c‖ * M1, A1, by positivity, hA1, fun r qt hqt => ?_⟩
               calc ‖opModToH3Form d (opModSmul c u) r qt.1 qt.2‖ = ‖c‖ * ‖opModToH3Form d u r qt.1 qt.2‖ := norm_mul _ _
                 _ ≤ ‖c‖ * (M1 * A1 ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hb1 r qt hqt) (norm_nonneg c)
                 _ = ‖c‖ * M1 * A1 ^ r * (r.factorial : ℝ) := by ring⟩
          exact (hS0a.1 d _ _ (hS0b.2.2.2.1 d _ (hSmM hw)) (hSmM (hS0b.2.2.2.1 d w hw))
            (hS0b.2.2.1 d c w hw) k pt hpt).trans (hS0a.2.2.1 d c _ (hS0b.2.2.2.1 d w hw) k pt hpt),
        fun d w hw => hS0a.2.2.2.1 d _ (hS0b.2.2.2.1 d w hw),
        fun m d P w hP hw k pt hpt => by
          have hT_oc := d2_h3Tube_open_conic (rZ := rZ) (rTh := rTh) hVo
          have hT_o : IsOpen (h3Tube V rZ rTh) := hT_oc.1
          have hT_c : f1IsConic (h3Tube V rZ rTh) := hT_oc.2
          have hT_subO : h3Tube V rZ rTh ⊆ d2FlatOOp a b := fun q hq => by
            have hmem : ((q.1 1, q.1 2), q.2 0) ∈ W0 := ⟨hq.2.1, hq.1⟩
            have hOv := hOv_eq x a b ▸ hPb.2.2.1 (hW0sub hmem)
            exact ⟨hq.1, ⟨hOv.1.1, hOv.1.2.1⟩, hOv.2.1, hOv.2.2⟩
          set U_mid : Set F1PhasePt := d2FlatOOp b a ∩ d2FlatPhiPhase b a ⁻¹' h3Tube V rZ rTh
          have hUmid_o : IsOpen U_mid := (d2_flatPhiPhase_cont b a).isOpen_inter_preimage (hDom.2.1 b a).1 hT_o
          have hUmid_c : f1IsConic U_mid := fun q hq c hc =>
            ⟨(hDom.2.1 b a).2.1 q hq.1 c hc, by
              change d2FlatPhiPhase b a (q.1, c • q.2) ∈ h3Tube V rZ rTh
              rw [d2_flatPhiPhase_hom hq.1.1 hc]; exact hT_c _ hq.2 c hc⟩
          have hLiftW0 : ∀ z ∈ W0, ((![0, z.1.1, z.1.2], ![z.2, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh :=
            fun z hz => ⟨hz.2, hz.1, by simp [hrZ], by simp [hrTh], by simp [hrTh]⟩
          have hLiftW0' : ∀ z ∈ W0', ((![0, z.1.1, z.1.2], ![z.2, 0, 0]) : F1PhasePt) ∈ U_mid := fun z hz => by
            have hOv := hOv_eq x b a ▸ hPb.2.2.2.2.2.1 (hW0's hz)
            have hO : ((![0, z.1.1, z.1.2], ![z.2, 0, 0]) : F1PhasePt) ∈ d2FlatOOp b a :=
              ⟨hz.2, ⟨hOv.1.1, hOv.1.2.1⟩, hOv.2.1, hOv.2.2⟩
            refine ⟨hO, ?_⟩
            set cfac : ℂ := (if b.1 = a.1 then 1 else z.1.1) * (if b.2 = a.2 then 1 else z.1.2)
            have hcfac : cfac ≠ 0 := mul_ne_zero
              (by split_ifs with h1; · exact one_ne_zero
                  · intro h; have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
              (by split_ifs with h2; · exact one_ne_zero
                  · intro h; have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
            change d2FlatPhiPhase b a (![0, z.1.1, z.1.2], ![z.2, 0, 0]) ∈ h3Tube V rZ rTh
            rw [d2_flatPhiPhase_lift_zero b a z.1 z.2]
            exact hLiftW0 (p1p1Coord b a z.1, cfac * z.2) ⟨hz.1, mul_ne_zero hcfac hz.2⟩
          have hS_b_loc := (hA.2.2.2.1.1 (h3Tube V rZ rTh) U_mid W0 W0' (d2FlatPhiPhase b a) (flatPhiOp b a)
            (d2FlatRootSec b a) hT_o hT_c (fun _ h => h.1) hUmid_o hUmid_c hW0o hW0c hW0'o hW0'c
            ((d2_flatPhiPhase_cont b a).mono Set.inter_subset_left) (fun q hq c hc => d2_flatPhiPhase_hom hq.1.1 hc)
            (fun _ h => h.2)
            (fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
              hPhiSheaf b a V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c
                (h2s.trans (Set.inter_subset_left.trans (hDom.2.1 b a).2.2.2)) hM)
            hLiftW0 hLiftW0'
            (fun z hz => by
              set cfac : ℂ := (if b.1 = a.1 then 1 else z.1.1) * (if b.2 = a.2 then 1 else z.1.2)
              have hOv := hOv_eq x b a ▸ hPb.2.2.2.2.2.1 (hW0's hz)
              have hcfac : cfac ≠ 0 := mul_ne_zero
                (by split_ifs with h1; · exact one_ne_zero
                    · intro h; have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
                (by split_ifs with h2; · exact one_ne_zero
                    · intro h; have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
              exact ⟨p1p1Coord b a z.1, cfac * z.2, ⟨hz.1, mul_ne_zero hcfac hz.2⟩,
                d2_flatPhiPhase_lift_zero b a z.1 z.2⟩)
            (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W0' (d2FlatRootZero b a) hW0'o hW0'c fun z hz => by
              have hOv := hOv_eq x b a ▸ hPb.2.2.2.2.2.1 (hW0's hz)
              have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if b.1 = a.1 then (1 : ℂ) else
                  (d2FlatPhase1 b.1 / d2FlatPhase1 a.1) * (q.1)⁻¹) z.1 := by
                by_cases h1 : b.1 = a.1; · simp only [h1, ↓reduceIte]; exact analyticAt_const
                · simp only [h1, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_fst.inv fun h => by
                    have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
              have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if b.2 = a.2 then (1 : ℂ) else
                  (d2FlatPhase2 b.2 / d2FlatPhase2 a.2) * (q.2)⁻¹) z.1 := by
                by_cases h2 : b.2 = a.2; · simp only [h2, ↓reduceIte]; exact analyticAt_const
                · simp only [h2, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_snd.inv fun h => by
                    have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
              exact h1.mul h2)
            (fun d' z hz => (d2_flatRootSec_annihilated hA hPhiGen b a).2.1 d' z (hOv_eq x b a ▸ hPb.2.2.2.2.2.1 (hW0's hz)))
            (fun i d' z hz => (d2_flatRootSec_annihilated hA hPhiGen b a).2.2 i d' z (hOv_eq x b a ▸ hPb.2.2.2.2.2.1 (hW0's hz)))).1
          have hS_a_loc := (hA.2.2.2.1.1 U_mid (h3Tube V rZ rTh) W0' W0 (d2FlatPhiPhase a b) (flatPhiOp a b)
            (d2FlatRootSec a b) hUmid_o hUmid_c (fun _ h => h.1.1) hT_o hT_c hW0'o hW0'c hW0o hW0c
            ((d2_flatPhiPhase_cont a b).mono hT_subO) (fun q hq c hc => d2_flatPhiPhase_hom hq.1 hc)
            (fun q hq => by
              have hO := hT_subO hq
              have hmaps : d2FlatPhiPhase a b q ∈ d2FlatOOp b a :=
                ⟨d2_flatPhiPhase_mem_conic hO, by
                  rw [d2_f1PhaseToContact_flatPhiPhase hO]; exact hD1.2.2.1 a b hO.2⟩
              refine ⟨hmaps, ?_⟩
              have hinv : d2FlatPhiPhase b a (d2FlatPhiPhase a b q) = q := by
                have h1 : f1PhaseToContact (d2FlatPhiPhase b a (d2FlatPhiPhase a b q)) = f1PhaseToContact q := by
                  rw [d2_f1PhaseToContact_flatPhiPhase hmaps, d2_f1PhaseToContact_flatPhiPhase hO]
                  exact hD1.2.2.2.1 a b _ hO.2
                have h2 : (d2FlatPhiPhase b a (d2FlatPhiPhase a b q)).2 0 = q.2 0 := by
                  change (d2FlatCY b a (f1PhaseToContact (d2FlatPhiPhase a b q)))⁻¹ *
                      ((d2FlatCY a b (f1PhaseToContact q))⁻¹ * q.2 0) = q.2 0
                  rw [d2_f1PhaseToContact_flatPhiPhase hO]
                  have hcc : d2FlatCY b a (d2FlatPhiY a b (f1PhaseToContact q)) * d2FlatCY a b (f1PhaseToContact q) =
                      d2FlatCY a a (f1PhaseToContact q) :=
                    hD1.1.1.2.1.1.2.2 a b a (f1PhaseToContact q) hO.2 (hD1.2.2.1 a b hO.2)
                  have h1c : d2FlatCY a a (f1PhaseToContact q) = 1 := by simp [d2FlatCY]
                  rw [h1c] at hcc
                  rw [← mul_assoc, ← mul_inv, hcc, inv_one, one_mul]
                ext idx <;> fin_cases idx
                · exact congrFun h1 0
                · exact congrFun h1 1
                · exact congrFun h1 4
                · exact h2
                · have h12 := congrFun h1 2
                  simp only [f1PhaseToContact, Matrix.cons_val] at h12
                  rw [h2] at h12; exact (div_left_inj' hq.1).mp h12
                · have h13 := congrFun h1 3
                  simp only [f1PhaseToContact, Matrix.cons_val] at h13
                  rw [h2] at h13; exact (div_left_inj' hq.1).mp h13
              simpa [hinv] using hq)
            (fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
              hPhiSheaf a b V1 V2 h1o h1c (h1s.trans fun _ h => h.1.1) h2o h2c
                (h2s.trans (hT_subO.trans (hDom.2.1 a b).2.2.2)) hM)
            hLiftW0' hLiftW0
            (fun z hz => by
              set cfac : ℂ := (if a.1 = b.1 then 1 else z.1.1) * (if a.2 = b.2 then 1 else z.1.2)
              have hOv := hOv_eq x a b ▸ hPb.2.2.1 (hW0sub hz)
              have hcfac : cfac ≠ 0 := mul_ne_zero
                (by split_ifs with h1; · exact one_ne_zero
                    · intro h; have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
                (by split_ifs with h2; · exact one_ne_zero
                    · intro h; have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
              refine ⟨p1p1Coord a b z.1, cfac * z.2, ?_, d2_flatPhiPhase_lift_zero a b z.1 z.2⟩
              change (p1p1Coord b a (p1p1Coord a b z.1), cfac * z.2) ∈ W0
              rw [d2_p1p1Coord_comp]; simpa [p1p1Coord, p1FactorCoord] using (hW0c z hz).2 cfac hcfac)
            (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W0 (d2FlatRootZero a b) hW0o hW0c fun z hz => by
              have hOv := hOv_eq x a b ▸ hPb.2.2.1 (hW0sub hz)
              have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if a.1 = b.1 then (1 : ℂ) else
                  (d2FlatPhase1 a.1 / d2FlatPhase1 b.1) * (q.1)⁻¹) z.1 := by
                by_cases h1 : a.1 = b.1; · simp only [h1, ↓reduceIte]; exact analyticAt_const
                · simp only [h1, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_fst.inv fun h => by
                    have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
              have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if a.2 = b.2 then (1 : ℂ) else
                  (d2FlatPhase2 a.2 / d2FlatPhase2 b.2) * (q.2)⁻¹) z.1 := by
                by_cases h2 : a.2 = b.2; · simp only [h2, ↓reduceIte]; exact analyticAt_const
                · simp only [h2, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_snd.inv fun h => by
                    have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
              exact h1.mul h2)
            (fun d' z hz => (d2_flatRootSec_annihilated hA hPhiGen a b).2.1 d' z (hOv_eq x a b ▸ hPb.2.2.1 (hW0sub hz)))
            (fun i d' z hz => (d2_flatRootSec_annihilated hA hPhiGen a b).2.2 i d' z (hOv_eq x a b ▸ hPb.2.2.1 (hW0sub hz)))).1
          have hP_mid : f1ZIsAnalytic m U_mid (flatPhiOp b a P) :=
            ((hPhiSheaf b a (h3Tube V rZ rTh) U_mid hT_o hT_c (fun _ h => h.1)
              hUmid_o hUmid_c (Set.inter_subset_left.trans (hDom.2.1 b a).2.2.2) (fun _ h => h.2)).2.2.2.2.1 m P hP).1
          have hP_ab : f1ZEqOn (h3Tube V rZ rTh) (flatPhiOp a b (flatPhiOp b a P)) P := by
            have hcoc := hPhiCoc a b a (h3Tube V rZ rTh) (h3Tube V rZ rTh) m P hT_o hT_c (fun _ h => h.1)
              hT_o hT_c (fun q hq => ⟨(hDom.2.1 a b).2.2.2 (hT_subO hq), hq.1, Or.inl rfl, Or.inl rfl⟩)
              (fun q hq =>
                (hDom.2.1 b a).2.2.2 ⟨d2_flatPhiPhase_mem_conic (hT_subO hq), by
                  rw [d2_f1PhaseToContact_flatPhiPhase (hT_subO hq)]; exact hD1.2.2.1 a b (hT_subO hq).2⟩)
              (fun q hq => by
                have heq : d2FlatPhiPhase a a q = q := by
                  ext idx <;> fin_cases idx <;> simp [d2FlatPhiPhase, f1ContactSymplect, f1ContactToPhase,
                    f1PhaseToContact, d2FlatPhiY, d2FlatCY, mul_div_cancel₀ _ hq.1]
                simpa [heq] using hq) hP
            intro d' q hq; simpa [hPhiDiag a] using hcoc d' q hq
          have hP_ab_ana : f1ZIsAnalytic m (h3Tube V rZ rTh) (flatPhiOp a b (flatPhiOp b a P)) :=
            hA.2.2.2.2.2.2.2.2.2.2.2.1 m (h3Tube V rZ rTh) P _ hP (fun d' q hq => (hP_ab d' q hq).symm)
          have hStd := hA.2.2.1 (h3Tube V rZ rTh) W0 hT_o hT_c hW0o hW0c hLiftW0
          have hStep1 := hS_a_loc.1 (m + d) _ _
            (hS_b_loc.2.2.2.1 (m + d) _ (hStd.2.1 m d P w hP hw))
            ((hA.2.2.1 U_mid W0' hUmid_o hUmid_c hW0'o hW0'c hLiftW0').2.1 m d _ _ hP_mid (hS_b_loc.2.2.2.1 d w hw))
            (hS_b_loc.2.2.2.2 m d P w hP hw) k pt hpt
          have hStep2 := hS_a_loc.2.2.2.2 m d (flatPhiOp b a P) (O.tauMod 0 b a w) hP_mid (hS_b_loc.2.2.2.1 d w hw) k pt hpt
          have hStep3 := hStd.1 m d _ P _ _ hP_ab_ana hP
            (hS_a_loc.2.2.2.1 d _ (hS_b_loc.2.2.2.1 d w hw)) (hS_a_loc.2.2.2.1 d _ (hS_b_loc.2.2.2.1 d w hw))
            hP_ab (fun _ _ _ => rfl) k pt hpt
          exact hStep1.trans (hStep2.trans hStep3)⟩
    · have hGen0A := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 Wa hPb.1 hPb.2.1
      have hPrin1 := hTauPrin a b Wb Wa (O.tauMod 0 b a opModGen0)
        hPa.1 hPa.2.1 (hOv_eq x b a ▸ hPa.2.2.1) hPa.2.2.2.1 hPa.2.2.2.2.1 (hOv_eq x a b ▸ hPa.2.2.2.2.2.1)
        hPa.2.2.2.2.2.2 (hSb.2.2.2.1 0 opModGen0 hGen0A) pt hpt
      rw [hPrin1]
      have hpt' := hPa.2.2.2.2.2.2 pt hpt
      have hPrin2 := (hTauSemi b a).2 0 (p1p1Coord a b pt.1, pt.2) (hOv_eq x b a ▸ hPa.2.2.1 hpt')
      have hEq2 : opModPrincipal 0 (O.tauMod 0 b a opModGen0) (p1p1Coord a b pt.1) pt.2 =
          d2FlatRootZero b a (p1p1Coord a b pt.1) := by
        simpa [opModPrincipal, d2FlatRootSec] using hPrin2
      rw [hEq2, mul_comm]
      have hOv := hOv_eq x a b ▸ hPb.2.2.1 hpt
      have h1ne : a.1 ≠ b.1 → pt.1.1 ≠ 0 := fun h h0 => by have := hOv.2.1 h; rw [h0, norm_zero] at this; linarith
      have h2ne : a.2 ≠ b.2 → pt.1.2 ≠ 0 := fun h h0 => by have := hOv.2.2 h; rw [h0, norm_zero] at this; linarith
      have hcoc := d2_flatRootZero_cocycle a b a h1ne h2ne
      simpa [d2FlatRootZero] using hcoc
  exact ⟨hActHelp, hSymLaw, hCompId⟩

private lemma d2_flatModAt_triple
    (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hProps : D2FlatCProps flatPhiOp flatStraightOp)
    (x : MPt) :
    let O := d2BuildFlatObj flatPhiOp flatStraightOp
    ∀ i j k W_k W_3,
      IsOpen W_k ∧ (∀ pt ∈ W_k, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_k) →
      W_k ⊆ opModDomOv O x k j ∩ opModDomOv O x k i →
      IsOpen W_3 ∧ (∀ pt ∈ W_3, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_3) →
      W_3 ⊆ opModDom3 O x i j k →
      (∀ pt ∈ W_3, (p1p1Coord (O.modPatch i) (O.modPatch k) pt.1, pt.2) ∈ W_k) →
      ∀ d v, opModIsAnalytic d W_k v →
        opModEqOn W_3
          (O.tauMod x i j (O.tauMod x j k v))
          (O.modAct x i (O.COp i j k) (O.tauMod x i k v)) := by
  have ⟨hTauSemi, hTauSemiSub, hTauPrin⟩ := d2_flatTauHelpers hD1 hA flatPhiOp flatStraightOp hProps
  have ⟨hActHelp, _, hCompId⟩ := d2_flatModCore hD1 hA flatPhiOp flatStraightOp hProps x
  rcases hProps with ⟨hPhiSheaf, _, hPhiCoc, _, _, hPhiGen, hStrSheaf, _, _, _⟩
  set O := d2BuildFlatObj flatPhiOp flatStraightOp
  have hDom := d2_flatDomains_open_conic hD1
  have hQIn : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart d2FlatOY (d2FlatQ x a b z) σ ↔
        (a ≠ σ.1 → (1 / 2 : ℝ) < ‖z.1‖) ∧ (a = σ.1 → ‖z.1‖ < 2) ∧
        (b ≠ σ.2 → (1 / 2 : ℝ) < ‖z.2‖) ∧ (b = σ.2 → ‖z.2‖ < 2) :=
    hD1.2.2.2.2.2.1
  have hQCoord : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart d2FlatOY (d2FlatQ x a b z) σ →
      atlasCoord d2FlatPhiY (d2FlatQ x a b z) σ = d2FlatSkyPt x σ (p1p1Coord (a, b) σ z) :=
    hD1.2.2.2.2.2.2.1
  have hOv_eq : ∀ x σ τ, opModDomOv O x σ τ = d2FlatModOvDom σ τ :=
    fun x σ τ => d2_flatObj_opModDomOv_eq hD1 flatPhiOp flatStraightOp x σ τ
  have hOvOC : ∀ σ τ, IsOpen (d2FlatModOvDom σ τ) ∧
      (∀ pt ∈ d2FlatModOvDom σ τ, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ d2FlatModOvDom σ τ) :=
    fun σ τ => ⟨d2_flatModOvDom_open σ τ,
      fun pt hpt => ⟨hpt.1.2.2, fun c hc => ⟨⟨hpt.1.1, hpt.1.2.1, mul_ne_zero hc hpt.1.2.2⟩, hpt.2⟩⟩⟩
  dsimp only
  intro i j k W_k W_3 hWkOC hWkSub hW3OC hW3Sub hMapsW d v hv
  -- First simplify `O.modAct x i f1ZOne (O.tauMod 0 i k v) = O.tauMod 0 i k v`!
  set W_i : Set ((ℂ × ℂ) × ℂ) := W_3
  set W_j : Set ((ℂ × ℂ) × ℂ) := {pt | (p1p1Coord j k pt.1, pt.2) ∈ W_k} ∩ d2FlatModOvDom j i ∩ d2FlatModOvDom j k
  have hW3_sub_ov : W_3 ⊆ d2FlatModOvDom i j ∩ d2FlatModOvDom i k := fun pt hpt => by
    have h3 := (hW3Sub hpt).1
    rw [hOv_eq x i j, hOv_eq x i k] at h3
    exact h3
  have hTau_ik_ana : opModIsAnalytic d W_3 (O.tauMod 0 i k v) :=
    (hTauSemiSub i k W_k W_3 hWkOC.1 hWkOC.2
      (hWkSub.trans (Set.inter_subset_right.trans (by rw [hOv_eq x k i])))
      hW3OC.1 hW3OC.2 (hW3_sub_ov.trans Set.inter_subset_right) hMapsW).2.2.2.1 d v hv
  -- Apply `O.modAct x i f1ZOne = id` on `W_3`!
  have hOneId : opModEqOn W_3 (O.modAct x i f1ZOne (O.tauMod 0 i k v)) (O.tauMod 0 i k v) := by
    have hL : OpModDomLiftsInto O x i (O.UOp i) W_3 := by
      refine ⟨(hDom.1 i).1, (hDom.1 i).2, subset_rfl, hW3OC.1, hW3OC.2,
        fun pt hpt => (hW3_sub_ov hpt).1.1, fun pt hpt => ?_⟩
      have hin : AtlasInChart d2FlatOY (d2FlatQ x i.1 i.2 pt.1) i := by
        rw [hQIn]; simp [(hW3_sub_ov hpt).1.1.1, (hW3_sub_ov hpt).1.1.2.1]
      have hcoord : atlasCoord d2FlatPhiY (d2FlatQ x i.1 i.2 pt.1) i = d2FlatSkyPt x i pt.1 := by
        rw [hQCoord x i.1 i.2 pt.1 i hin]; simp [p1p1Coord, p1FactorCoord]
      refine ⟨hin, (hW3_sub_ov hpt).1.1.2.2, ?_⟩
      dsimp only [O, d2BuildFlatObj, id_eq]
      rw [hcoord, d2_f1PhaseToContact_contactToPhase _ (hW3_sub_ov hpt).1.1.2.2]
      exact ⟨(hW3_sub_ov hpt).1.1.1, (hW3_sub_ov hpt).1.1.2.1⟩
    obtain ⟨U', hU'o, hU'c, hU's, hMapsStr, hLift⟩ := hActHelp i (O.UOp i) W_3 hL
    have hLoc := hStrSheaf x i (O.UOp i) U' (hDom.1 i).1 (hDom.1 i).2 (fun _ h => h.1) hU'o hU'c hU's hMapsStr
    have hStd := hA.2.2.1 U' W_3 hU'o hU'c hW3OC.1 hW3OC.2 hLift
    have h1U := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O.UOp i) (hDom.1 i).1 (hDom.1 i).2).1
    have h1U' := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U' hU'o hU'c).1
    intro deg pt hpt
    exact (hStd.1 0 d _ f1ZOne _ _ (hLoc.2.2.2.2.1 0 f1ZOne h1U).1 h1U' hTau_ik_ana hTau_ik_ana
      hLoc.2.1 (fun _ _ _ => rfl) deg pt hpt).trans (hStd.2.2.1 d _ hTau_ik_ana deg pt hpt)
  -- Now prove `O.tauMod 0 i j (O.tauMod 0 j k v) = O.tauMod 0 i k v` on `W_3` by shrinking to `W_k' ⊆ W_k`
  -- and showing `T := tauMod 0 k i ∘ tauMod 0 i j ∘ tauMod 0 j k` is `id` on `W_k'` via `hA.2.2.2.2`!
  set W_3' : Set ((ℂ × ℂ) × ℂ) := {pt ∈ W_3 | (p1p1Coord i j pt.1, pt.2) ∈ W_j}
  have hW3'_eq : W_3' = W_3 := by
    ext pt; refine ⟨fun h => h.1, fun hpt => ⟨hpt, ⟨?_, ?_⟩, ?_⟩⟩
    · change (p1p1Coord j k (p1p1Coord i j pt.1), pt.2) ∈ W_k
      rw [d2_p1p1Coord_comp]; exact hMapsW pt hpt
    · have hOv := (hW3_sub_ov hpt).1
      refine ⟨⟨?_, ?_, hOv.1.2.2⟩, ?_, ?_⟩
      · by_cases h1 : i.1 = j.1; · simpa [p1p1Coord, p1FactorCoord, h1] using hOv.1.1
        · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte, norm_inv]
          rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hOv.2.1 h1)
      · by_cases h2 : i.2 = j.2; · simpa [p1p1Coord, p1FactorCoord, h2] using hOv.1.2.1
        · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte, norm_inv]
          rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by norm_num) (hOv.2.2 h2)
      · intro h1; have h1' := Ne.symm h1
        simp only [p1p1Coord, p1FactorCoord, h1', ↓reduceIte, norm_inv]
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by linarith [hOv.2.1 h1']) hOv.1.1
      · intro h2; have h2' := Ne.symm h2
        simp only [p1p1Coord, p1FactorCoord, h2', ↓reduceIte, norm_inv]
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact inv_strictAnti₀ (by linarith [hOv.2.2 h2']) hOv.1.2.1
    · have h3 := (hW3Sub hpt).2.2.2.2.2.2.2
      rw [hOv_eq x j k] at h3
      exact h3
  -- Pointwise on any open ball around pt ∈ W_3: prove `tauMod i j (tauMod j k v) = tauMod i k v`
  -- using `hA.2.1` (`part2b_uniqueness` on a connected open ball `V_ball ∋ pt.1`!!)!
  intro deg pt hpt
  change O.tauMod 0 i j (O.tauMod 0 j k v) deg pt.1 pt.2 =
    O.modAct x i f1ZOne (O.tauMod 0 i k v) deg pt.1 pt.2
  rw [hOneId deg pt hpt]
  have hWk_pt : (p1p1Coord i k pt.1, pt.2) ∈ W_k := hMapsW pt hpt
  have hWj_pt : (p1p1Coord i j pt.1, pt.2) ∈ W_j := by
    have hpt' : pt ∈ W_3 := hpt; rw [← hW3'_eq] at hpt'; exact hpt'.2
  -- Pick a small ball `V_t ∋ ![pt.1.1, pt.1.2]` whose conic lift `W_t` lies in `W_3` and maps into `W_k` & `W_j`!
  have hWjo : IsOpen W_j := by
    have hcont : ContinuousOn (fun z : (ℂ × ℂ) × ℂ => (p1p1Coord j k z.1, z.2)) (d2FlatModOvDom j k) := by
      have hne1 : ∀ z ∈ d2FlatModOvDom j k, j.1 ≠ k.1 → z.1.1 ≠ 0 := fun z hz h1 h => by
        have := hz.2.1 h1; rw [h, norm_zero] at this; linarith
      have hne2 : ∀ z ∈ d2FlatModOvDom j k, j.2 ≠ k.2 → z.1.2 ≠ 0 := fun z hz h2 h => by
        have := hz.2.2 h2; rw [h, norm_zero] at this; linarith
      refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) continuousOn_snd
      · by_cases h1 : j.1 = k.1
        · simp [p1FactorCoord, h1]; exact (continuous_fst.comp continuous_fst).continuousOn
        · simp [p1FactorCoord, h1]
          exact (continuous_fst.comp continuous_fst).continuousOn.inv₀ fun z hz => hne1 z hz h1
      · by_cases h2 : j.2 = k.2
        · simp [p1FactorCoord, h2]; exact (continuous_snd.comp continuous_fst).continuousOn
        · simp [p1FactorCoord, h2]
          exact (continuous_snd.comp continuous_fst).continuousOn.inv₀ fun z hz => hne2 z hz h2
    have hEq : W_j = (d2FlatModOvDom j k ∩ {z | (p1p1Coord j k z.1, z.2) ∈ W_k}) ∩ d2FlatModOvDom j i := by
      ext z; simp [W_j]; tauto
    rw [hEq]
    exact (hcont.isOpen_inter_preimage (hOvOC j k).1 hWkOC.1).inter (hOvOC j i).1
  have hWjc : ∀ z ∈ W_j, z.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (z.1, c * z.2) ∈ W_j := fun z hz =>
    ⟨hz.2.1.2.2, fun c hc => ⟨⟨(hWkOC.2 _ hz.1.1).2 c hc, ((hOvOC j i).2 z hz.1.2).2 c hc⟩, ((hOvOC j k).2 z hz.2).2 c hc⟩⟩
  -- On an open ball `V_s ∋ p1p1Coord i k pt.1`, apply `hA.2.1` (`part2b_uniqueness`) with
  -- `F1 := O.tauMod 0 i k`, `F1Inv := O.tauMod 0 k i`, `F2 := O.tauMod 0 i j ∘ O.tauMod 0 j k`!
  set qk0 : H3ModQ := ![(p1p1Coord i k pt.1).1, (p1p1Coord i k pt.1).2]
  have hCont_ki : ContinuousOn (fun q : H3ModQ => ((p1p1Coord k i (q 0, q 1)), (1 : ℂ)))
      {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom k i} := by
    have hne1 : ∀ q : H3ModQ, ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom k i → k.1 ≠ i.1 → q 0 ≠ 0 :=
      fun q hq h1 h => by have := hq.2.1 h1; rw [h, norm_zero] at this; linarith
    have hne2 : ∀ q : H3ModQ, ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom k i → k.2 ≠ i.2 → q 1 ≠ 0 :=
      fun q hq h2 h => by have := hq.2.2 h2; rw [h, norm_zero] at this; linarith
    refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) continuousOn_const
    · by_cases h1 : k.1 = i.1
      · simp [p1FactorCoord, h1]; exact (continuous_apply (0 : Fin 2)).continuousOn
      · simp [p1FactorCoord, h1]; exact (continuous_apply (0 : Fin 2)).continuousOn.inv₀ fun q hq => hne1 q hq h1
    · by_cases h2 : k.2 = i.2
      · simp [p1FactorCoord, h2]; exact (continuous_apply (1 : Fin 2)).continuousOn
      · simp [p1FactorCoord, h2]; exact (continuous_apply (1 : Fin 2)).continuousOn.inv₀ fun q hq => hne2 q hq h2
  have hCont_kj : ContinuousOn (fun q : H3ModQ => ((p1p1Coord k j (q 0, q 1)), (1 : ℂ)))
      {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom k j} := by
    have hne1 : ∀ q : H3ModQ, ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom k j → k.1 ≠ j.1 → q 0 ≠ 0 :=
      fun q hq h1 h => by have := hq.2.1 h1; rw [h, norm_zero] at this; linarith
    have hne2 : ∀ q : H3ModQ, ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom k j → k.2 ≠ j.2 → q 1 ≠ 0 :=
      fun q hq h2 h => by have := hq.2.2 h2; rw [h, norm_zero] at this; linarith
    refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) continuousOn_const
    · by_cases h1 : k.1 = j.1
      · simp [p1FactorCoord, h1]; exact (continuous_apply (0 : Fin 2)).continuousOn
      · simp [p1FactorCoord, h1]; exact (continuous_apply (0 : Fin 2)).continuousOn.inv₀ fun q hq => hne1 q hq h1
    · by_cases h2 : k.2 = j.2
      · simp [p1FactorCoord, h2]; exact (continuous_apply (1 : Fin 2)).continuousOn
      · simp [p1FactorCoord, h2]; exact (continuous_apply (1 : Fin 2)).continuousOn.inv₀ fun q hq => hne2 q hq h2
  set Vs_all : Set H3ModQ := {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_k ∧
    ((p1p1Coord k i (q 0, q 1)), (1 : ℂ)) ∈ W_3 ∧
    ((p1p1Coord k j (q 0, q 1)), (1 : ℂ)) ∈ W_j}
  have hVs_all_o : IsOpen Vs_all := by
    have h1 : IsOpen {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_k} :=
      hWkOC.1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
    have hsub_ki : {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_k} ⊆
        {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom k i} := fun q hq =>
      hOv_eq x k i ▸ (hWkSub hq).2
    have hsub_kj : {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_k} ⊆
        {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom k j} := fun q hq =>
      hOv_eq x k j ▸ (hWkSub hq).1
    have h2 : IsOpen ({q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_k} ∩
        (fun q : H3ModQ => ((p1p1Coord k i (q 0, q 1)), (1 : ℂ))) ⁻¹' W_3) :=
      (hCont_ki.mono hsub_ki).isOpen_inter_preimage h1 hW3OC.1
    have h3 : IsOpen ({q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_k} ∩
        (fun q : H3ModQ => ((p1p1Coord k j (q 0, q 1)), (1 : ℂ))) ⁻¹' W_j) :=
      (hCont_kj.mono hsub_kj).isOpen_inter_preimage h1 hWjo
    have heq : Vs_all = ({q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_k} ∩
        (fun q : H3ModQ => ((p1p1Coord k i (q 0, q 1)), (1 : ℂ))) ⁻¹' W_3) ∩
        ({q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ W_k} ∩
        (fun q : H3ModQ => ((p1p1Coord k j (q 0, q 1)), (1 : ℂ))) ⁻¹' W_j) := by
      ext q; simp [Vs_all]; tauto
    rw [heq]; exact h2.inter h3
  have hqk0_mem : qk0 ∈ Vs_all := by
    have h1 : ((qk0 0, qk0 1), (1 : ℂ)) ∈ W_k := by
      simpa [qk0, inv_mul_cancel₀ (hW3OC.2 pt hpt).1] using (hWkOC.2 _ hWk_pt).2 pt.2⁻¹ (inv_ne_zero (hW3OC.2 pt hpt).1)
    have h2 : (p1p1Coord k i (qk0 0, qk0 1), (1 : ℂ)) ∈ W_3 := by
      have heq : p1p1Coord k i (qk0 0, qk0 1) = pt.1 := by simpa [qk0, p1p1Coord, p1FactorCoord] using d2_p1p1Coord_comp i k i (q := pt.1)
      rw [heq]; simpa [inv_mul_cancel₀ (hW3OC.2 pt hpt).1] using (hW3OC.2 pt hpt).2 pt.2⁻¹ (inv_ne_zero (hW3OC.2 pt hpt).1)
    have h3 : (p1p1Coord k j (qk0 0, qk0 1), (1 : ℂ)) ∈ W_j := by
      have heq : p1p1Coord k j (qk0 0, qk0 1) = p1p1Coord i j pt.1 := by simpa [qk0] using d2_p1p1Coord_comp i k j (q := pt.1)
      rw [heq]; simpa [inv_mul_cancel₀ (hW3OC.2 pt hpt).1] using (hWjc _ hWj_pt).2 pt.2⁻¹ (inv_ne_zero (hW3OC.2 pt hpt).1)
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε, hBallSub⟩ := Metric.isOpen_iff.mp hVs_all_o qk0 hqk0_mem
  set Vs : Set H3ModQ := Metric.ball qk0 ε
  set Vt : Set H3ModQ := {q : H3ModQ | (![(p1p1Coord i k (q 0, q 1)).1, (p1p1Coord i k (q 0, q 1)).2] : H3ModQ) ∈ Vs}
  have hVso : IsOpen Vs := Metric.isOpen_ball
  have hVs_sub_ki : ∀ q ∈ Vs, ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom k i := fun q hq =>
    hOv_eq x k i ▸ (hWkSub (hBallSub hq).1).2
  have hVs_sub_kj : ∀ q ∈ Vs, ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom k j := fun q hq =>
    hOv_eq x k j ▸ (hWkSub (hBallSub hq).1).1
  have hVt_sub : ∀ q ∈ Vt, ((q 0, q 1), (1 : ℂ)) ∈ W_3 := fun q hq => by
    have h := (hBallSub hq).2.1
    have heq : p1p1Coord k i (p1p1Coord i k (q 0, q 1)) = (q 0, q 1) := by
      simpa [p1p1Coord, p1FactorCoord] using d2_p1p1Coord_comp i k i (q := (q 0, q 1))
    simpa [heq] using h
  have hVto : IsOpen Vt := by
    have heq : Vt = {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom i k} ∩
        (fun q : H3ModQ => (![(p1p1Coord i k (q 0, q 1)).1, (p1p1Coord i k (q 0, q 1)).2] : H3ModQ)) ⁻¹' Vs := by
      ext q; refine ⟨fun h => ⟨(hW3_sub_ov (hVt_sub q h)).2, h⟩, fun h => h.2⟩
    rw [heq]
    have ho : IsOpen {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom i k} :=
      (hOvOC i k).1.preimage (((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const)
    have hc : ContinuousOn (fun q : H3ModQ => (![(p1p1Coord i k (q 0, q 1)).1, (p1p1Coord i k (q 0, q 1)).2] : H3ModQ))
        {q : H3ModQ | ((q 0, q 1), (1 : ℂ)) ∈ d2FlatModOvDom i k} := by
      refine continuousOn_pi.mpr fun a => ?_
      fin_cases a
      · by_cases h1 : i.1 = k.1
        · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte]
          exact (continuous_apply (0 : Fin 2)).continuousOn
        · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte]
          exact (continuous_apply (0 : Fin 2)).continuousOn.inv₀ fun q hq h => by
            have := hq.2.1 h1; rw [h, norm_zero] at this; linarith
      · by_cases h2 : i.2 = k.2
        · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte]
          exact (continuous_apply (1 : Fin 2)).continuousOn
        · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte]
          exact (continuous_apply (1 : Fin 2)).continuousOn.inv₀ fun q hq h => by
            have := hq.2.2 h2; rw [h, norm_zero] at this; linarith
    exact hc.isOpen_inter_preimage ho hVso
  set Ws : Set ((ℂ × ℂ) × ℂ) := {z | (![z.1.1, z.1.2] : H3ModQ) ∈ Vs ∧ z.2 ≠ 0}
  set Wt : Set ((ℂ × ℂ) × ℂ) := {z | (![z.1.1, z.1.2] : H3ModQ) ∈ Vt ∧ z.2 ≠ 0}
  set Wm : Set ((ℂ × ℂ) × ℂ) := {z | (p1p1Coord j k z.1, z.2) ∈ Ws}
  have hWso : IsOpen Ws := (hVso.preimage (continuous_pi fun a => by
    fin_cases a; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter
    (isOpen_ne.preimage continuous_snd)
  have hWsc : ∀ z ∈ Ws, z.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (z.1, c * z.2) ∈ Ws :=
    fun z hz => ⟨hz.2, fun c hc => ⟨hz.1, mul_ne_zero hc hz.2⟩⟩
  have hWto : IsOpen Wt := (hVto.preimage (continuous_pi fun a => by
    fin_cases a; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter
    (isOpen_ne.preimage continuous_snd)
  have hWtc : ∀ z ∈ Wt, z.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (z.1, c * z.2) ∈ Wt :=
    fun z hz => ⟨hz.2, fun c hc => ⟨hz.1, mul_ne_zero hc hz.2⟩⟩
  have hWs_sub_Wk : Ws ⊆ W_k := fun z hz => by
    have h1 := (hBallSub hz.1).1
    simpa [mul_one] using (hWkOC.2 _ h1).2 z.2 hz.2
  have hWt_sub_W3 : Wt ⊆ W_3 := fun z hz => by
    have h1 := hVt_sub _ hz.1
    simpa [mul_one] using (hW3OC.2 _ h1).2 z.2 hz.2
  have hWm_sub_Wj : Wm ⊆ W_j := fun z hz => by
    have h1 := (hBallSub hz.1).2.2
    have heq : p1p1Coord k j (p1p1Coord j k z.1) = z.1 := by simpa [p1p1Coord, p1FactorCoord] using d2_p1p1Coord_comp j k j (q := z.1)
    simpa [heq, mul_one] using (hWjc _ h1).2 z.2 hz.2
  have hWmo : IsOpen Wm := by
    have heq : Wm = W_j ∩ {z | (p1p1Coord j k z.1, z.2) ∈ Ws} := by
      ext z; exact ⟨fun h => ⟨hWm_sub_Wj h, h⟩, fun h => h.2⟩
    rw [heq]
    have hcont : ContinuousOn (fun z : (ℂ × ℂ) × ℂ => (p1p1Coord j k z.1, z.2)) W_j := by
      refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ ?_) continuousOn_snd
      · by_cases h1 : j.1 = k.1
        · simp [p1FactorCoord, h1]; exact (continuous_fst.comp continuous_fst).continuousOn
        · simp [p1FactorCoord, h1]
          exact (continuous_fst.comp continuous_fst).continuousOn.inv₀ fun z hz h => by
            dsimp only [Function.comp_apply] at h; have := hz.2.2.1 h1; rw [h, norm_zero] at this; linarith
      · by_cases h2 : j.2 = k.2
        · simp [p1FactorCoord, h2]; exact (continuous_snd.comp continuous_fst).continuousOn
        · simp [p1FactorCoord, h2]
          exact (continuous_snd.comp continuous_fst).continuousOn.inv₀ fun z hz h => by
            dsimp only [Function.comp_apply] at h; have := hz.2.2.2 h2; rw [h, norm_zero] at this; linarith
    exact hcont.isOpen_inter_preimage hWjo hWso
  have hWmc : ∀ z ∈ Wm, z.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (z.1, c * z.2) ∈ Wm :=
    fun z hz => ⟨hz.2, fun c hc => ⟨hz.1, mul_ne_zero hc hz.2⟩⟩
  -- Semilinearity of F1 = tauMod i k, F1Inv = tauMod k i, F2 = tauMod i j ∘ tauMod j k on (h3Tube Vs 1 1, Ws, Wt)
  have hS_ik := hTauSemiSub i k Ws Wt hWso hWsc (hWs_sub_Wk.trans fun z hz => hOv_eq x k i ▸ (hWkSub hz).2)
    hWto hWtc (hWt_sub_W3.trans (hW3_sub_ov.trans Set.inter_subset_right)) (fun z hz => ⟨hz.1, hz.2⟩)
  have hS_ki := hTauSemiSub k i Wt Ws hWto hWtc (hWt_sub_W3.trans (hW3_sub_ov.trans Set.inter_subset_right))
    hWso hWsc (hWs_sub_Wk.trans fun z hz => hOv_eq x k i ▸ (hWkSub hz).2)
    (fun z hz => ⟨by
      change (![(p1p1Coord i k (p1p1Coord k i z.1)).1, (p1p1Coord i k (p1p1Coord k i z.1)).2] : H3ModQ) ∈ Vs
      rw [d2_p1p1Coord_comp]; simpa [p1p1Coord, p1FactorCoord] using hz.1, hz.2⟩)
  have hS_jk := hTauSemiSub j k Ws Wm hWso hWsc (hWs_sub_Wk.trans fun z hz => hOv_eq x k j ▸ (hWkSub hz).1)
    hWmo hWmc (hWm_sub_Wj.trans fun _ h => h.2) (fun _ h => h)
  have hS_ij := hTauSemiSub i j Wm Wt hWmo hWmc (hWm_sub_Wj.trans fun _ h => h.1.2)
    hWto hWtc (hWt_sub_W3.trans (hW3_sub_ov.trans Set.inter_subset_left))
    (fun z hz => by
      change (p1p1Coord j k (p1p1Coord i j z.1), z.2) ∈ Ws
      rw [d2_p1p1Coord_comp]; exact ⟨hz.1, hz.2⟩)
  have hTubeVs_oc := d2_h3Tube_open_conic (rZ := 1) (rTh := 1) hVso
  have hTubeVs_o : IsOpen (h3Tube Vs 1 1) := hTubeVs_oc.1
  have hTubeVs_c : f1IsConic (h3Tube Vs 1 1) := hTubeVs_oc.2
  -- Helper: restrict hS_ik / hS_ij∘hS_jk to h3Tube Vs 1 1
  have hSemiF1 : h4IsOpModSemiOn (h3Tube Vs 1 1) Ws Wt h4GermStdModAct h4GermStdModAct (flatPhiOp i k) (O.tauMod 0 i k) := by
    set U_t := d2FlatOOp i k ∩ d2FlatPhiPhase i k ⁻¹' h3Tube Vs 1 1
    have hUto : IsOpen U_t := (d2_flatPhiPhase_cont i k).isOpen_inter_preimage (hDom.2.1 i k).1 hTubeVs_o
    have hUtc : f1IsConic U_t := fun q hq c hc =>
      ⟨(hDom.2.1 i k).2.1 q hq.1 c hc, by
        change d2FlatPhiPhase i k (q.1, c • q.2) ∈ h3Tube Vs 1 1
        rw [d2_flatPhiPhase_hom hq.1.1 hc]; exact hTubeVs_c _ hq.2 c hc⟩
    refine (hA.2.2.2.1.1 (h3Tube Vs 1 1) U_t Ws Wt (d2FlatPhiPhase i k) (flatPhiOp i k) (d2FlatRootSec i k)
      hTubeVs_o hTubeVs_c (fun _ h => h.1) hUto hUtc hWso hWsc hWto hWtc
      ((d2_flatPhiPhase_cont i k).mono Set.inter_subset_left) (fun q hq c hc => d2_flatPhiPhase_hom hq.1.1 hc)
      (fun _ h => h.2)
      (fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hPhiSheaf i k V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c
          (h2s.trans (Set.inter_subset_left.trans (hDom.2.1 i k).2.2.2)) hM)
      (fun z hz => ⟨hz.2, hz.1, by norm_num, by simp, by simp⟩)
      (fun z hz => by
        have hOv := (hW3_sub_ov (hWt_sub_W3 hz)).2
        have hO : ((![0, z.1.1, z.1.2], ![z.2, 0, 0]) : F1PhasePt) ∈ d2FlatOOp i k :=
          ⟨hz.2, ⟨hOv.1.1, hOv.1.2.1⟩, hOv.2.1, hOv.2.2⟩
        refine ⟨hO, ?_⟩
        set cfac : ℂ := (if i.1 = k.1 then 1 else z.1.1) * (if i.2 = k.2 then 1 else z.1.2)
        have hcfac : cfac ≠ 0 := mul_ne_zero
          (by split_ifs with h1; · exact one_ne_zero
              · intro h; have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
          (by split_ifs with h2; · exact one_ne_zero
              · intro h; have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
        change d2FlatPhiPhase i k (![0, z.1.1, z.1.2], ![z.2, 0, 0]) ∈ h3Tube Vs 1 1
        rw [d2_flatPhiPhase_lift_zero i k z.1 z.2]
        exact ⟨mul_ne_zero hcfac hz.2, hz.1, by norm_num, by simp, by simp⟩)
      (fun z hz => by
        have hOv := (hW3_sub_ov (hWt_sub_W3 hz)).2
        set cfac : ℂ := (if i.1 = k.1 then 1 else z.1.1) * (if i.2 = k.2 then 1 else z.1.2)
        have hcfac : cfac ≠ 0 := mul_ne_zero
          (by split_ifs with h1; · exact one_ne_zero
              · intro h; have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
          (by split_ifs with h2; · exact one_ne_zero
              · intro h; have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
        exact ⟨p1p1Coord i k z.1, cfac * z.2, ⟨hz.1, mul_ne_zero hcfac hz.2⟩,
          d2_flatPhiPhase_lift_zero i k z.1 z.2⟩)
      (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Wt (d2FlatRootZero i k) hWto hWtc fun z hz => by
        have hOv := (hW3_sub_ov (hWt_sub_W3 hz)).2
        have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if i.1 = k.1 then (1 : ℂ) else
            (d2FlatPhase1 i.1 / d2FlatPhase1 k.1) * (q.1)⁻¹) z.1 := by
          by_cases h1 : i.1 = k.1; · simp only [h1, ↓reduceIte]; exact analyticAt_const
          · simp only [h1, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_fst.inv fun h => by
              have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
        have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if i.2 = k.2 then (1 : ℂ) else
            (d2FlatPhase2 i.2 / d2FlatPhase2 k.2) * (q.2)⁻¹) z.1 := by
          by_cases h2 : i.2 = k.2; · simp only [h2, ↓reduceIte]; exact analyticAt_const
          · simp only [h2, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_snd.inv fun h => by
              have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
        exact h1.mul h2)
      (fun d' z hz => (d2_flatRootSec_annihilated hA hPhiGen i k).2.1 d' z (hW3_sub_ov (hWt_sub_W3 hz)).2)
      (fun a d' z hz => (d2_flatRootSec_annihilated hA hPhiGen i k).2.2 a d' z (hW3_sub_ov (hWt_sub_W3 hz)).2)).1
  have hSemiF2 : h4IsOpModSemiOn (h3Tube Vs 1 1) Ws Wt h4GermStdModAct h4GermStdModAct (flatPhiOp i k)
      (fun w => O.tauMod 0 i j (O.tauMod 0 j k w)) := by
    set U_m : Set F1PhasePt := d2FlatOOp j k ∩ d2FlatPhiPhase j k ⁻¹' h3Tube Vs 1 1
    set U_t : Set F1PhasePt := d2FlatO3Op i j k ∩ d2FlatPhiPhase i j ⁻¹' U_m
    have hUmo : IsOpen U_m := (d2_flatPhiPhase_cont j k).isOpen_inter_preimage (hDom.2.1 j k).1 hTubeVs_o
    have hUmc : f1IsConic U_m := fun q hq c hc =>
      ⟨(hDom.2.1 j k).2.1 q hq.1 c hc, by
        change d2FlatPhiPhase j k (q.1, c • q.2) ∈ h3Tube Vs 1 1
        rw [d2_flatPhiPhase_hom hq.1.1 hc]; exact hTubeVs_c _ hq.2 c hc⟩
    have hUto : IsOpen U_t := ((d2_flatPhiPhase_cont i j).mono (hDom.2.2.1 i j k).2.2.1).isOpen_inter_preimage
      (hDom.2.2.1 i j k).1 hUmo
    have hUtc : f1IsConic U_t := fun q hq c hc =>
      ⟨(hDom.2.2.1 i j k).2.1 q hq.1 c hc, by
        change d2FlatPhiPhase i j (q.1, c • q.2) ∈ U_m
        rw [d2_flatPhiPhase_hom hq.1.1 hc]; exact hUmc _ hq.2 c hc⟩
    have hLiftWs : ∀ z ∈ Ws, ((![0, z.1.1, z.1.2], ![z.2, 0, 0]) : F1PhasePt) ∈ h3Tube Vs 1 1 :=
      fun z hz => ⟨hz.2, hz.1, by norm_num, by simp, by simp⟩
    have hLiftWm : ∀ z ∈ Wm, ((![0, z.1.1, z.1.2], ![z.2, 0, 0]) : F1PhasePt) ∈ U_m := fun z hz => by
      have hOv := (hWm_sub_Wj hz).2
      have hO : ((![0, z.1.1, z.1.2], ![z.2, 0, 0]) : F1PhasePt) ∈ d2FlatOOp j k :=
        ⟨hz.2, ⟨hOv.1.1, hOv.1.2.1⟩, hOv.2.1, hOv.2.2⟩
      refine ⟨hO, ?_⟩
      set cfac : ℂ := (if j.1 = k.1 then 1 else z.1.1) * (if j.2 = k.2 then 1 else z.1.2)
      have hcfac : cfac ≠ 0 := mul_ne_zero
        (by split_ifs with h1; · exact one_ne_zero
            · intro h; have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
        (by split_ifs with h2; · exact one_ne_zero
            · intro h; have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
      change d2FlatPhiPhase j k (![0, z.1.1, z.1.2], ![z.2, 0, 0]) ∈ h3Tube Vs 1 1
      rw [d2_flatPhiPhase_lift_zero j k z.1 z.2]
      exact hLiftWs (p1p1Coord j k z.1, cfac * z.2) ⟨hz.1, mul_ne_zero hcfac hz.2⟩
    have hLiftWt : ∀ z ∈ Wt, ((![0, z.1.1, z.1.2], ![z.2, 0, 0]) : F1PhasePt) ∈ U_t := fun z hz => by
      have hOvij := (hW3_sub_ov (hWt_sub_W3 hz)).1
      have hOvik := (hW3_sub_ov (hWt_sub_W3 hz)).2
      have hOvjk : (p1p1Coord i j z.1, z.2) ∈ d2FlatModOvDom j k := by
        have h3 := (hW3Sub (hWt_sub_W3 hz)).2.2.2.2.2.2.2
        rw [hOv_eq x j k] at h3
        exact h3
      have h1eq : (d2FlatPhiY i j (f1PhaseToContact (![0, z.1.1, z.1.2], ![z.2, 0, 0]))) 1 = (p1p1Coord i j z.1).1 := by
        by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
          simp [d2FlatPhiY, d2FlatPhi1, d2FlatPhi2, f1PhaseToContact, p1p1Coord, p1FactorCoord, h1, h2]
      have h4eq : (d2FlatPhiY i j (f1PhaseToContact (![0, z.1.1, z.1.2], ![z.2, 0, 0]))) 4 = (p1p1Coord i j z.1).2 := by
        by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
          simp [d2FlatPhiY, d2FlatPhi1, d2FlatPhi2, f1PhaseToContact, p1p1Coord, p1FactorCoord, h1, h2]
      have hO3_z : ((![0, z.1.1, z.1.2], ![z.2, 0, 0]) : F1PhasePt) ∈ d2FlatO3Op i j k :=
        ⟨hz.2, ⟨⟨hOvij.1.1, hOvij.1.2.1⟩, hOvij.2.1, hOvij.2.2⟩,
          ⟨⟨by rw [h1eq]; exact hOvjk.1.1, by rw [h4eq]; exact hOvjk.1.2.1⟩,
            fun h => by rw [h1eq]; exact hOvjk.2.1 h, fun h => by rw [h4eq]; exact hOvjk.2.2 h⟩,
          ⟨⟨hOvik.1.1, hOvik.1.2.1⟩, hOvik.2.1, hOvik.2.2⟩⟩
      refine ⟨hO3_z, ?_⟩
      set cfac : ℂ := (if i.1 = j.1 then 1 else z.1.1) * (if i.2 = j.2 then 1 else z.1.2)
      have hcfac : cfac ≠ 0 := mul_ne_zero
        (by split_ifs with h1; · exact one_ne_zero
            · intro h; have := hOvij.2.1 h1; rw [h, norm_zero] at this; linarith)
        (by split_ifs with h2; · exact one_ne_zero
            · intro h; have := hOvij.2.2 h2; rw [h, norm_zero] at this; linarith)
      change d2FlatPhiPhase i j (![0, z.1.1, z.1.2], ![z.2, 0, 0]) ∈ U_m
      rw [d2_flatPhiPhase_lift_zero i j z.1 z.2]
      exact hLiftWm (p1p1Coord i j z.1, cfac * z.2) (by
        change (p1p1Coord j k (p1p1Coord i j z.1), cfac * z.2) ∈ Ws
        rw [d2_p1p1Coord_comp]; exact ⟨hz.1, mul_ne_zero hcfac hz.2⟩)
    have hSjk_loc := (hA.2.2.2.1.1 (h3Tube Vs 1 1) U_m Ws Wm (d2FlatPhiPhase j k) (flatPhiOp j k) (d2FlatRootSec j k)
      hTubeVs_o hTubeVs_c (fun _ h => h.1) hUmo hUmc hWso hWsc hWmo hWmc
      ((d2_flatPhiPhase_cont j k).mono Set.inter_subset_left) (fun q hq c hc => d2_flatPhiPhase_hom hq.1.1 hc)
      (fun _ h => h.2)
      (fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hPhiSheaf j k V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c
          (h2s.trans (Set.inter_subset_left.trans (hDom.2.1 j k).2.2.2)) hM)
      hLiftWs hLiftWm
      (fun z hz => by
        have hOv := (hWm_sub_Wj hz).2
        set cfac : ℂ := (if j.1 = k.1 then 1 else z.1.1) * (if j.2 = k.2 then 1 else z.1.2)
        have hcfac : cfac ≠ 0 := mul_ne_zero
          (by split_ifs with h1; · exact one_ne_zero
              · intro h; have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
          (by split_ifs with h2; · exact one_ne_zero
              · intro h; have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
        exact ⟨p1p1Coord j k z.1, cfac * z.2, ⟨hz.1, mul_ne_zero hcfac hz.2⟩,
          d2_flatPhiPhase_lift_zero j k z.1 z.2⟩)
      (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Wm (d2FlatRootZero j k) hWmo hWmc fun z hz => by
        have hOv := (hWm_sub_Wj hz).2
        have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if j.1 = k.1 then (1 : ℂ) else
            (d2FlatPhase1 j.1 / d2FlatPhase1 k.1) * (q.1)⁻¹) z.1 := by
          by_cases h1 : j.1 = k.1; · simp only [h1, ↓reduceIte]; exact analyticAt_const
          · simp only [h1, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_fst.inv fun h => by
              have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
        have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if j.2 = k.2 then (1 : ℂ) else
            (d2FlatPhase2 j.2 / d2FlatPhase2 k.2) * (q.2)⁻¹) z.1 := by
          by_cases h2 : j.2 = k.2; · simp only [h2, ↓reduceIte]; exact analyticAt_const
          · simp only [h2, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_snd.inv fun h => by
              have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
        exact h1.mul h2)
      (fun d' z hz => (d2_flatRootSec_annihilated hA hPhiGen j k).2.1 d' z (hWm_sub_Wj hz).2)
      (fun a d' z hz => (d2_flatRootSec_annihilated hA hPhiGen j k).2.2 a d' z (hWm_sub_Wj hz).2)).1
    have hSij_loc := (hA.2.2.2.1.1 U_m U_t Wm Wt (d2FlatPhiPhase i j) (flatPhiOp i j) (d2FlatRootSec i j)
      hUmo hUmc (fun _ h => h.1.1) hUto hUtc hWmo hWmc hWto hWtc
      ((d2_flatPhiPhase_cont i j).mono (Set.inter_subset_left.trans (hDom.2.2.1 i j k).2.2.1))
      (fun q hq c hc => d2_flatPhiPhase_hom hq.1.1 hc) (fun _ h => h.2)
      (fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hPhiSheaf i j V1 V2 h1o h1c (h1s.trans fun _ h => h.1.1) h2o h2c
          (h2s.trans (Set.inter_subset_left.trans ((hDom.2.2.1 i j k).2.2.1.trans (hDom.2.1 i j).2.2.2))) hM)
      hLiftWm hLiftWt
      (fun z hz => by
        have hOv := (hW3_sub_ov (hWt_sub_W3 hz)).1
        set cfac : ℂ := (if i.1 = j.1 then 1 else z.1.1) * (if i.2 = j.2 then 1 else z.1.2)
        have hcfac : cfac ≠ 0 := mul_ne_zero
          (by split_ifs with h1; · exact one_ne_zero
              · intro h; have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
          (by split_ifs with h2; · exact one_ne_zero
              · intro h; have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
        refine ⟨p1p1Coord i j z.1, cfac * z.2, ?_, d2_flatPhiPhase_lift_zero i j z.1 z.2⟩
        change (p1p1Coord j k (p1p1Coord i j z.1), cfac * z.2) ∈ Ws
        rw [d2_p1p1Coord_comp]; exact ⟨hz.1, mul_ne_zero hcfac hz.2⟩)
      (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Wt (d2FlatRootZero i j) hWto hWtc fun z hz => by
        have hOv := (hW3_sub_ov (hWt_sub_W3 hz)).1
        have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if i.1 = j.1 then (1 : ℂ) else
            (d2FlatPhase1 i.1 / d2FlatPhase1 j.1) * (q.1)⁻¹) z.1 := by
          by_cases h1 : i.1 = j.1; · simp only [h1, ↓reduceIte]; exact analyticAt_const
          · simp only [h1, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_fst.inv fun h => by
              have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
        have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if i.2 = j.2 then (1 : ℂ) else
            (d2FlatPhase2 i.2 / d2FlatPhase2 j.2) * (q.2)⁻¹) z.1 := by
          by_cases h2 : i.2 = j.2; · simp only [h2, ↓reduceIte]; exact analyticAt_const
          · simp only [h2, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_snd.inv fun h => by
              have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
        exact h1.mul h2)
      (fun d' z hz => (d2_flatRootSec_annihilated hA hPhiGen i j).2.1 d' z (hW3_sub_ov (hWt_sub_W3 hz)).1)
      (fun a d' z hz => (d2_flatRootSec_annihilated hA hPhiGen i j).2.2 a d' z (hW3_sub_ov (hWt_sub_W3 hz)).1)).1
    refine ⟨fun d' m1 m2 h1 h2 heq => hSij_loc.1 d' _ _ (hSjk_loc.2.2.2.1 d' m1 h1) (hSjk_loc.2.2.2.1 d' m2 h2) (hSjk_loc.1 d' m1 m2 h1 h2 heq),
      fun d' m1 m2 h1 h2 k' z hz => by
        have hAddM : ∀ {S : Set ((ℂ × ℂ) × ℂ)} {u1 u2 : OpModSec}, opModIsAnalytic d' S u1 → opModIsAnalytic d' S u2 →
            opModIsAnalytic d' S (opModAdd u1 u2) := fun {S u1 u2} hu1 hu2 =>
          ⟨fun d0 hd0 w hw => by simp [opModAdd, hu1.1 d0 hd0 w hw, hu2.1 d0 hd0 w hw],
           hu1.2.1, hu1.2.2.1, hu1.2.2.2.1,
           fun r => ⟨(hu1.2.2.2.2.1 r).1.add (hu2.2.2.2.2.1 r).1, fun qt hqt c hc => by
             have e1 := (hu1.2.2.2.2.1 r).2 qt hqt c hc; have e2 := (hu2.2.2.2.2.1 r).2 qt hqt c hc
             simp only [h3ModPiece, opModToH3Form, opModAdd] at e1 e2 ⊢; rw [e1, e2]; ring⟩,
           fun K hK hKs => by
             obtain ⟨M1, A1, _, hA1, hb1⟩ := hu1.2.2.2.2.2 K hK hKs
             obtain ⟨M2, A2, _, hA2, hb2⟩ := hu2.2.2.2.2.2 K hK hKs
             refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun r qt hqt => ?_⟩
             have e1 := hb1 r qt hqt; have e2 := hb2 r qt hqt
             have h1' : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
             have h2' : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
             calc ‖opModToH3Form d' (opModAdd u1 u2) r qt.1 qt.2‖
                 ≤ ‖opModToH3Form d' u1 r qt.1 qt.2‖ + ‖opModToH3Form d' u2 r qt.1 qt.2‖ := norm_add_le _ _
               _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add e1 e2
               _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
               _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩
        exact (hSij_loc.1 d' _ _ (hSjk_loc.2.2.2.1 d' _ (hAddM h1 h2))
          (hAddM (hSjk_loc.2.2.2.1 d' m1 h1) (hSjk_loc.2.2.2.1 d' m2 h2)) (hSjk_loc.2.1 d' m1 m2 h1 h2) k' z hz).trans
          (hSij_loc.2.1 d' _ _ (hSjk_loc.2.2.2.1 d' m1 h1) (hSjk_loc.2.2.2.1 d' m2 h2) k' z hz),
      fun d' c w hw k' z hz => by
        have hSmM : ∀ {S : Set ((ℂ × ℂ) × ℂ)} {u : OpModSec}, opModIsAnalytic d' S u →
            opModIsAnalytic d' S (opModSmul c u) := fun {S u} hu =>
          ⟨fun d0 hd0 w0 hw0 => by simp [opModSmul, hu.1 d0 hd0 w0 hw0], hu.2.1, hu.2.2.1, hu.2.2.2.1,
           fun r => ⟨analyticOnNhd_const.mul (hu.2.2.2.2.1 r).1, fun qt hqt s hs => by
             have e := (hu.2.2.2.2.1 r).2 qt hqt s hs
             simp only [h3ModPiece, opModToH3Form, opModSmul] at e ⊢; rw [e]; ring⟩,
           fun K hK hKs => by
             obtain ⟨M1, A1, _, hA1, hb1⟩ := hu.2.2.2.2.2 K hK hKs
             refine ⟨‖c‖ * M1, A1, by positivity, hA1, fun r qt hqt => ?_⟩
             calc ‖opModToH3Form d' (opModSmul c u) r qt.1 qt.2‖ = ‖c‖ * ‖opModToH3Form d' u r qt.1 qt.2‖ := norm_mul _ _
               _ ≤ ‖c‖ * (M1 * A1 ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hb1 r qt hqt) (norm_nonneg c)
               _ = ‖c‖ * M1 * A1 ^ r * (r.factorial : ℝ) := by ring⟩
        exact (hSij_loc.1 d' _ _ (hSjk_loc.2.2.2.1 d' _ (hSmM hw)) (hSmM (hSjk_loc.2.2.2.1 d' w hw))
          (hSjk_loc.2.2.1 d' c w hw) k' z hz).trans (hSij_loc.2.2.1 d' c _ (hSjk_loc.2.2.2.1 d' w hw) k' z hz),
      fun d' w hw => hSij_loc.2.2.2.1 d' _ (hSjk_loc.2.2.2.1 d' w hw),
      fun m d' P w hP hw k' z hz => by
        have hP_jk : f1ZIsAnalytic m U_m (flatPhiOp j k P) :=
          ((hPhiSheaf j k (h3Tube Vs 1 1) U_m hTubeVs_o hTubeVs_c (fun _ h => h.1)
            hUmo hUmc (Set.inter_subset_left.trans (hDom.2.1 j k).2.2.2) (fun _ h => h.2)).2.2.2.2.1 m P hP).1
        have hP_ij : f1ZIsAnalytic m U_t (flatPhiOp i j (flatPhiOp j k P)) :=
          ((hPhiSheaf i j U_m U_t hUmo hUmc (fun _ h => h.1.1) hUto hUtc
            (Set.inter_subset_left.trans ((hDom.2.2.1 i j k).2.2.1.trans (hDom.2.1 i j).2.2.2))
            (fun _ h => h.2)).2.2.2.2.1 m _ hP_jk).1
        have hCoc_ik : f1ZEqOn U_t (flatPhiOp i j (flatPhiOp j k P)) (flatPhiOp i k P) :=
          hPhiCoc i j k (h3Tube Vs 1 1) U_t m P hTubeVs_o hTubeVs_c (fun _ h => h.1) hUto hUtc
            (fun q hq => ⟨(hDom.2.1 i j).2.2.2 ((hDom.2.2.1 i j k).2.2.1 hq.1),
              (hDom.2.1 i k).2.2.2 ((hDom.2.2.1 i j k).2.2.2 hq.1)⟩)
            (fun q hq => (hDom.2.1 j k).2.2.2 hq.2.1)
            (fun q hq => by
              have heq : d2FlatPhiPhase i k q = d2FlatPhiPhase j k (d2FlatPhiPhase i j q) := by
                have h1 : f1PhaseToContact (d2FlatPhiPhase j k (d2FlatPhiPhase i j q)) =
                    d2FlatPhiY i k (f1PhaseToContact q) := by
                  rw [d2_f1PhaseToContact_flatPhiPhase hq.2.1, d2_f1PhaseToContact_flatPhiPhase ⟨hq.1.1, hq.1.2.1⟩]
                  exact (hD1.2.2.2.2.1 i j k _ hq.1.2.1 hq.1.2.2.1).2
                have h2 : (d2FlatPhiPhase j k (d2FlatPhiPhase i j q)).2 0 = (d2FlatPhiPhase i k q).2 0 := by
                  change (d2FlatCY j k (f1PhaseToContact (d2FlatPhiPhase i j q)))⁻¹ *
                      ((d2FlatCY i j (f1PhaseToContact q))⁻¹ * q.2 0) =
                    (d2FlatCY i k (f1PhaseToContact q))⁻¹ * q.2 0
                  rw [d2_f1PhaseToContact_flatPhiPhase ⟨hq.1.1, hq.1.2.1⟩]
                  have hcc : d2FlatCY j k (d2FlatPhiY i j (f1PhaseToContact q)) * d2FlatCY i j (f1PhaseToContact q) =
                      d2FlatCY i k (f1PhaseToContact q) :=
                    hD1.1.1.2.1.1.2.2 i j k (f1PhaseToContact q) hq.1.2.1 hq.1.2.2.1
                  rw [← mul_assoc, ← mul_inv, hcc]
                ext idx <;> fin_cases idx
                · exact (congrFun h1 0).symm
                · exact (congrFun h1 1).symm
                · exact (congrFun h1 4).symm
                · exact h2.symm
                · have h12 := congrFun h1 2
                  simp only [f1PhaseToContact, Matrix.cons_val] at h12
                  have hp0' := d2_flatPhiPhase_mem_conic ⟨hq.1.1, hq.1.2.2.2⟩
                  rw [h2] at h12
                  change (d2FlatPhiPhase i k q).2 1 = (d2FlatPhiPhase j k (d2FlatPhiPhase i j q)).2 1
                  have hL : (d2FlatPhiPhase i k q).2 1 / (d2FlatPhiPhase i k q).2 0 = d2FlatPhiY i k (f1PhaseToContact q) 2 := by
                    simpa [f1PhaseToContact] using congrFun (d2_f1PhaseToContact_flatPhiPhase ⟨hq.1.1, hq.1.2.2.2⟩) 2
                  exact (div_left_inj' hp0').mp (hL.trans h12.symm)
                · have h13 := congrFun h1 3
                  simp only [f1PhaseToContact, Matrix.cons_val] at h13
                  have hp0' := d2_flatPhiPhase_mem_conic ⟨hq.1.1, hq.1.2.2.2⟩
                  rw [h2] at h13
                  change (d2FlatPhiPhase i k q).2 2 = (d2FlatPhiPhase j k (d2FlatPhiPhase i j q)).2 2
                  have hL : (d2FlatPhiPhase i k q).2 2 / (d2FlatPhiPhase i k q).2 0 = d2FlatPhiY i k (f1PhaseToContact q) 3 := by
                    simpa [f1PhaseToContact] using congrFun (d2_f1PhaseToContact_flatPhiPhase ⟨hq.1.1, hq.1.2.2.2⟩) 3
                  exact (div_left_inj' hp0').mp (hL.trans h13.symm)
              rw [heq]; exact hq.2.2) hP
        have hP_ik : f1ZIsAnalytic m U_t (flatPhiOp i k P) :=
          hA.2.2.2.2.2.2.2.2.2.2.2.1 m U_t _ _ hP_ij hCoc_ik
        have hStdUt := hA.2.2.1 U_t Wt hUto hUtc hWto hWtc hLiftWt
        have hStdVs := hA.2.2.1 (h3Tube Vs 1 1) Ws hTubeVs_o hTubeVs_c hWso hWsc hLiftWs
        have hStdUm := hA.2.2.1 U_m Wm hUmo hUmc hWmo hWmc hLiftWm
        have h1 := hSij_loc.1 (m + d') _ _ (hSjk_loc.2.2.2.1 (m + d') _ (hStdVs.2.1 m d' P w hP hw))
          (hStdUm.2.1 m d' _ _ hP_jk (hSjk_loc.2.2.2.1 d' w hw)) (hSjk_loc.2.2.2.2 m d' P w hP hw) k' z hz
        have h2 := hSij_loc.2.2.2.2 m d' (flatPhiOp j k P) (O.tauMod 0 j k w) hP_jk (hSjk_loc.2.2.2.1 d' w hw) k' z hz
        have h3 := hStdUt.1 m d' _ _ _ _ hP_ij hP_ik (hSij_loc.2.2.2.1 d' _ (hSjk_loc.2.2.2.1 d' w hw))
          (hSij_loc.2.2.2.1 d' _ (hSjk_loc.2.2.2.1 d' w hw)) hCoc_ik (fun _ _ _ => rfl) k' z hz
        exact h1.trans (h2.trans h3)⟩
  -- Apply `hA.2.1` (`part2b_uniqueness`) on connected ball `Vs`!
  have hP_ik_pair : OpModOvPair O x i k Ws Wt :=
    ⟨hWso, hWsc, hWs_sub_Wk.trans fun z hz => (hWkSub hz).2, hWto, hWtc,
      hWt_sub_W3.trans (hW3_sub_ov.trans Set.inter_subset_right) |>.trans (hOv_eq x i k).symm.subset,
      fun z hz => ⟨hz.1, hz.2⟩⟩
  have hP_ki_pair : OpModOvPair O x k i Wt Ws :=
    ⟨hWto, hWtc, hWt_sub_W3.trans (hW3_sub_ov.trans Set.inter_subset_right) |>.trans (hOv_eq x i k).symm.subset,
      hWso, hWsc, hWs_sub_Wk.trans fun z hz => (hWkSub hz).2,
      fun z hz => ⟨by
        change (![(p1p1Coord i k (p1p1Coord k i z.1)).1, (p1p1Coord i k (p1p1Coord k i z.1)).2] : H3ModQ) ∈ Vs
        rw [d2_p1p1Coord_comp]; simpa [p1p1Coord, p1FactorCoord] using hz.1, hz.2⟩⟩
  have hInv_l : ∀ d' w, opModIsAnalytic d' Ws w → opModEqOn Ws (O.tauMod 0 k i (O.tauMod 0 i k w)) w :=
    hCompId k i Ws Wt hP_ki_pair hP_ik_pair
  have hInv_r : ∀ d' w, opModIsAnalytic d' Wt w →
      opModIsAnalytic d' Ws (O.tauMod 0 k i w) ∧ opModEqOn Wt (O.tauMod 0 i k (O.tauMod 0 k i w)) w :=
    fun d' w hw => ⟨hS_ki.2.2.2.1 d' w hw, hCompId i k Wt Ws hP_ik_pair hP_ki_pair d' w hw⟩
  have hPrin_ik : opModPrincipal 0 (O.tauMod 0 i k opModGen0) pt.1 pt.2 = d2FlatRootZero i k pt.1 := by
    simpa [opModPrincipal, d2FlatRootSec] using (hTauSemi i k).2 0 pt (hW3_sub_ov hpt).2
  have hPrin_ik_ne : opModPrincipal 0 (O.tauMod 0 i k opModGen0) pt.1 pt.2 ≠ 0 := by
    rw [hPrin_ik]
    have hp1 : ∀ c, d2FlatPhase1 c ≠ 0 := fun c => by cases c <;> simp [d2FlatPhase1, Complex.I_ne_zero]
    have hp2 : ∀ c, d2FlatPhase2 c ≠ 0 := fun c => by cases c <;> simp [d2FlatPhase2, Complex.I_ne_zero]
    refine mul_ne_zero ?_ ?_
    · by_cases h1 : i.1 = k.1; · simp [h1]
      · simp only [h1, ↓reduceIte]
        exact mul_ne_zero (div_ne_zero (hp1 i.1) (hp1 k.1)) (inv_ne_zero fun h => by
          have := (hW3_sub_ov hpt).2.2.1 h1; rw [h, norm_zero] at this; linarith)
    · by_cases h2 : i.2 = k.2; · simp [h2]
      · simp only [h2, ↓reduceIte]
        exact mul_ne_zero (div_ne_zero (hp2 i.2) (hp2 k.2)) (inv_ne_zero fun h => by
          have := (hW3_sub_ov hpt).2.2.2 h2; rw [h, norm_zero] at this; linarith)
  have hPrin_ijk : opModPrincipal 0 (O.tauMod 0 i j (O.tauMod 0 j k opModGen0)) pt.1 pt.2 =
      opModPrincipal 0 (O.tauMod 0 i k opModGen0) pt.1 pt.2 := by
    have hGen0_Ws := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 Ws hWso hWsc
    have h1 := hTauPrin i j Wm Wt (O.tauMod 0 j k opModGen0) hWmo hWmc (hWm_sub_Wj.trans fun _ h => h.1.2)
      hWto hWtc (hWt_sub_W3.trans (hW3_sub_ov.trans Set.inter_subset_left))
      (fun z hz => by
        change (p1p1Coord j k (p1p1Coord i j z.1), z.2) ∈ Ws
        rw [d2_p1p1Coord_comp]; exact ⟨hz.1, hz.2⟩)
      (hS_jk.2.2.2.1 0 opModGen0 hGen0_Ws) pt ⟨Metric.mem_ball_self hε, (hW3OC.2 pt hpt).1⟩
    rw [h1, hPrin_ik]
    have h2 : opModPrincipal 0 (O.tauMod 0 j k opModGen0) (p1p1Coord i j pt.1) pt.2 =
        d2FlatRootZero j k (p1p1Coord i j pt.1) := by
      simpa [opModPrincipal, d2FlatRootSec] using (hTauSemi j k).2 0 (p1p1Coord i j pt.1, pt.2) hWj_pt.2
    rw [h2, mul_comm]
    exact d2_flatRootZero_cocycle i j k
      (fun h h0 => by have := (hW3_sub_ov hpt).1.2.1 h; rw [h0, norm_zero] at this; linarith)
      (fun h h0 => by have := (hW3_sub_ov hpt).1.2.2 h; rw [h0, norm_zero] at this; linarith)
  have hUniq := hA.2.1 Vs Vt 1 1 (flatPhiOp i k) (O.tauMod 0 i k) (fun w => O.tauMod 0 i j (O.tauMod 0 j k w))
    (O.tauMod 0 k i) hVso (convex_ball qk0 ε).isPreconnected ⟨qk0, Metric.mem_ball_self hε⟩ hVto zero_lt_one zero_lt_one
    hSemiF1 hSemiF2 hInv_l hInv_r hS_ki.1 hS_ki.2.2.1
    ⟨pt, ⟨Metric.mem_ball_self hε, (hW3OC.2 pt hpt).1⟩, hPrin_ik_ne, hPrin_ijk⟩ d v
    ⟨fun d' hd' z hz => hv.1 d' hd' z (hWs_sub_Wk hz),
      hWso.preimage ((((continuous_apply (0 : Fin 2)).comp continuous_fst).prodMk
        ((continuous_apply (1 : Fin 2)).comp continuous_fst)).prodMk continuous_snd),
      fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun _ h => h.2,
      fun r => ⟨(hv.2.2.2.2.1 r).1.mono fun z hz => hWs_sub_Wk hz,
        fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hWs_sub_Wk hqt) c hc⟩,
      fun K hK hKs => hv.2.2.2.2.2 K hK (hKs.trans fun z hz => hWs_sub_Wk hz)⟩
  exact hUniq deg pt ⟨Metric.mem_ball_self hε, (hW3OC.2 pt hpt).1⟩

private lemma d2_flatModAt
    (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (hProps : D2FlatCProps flatPhiOp flatStraightOp)
    (x : MPt) :
    let O := d2BuildFlatObj flatPhiOp flatStraightOp
    OpIsLocallyStandardModuleAtV2 O x ∧ h4HasOrder0SymbolLawAt O x := by
  have ⟨hTauSemi, hTauSemiSub, _⟩ := d2_flatTauHelpers hD1 hA flatPhiOp flatStraightOp hProps
  have ⟨hActHelp, hSymLaw, hCompId⟩ := d2_flatModCore hD1 hA flatPhiOp flatStraightOp hProps x
  have hTriple := d2_flatModAt_triple hD1 hA flatPhiOp flatStraightOp hProps x
  rcases hProps with ⟨hPhiSheaf, hPhiDiag, _, _, _, hPhiGen, hStrSheaf, _, _, hStrComm⟩
  set O := d2BuildFlatObj flatPhiOp flatStraightOp
  have hDom := d2_flatDomains_open_conic hD1
  have hModDomOC := d2_flatModDom_open_conic
  have hQIn : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart d2FlatOY (d2FlatQ x a b z) σ ↔
        (a ≠ σ.1 → (1 / 2 : ℝ) < ‖z.1‖) ∧ (a = σ.1 → ‖z.1‖ < 2) ∧
        (b ≠ σ.2 → (1 / 2 : ℝ) < ‖z.2‖) ∧ (b = σ.2 → ‖z.2‖ < 2) :=
    hD1.2.2.2.2.2.1
  have hQCoord : ∀ (x : MPt) (a b : Bool) (z : ℂ × ℂ) (σ : P1P1Chart),
      AtlasInChart d2FlatOY (d2FlatQ x a b z) σ →
      atlasCoord d2FlatPhiY (d2FlatQ x a b z) σ = d2FlatSkyPt x σ (p1p1Coord (a, b) σ z) :=
    hD1.2.2.2.2.2.2.1
  have hOv_eq : ∀ x σ τ, opModDomOv O x σ τ = d2FlatModOvDom σ τ :=
    fun x σ τ => d2_flatObj_opModDomOv_eq hD1 flatPhiOp flatStraightOp x σ τ
  refine ⟨?_, hSymLaw⟩
  refine ⟨fun _ => hModDomOC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1b) Exact char of modDom
    intro i q t
    simp only [O, d2BuildFlatObj, d2FlatModDom, id_eq, Set.mem_ofPred_eq, hQIn]
    simp; tauto
  · -- (1c) Lift into UOp
    intro i pt hpt
    have hin : AtlasInChart d2FlatOY (d2FlatQ x i.1 i.2 pt.1) i := by
      rw [hQIn]; simp [hpt.1, hpt.2.1]
    have hcoord : atlasCoord d2FlatPhiY (d2FlatQ x i.1 i.2 pt.1) i = d2FlatSkyPt x i pt.1 := by
      rw [hQCoord x i.1 i.2 pt.1 i hin]; simp [p1p1Coord, p1FactorCoord]
    refine ⟨hpt.2.2, ?_⟩
    change f1PhaseToContact (f1ContactToPhase (atlasCoord d2FlatPhiY (d2FlatQ x i.1 i.2 pt.1) i) pt.2) ∈ d2FlatUY i
    rw [hcoord, d2_f1PhaseToContact_contactToPhase _ hpt.2.2]
    exact ⟨hpt.1, hpt.2.1⟩
  · -- (1d) Sky cover
    intro a b q
    set τ : P1P1Chart := (if ‖q.1‖ ≤ 1 then a else !a, if ‖q.2‖ ≤ 1 then b else !b)
    refine ⟨τ, ?_, ?_, ?_⟩
    · intro h1 h0; dsimp only [O, d2BuildFlatObj, id_eq, τ] at h1; rw [h0, norm_zero] at h1; simp at h1
    · intro h2 h0; dsimp only [O, d2BuildFlatObj, id_eq, τ] at h2; rw [h0, norm_zero] at h2; simp at h2
    · dsimp only [O, d2BuildFlatObj, id_eq]; rw [hQIn]
      have h1 : ‖p1FactorCoord a τ.1 q.1‖ ≤ 1 := by
        by_cases h : ‖q.1‖ ≤ 1
        · simp [τ, h, p1FactorCoord]
        · simp only [τ, h, ↓reduceIte, p1FactorCoord, show a ≠ !a by cases a <;> simp, norm_inv]
          exact inv_le_one_of_one_le₀ (le_of_not_ge h)
      have h2 : ‖p1FactorCoord b τ.2 q.2‖ ≤ 1 := by
        by_cases h : ‖q.2‖ ≤ 1
        · simp [τ, h, p1FactorCoord]
        · simp only [τ, h, ↓reduceIte, p1FactorCoord, show b ≠ !b by cases b <;> simp, norm_inv]
          exact inv_le_one_of_one_le₀ (le_of_not_ge h)
      simp only [p1p1Coord]
      refine ⟨fun h => (h rfl).elim, fun _ => by linarith, fun h => (h rfl).elim, fun _ => by linarith⟩
  · -- (2a) modAct congr
    intro i U W m d P1 P2 m1 m2 hL hP1 hP2 hm1 hm2 hPeq hmeq
    obtain ⟨U', hU'o, hU'c, hU's, hMaps, hLift⟩ := hActHelp i U W hL
    have hLoc := hStrSheaf x i U U' hL.1 hL.2.1 (hL.2.2.1.trans fun _ h => h.1) hU'o hU'c hU's hMaps
    exact (hA.2.2.1 U' W hU'o hU'c hL.2.2.2.1 hL.2.2.2.2.1 hLift).1 m d _ _ m1 m2
      (hLoc.2.2.2.2.1 m P1 hP1).1 (hLoc.2.2.2.2.1 m P2 hP2).1 hm1 hm2 (hLoc.1 P1 P2 hPeq) hmeq
  · -- (2b) modAct analytic
    intro i U W m d P v hL hP hv
    obtain ⟨U', hU'o, hU'c, hU's, hMaps, hLift⟩ := hActHelp i U W hL
    have hLoc := hStrSheaf x i U U' hL.1 hL.2.1 (hL.2.2.1.trans fun _ h => h.1) hU'o hU'c hU's hMaps
    exact (hA.2.2.1 U' W hU'o hU'c hL.2.2.2.1 hL.2.2.2.2.1 hLift).2.1 m d _ v
      (hLoc.2.2.2.2.1 m P hP).1 hv
  · -- (2c) modAct one
    intro i U W d v hL hv
    obtain ⟨U', hU'o, hU'c, hU's, hMaps, hLift⟩ := hActHelp i U W hL
    have hLoc := hStrSheaf x i U U' hL.1 hL.2.1 (hL.2.2.1.trans fun _ h => h.1) hU'o hU'c hU's hMaps
    have hStd := hA.2.2.1 U' W hU'o hU'c hL.2.2.2.1 hL.2.2.2.2.1 hLift
    have h1a := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U' hU'o hU'c).1
    have h1U := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 U hL.1 hL.2.1).1
    intro k pt hpt
    exact (hStd.1 0 d _ f1ZOne v v (hLoc.2.2.2.2.1 0 f1ZOne h1U).1 h1a hv hv hLoc.2.1
      (fun _ _ _ => rfl) k pt hpt).trans (hStd.2.2.1 d v hv k pt hpt)
  · -- (2d) modAct prod
    intro i U W m1 m2 d P Q v hL hP hQ hv
    obtain ⟨U', hU'o, hU'c, hU's, hMaps, hLift⟩ := hActHelp i U W hL
    have hLoc := hStrSheaf x i U U' hL.1 hL.2.1 (hL.2.2.1.trans fun _ h => h.1) hU'o hU'c hU's hMaps
    have hStd := hA.2.2.1 U' W hU'o hU'c hL.2.2.2.1 hL.2.2.2.2.1 hLift
    have hPQa := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m1 m2 U P Q hP hQ
    have hSP := (hLoc.2.2.2.2.1 m1 P hP).1
    have hSQ := (hLoc.2.2.2.2.1 m2 Q hQ).1
    intro k pt hpt
    exact (hStd.1 (m1 + m2) d _ _ v v (hLoc.2.2.2.2.1 (m1 + m2) _ hPQa).1
      (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m1 m2 U' _ _ hSP hSQ) hv hv
      (hLoc.2.2.2.2.2.1 m1 m2 P Q hP hQ) (fun _ _ _ => rfl) k pt hpt).trans
      (hStd.2.2.2.1 m1 m2 d _ _ v hSP hSQ hv k pt hpt)
  · -- (2e) modAct add_left
    intro i U W m d P1 P2 v hL hP1 hP2 hv
    obtain ⟨U', hU'o, hU'c, hU's, hMaps, hLift⟩ := hActHelp i U W hL
    have hLoc := hStrSheaf x i U U' hL.1 hL.2.1 (hL.2.2.1.trans fun _ h => h.1) hU'o hU'c hU's hMaps
    have hStd := hA.2.2.1 U' W hU'o hU'c hL.2.2.2.1 hL.2.2.2.2.1 hLift
    have hSP1 := (hLoc.2.2.2.2.1 m P1 hP1).1
    have hSP2 := (hLoc.2.2.2.2.1 m P2 hP2).1
    have hAddA : ∀ {S : Set F1PhasePt} {A B : F1ZSym}, f1ZIsAnalytic m S A → f1ZIsAnalytic m S B →
        f1ZIsAnalytic m S (f1ZAdd A B) := fun {S A B} hA' hB' =>
      ⟨fun k hk q hq => by simp [f1ZAdd, hA'.1 k hk q hq, hB'.1 k hk q hq], hA'.2.1, hA'.2.2.1,
       fun r => ⟨(hA'.2.2.2.1 r).1.add (hB'.2.2.2.1 r).1, fun q hq c hc => by
         have h1 := (hA'.2.2.2.1 r).2 q hq c hc; have h2 := (hB'.2.2.2.1 r).2 q hq c hc
         simp only [f1Piece, f1ToDrop, f1ZAdd] at h1 h2 ⊢
         rw [h1, h2]; ring⟩,
       fun K hK hKs => by
         obtain ⟨M1, A1, _, hA1, hb1⟩ := hA'.2.2.2.2 K hK hKs
         obtain ⟨M2, A2, _, hA2, hb2⟩ := hB'.2.2.2.2 K hK hKs
         refine ⟨M1 + M2, max A1 A2, by linarith, lt_max_of_lt_left hA1, fun r q hq => ?_⟩
         have h1 := hb1 r q hq; have h2 := hb2 r q hq
         have h1' : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r
         have h2' : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r
         calc ‖f1ToDrop m (f1ZAdd A B) r q.1 q.2‖
             ≤ ‖f1ToDrop m A r q.1 q.2‖ + ‖f1ToDrop m B r q.1 q.2‖ := norm_add_le _ _
           _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add h1 h2
           _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by gcongr
           _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩
    intro k pt hpt
    exact (hStd.1 m d _ _ v v (hLoc.2.2.2.2.1 m _ (hAddA hP1 hP2)).1 (hAddA hSP1 hSP2) hv hv
      (hLoc.2.2.1 P1 P2) (fun _ _ _ => rfl) k pt hpt).trans (hStd.2.2.2.2.1 m d _ _ v hSP1 hSP2 hv k pt hpt)
  · -- (2f) modAct smul_left
    intro i U W m d c P v hL hP hv
    obtain ⟨U', hU'o, hU'c, hU's, hMaps, hLift⟩ := hActHelp i U W hL
    have hLoc := hStrSheaf x i U U' hL.1 hL.2.1 (hL.2.2.1.trans fun _ h => h.1) hU'o hU'c hU's hMaps
    have hStd := hA.2.2.1 U' W hU'o hU'c hL.2.2.2.1 hL.2.2.2.2.1 hLift
    have hSP := (hLoc.2.2.2.2.1 m P hP).1
    have hSmA : ∀ {S : Set F1PhasePt} {A : F1ZSym}, f1ZIsAnalytic m S A →
        f1ZIsAnalytic m S (f1ZSmul c A) := fun {S A} hA' =>
      ⟨fun k hk q hq => by simp [f1ZSmul, hA'.1 k hk q hq], hA'.2.1, hA'.2.2.1,
       fun r => ⟨analyticOnNhd_const.mul (hA'.2.2.2.1 r).1, fun q hq s hs => by
         have h1 := (hA'.2.2.2.1 r).2 q hq s hs; simp only [f1Piece, f1ToDrop, f1ZSmul] at h1 ⊢
         rw [h1]; ring⟩,
       fun K hK hKs => by
         obtain ⟨M1, A1, _, hA1, hb1⟩ := hA'.2.2.2.2 K hK hKs
         refine ⟨‖c‖ * M1, A1, by positivity, hA1, fun r q hq => ?_⟩
         calc ‖f1ToDrop m (f1ZSmul c A) r q.1 q.2‖ = ‖c‖ * ‖f1ToDrop m A r q.1 q.2‖ := norm_mul _ _
           _ ≤ ‖c‖ * (M1 * A1 ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hb1 r q hq) (norm_nonneg c)
           _ = ‖c‖ * M1 * A1 ^ r * (r.factorial : ℝ) := by ring⟩
    intro k pt hpt
    exact (hStd.1 m d _ _ v v (hLoc.2.2.2.2.1 m _ (hSmA hP)).1 (hSmA hSP) hv hv
      (hLoc.2.2.2.1 c P) (fun _ _ _ => rfl) k pt hpt).trans (hStd.2.2.2.2.2.1 m d c _ v hSP hv k pt hpt)
  · -- (2g) modAct add_right
    intro i U W m d P m1 m2 hL hP hm1 hm2
    obtain ⟨U', hU'o, hU'c, hU's, hMaps, hLift⟩ := hActHelp i U W hL
    have hLoc := hStrSheaf x i U U' hL.1 hL.2.1 (hL.2.2.1.trans fun _ h => h.1) hU'o hU'c hU's hMaps
    exact (hA.2.2.1 U' W hU'o hU'c hL.2.2.2.1 hL.2.2.2.2.1 hLift).2.2.2.2.2.2.1 m d _ m1 m2
      (hLoc.2.2.2.2.1 m P hP).1 hm1 hm2
  · -- (2h) modAct smul_right
    intro i U W m d c P v hL hP hv
    obtain ⟨U', hU'o, hU'c, hU's, hMaps, hLift⟩ := hActHelp i U W hL
    have hLoc := hStrSheaf x i U U' hL.1 hL.2.1 (hL.2.2.1.trans fun _ h => h.1) hU'o hU'c hU's hMaps
    exact (hA.2.2.1 U' W hU'o hU'c hL.2.2.2.1 hL.2.2.2.2.1 hLift).2.2.2.2.2.2.2.1 m d c _ v
      (hLoc.2.2.2.2.1 m P hP).1 hv
  · -- (2i) first-unit principal symbol law
    intro i U W P v hL hP h1u hv pt hpt
    rw [hSymLaw i U W P v hL hP hv pt hpt]
    have hmem : f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2 ∈ U :=
      (hL.2.2.2.2.2.2 pt hpt).2
    rw [f1Principal, h1u.2 _ hmem, one_mul]
  · -- (3) Local straightening around pt0
    intro i pt0 hpt0
    set δ : ℝ := min (2 - ‖pt0.1.1‖) (2 - ‖pt0.1.2‖) / 2
    have hδ : 0 < δ := half_pos (lt_min (by linarith [hpt0.1]) (by linarith [hpt0.2.1]))
    set V : Set H3ModQ := Metric.ball (![pt0.1.1, pt0.1.2] : H3ModQ) δ
    have hV_sub : ∀ q ∈ V, ‖q 0‖ < 2 ∧ ‖q 1‖ < 2 := fun q hq => by
      have hd := Metric.mem_ball.mp hq
      rw [dist_eq_norm] at hd
      have h0 : ‖q 0 - pt0.1.1‖ < δ := lt_of_le_of_lt (norm_le_pi_norm (q - ![pt0.1.1, pt0.1.2]) 0) hd
      have h1 : ‖q 1 - pt0.1.2‖ < δ := lt_of_le_of_lt (norm_le_pi_norm (q - ![pt0.1.1, pt0.1.2]) 1) hd
      have hδ0 : δ ≤ (2 - ‖pt0.1.1‖) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hδ1 : δ ≤ (2 - ‖pt0.1.2‖) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      constructor
      · calc ‖q 0‖ = ‖(q 0 - pt0.1.1) + pt0.1.1‖ := by ring_nf
          _ ≤ ‖q 0 - pt0.1.1‖ + ‖pt0.1.1‖ := norm_add_le _ _
          _ < 2 := by linarith
      · calc ‖q 1‖ = ‖(q 1 - pt0.1.2) + pt0.1.2‖ := by ring_nf
          _ ≤ ‖q 1 - pt0.1.2‖ + ‖pt0.1.2‖ := norm_add_le _ _
          _ < 2 := by linarith
    have hStr := d2_flatStraightPhase_basic x i
    refine ⟨V, 1, 1, d2FlatStraightPhase x i, flatStraightOp x i, id, id,
      Metric.isOpen_ball, (convex_ball _ _).isPreconnected, Metric.mem_ball_self hδ,
      zero_lt_one, zero_lt_one, fun q hq t ht => ⟨(hV_sub q hq).1, (hV_sub q hq).2, ht⟩,
      hStr.1.mono (Set.subset_univ _),
      fun q hq => ⟨hq.1, by
        simp only [d2FlatUY, d2FlatStraightPhase, f1PhaseToContact, Set.mem_ofPred_eq]
        exact hV_sub (h3BaseQ q) hq.2.1⟩,
      fun q _ c _ => hStr.2.1 q c,
      fun q _ v => hStr.2.2.1 q v,
      fun q hq => ⟨q.2 0, hq.1.1, by
        have hin : AtlasInChart d2FlatOY (d2FlatQ x i.1 i.2 (q.1 1, q.1 2)) i := by
          rw [hQIn]; simpa [h3BaseQ] using hV_sub (h3BaseQ q) hq.1.2.1
        have hcoord : atlasCoord d2FlatPhiY (d2FlatQ x i.1 i.2 (q.1 1, q.1 2)) i =
            d2FlatSkyPt x i (q.1 1, q.1 2) := by
          rw [hQCoord x i.1 i.2 (q.1 1, q.1 2) i hin]; simp [p1p1Coord, p1FactorCoord]
        have hqeq : q = (![0, q.1 1, q.1 2], ![q.2 0, 0, 0]) := by
          ext k <;> fin_cases k
          · exact hq.2.1
          · rfl
          · rfl
          · rfl
          · exact hq.2.2.1
          · exact hq.2.2.2.1
        rw [hqeq, hStr.2.2.2 (q.1 1, q.1 2) (q.2 0)]
        simp [O, d2BuildFlatObj, h3BaseQ, hcoord]⟩,
      fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hStrSheaf x i V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c (h2s.trans fun _ h => h.1) hM,
      fun V' hV'o hV's => ⟨fun _ _ _ _ _ h => ⟨h, h⟩, fun _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
        fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ hv => ⟨hv, hv⟩,
        fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
        fun U' rZ' rTh' hrZ' _ hrTh' _ hU'o hU'c hU's hMaps m d P v hP hv => by
          have hT_oc := d2_h3Tube_open_conic (rZ := rZ') (rTh := rTh') hV'o
          have hT_o : IsOpen (h3Tube V' rZ' rTh') := hT_oc.1
          have hT_c : f1IsConic (h3Tube V' rZ' rTh') := hT_oc.2
          have hLoc := hStrSheaf x i U' (h3Tube V' rZ' rTh') hU'o hU'c (hU's.trans fun _ h => h.1)
            hT_o hT_c (fun _ h => h.1) hMaps
          have hW'_o : IsOpen {pt ∈ d2FlatModDom | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'} :=
            hModDomOC.1.inter (hV'o.preimage (continuous_pi fun k => by
              fin_cases k
              · exact continuous_fst.comp continuous_fst
              · exact continuous_snd.comp continuous_fst))
          exact hA.1.2.2 V' rZ' rTh' {pt ∈ d2FlatModDom | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'}
            m d (flatStraightOp x i P) v hV'o hrZ' hrTh' hW'_o
            (fun pt hpt => ⟨hpt.1.2.2, hpt.2⟩) (hLoc.2.2.2.2.1 m P hP).1 hv⟩⟩
  · -- (4a) tauMod linearity & analyticity
    intro i j W_src W_tgt hPair
    have hS := hTauSemiSub i j W_src W_tgt hPair.1 hPair.2.1 (hOv_eq x j i ▸ hPair.2.2.1)
      hPair.2.2.2.1 hPair.2.2.2.2.1 (hOv_eq x i j ▸ hPair.2.2.2.2.2.1) hPair.2.2.2.2.2.2
    exact ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1⟩
  · -- (4b) tauMod inverse = O.tauMod 0 j i
    intro i j
    refine ⟨O.tauMod 0 j i, fun W_src W_tgt hP1 hP2 => ?_⟩
    have hS2 := hTauSemiSub j i W_tgt W_src hP2.1 hP2.2.1 (hOv_eq x i j ▸ hP2.2.2.1)
      hP2.2.2.2.1 hP2.2.2.2.2.1 (hOv_eq x j i ▸ hP2.2.2.2.2.2.1) hP2.2.2.2.2.2.2
    exact ⟨hS2.1, hS2.2.1, hS2.2.2.1, hS2.2.2.2.1,
      fun d v hv => hCompId j i W_src W_tgt hP2 hP1 d v hv,
      fun d v hv => hCompId i j W_tgt W_src hP1 hP2 d v hv⟩
  · -- (4c) tauMod semilinearity for O.modAct x
    intro i j U_src U_tgt W_src W_tgt hPair hLsrc hLtgt hUtgtSub hMapsPhi m d P v hP hv
    obtain ⟨U_src', hU'o, hU'c, hU's, hMapsStrS, hLiftS⟩ := hActHelp j U_src W_src hLsrc
    obtain ⟨U_tgt', hV'o, hV'c, hV's, hMapsStrT, hLiftT⟩ := hActHelp i U_tgt W_tgt hLtgt
    set U_com : Set F1PhasePt := U_tgt' ∩ d2FlatPhiPhase i j ⁻¹' U_src' ∩ d2FlatOOp i j
    have hUcom_o : IsOpen U_com := by
      have h1 : U_com = (U_tgt' ∩ d2FlatOOp i j) ∩ d2FlatPhiPhase i j ⁻¹' U_src' := by
        ext q; simp [U_com]; tauto
      rw [h1]
      exact ((d2_flatPhiPhase_cont i j).mono Set.inter_subset_right).isOpen_inter_preimage
        (hV'o.inter (hDom.2.1 i j).1) hU'o
    have hUcom_c : f1IsConic U_com := fun q hq c hc =>
      ⟨⟨hV'c q hq.1.1 c hc, by
        change d2FlatPhiPhase i j (q.1, c • q.2) ∈ U_src'
        rw [d2_flatPhiPhase_hom hq.2.1 hc]; exact hU'c _ hq.1.2 c hc⟩,
        (hDom.2.1 i j).2.1 q hq.2 c hc⟩
    have hLiftCom : ∀ pt ∈ W_tgt, ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ U_com := fun pt hpt => by
      have hOv := hOv_eq x i j ▸ hPair.2.2.2.2.2.1 hpt
      have hO : ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ d2FlatOOp i j :=
        ⟨hOv.1.2.2, ⟨hOv.1.1, hOv.1.2.1⟩, hOv.2.1, hOv.2.2⟩
      refine ⟨⟨hLiftT pt hpt, ?_⟩, hO⟩
      set cfac : ℂ := (if i.1 = j.1 then 1 else pt.1.1) * (if i.2 = j.2 then 1 else pt.1.2)
      have hcfac : cfac ≠ 0 := mul_ne_zero
        (by split_ifs with h1; · exact one_ne_zero
            · intro h; have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
        (by split_ifs with h2; · exact one_ne_zero
            · intro h; have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
      change d2FlatPhiPhase i j (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) ∈ U_src'
      rw [d2_flatPhiPhase_lift_zero i j pt.1 pt.2]
      exact hLiftS (p1p1Coord i j pt.1, cfac * pt.2) ((hPair.2.1 _ (hPair.2.2.2.2.2.2 pt hpt)).2 cfac hcfac)
    have hStrLocS := hStrSheaf x j U_src U_src' hLsrc.1 hLsrc.2.1 (hLsrc.2.2.1.trans fun _ h => h.1)
      hU'o hU'c hU's hMapsStrS
    have hP_strS : f1ZIsAnalytic m U_src' (flatStraightOp x j P) := (hStrLocS.2.2.2.2.1 m P hP).1
    have hPhiLoc := hPhiSheaf i j U_src U_tgt hLsrc.1 hLsrc.2.1 (hLsrc.2.2.1.trans fun _ h => h.1)
      hLtgt.1 hLtgt.2.1 (hUtgtSub.trans (hDom.2.1 i j).2.2.2) hMapsPhi
    have hP_phi : f1ZIsAnalytic m U_tgt (flatPhiOp i j P) := (hPhiLoc.2.2.2.2.1 m P hP).1
    have hStrLocT := hStrSheaf x i U_tgt U_com hLtgt.1 hLtgt.2.1 (hLtgt.2.2.1.trans fun _ h => h.1)
      hUcom_o hUcom_c (fun _ h => h.2.1) (fun _ h => hMapsStrT h.1.1)
    have hP_lhs_ana : f1ZIsAnalytic m U_com (flatPhiOp i j (flatStraightOp x j P)) :=
      ((hPhiSheaf i j U_src' U_com hU'o hU'c hU's hUcom_o hUcom_c
        (Set.inter_subset_right.trans (hDom.2.1 i j).2.2.2) (fun _ h => h.1.2)).2.2.2.2.1 m _ hP_strS).1
    have hP_rhs_ana : f1ZIsAnalytic m U_com (flatStraightOp x i (flatPhiOp i j P)) :=
      (hStrLocT.2.2.2.2.1 m _ hP_phi).1
    have hComm : f1ZEqOn U_com (flatStraightOp x i (flatPhiOp i j P)) (flatPhiOp i j (flatStraightOp x j P)) :=
      hStrComm x i j U_src U_com m P hLsrc.1 hLsrc.2.1 (hLsrc.2.2.1.trans fun _ h => h.1)
        hUcom_o hUcom_c (Set.inter_subset_right.trans (hDom.2.1 i j).2.2.2)
        (fun q hq => hMapsPhi (hMapsStrT hq.1.1)) hP
    -- Master intertwiner directly on (U_src', U_com, W_src, W_tgt)!
    have hS_loc := (hA.2.2.2.1.1 U_src' U_com W_src W_tgt (d2FlatPhiPhase i j) (flatPhiOp i j)
      (d2FlatRootSec i j) hU'o hU'c hU's hUcom_o hUcom_c hPair.1 hPair.2.1
      hPair.2.2.2.1 hPair.2.2.2.2.1
      ((d2_flatPhiPhase_cont i j).mono Set.inter_subset_right) (fun q hq c hc => d2_flatPhiPhase_hom hq.2.1 hc)
      (fun _ h => h.1.2)
      (fun V1 V2 h1o h1c h1s h2o h2c h2s hM =>
        hPhiSheaf i j V1 V2 h1o h1c (h1s.trans hU's) h2o h2c
          (h2s.trans (Set.inter_subset_right.trans (hDom.2.1 i j).2.2.2)) hM)
      hLiftS hLiftCom
      (fun pt hpt => by
        have hOv := hOv_eq x i j ▸ hPair.2.2.2.2.2.1 hpt
        set cfac : ℂ := (if i.1 = j.1 then 1 else pt.1.1) * (if i.2 = j.2 then 1 else pt.1.2)
        have hcfac : cfac ≠ 0 := mul_ne_zero
          (by split_ifs with h1; · exact one_ne_zero
              · intro h; have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
          (by split_ifs with h2; · exact one_ne_zero
              · intro h; have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
        exact ⟨p1p1Coord i j pt.1, cfac * pt.2, (hPair.2.1 _ (hPair.2.2.2.2.2.2 pt hpt)).2 cfac hcfac,
          d2_flatPhiPhase_lift_zero i j pt.1 pt.2⟩)
      (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 W_tgt (d2FlatRootZero i j) hPair.2.2.2.1 hPair.2.2.2.2.1 fun pt hpt => by
        have hOv := hOv_eq x i j ▸ hPair.2.2.2.2.2.1 hpt
        have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ => if i.1 = j.1 then (1 : ℂ) else
            (d2FlatPhase1 i.1 / d2FlatPhase1 j.1) * (q.1)⁻¹) pt.1 := by
          by_cases h1 : i.1 = j.1; · simp only [h1, ↓reduceIte]; exact analyticAt_const
          · simp only [h1, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_fst.inv fun h => by
              have := hOv.2.1 h1; rw [h, norm_zero] at this; linarith)
        have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ => if i.2 = j.2 then (1 : ℂ) else
            (d2FlatPhase2 i.2 / d2FlatPhase2 j.2) * (q.2)⁻¹) pt.1 := by
          by_cases h2 : i.2 = j.2; · simp only [h2, ↓reduceIte]; exact analyticAt_const
          · simp only [h2, ↓reduceIte]; exact analyticAt_const.mul (analyticAt_snd.inv fun h => by
              have := hOv.2.2 h2; rw [h, norm_zero] at this; linarith)
        exact h1.mul h2)
      (fun d' pt hpt => (d2_flatRootSec_annihilated hA hPhiGen i j).2.1 d' pt (hOv_eq x i j ▸ hPair.2.2.2.2.2.1 hpt))
      (fun a d' pt hpt => (d2_flatRootSec_annihilated hA hPhiGen i j).2.2 a d' pt (hOv_eq x i j ▸ hPair.2.2.2.2.2.1 hpt))).1
    have hStd := hA.2.2.1 U_com W_tgt hUcom_o hUcom_c hPair.2.2.2.1 hPair.2.2.2.2.1 hLiftCom
    have h1 := hS_loc.2.2.2.2 m d (flatStraightOp x j P) v hP_strS hv
    have h2 := hStd.1 m d _ _ _ _ hP_lhs_ana hP_rhs_ana (hS_loc.2.2.2.1 d v hv) (hS_loc.2.2.2.1 d v hv)
      (fun d' q hq => (hComm d' q hq).symm) (fun _ _ _ => rfl)
    intro k pt hpt
    exact (h1 k pt hpt).trans (h2 k pt hpt)
  · -- (4d) tauMod diagonal = id
    intro i W d v hPair hv
    refine hA.2.2.2.1.2 W (O.tauMod 0 i i) hPair.1 hPair.2.1 (fun V rZ rTh hVo hrZ hrTh hW0sub => ?_)
      (fun pt hpt => ?_) d v hv
    · set W0 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
      have hW0o : IsOpen W0 := (hVo.preimage (continuous_pi fun k => by
        fin_cases k; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst)).inter
        (isOpen_ne.preimage continuous_snd)
      have hW0c : ∀ pt ∈ W0, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W0 :=
        fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
      have hT_oc := d2_h3Tube_open_conic (rZ := rZ) (rTh := rTh) hVo
      have hT_o : IsOpen (h3Tube V rZ rTh) := hT_oc.1
      have hT_c : f1IsConic (h3Tube V rZ rTh) := hT_oc.2
      have hLiftW0 : ∀ z ∈ W0, ((![0, z.1.1, z.1.2], ![z.2, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh :=
        fun z hz => ⟨hz.2, hz.1, by simp [hrZ], by simp [hrTh], by simp [hrTh]⟩
      have hS := (hA.2.2.2.1.1 (h3Tube V rZ rTh) (h3Tube V rZ rTh) W0 W0 id id (d2FlatRootSec i i)
        hT_o hT_c (fun _ h => h.1) hT_o hT_c hW0o hW0c hW0o hW0c continuousOn_id (fun _ _ _ _ => rfl)
        (fun _ h => h)
        (fun V1 V2 h1o h1c h1s h2o h2c h2s hM => by
          have h := hPhiSheaf i i V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c
            (h2s.trans fun q hq => ⟨hq.1, Or.inl rfl, Or.inl rfl⟩)
            (fun q hq => by
              have heq : d2FlatPhiPhase i i q = q := by
                ext idx <;> fin_cases idx <;> simp [d2FlatPhiPhase, f1ContactSymplect, f1ContactToPhase,
                  f1PhaseToContact, d2FlatPhiY, d2FlatCY, mul_div_cancel₀ _ (h2s hq).1]
              rw [heq]; exact hM hq)
          rw [hPhiDiag i] at h
          refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun m' P hP => ⟨(h.2.2.2.2.1 m' P hP).1,
            fun q hq => by
              have heq : d2FlatPhiPhase i i q = q := by
                ext idx <;> fin_cases idx <;> simp [d2FlatPhiPhase, f1ContactSymplect, f1ContactToPhase,
                  f1PhaseToContact, d2FlatPhiY, d2FlatCY, mul_div_cancel₀ _ (h2s hq).1]
              have h2 := (h.2.2.2.2.1 m' P hP).2 q hq
              change f1Principal m' P q = f1Principal m' P (d2FlatPhiPhase i i q) at h2
              rwa [heq] at h2⟩, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
        hLiftW0 hLiftW0 (fun z hz => ⟨z.1, z.2, hz, rfl⟩)
        (by
          have hreq : d2FlatRootSec i i = opModGen0 := by funext d' q t; simp [d2FlatRootSec, d2FlatRootZero, opModGen0]
          rw [hreq]; exact hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 W0 hW0o hW0c)
        (fun d' z hz => by
          have h := (d2_flatRootSec_annihilated hA hPhiGen i i).2.1 d' z (hOv_eq x i i ▸ hPair.2.2.1 (hW0sub hz))
          simpa [hPhiDiag i] using h)
        (fun a d' z hz => by
          have h := (d2_flatRootSec_annihilated hA hPhiGen i i).2.2 a d' z (hOv_eq x i i ▸ hPair.2.2.1 (hW0sub hz))
          simpa [hPhiDiag i] using h)).1
      simpa [O, d2BuildFlatObj, hPhiDiag i] using hS
    · have h := (hTauSemi i i).2 0 pt (hOv_eq x i i ▸ hPair.2.2.1 hpt)
      simpa [opModPrincipal, d2FlatRootSec, d2FlatRootZero] using h
  · exact hTriple
  · -- (4f) tauMod principal symbol on opModGen0
    intro i j q t hqt
    have h := (hTauSemi i j).2 0 (q, t) (hOv_eq x i j ▸ hqt)
    simpa [opModPrincipal, d2FlatRootSec, O, d2BuildFlatObj, p1p1Coord, p1FactorCoord] using h
  · -- (5a) skyFrame analytic and nonzero
    intro i pt _
    refine ⟨analyticAt_const, mul_ne_zero ?_ ?_⟩
    · cases i.1 <;> simp [d2FlatPhase1, Complex.I_ne_zero]
    · cases i.2 <;> simp [d2FlatPhase2]
  · -- (5b) skyFrame overlap equation
    intro i j pt hpt
    have hOv := hOv_eq x i j ▸ hpt
    have hin : AtlasInChart d2FlatOY (d2FlatQ x i.1 i.2 pt.1) i := by
      rw [hQIn]; simp [hOv.1.1, hOv.1.2.1]
    have hcoord : atlasCoord d2FlatPhiY (d2FlatQ x i.1 i.2 pt.1) i = d2FlatSkyPt x i pt.1 := by
      rw [hQCoord x i.1 i.2 pt.1 i hin]; simp [p1p1Coord, p1FactorCoord]
    have hp1 : ∀ b, d2FlatPhase1 b ≠ 0 := fun b => by cases b <;> simp [d2FlatPhase1, Complex.I_ne_zero]
    have hp2 : ∀ b, d2FlatPhase2 b ≠ 0 := fun b => by cases b <;> simp [d2FlatPhase2, Complex.I_ne_zero]
    dsimp only [O, d2BuildFlatObj, id_eq]
    rw [hcoord]
    simp only [d2FlatCY, d2FlatSkyPt, d2FlatRootZero, p1p1Coord, p1FactorCoord, Matrix.cons_val]
    by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
      simp [h1, h2] <;> field_simp [hp1 i.1, hp1 j.1, hp2 i.2, hp2 j.2]

/-- Proof of Appendix H.4 Block B2d2 (`T_h_4b2d2_flat_op_obj_v1`). -/
theorem S_h_4b2d2_flat_op_obj_v1_v1
    (hD1 : T_h_4b2d1_flat_cal_aff_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC : T_h_4b2c_flat_ops_and_flattener_v1) :
    T_h_4b2d2_flat_op_obj_v1 := by
  rcases hC with ⟨flatPhiOp, flatStraightOp, hProps⟩
  have hModAt : ∀ x : MPt,
      OpIsLocallyStandardModuleAtV2 (d2BuildFlatObj flatPhiOp flatStraightOp) x ∧
      h4HasOrder0SymbolLawAt (d2BuildFlatObj flatPhiOp flatStraightOp) x :=
    fun x => d2_flatModAt hD1 hA flatPhiOp flatStraightOp hProps x
  rcases hProps with ⟨hPhiSheaf, hPhiDiag, hPhiCoc, hPhiSwap, hPhiConj,
    _, hStrSheaf, hStrZero, hStrGroup, hStrComm⟩
  set O := d2BuildFlatObj flatPhiOp flatStraightOp
  have hDom := d2_flatDomains_open_conic hD1
  have hU1 := d2_flatU1Torsor_spec hD1 hPhiSheaf
  -- Now finish `S_h_4b2d2_flat_op_obj_v1_v1`!
  refine ⟨flatPhiOp, flatStraightOp, O, rfl, hPhiSheaf, hPhiDiag, hPhiCoc, hPhiSwap, hPhiConj,
    hStrSheaf, hStrZero, hStrGroup, hStrComm, ?_, ?_, hD1.2.1, fun x => (hModAt x).1, fun x => (hModAt x).2⟩
  · -- `IsIndependentOperatorObjectV2 0 O`
    refine ⟨?_, ?_, ?_, hD1.2.1, ?_, ?_, ?_, ?_, ?_, hU1.1, hU1.2.1, hU1.2.2, hD1.1, ?_, ?_⟩
    · -- f1IsStructuredQuantization
      refine ⟨hDom.1, fun i j => ⟨(hDom.2.1 i j).1, (hDom.2.1 i j).2.1, (hDom.2.1 i j).2.2.1⟩,
        hDom.2.2.1, hDom.2.2.2,
        fun i j => hPhiSheaf i j (O.UOp j) (O.OOp i j) (hDom.1 j).1 (hDom.1 j).2 (fun _ h => h.1)
          (hDom.2.1 i j).1 (hDom.2.1 i j).2.1 (hDom.2.1 i j).2.2.2
          (fun q hq => ⟨d2_flatPhiPhase_mem_conic hq, by
            change f1PhaseToContact (d2FlatPhiPhase i j q) ∈ d2FlatUY j
            rw [d2_f1PhaseToContact_flatPhiPhase hq]; exact (hD1.2.2.1 i j hq.2).1⟩),
        fun i j k => hPhiSheaf i j (O.OOp j k) (O.O3Op i j k) (hDom.2.1 j k).1 (hDom.2.1 j k).2.1
          (fun _ h => h.1) (hDom.2.2.1 i j k).1 (hDom.2.2.1 i j k).2.1
          ((hDom.2.2.1 i j k).2.2.1.trans (hDom.2.1 i j).2.2.2)
          (fun q hq => ⟨d2_flatPhiPhase_mem_conic ⟨hq.1, hq.2.1⟩, by
            change f1PhaseToContact (d2FlatPhiPhase i j q) ∈ d2FlatOY j k
            rw [d2_f1PhaseToContact_flatPhiPhase ⟨hq.1, hq.2.1⟩]; exact hq.2.2.1⟩),
        fun i j k l => hPhiSheaf i j (O.O3Op j k l) (O.O4Op i j k l) (hDom.2.2.1 j k l).1 (hDom.2.2.1 j k l).2.1
          (fun _ h => h.1) (hDom.2.2.2 i j k l).1 (hDom.2.2.2 i j k l).2.1
          ((hDom.2.2.2 i j k l).2.2.1.trans ((hDom.2.2.1 i j k).2.2.1.trans (hDom.2.1 i j).2.2.2))
          (fun _ h => h.2.2.2),
        fun i j k =>
          have h1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O.O3Op i j k) (hDom.2.2.1 i j k).1 (hDom.2.2.1 i j k).2.1).1
          ⟨h1, ⟨h1.1, fun _ _ => by dsimp only [O, d2BuildFlatObj]; simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
           by dsimp only [O, d2BuildFlatObj]; rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ 0 f1ZOne h1.1).1,
           by dsimp only [O, d2BuildFlatObj]; rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ 0 f1ZOne h1.1).1⟩,
        fun i j k m P hP => by
          have hCoc := hPhiCoc i j k (O.UOp k) (O.O3Op i j k) m P (hDom.1 k).1 (hDom.1 k).2 (fun _ h => h.1)
            (hDom.2.2.1 i j k).1 (hDom.2.2.1 i j k).2.1
            (fun q hq => ⟨(hDom.2.1 i j).2.2.2 ((hDom.2.2.1 i j k).2.2.1 hq),
              (hDom.2.1 i k).2.2.2 ((hDom.2.2.1 i j k).2.2.2 hq)⟩)
            (fun q hq => (hDom.2.1 j k).2.2.2 ⟨d2_flatPhiPhase_mem_conic ⟨hq.1, hq.2.1⟩, by
              change f1PhaseToContact (d2FlatPhiPhase i j q) ∈ d2FlatOY j k
              rw [d2_f1PhaseToContact_flatPhiPhase ⟨hq.1, hq.2.1⟩]; exact hq.2.2.1⟩)
            (fun q hq => ⟨d2_flatPhiPhase_mem_conic ⟨hq.1, hq.2.2.2⟩, by
              change f1PhaseToContact (d2FlatPhiPhase i k q) ∈ d2FlatUY k
              rw [d2_f1PhaseToContact_flatPhiPhase ⟨hq.1, hq.2.2.2⟩]; exact (hD1.2.2.1 i k hq.2.2.2).1⟩) hP
          have hPik := ((hPhiSheaf i k (O.UOp k) (O.O3Op i j k) (hDom.1 k).1 (hDom.1 k).2 (fun _ h => h.1)
            (hDom.2.2.1 i j k).1 (hDom.2.2.1 i j k).2.1 ((hDom.2.2.1 i j k).2.2.2.trans (hDom.2.1 i k).2.2.2)
            (fun q hq => ⟨d2_flatPhiPhase_mem_conic ⟨hq.1, hq.2.2.2⟩, by
              change f1PhaseToContact (d2FlatPhiPhase i k q) ∈ d2FlatUY k
              rw [d2_f1PhaseToContact_flatPhiPhase ⟨hq.1, hq.2.2.2⟩]; exact (hD1.2.2.1 i k hq.2.2.2).1⟩)).2.2.2.2.1 m P hP).1
          have h1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O.O3Op i j k) (hDom.2.2.1 i j k).1 (hDom.2.2.1 i j k).2.1).1
          have hL := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O.O3Op i j k) m _ hPik.1).1
          have hProd1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m (O.O3Op i j k) f1ZOne (flatPhiOp i k P) h1 hPik
          have hR := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O.O3Op i j k) m _ (by simpa using hProd1.1)).2
          intro deg q hq
          dsimp only [O, d2BuildFlatObj]
          rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact (hCoc deg q hq).trans ((hL deg q hq).symm.trans (hR deg q hq).symm),
        fun i j k l => by
          have h1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O.O4Op i j k l) (hDom.2.2.2 i j k l).1 (hDom.2.2.2 i j k l).2.1).1
          have hLoc := hPhiSheaf i j (O.O3Op j k l) (O.O4Op i j k l) (hDom.2.2.1 j k l).1 (hDom.2.2.1 j k l).2.1
            (fun _ h => h.1) (hDom.2.2.2 i j k l).1 (hDom.2.2.2 i j k l).2.1
            ((hDom.2.2.2 i j k l).2.2.1.trans ((hDom.2.2.1 i j k).2.2.1.trans (hDom.2.1 i j).2.2.2))
            (fun _ h => h.2.2.2)
          have hC := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (O.O4Op i j k l) 0 0 (flatPhiOp i j f1ZOne) f1ZOne f1ZOne f1ZOne
            (hDom.2.2.2 i j k l).1 hLoc.2.1 (fun _ _ _ => rfl)
          intro deg q hq; exact (hC deg q hq).symm⟩
    · -- Sheaf-local phiOp on (UOp j, OOp i j)
      intro i j V1 V2 h1o h1c h1s h2o h2c h2s hM
      exact hPhiSheaf i j V1 V2 h1o h1c (h1s.trans fun _ h => h.1) h2o h2c (h2s.trans (hDom.2.1 i j).2.2.2) hM
    · -- Sheaf-local triple associator
      intro i j k V_k V_i hVko hVkc hVks hVio hVic hVis hMaps m P hP
      have hCoc := hPhiCoc i j k V_k V_i m P hVko hVkc (hVks.trans fun _ h => h.1)
        hVio hVic (fun q hq => ⟨(hDom.2.1 i j).2.2.2 ((hDom.2.2.1 i j k).2.2.1 (hVis hq)),
          (hDom.2.1 i k).2.2.2 ((hDom.2.2.1 i j k).2.2.2 (hVis hq))⟩)
        (fun q hq => (hDom.2.1 j k).2.2.2 ⟨d2_flatPhiPhase_mem_conic ⟨(hVis hq).1, (hVis hq).2.1⟩, by
          change f1PhaseToContact (d2FlatPhiPhase i j q) ∈ d2FlatOY j k
          rw [d2_f1PhaseToContact_flatPhiPhase ⟨(hVis hq).1, (hVis hq).2.1⟩]; exact (hVis hq).2.2.1⟩)
        hMaps hP
      have hPik := ((hPhiSheaf i k V_k V_i hVko hVkc (hVks.trans fun _ h => h.1)
        hVio hVic (hVis.trans ((hDom.2.2.1 i j k).2.2.2.trans (hDom.2.1 i k).2.2.2)) hMaps).2.2.2.2.1 m P hP).1
      have h1 := (hA.2.2.2.2.2.2.2.2.2.2.2.2.1 V_i hVio hVic).1
      have hL := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V_i m _ hPik.1).1
      have hProd1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 m V_i f1ZOne (flatPhiOp i k P) h1 hPik
      have hR := (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V_i m _ (by simpa using hProd1.1)).2
      intro deg q hq
      dsimp only [O, d2BuildFlatObj]
      rw [hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact (hCoc deg q hq).trans ((hL deg q hq).symm.trans (hR deg q hq).symm)
    · -- UOp ⊆ f1ConicSector and MapsTo f1PhaseToContact
      intro i; exact ⟨fun _ h => h.1, fun _ h => h.2⟩
    · -- OOp compatibility
      intro i j; exact ⟨fun _ h => h.2, fun q hq => ⟨d2_flatPhiPhase_mem_conic hq, by
        change f1PhaseToContact (d2FlatPhiPhase i j q) ∈ d2FlatOY j i
        rw [d2_f1PhaseToContact_flatPhiPhase hq]; exact hD1.2.2.1 i j hq.2⟩⟩
    · -- O3Op compatibility
      intro i j k q hq; exact ⟨d2_flatPhiPhase_mem_conic ⟨hq.1, hq.2.1⟩, by
        change f1PhaseToContact (d2FlatPhiPhase i j q) ∈ d2FlatOY j k
        rw [d2_f1PhaseToContact_flatPhiPhase ⟨hq.1, hq.2.1⟩]; exact hq.2.2.1⟩
    · -- O4Op compatibility
      intro i j k l _ hq; exact hq.2.2.2
    · -- Phase-space sky coverage near 0 (globally on Set.univ!)
      refine ⟨Set.univ, Filter.univ_mem, isOpen_univ, fun x _ a b z t ht => ?_⟩
      have hcov : ∀ i j, AtlasInChart d2FlatOY (d2FlatQ x a b z) i → AtlasInChart d2FlatOY (d2FlatQ x a b z) j →
          atlasCoord d2FlatPhiY (d2FlatQ x a b z) i ∈ d2FlatOY i j ∧
          d2FlatPhiY i j (atlasCoord d2FlatPhiY (d2FlatQ x a b z) i) = atlasCoord d2FlatPhiY (d2FlatQ x a b z) j := by
        intro i j hi hj
        have h1 : d2FlatPhiY (d2FlatQ x a b z).1 i (d2FlatQ x a b z).2 ∈ d2FlatOY i (d2FlatQ x a b z).1 :=
          hD1.2.2.1 (d2FlatQ x a b z).1 i hi
        have h2 : d2FlatPhiY i (d2FlatQ x a b z).1 (d2FlatPhiY (d2FlatQ x a b z).1 i (d2FlatQ x a b z).2) =
            (d2FlatQ x a b z).2 :=
          hD1.2.2.2.1 (d2FlatQ x a b z).1 i _ hi
        have hhj : d2FlatPhiY i (d2FlatQ x a b z).1 (d2FlatPhiY (d2FlatQ x a b z).1 i (d2FlatQ x a b z).2) ∈
            d2FlatOY (d2FlatQ x a b z).1 j := by rw [h2]; exact hj
        have hcoc : d2FlatPhiY (d2FlatQ x a b z).1 i (d2FlatQ x a b z).2 ∈ d2FlatOY i j ∧
            d2FlatPhiY (d2FlatQ x a b z).1 j (d2FlatPhiY i (d2FlatQ x a b z).1 (d2FlatPhiY (d2FlatQ x a b z).1 i (d2FlatQ x a b z).2)) =
              d2FlatPhiY i j (d2FlatPhiY (d2FlatQ x a b z).1 i (d2FlatQ x a b z).2) :=
          hD1.2.2.2.2.1 i (d2FlatQ x a b z).1 j _ h1 hhj
        exact ⟨hcoc.1, by dsimp only [atlasCoord]; rw [← hcoc.2, h2]⟩
      dsimp only [O, d2BuildFlatObj]
      refine ⟨fun i hi => ⟨ht, by
          rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hD1.2.2.1 _ i hi).1⟩,
        fun i j hi hj => ⟨ht, by rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hcov i j hi hj).1⟩,
        fun i j k hi hj hk => ⟨ht, by rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hcov i j hi hj).1,
          by rw [d2_f1PhaseToContact_contactToPhase _ ht, (hcov i j hi hj).2]; exact (hcov j k hj hk).1,
          by rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hcov i k hi hk).1⟩,
        fun i j k l hi hj hk hl => ⟨⟨ht, by rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hcov i j hi hj).1,
            by rw [d2_f1PhaseToContact_contactToPhase _ ht, (hcov i j hi hj).2]; exact (hcov j k hj hk).1,
            by rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hcov i k hi hk).1⟩,
          ⟨ht, by rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hcov i k hi hk).1,
            by rw [d2_f1PhaseToContact_contactToPhase _ ht, (hcov i k hi hk).2]; exact (hcov k l hk hl).1,
            by rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hcov i l hi hl).1⟩,
          ⟨ht, by rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hcov i j hi hj).1,
            by rw [d2_f1PhaseToContact_contactToPhase _ ht, (hcov i j hi hj).2]; exact (hcov j l hj hl).1,
            by rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hcov i l hi hl).1⟩,
          by
            have hO : f1ContactToPhase (atlasCoord d2FlatPhiY (d2FlatQ x a b z) i) t ∈ d2FlatOOp i j :=
              ⟨ht, by rw [d2_f1PhaseToContact_contactToPhase _ ht]; exact (hcov i j hi hj).1⟩
            refine ⟨d2_flatPhiPhase_mem_conic hO, ?_, ?_, ?_⟩
            · change f1PhaseToContact (d2FlatPhiPhase i j _) ∈ d2FlatOY j k
              rw [d2_f1PhaseToContact_flatPhiPhase hO, d2_f1PhaseToContact_contactToPhase _ ht, (hcov i j hi hj).2]
              exact (hcov j k hj hk).1
            · change d2FlatPhiY j k (f1PhaseToContact (d2FlatPhiPhase i j _)) ∈ d2FlatOY k l
              rw [d2_f1PhaseToContact_flatPhiPhase hO, d2_f1PhaseToContact_contactToPhase _ ht, (hcov i j hi hj).2,
                (hcov j k hj hk).2]
              exact (hcov k l hk hl).1
            · change f1PhaseToContact (d2FlatPhiPhase i j _) ∈ d2FlatOY j l
              rw [d2_f1PhaseToContact_flatPhiPhase hO, d2_f1PhaseToContact_contactToPhase _ ht, (hcov i j hi hj).2]
              exact (hcov j l hj hl).1⟩⟩
    · -- `OpIsLocallyStandardModuleV2 O`
      refine ⟨Set.univ, Filter.univ_mem, isOpen_univ, fun x _ => (hModAt x).1,
        fun _ _ _ _ _ => analyticAt_const, ?_, ?_, ?_, ?_,
        fun _ _ => ⟨analyticOnNhd_const, fun _ _ => one_ne_zero⟩,
        fun _ _ _ => rfl, fun _ _ _ _ _ => one_mul 1,
        fun _ _ => ⟨fun _ _ _ _ => ⟨1, zero_lt_one, fun _ _ _ => rfl⟩, fun _ _ _ _ => one_ne_zero,
          fun _ _ _ => rfl, fun _ _ _ _ _ => one_mul 1⟩,
        fun _ _ _ _ => analyticOnNhd_const, analyticOnNhd_const, fun _ _ => one_ne_zero,
        ⟨fun _ _ _ => 1, fun _ _ => ⟨fun _ _ _ => ⟨1, zero_lt_one, fun _ _ _ => rfl⟩,
          fun _ _ _ => one_ne_zero, fun _ _ _ _ => by simp [O, d2BuildFlatObj, f1TrivialConeLocalSystem]⟩,
          fun _ _ _ => analyticOnNhd_const, fun _ _ => rfl⟩⟩
      · intro i j a b x _ p hi hj
        have hIn1 := (hD1.2.2.2.2.2.1 x a b p i).mp hi
        have hIn2 := (hD1.2.2.2.2.2.1 x a b p j).mp hj
        have hne1 : i.1 ≠ j.1 → p1FactorCoord a i.1 p.1 ≠ 0 := fun h h0 => by
          by_cases ha : a = i.1
          · subst ha; simp [p1FactorCoord] at h0; have := hIn2.1 h; rw [h0, norm_zero] at this; linarith
          · simp only [p1FactorCoord, ha, ↓reduceIte, inv_eq_zero] at h0
            have := hIn1.1 ha; rw [h0, norm_zero] at this; linarith
        have hne2 : i.2 ≠ j.2 → p1FactorCoord b i.2 p.2 ≠ 0 := fun h h0 => by
          by_cases hb : b = i.2
          · subst hb; simp [p1FactorCoord] at h0; have := hIn2.2.2.1 h; rw [h0, norm_zero] at this; linarith
          · simp only [p1FactorCoord, hb, ↓reduceIte, inv_eq_zero] at h0
            have := hIn1.2.2.1 hb; rw [h0, norm_zero] at this; linarith
        have hp1 : ∀ c, d2FlatPhase1 c ≠ 0 := fun c => by cases c <;> simp [d2FlatPhase1, Complex.I_ne_zero]
        have hp2 : ∀ c, d2FlatPhase2 c ≠ 0 := fun c => by cases c <;> simp [d2FlatPhase2, Complex.I_ne_zero]
        have hana1 : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) =>
            if i.1 = j.1 then (1 : ℂ) else (d2FlatPhase1 i.1 / d2FlatPhase1 j.1) * (p1FactorCoord a i.1 xp.2.1)⁻¹) (x, p) := by
          by_cases h1 : i.1 = j.1; · simp only [h1, ↓reduceIte]; exact analyticAt_const
          · simp only [h1, ↓reduceIte]
            by_cases ha : a = i.1
            · simp only [p1FactorCoord, ha, ↓reduceIte]
              have hpne : p.1 ≠ 0 := by simpa [p1FactorCoord, ha] using hne1 h1
              exact analyticAt_const.mul ((analyticAt_fst.comp analyticAt_snd).inv hpne)
            · simp only [p1FactorCoord, ha, ↓reduceIte, inv_inv]
              exact analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)
        have hana2 : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) =>
            if i.2 = j.2 then (1 : ℂ) else (d2FlatPhase2 i.2 / d2FlatPhase2 j.2) * (p1FactorCoord b i.2 xp.2.2)⁻¹) (x, p) := by
          by_cases h2 : i.2 = j.2; · simp only [h2, ↓reduceIte]; exact analyticAt_const
          · simp only [h2, ↓reduceIte]
            by_cases hb : b = i.2
            · simp only [p1FactorCoord, hb, ↓reduceIte]
              have hpne : p.2 ≠ 0 := by simpa [p1FactorCoord, hb] using hne2 h2
              exact analyticAt_const.mul ((analyticAt_snd.comp analyticAt_snd).inv hpne)
            · simp only [p1FactorCoord, hb, ↓reduceIte, inv_inv]
              exact analyticAt_const.mul (analyticAt_snd.comp analyticAt_snd)
        refine ⟨hana1.mul hana2, mul_ne_zero ?_ ?_, rfl, by simp [O, d2BuildFlatObj]⟩
        · by_cases h1 : i.1 = j.1; · simp [h1]
          · simp only [h1, ↓reduceIte]; exact mul_ne_zero (div_ne_zero (hp1 i.1) (hp1 j.1)) (inv_ne_zero (hne1 h1))
        · by_cases h2 : i.2 = j.2; · simp [h2]
          · simp only [h2, ↓reduceIte]; exact mul_ne_zero (div_ne_zero (hp2 i.2) (hp2 j.2)) (inv_ne_zero (hne2 h2))
      · intro i _ _ _ _ _ _; simp [O, d2BuildFlatObj, d2FlatRootZero]
      · intro i j k a b x _ p hi hj _
        have hIn1 := (hD1.2.2.2.2.2.1 x a b p i).mp hi
        have hIn2 := (hD1.2.2.2.2.2.1 x a b p j).mp hj
        have hne1 : i.1 ≠ j.1 → p1FactorCoord a i.1 p.1 ≠ 0 := fun h h0 => by
          by_cases ha : a = i.1
          · subst ha; simp [p1FactorCoord] at h0; have := hIn2.1 h; rw [h0, norm_zero] at this; linarith
          · simp only [p1FactorCoord, ha, ↓reduceIte, inv_eq_zero] at h0
            have := hIn1.1 ha; rw [h0, norm_zero] at this; linarith
        have hne2 : i.2 ≠ j.2 → p1FactorCoord b i.2 p.2 ≠ 0 := fun h h0 => by
          by_cases hb : b = i.2
          · subst hb; simp [p1FactorCoord] at h0; have := hIn2.2.2.1 h; rw [h0, norm_zero] at this; linarith
          · simp only [p1FactorCoord, hb, ↓reduceIte, inv_eq_zero] at h0
            have := hIn1.2.2.1 hb; rw [h0, norm_zero] at this; linarith
        have hcoc := d2_flatRootZero_cocycle i j k (q := p1p1Coord (a, b) i p) hne1 hne2
        rw [d2_p1p1Coord_comp] at hcoc
        exact ⟨hcoc, by dsimp only [O, d2BuildFlatObj]; rw [← mul_pow, hcoc]⟩
      · intro i j _ σ τ p _ _ _ _ _
        simp [O, d2BuildFlatObj, d2_p1p1Coord_comp]
    · -- `OpHasSymbolAndRootMargins O`
      refine ⟨fun i j K hK hKs => ?_, Set.univ, Filter.univ_mem, 1 / 4, 4, 1, 1,
        by norm_num, by norm_num, by norm_num, le_rfl, fun _ _ => by simp [O, d2BuildFlatObj], ?_⟩
      · have hLoc := hPhiSheaf i j (O.UOp j) (O.OOp i j) (hDom.1 j).1 (hDom.1 j).2 (fun _ h => h.1)
          (hDom.2.1 i j).1 (hDom.2.1 i j).2.1 (hDom.2.1 i j).2.2.2
          (fun q hq => ⟨d2_flatPhiPhase_mem_conic hq, by
            change f1PhaseToContact (d2FlatPhiPhase i j q) ∈ d2FlatUY j
            rw [d2_f1PhaseToContact_flatPhiPhase hq]; exact (hD1.2.2.1 i j hq.2).1⟩)
        have hY : ∀ a : Fin 3, ∃ M A : ℝ, f1DropHasGevrey K (f1ToDrop 0 (flatPhiOp i j (f1ZCoordY a))) M A :=
          fun a => (hLoc.2.2.2.2.1 0 _ ((hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O.UOp j) (hDom.1 j).1 (hDom.1 j).2).2.1 a)).1.2.2.2.2 K hK hKs
        have hP : ∀ a : Fin 3, ∃ M A : ℝ, f1DropHasGevrey K (f1ToDrop 1 (flatPhiOp i j (f1ZCoordP a))) M A :=
          fun a => (hLoc.2.2.2.2.1 1 _ ((hA.2.2.2.2.2.2.2.2.2.2.2.2.1 (O.UOp j) (hDom.1 j).1 (hDom.1 j).2).2.2 a)).1.2.2.2.2 K hK hKs
        choose MY AY hGY using hY
        choose MP AP hGP using hP
        set M : ℝ := max (max (MY 0) (max (MY 1) (MY 2))) (max (MP 0) (max (MP 1) (MP 2)))
        set A : ℝ := max (max (AY 0) (max (AY 1) (AY 2))) (max (AP 0) (max (AP 1) (AP 2)))
        have hM_Y : ∀ a : Fin 3, MY a ≤ M := fun a => by fin_cases a <;> simp [M]
        have hM_P : ∀ a : Fin 3, MP a ≤ M := fun a => by fin_cases a <;> simp [M]
        have hA_Y : ∀ a : Fin 3, AY a ≤ A := fun a => by fin_cases a <;> simp [A]
        have hA_P : ∀ a : Fin 3, AP a ≤ A := fun a => by fin_cases a <;> simp [A]
        have hM0 : 0 ≤ M := (hGY 0).1.trans (hM_Y 0)
        have hA0 : 0 < A := lt_of_lt_of_le (hGY 0).2.1 (hA_Y 0)
        refine ⟨M, A, fun a => ⟨hM0, hA0, fun r q hq => ?_⟩, fun a => ⟨hM0, hA0, fun r q hq => ?_⟩⟩
        · have h1 := (hGY a).2.2 r q hq
          have h2 : (AY a) ^ r ≤ A ^ r := pow_le_pow_left₀ (le_of_lt (hGY a).2.1) (hA_Y a) r
          have h3 : MY a * (AY a) ^ r ≤ M * A ^ r :=
            mul_le_mul (hM_Y a) h2 (pow_nonneg (le_of_lt (hGY a).2.1) r) hM0
          exact h1.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
        · have h1 := (hGP a).2.2 r q hq
          have h2 : (AP a) ^ r ≤ A ^ r := pow_le_pow_left₀ (le_of_lt (hGP a).2.1) (hA_P a) r
          have h3 : MP a * (AP a) ^ r ≤ M * A ^ r :=
            mul_le_mul (hM_P a) h2 (pow_nonneg (le_of_lt (hGP a).2.1) r) hM0
          exact h1.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
      · intro i j a b x _ p hp1 hp2 hi hj
        have hIn1 := (hD1.2.2.2.2.2.1 x a b p i).mp hi
        have hIn2 := (hD1.2.2.2.2.2.1 x a b p j).mp hj
        have hfac_bd : ∀ (ph : Bool → ℂ), (∀ c, ‖ph c‖ = 1) →
            ∀ (s t u : Bool) (z : ℂ), ‖z‖ ≤ 1 →
            (s ≠ t → (1 / 2 : ℝ) < ‖z‖) → (s = t → ‖z‖ < 2) →
            (s ≠ u → (1 / 2 : ℝ) < ‖z‖) → (s = u → ‖z‖ < 2) →
            (1 / 2 : ℝ) ≤ ‖if t = u then (1 : ℂ) else (ph t / ph u) * (p1FactorCoord s t z)⁻¹‖ ∧
            ‖if t = u then (1 : ℂ) else (ph t / ph u) * (p1FactorCoord s t z)⁻¹‖ ≤ 2 := by
          intro ph hph s t u z hz hst1 _ hsu1 _
          by_cases htu : t = u
          · simp [htu]; norm_num
          · simp only [htu, ↓reduceIte, norm_mul, norm_div, hph, div_one, one_mul, norm_inv]
            by_cases hst : s = t
            · subst hst; simp only [p1FactorCoord, ↓reduceIte]
              have hlo : (1 / 2 : ℝ) < ‖z‖ := hsu1 htu
              constructor
              · rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by linarith) (by linarith)
              · rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) (le_of_lt hlo)
            · simp only [p1FactorCoord, hst, ↓reduceIte, norm_inv, inv_inv]
              exact ⟨le_of_lt (hst1 hst), by linarith⟩
        have hph1 : ∀ c, ‖d2FlatPhase1 c‖ = 1 := fun c => by cases c <;> simp [d2FlatPhase1]
        have hph2 : ∀ c, ‖d2FlatPhase2 c‖ = 1 := fun c => by cases c <;> simp [d2FlatPhase2]
        have hb1 := hfac_bd d2FlatPhase1 hph1 a i.1 j.1 p.1 hp1 hIn1.1 hIn1.2.1 hIn2.1 hIn2.2.1
        have hb2 := hfac_bd d2FlatPhase2 hph2 b i.2 j.2 p.2 hp2 hIn1.2.2.1 hIn1.2.2.2 hIn2.2.2.1 hIn2.2.2.2
        dsimp only [O, d2BuildFlatObj, d2FlatRootZero, p1p1Coord]
        rw [norm_mul]
        constructor <;> nlinarith [hb1.1, hb1.2, hb2.1, hb2.2]
  · -- `h4HasOrder0SymbolLaw O`
    exact Filter.Eventually.of_forall fun x => (hModAt x).2

end ProjectiveTwistorEinsteinGerms.Cards

end
