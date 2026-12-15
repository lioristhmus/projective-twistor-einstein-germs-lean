module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B2d2: Flat `Λ = 0` Independent Operator Object `O_flat`
(`T_h_4b2d2_flat_op_obj_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring the
construction and verification of the flat `Λ = 0` independent operator object `O_flat` (`T_h_4b2`
Clause (3a)) together with its exact definitional presentation in terms of `(flatPhiOp, flatStraightOp)`
and the full `T_h_4b2c` operator/flattener laws needed by the anti-vacuity witnesses (3b)–(3e).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2d2: concrete flat `Λ = 0` independent operator object `O_flat` satisfying
`IsIndependentOperatorObjectV2 0 O_flat`, `h4HasOrder0SymbolLaw O_flat`, `h4IsDarbouxCalibratedAffine`,
global `OpIsLocallyStandardModuleAtV2 O_flat x` and `h4HasOrder0SymbolLawAt O_flat x` for all `x`,
with all fields and underlying `(flatPhiOp, flatStraightOp)` laws exposed explicitly for (3b)–(3e). -/
def T_h_4b2d2_flat_op_obj_v1 : Prop :=
  let p9Proj : Fin 5 → (P9Pt →L[ℂ] ℂ) :=
    fun k => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) k
  let flatUY : P1P1Chart → Set P9Pt :=
    fun _ => {y : P9Pt | ‖y 1‖ < 2 ∧ ‖y 4‖ < 2}
  let flatOY : P1P1Chart → P1P1Chart → Set P9Pt :=
    fun σ τ =>
      {y ∈ flatUY σ |
        (σ.1 ≠ τ.1 → (1 / 2 : ℝ) < ‖y 1‖) ∧
        (σ.2 ≠ τ.2 → (1 / 2 : ℝ) < ‖y 4‖)}
  let flatPhi1 : P9Pt → P9Pt :=
    fun y => ![(y 1)⁻¹ * y 0, (y 1)⁻¹, -(y 0) - y 1 * y 2, (y 1)⁻¹ * y 3, y 4]
  let flatPhi2 : P9Pt → P9Pt :=
    fun y => ![(y 4)⁻¹ * y 0, y 1, (y 4)⁻¹ * y 2, -(y 0) - y 4 * y 3, (y 4)⁻¹]
  let flatPhiY : P1P1Chart → P1P1Chart → P9Pt → P9Pt :=
    fun σ τ y => (if σ.2 = τ.2 then id else flatPhi2) ((if σ.1 = τ.1 then id else flatPhi1) y)
  let flatCY : P1P1Chart → P1P1Chart → P9Pt → ℂ :=
    fun σ τ y => (if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹)
  let flatAlphaY : P1P1Chart → P9Pt → (P9Pt →L[ℂ] ℂ) :=
    fun _ y => p9Proj 0 + y 2 • p9Proj 1 + y 3 • p9Proj 4
  let flatSgn : P1P1Chart → ℂ :=
    fun σ => (if σ.1 then -1 else 1) * (if σ.2 then -1 else 1)
  let flatA : P1P1Chart → P1P1Chart → P9Pt → ℂ :=
    fun σ τ y =>
      if σ.1 = τ.1 then
        if σ.2 = τ.2 then 0 else flatSgn σ * y 2
      else
        if σ.2 = τ.2 then flatSgn σ * y 3 else flatSgn σ * (y 0 + y 1 * y 2 + y 4 * y 3)
  let flatSpin : Bool → ℂ → Fin 2 → ℂ :=
    fun a z => if a then ![z, 1] else ![1, z]
  let flatSpinDeriv : Bool → Fin 2 → ℂ :=
    fun a => if a then ![1, 0] else ![0, 1]
  let flatSkyF : MPt → P1P1Chart → ℂ × ℂ → ℂ :=
    fun x σ q => rayKodModel (flatSpin σ.1 q.1) (flatSpin σ.2 q.2) x
  let flatSkyD1 : MPt → P1P1Chart → ℂ × ℂ → ℂ :=
    fun x σ q => rayKodModel (flatSpinDeriv σ.1) (flatSpin σ.2 q.2) x
  let flatSkyD2 : MPt → P1P1Chart → ℂ × ℂ → ℂ :=
    fun x σ q => rayKodModel (flatSpin σ.1 q.1) (flatSpinDeriv σ.2) x
  let flatSkyPt : MPt → P1P1Chart → ℂ × ℂ → P9Pt :=
    fun x σ q => ![flatSkyF x σ q, q.1, -flatSkyD1 x σ q, -flatSkyD2 x σ q, q.2]
  let flatQ : MPt → Bool → Bool → ℂ × ℂ → P1P1Chart × P9Pt :=
    fun x a b z =>
      let a' : Bool := if ‖z.1‖ ≤ 1 then a else !a
      let b' : Bool := if ‖z.2‖ ≤ 1 then b else !b
      let q1 : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
      let q2 : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
      ((a', b'), flatSkyPt x (a', b') (q1, q2))
  let flatTau : MPt → Bool → Bool → ℂ × ℂ → P1P1Chart → ℂ :=
    fun x _ _ _ σ => x (if σ.1 then 1 else 0, if σ.2 then 1 else 0)
  let flatPhiPhase : P1P1Chart → P1P1Chart → F1PhasePt → F1PhasePt :=
    fun σ τ => f1ContactSymplect (flatPhiY σ τ) (flatCY σ τ)
  let flatPhaseDom : P1P1Chart → P1P1Chart → Set F1PhasePt :=
    fun σ τ =>
      {q ∈ f1ConicSector |
        (σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
        (σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))}
  let flatSwapM : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let flatStraightPhase : MPt → P1P1Chart → F1PhasePt → F1PhasePt :=
    fun x σ q =>
      (![q.1 0 + flatSkyF x σ (q.1 1, q.1 2), q.1 1, q.1 2],
       ![q.2 0, q.2 1 - flatSkyD1 x σ (q.1 1, q.1 2) * q.2 0,
         q.2 2 - flatSkyD2 x σ (q.1 1, q.1 2) * q.2 0])
  let flatPhase1 : Bool → ℂ := fun a => if a then Complex.I else 1
  let flatPhase2 : Bool → ℂ := fun b => if b then -Complex.I else 1
  let flatRootZero : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ :=
    fun σ τ q =>
      (if σ.1 = τ.1 then 1 else (flatPhase1 σ.1 / flatPhase1 τ.1) * (q.1)⁻¹) *
      (if σ.2 = τ.2 then 1 else (flatPhase2 σ.2 / flatPhase2 τ.2) * (q.2)⁻¹)
  let flatO3Op : P1P1Chart → P1P1Chart → P1P1Chart → Set F1PhasePt :=
    fun i j k =>
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ flatOY i j ∧
        flatPhiY i j (f1PhaseToContact q) ∈ flatOY j k ∧
        f1PhaseToContact q ∈ flatOY i k}
  ∃ (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym)
    (O_flat : IndependentOperatorTuple P1P1Chart),
    O_flat =
      { UOp := fun i => {q ∈ f1ConicSector | f1PhaseToContact q ∈ flatUY i}
        OOp := fun i j => {q ∈ f1ConicSector | f1PhaseToContact q ∈ flatOY i j}
        O3Op := flatO3Op
        O4Op := fun i j k l =>
          {q ∈ flatO3Op i j k | q ∈ flatO3Op i k l ∧ q ∈ flatO3Op i j l ∧
            f1ContactSymplect (flatPhiY i j) (flatCY i j) q ∈ flatO3Op j k l}
        phiOp := flatPhiOp
        COp := fun _ _ _ => f1ZOne
        UY := flatUY
        OY := flatOY
        phiY := flatPhiY
        alphaY := flatAlphaY
        cY := flatCY
        u1Torsor := fun i j =>
          f1UnitOfNeg1 (fun q =>
            flatCY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * flatA i j (f1PhaseToContact q))
        u1Shift := flatA
        Q := flatQ
        tau := flatTau
        e0 := 1
        beta0 := 1
        modPatch := id
        modDom := fun _ _ => {pt : (ℂ × ℂ) × ℂ | ‖pt.1.1‖ < 2 ∧ ‖pt.1.2‖ < 2 ∧ pt.2 ≠ 0}
        modAct := fun x σ P v => h4GermStdModAct (flatStraightOp x σ P) v
        tauMod := fun _ σ τ v =>
          h4GermStdModAct (flatPhiOp σ τ (fun d y p => v d (y 1, y 2) (p 0)))
            (fun d q _ => if d = 0 then flatRootZero σ τ q else 0)
        rootTrans := fun σ τ _ a b p => flatRootZero σ τ (p1p1Coord (a, b) σ p)
        rootSquareId := fun σ τ _ a b p => (flatRootZero σ τ (p1p1Coord (a, b) σ p)) ^ 2
        baseCanonFactor := fun _ _ _ => 1
        totalCanonCocycle := fun σ τ _ a b p => (flatRootZero σ τ (p1p1Coord (a, b) σ p)) ^ 2
        coneLocSys := fun _ => f1TrivialConeLocalSystem
        coneFrame := fun _ => 1
        skyFrame := fun _ σ _ => flatPhase1 σ.1 * flatPhase2 σ.2 } ∧
    -- Underlying `flatPhiOp` / `flatStraightOp` properties exported for (3b)–(3e).
    (∀ σ τ : P1P1Chart,
      f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ)
        (flatPhiOp σ τ) (flatPhiPhase σ τ)) ∧
    (∀ σ : P1P1Chart, flatPhiOp σ σ = id) ∧
    (∀ (σ τ υ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ ∩ flatPhaseDom σ υ →
      Set.MapsTo (flatPhiPhase σ τ) V_tgt (flatPhaseDom τ υ) →
      Set.MapsTo (flatPhiPhase σ υ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhiOp σ τ (flatPhiOp τ υ P)) (flatPhiOp σ υ P)) ∧
    (∀ (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ →
      Set.MapsTo (fun q => h4LinearBasePhase flatSwapM (flatPhiPhase σ τ q)) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhiOp σ τ (h4LinearBaseOp flatSwapM P))
        (h4LinearBaseOp flatSwapM (flatPhiOp (σ.2, σ.1) (τ.2, τ.1) P))) ∧
    (∀ (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ →
      Set.MapsTo (flatPhiPhase σ τ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (f1ZConj (flatPhiOp σ τ (f1ZConj P))) (flatPhiOp σ τ P)) ∧
    (∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector
        (flatStraightOp x σ) (flatStraightPhase x σ)) ∧
    (∀ (σ : P1P1Chart) (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ f1ConicSector → f1ZIsAnalytic m V P →
      f1ZEqOn V (flatStraightOp 0 σ P) P) ∧
    (∀ (x y : MPt) (σ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ f1ConicSector →
      Set.MapsTo (flatStraightPhase (x + y) σ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatStraightOp x σ (flatStraightOp y σ P)) (flatStraightOp (x + y) σ P)) ∧
    (∀ (x : MPt) (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ →
      Set.MapsTo (fun q => flatPhiPhase σ τ (flatStraightPhase x σ q)) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatStraightOp x σ (flatPhiOp σ τ P))
        (flatPhiOp σ τ (flatStraightOp x τ P))) ∧
    -- All Clause (3a) properties + global `OpIsLocallyStandardModuleAtV2` / `h4HasOrder0SymbolLawAt`.
    IsIndependentOperatorObjectV2 0 O_flat ∧
    h4HasOrder0SymbolLaw O_flat ∧
    h4IsDarbouxCalibratedAffine (opToCalibratedAffine O_flat) ∧
    (∀ x : MPt, OpIsLocallyStandardModuleAtV2 O_flat x) ∧
    (∀ x : MPt, h4HasOrder0SymbolLawAt O_flat x)

end ProjectiveTwistorEinsteinGerms.Cards

end
