module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B2c: Flat `ℙ¹ × ℙ¹` Quantized Contact Transitions and Global Graph Flattener
(`T_h_4b2c_flat_ops_and_flattener_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) asserting the
existence of the global quantized chart transitions `flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym`
and global flat-sky graph flattener `flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym` with all
exact sheaf-local, cocycle (`COp = 1`), swap-equivariance, conjugation-invariance, generator-action,
group-law, and commutation properties needed to assemble `O_flat` and its anti-vacuity witnesses.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2c: existence and complete algebraic/sheaf-local specification of the
flat `ℙ¹ × ℙ¹` quantized contact transitions `flatPhiOp` and global graph flattener
`flatStraightOp`. -/
def T_h_4b2c_flat_ops_and_flattener_v1 : Prop :=
  let flatPhi1Y : P9Pt → P9Pt :=
    fun y => ![(y 1)⁻¹ * y 0, (y 1)⁻¹, -(y 0) - y 1 * y 2, (y 1)⁻¹ * y 3, y 4]
  let flatPhi2Y : P9Pt → P9Pt :=
    fun y => ![(y 4)⁻¹ * y 0, y 1, (y 4)⁻¹ * y 2, -(y 0) - y 4 * y 3, (y 4)⁻¹]
  let flatPhiY : P1P1Chart → P1P1Chart → P9Pt → P9Pt :=
    fun σ τ y => (if σ.2 = τ.2 then id else flatPhi2Y) ((if σ.1 = τ.1 then id else flatPhi1Y) y)
  let flatCY : P1P1Chart → P1P1Chart → P9Pt → ℂ :=
    fun σ τ y => (if σ.1 = τ.1 then 1 else (y 1)⁻¹) * (if σ.2 = τ.2 then 1 else (y 4)⁻¹)
  let flatPhiPhase : P1P1Chart → P1P1Chart → F1PhasePt → F1PhasePt :=
    fun σ τ => f1ContactSymplect (flatPhiY σ τ) (flatCY σ τ)
  let flatPhaseDom : P1P1Chart → P1P1Chart → Set F1PhasePt :=
    fun σ τ =>
      {q ∈ f1ConicSector |
        (σ.1 = τ.1 ∨ ((1 / 2 : ℝ) < ‖q.1 1‖ ∧ ‖q.1 1‖ < 2)) ∧
        (σ.2 = τ.2 ∨ ((1 / 2 : ℝ) < ‖q.1 2‖ ∧ ‖q.1 2‖ < 2))}
  let flatSwapM : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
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
  let flatStraightPhase : MPt → P1P1Chart → F1PhasePt → F1PhasePt :=
    fun x σ q =>
      (![q.1 0 + flatSkyF x σ (q.1 1, q.1 2), q.1 1, q.1 2],
       ![q.2 0, q.2 1 - flatSkyD1 x σ (q.1 1, q.1 2) * q.2 0,
         q.2 2 - flatSkyD2 x σ (q.1 1, q.1 2) * q.2 0])
  let flatPhi1Dq0 : F1ZSym :=
    fun d y p =>
      if d = 1 then -y 0 * y 1 * p 0 + (-(y 1) ^ 2 * p 1)
      else if d = 0 then -(3 / 2 : ℂ) * y 1
      else 0
  let flatPhi2Dq1 : F1ZSym :=
    fun d y p =>
      if d = 1 then -y 0 * y 2 * p 0 + (-(y 2) ^ 2 * p 2)
      else if d = 0 then -(3 / 2 : ℂ) * y 2
      else 0
  ∃ (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym)
    (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym),
    -- (1) Sheaf-locality of `flatPhiOp σ τ` lifting `flatPhiPhase σ τ`.
    (∀ σ τ : P1P1Chart,
      f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ)
        (flatPhiOp σ τ) (flatPhiPhase σ τ)) ∧
    -- (2) Diagonal identity `flatPhiOp σ σ = id`.
    (∀ σ : P1P1Chart, flatPhiOp σ σ = id) ∧
    -- (3) Exact cocycle (`COp = 1`): `flatPhiOp σ τ ∘ flatPhiOp τ υ = flatPhiOp σ υ`.
    (∀ (σ τ υ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ ∩ flatPhaseDom σ υ →
      Set.MapsTo (flatPhiPhase σ τ) V_tgt (flatPhaseDom τ υ) →
      Set.MapsTo (flatPhiPhase σ υ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhiOp σ τ (flatPhiOp τ υ P)) (flatPhiOp σ υ P)) ∧
    -- (4) Exact swap equivariance for `(3e)` reality.
    (∀ (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ →
      Set.MapsTo (fun q => h4LinearBasePhase flatSwapM (flatPhiPhase σ τ q)) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatPhiOp σ τ (h4LinearBaseOp flatSwapM P))
        (h4LinearBaseOp flatSwapM (flatPhiOp (σ.2, σ.1) (τ.2, τ.1) P))) ∧
    -- (5) Exact conjugation invariance `f1ZConj ∘ flatPhiOp σ τ ∘ f1ZConj = flatPhiOp σ τ`.
    (∀ (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ →
      Set.MapsTo (flatPhiPhase σ τ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (f1ZConj (flatPhiOp σ τ (f1ZConj P))) (flatPhiOp σ τ P)) ∧
    -- (6) Exact closed-form action on `g1OpP0`, `g1OpDq 0`, `g1OpDq 1`.
    (∀ σ τ : P1P1Chart,
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ g1OpP0) g1OpP0 ∧
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (g1OpDq 0))
        (if σ.1 = τ.1 then g1OpDq 0 else flatPhi1Dq0) ∧
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (g1OpDq 1))
        (if σ.2 = τ.2 then g1OpDq 1 else flatPhi2Dq1)) ∧
    -- (7) Sheaf-locality of the global graph flattener `flatStraightOp x σ`.
    (∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector
        (flatStraightOp x σ) (flatStraightPhase x σ)) ∧
    -- (8) `flatStraightOp 0 σ = id`.
    (∀ (σ : P1P1Chart) (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ f1ConicSector → f1ZIsAnalytic m V P →
      f1ZEqOn V (flatStraightOp 0 σ P) P) ∧
    -- (9) Group law `flatStraightOp x σ ∘ flatStraightOp y σ = flatStraightOp (x + y) σ`.
    (∀ (x y : MPt) (σ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ f1ConicSector →
      Set.MapsTo (flatStraightPhase (x + y) σ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatStraightOp x σ (flatStraightOp y σ P)) (flatStraightOp (x + y) σ P)) ∧
    -- (10) Exact commutation `flatStraightOp x σ ∘ flatPhiOp σ τ = flatPhiOp σ τ ∘ flatStraightOp x τ`.
    (∀ (x : MPt) (σ τ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ flatPhaseDom σ τ →
      Set.MapsTo (fun q => flatPhiPhase σ τ (flatStraightPhase x σ q)) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatStraightOp x σ (flatPhiOp σ τ P))
        (flatPhiOp σ τ (flatStraightOp x τ P)))

end ProjectiveTwistorEinsteinGerms.Cards

end
