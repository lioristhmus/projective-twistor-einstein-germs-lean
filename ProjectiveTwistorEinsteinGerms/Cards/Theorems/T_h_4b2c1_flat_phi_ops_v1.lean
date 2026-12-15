module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B2c1: Flat `ℙ¹ × ℙ¹` Quantized Contact Transitions (`T_h_4b2c1_flat_phi_ops_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring the
construction and complete algebraic/sheaf-local laws of the flat `ℙ¹ × ℙ¹` quantized contact
transition operators `flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym` (Clauses (1)–(6) of
`T_h_4b2c_flat_ops_and_flattener_v1` plus its exact action on `f1ZCoordY i`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2c1: existence and complete sheaf-local, cocycle, swap-equivariance,
conjugation-invariance, generator-action, and coordinate-action specification of `flatPhiOp`. -/
def T_h_4b2c1_flat_phi_ops_v1 : Prop :=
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
  ∃ flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym,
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
    -- (7) Exact coordinate action on `f1ZCoordY i`.
    (∀ (σ τ : P1P1Chart) (i : Fin 3),
      f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatPhiPhase σ τ q).1 i)))

end ProjectiveTwistorEinsteinGerms.Cards

end
