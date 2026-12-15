module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B2c3: Flat Phase Geometry, Flattener Group Law, and Coordinate Commutation
(`T_h_4b2c3_flat_straight_group_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out:
1. Openness, conicity, continuity, homogeneity, symmetry, involution, and commutation of the
   flat contact phase maps `flatPhiPhase` and `flatStraightPhase`;
2. The flattener group law (`flatStraightOp 0 = id`, inverse cancellation, and additivity) for
   any sheaf-local operator matching `flatStraightPhase` on `f1ZCoordY`;
3. Coordinate-level commutation `flatStraightOp x σ (flatPhiOp σ τ (f1ZCoordY i)) =
   flatPhiOp σ τ (flatStraightOp x τ (f1ZCoordY i))`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2c3: flat phase geometry, flattener group law, and coordinate-level
commutation with `flatPhiOp`. -/
def T_h_4b2c3_flat_straight_group_v1 : Prop :=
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
  -- (1) Openness and conicity of `f1ConicSector` and `flatPhaseDom σ τ`.
  (IsOpen f1ConicSector ∧ f1IsConic f1ConicSector) ∧
  (∀ σ τ : P1P1Chart, IsOpen (flatPhaseDom σ τ) ∧ f1IsConic (flatPhaseDom σ τ)) ∧
  -- (2) Basic geometric properties of `flatPhiPhase σ τ` on `flatPhaseDom σ τ`.
  (∀ σ τ : P1P1Chart,
    flatPhaseDom τ σ = flatPhaseDom σ τ ∧
    ContinuousOn (flatPhiPhase σ τ) (flatPhaseDom σ τ) ∧
    (∀ q ∈ flatPhaseDom σ τ, ∀ c : ℂ, c ≠ 0 →
      flatPhiPhase σ τ (q.1, c • q.2) = ((flatPhiPhase σ τ q).1, c • (flatPhiPhase σ τ q).2)) ∧
    Set.MapsTo (flatPhiPhase σ τ) (flatPhaseDom σ τ) (flatPhaseDom σ τ) ∧
    (∀ q ∈ flatPhaseDom σ τ, flatPhiPhase τ σ q = flatPhiPhase σ τ q) ∧
    (∀ q ∈ flatPhaseDom σ τ, flatPhiPhase τ σ (flatPhiPhase σ τ q) = q) ∧
    (∀ q ∈ f1ConicSector, flatPhiPhase σ σ q = q)) ∧
  -- (3) Basic geometric properties of `flatStraightPhase x σ`.
  (∀ (x y : MPt) (σ : P1P1Chart),
    Continuous (flatStraightPhase x σ) ∧
    (∀ (q : F1PhasePt) (c : ℂ),
      flatStraightPhase x σ (q.1, c • q.2) =
        ((flatStraightPhase x σ q).1, c • (flatStraightPhase x σ q).2)) ∧
    (∀ q : F1PhasePt, flatStraightPhase 0 σ q = q) ∧
    (∀ q : F1PhasePt,
      flatStraightPhase x σ (flatStraightPhase y σ q) = flatStraightPhase (x + y) σ q) ∧
    (∀ q : F1PhasePt, flatStraightPhase (-x) σ (flatStraightPhase x σ q) = q) ∧
    (∀ q : F1PhasePt, flatStraightPhase x σ q ∈ f1ConicSector ↔ q ∈ f1ConicSector) ∧
    (∀ (τ υ : P1P1Chart) (q : F1PhasePt),
      q ∈ flatPhaseDom τ υ → flatStraightPhase x σ q ∈ flatPhaseDom τ υ)) ∧
  -- (4) Phase-level commutation between `flatPhiPhase` and `flatStraightPhase`.
  (∀ (x : MPt) (σ τ : P1P1Chart) (q : F1PhasePt),
    q ∈ flatPhaseDom σ τ →
    flatPhiPhase σ τ (flatStraightPhase x σ q) = flatStraightPhase x τ (flatPhiPhase σ τ q)) ∧
  -- (5) Flattener group law (`zero`, `neg_cancel`, `add`).
  (∀ (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym),
    (∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector
        (flatStraightOp x σ) (flatStraightPhase x σ)) →
    (∀ (x : MPt) (σ : P1P1Chart) (i : Fin 3),
      f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i))) →
    (∀ (σ : P1P1Chart) (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ f1ConicSector → f1ZIsAnalytic m V P →
      f1ZEqOn V (flatStraightOp 0 σ P) P) ∧
    (∀ (z : MPt) (σ : P1P1Chart) (W : Set F1PhasePt) (m' : ℤ) (Q : F1ZSym),
      IsOpen W → f1IsConic W → W ⊆ f1ConicSector → f1ZIsAnalytic m' W Q →
      f1ZEqOn W (flatStraightOp (-z) σ (flatStraightOp z σ Q)) Q) ∧
    (∀ (x y : MPt) (σ : P1P1Chart) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ f1ConicSector →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ f1ConicSector →
      Set.MapsTo (flatStraightPhase (x + y) σ) V_tgt V_src →
      f1ZIsAnalytic m V_src P →
      f1ZEqOn V_tgt (flatStraightOp x σ (flatStraightOp y σ P)) (flatStraightOp (x + y) σ P))) ∧
  -- (6) Coordinate-level commutation on `f1ZCoordY i`.
  (∀ (flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym),
    (∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector
        (flatStraightOp x σ) (flatStraightPhase x σ)) →
    (∀ (x : MPt) (σ : P1P1Chart) (i : Fin 3),
      f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i))) →
    ∀ (flatPhiOp : P1P1Chart → P1P1Chart → F1ZSym → F1ZSym),
      (∀ σ τ : P1P1Chart,
        f1IsSheafLocalOpMap f1ConicSector (flatPhaseDom σ τ)
          (flatPhiOp σ τ) (flatPhiPhase σ τ)) →
      (∀ (σ τ : P1P1Chart) (i : Fin 3),
        f1ZEqOn (flatPhaseDom σ τ) (flatPhiOp σ τ (f1ZCoordY i))
          (f1OfDrop 0 (f1DropQ0 fun q => (flatPhiPhase σ τ q).1 i))) →
      ∀ (x : MPt) (σ τ : P1P1Chart) (i : Fin 3),
        f1ZEqOn (flatPhaseDom σ τ)
          (flatStraightOp x σ (flatPhiOp σ τ (f1ZCoordY i)))
          (flatPhiOp σ τ (flatStraightOp x τ (f1ZCoordY i))))

end ProjectiveTwistorEinsteinGerms.Cards

end
