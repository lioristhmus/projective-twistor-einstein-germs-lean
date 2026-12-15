module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B2c2: Flat-Sky Graph Flattener Construction and Specification
(`T_h_4b2c2_flat_straight_spec_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring the
Hamiltonian tube-flow construction and sheaf-local + coordinate-action specification of the
flat-sky graph flattener `flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2c2: existence, sheaf-locality, and coordinate action of the global
flat-sky graph flattener `flatStraightOp`. -/
def T_h_4b2c2_flat_straight_spec_v1 : Prop :=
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
  ∃ flatStraightOp : MPt → P1P1Chart → F1ZSym → F1ZSym,
    (∀ (x : MPt) (σ : P1P1Chart),
      f1IsSheafLocalOpMap f1ConicSector f1ConicSector
        (flatStraightOp x σ) (flatStraightPhase x σ)) ∧
    (∀ (x : MPt) (σ : P1P1Chart) (i : Fin 3),
      f1ZEqOn f1ConicSector (flatStraightOp x σ (f1ZCoordY i))
        (f1OfDrop 0 (f1DropQ0 fun q => (flatStraightPhase x σ q).1 i)))

end ProjectiveTwistorEinsteinGerms.Cards

end
