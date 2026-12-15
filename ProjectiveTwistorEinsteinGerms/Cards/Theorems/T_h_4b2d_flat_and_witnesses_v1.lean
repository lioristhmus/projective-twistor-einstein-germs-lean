module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block B2d: Concrete Anti-Vacuity Witnesses for Theorem H.4
(`T_h_4b2d_flat_and_witnesses_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring
`T_h_4b2_intertwiner_and_witnesses_v1` Part (3) verbatim: flat `Λ = 0` independent operator
object `O_flat`, nontrivial twisted `O_twist`, full-spin central distinction `(-1, -1) ≠ (1, 1)`,
moving comparison `c_mov`, and coupled Lorentz reality involution `IsOpRealStructureV2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block B2d: exact `T_h_4b2` Part (3) (concrete flat, twisted, central-spin,
moving-comparison, and Lorentz-reality witnesses). -/
def T_h_4b2d_flat_and_witnesses_v1 : Prop :=
  ∃ (O_flat O_twist : IndependentOperatorTuple P1P1Chart)
    (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
    (c_mov : OpPhysicalComparison P1P1Chart P1P1Chart)
    (J_aff : CalibratedAffineHom P1P1Chart P1P1Chart)
    (JOp : P1P1Chart → F1ZSym → F1ZSym)
    (TOp : P1P1Chart → P1P1Chart → F1ZSym)
    (ZOp : P1P1Chart → F1ZSym)
    (jMod : P1P1Chart → OpModSec → OpModSec),
    -- (3a) Flat Λ = 0 independent operator object (Darboux, order-0 symbol law, exact overlap domains)
    IsIndependentOperatorObjectV2 0 O_flat ∧
    h4HasOrder0SymbolLaw O_flat ∧
    h4IsDarbouxCalibratedAffine (opToCalibratedAffine O_flat) ∧
    (∀ i j, O_flat.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O_flat.OY i j}) ∧
    (∀ i j k, O_flat.O3Op i j k =
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ O_flat.OY i j ∧
        O_flat.phiY i j (f1PhaseToContact q) ∈ O_flat.OY j k ∧
        f1PhaseToContact q ∈ O_flat.OY i k}) ∧
    (∀ i j k l, O_flat.O4Op i j k l =
      {q ∈ O_flat.O3Op i j k | q ∈ O_flat.O3Op i k l ∧ q ∈ O_flat.O3Op i j l ∧
        f1ContactSymplect (O_flat.phiY i j) (O_flat.cY i j) q ∈ O_flat.O3Op j k l}) ∧
    -- (3b) Twisted COp ≠ 1 independent operator object over the same calibrated affine object
    opToCalibratedAffine O_twist = opToCalibratedAffine O_flat ∧
    IsIndependentOperatorObjectV2 0 O_twist ∧
    h4HasOrder0SymbolLaw O_twist ∧
    (∃ i j k, ∃ q ∈ O_twist.O3Op i j k, O_twist.COp i j k (-1) q.1 q.2 ≠ 0) ∧
    -- (3c) Distinct full-spin identity comparisons (-1, -1) ≠ (1, 1)
    IsOpPhysicalComparisonV2 O_flat O_flat rho2 E2 phi2 psi2 (h4IdOpComparison O_flat 1) ∧
    IsOpPhysicalComparisonV2 O_flat O_flat rho2 E2 phi2 psi2
      (h4IdOpComparison O_flat FullSpinGroup.central) ∧
    ¬ OpPhysicalHomEquivV2 O_flat O_flat
      (h4IdOpComparison O_flat 1) (h4IdOpComparison O_flat FullSpinGroup.central) ∧
    -- (3d) Moving point-displacing physical comparison (base 0 ≠ 0)
    IsOpPhysicalComparisonV2 O_flat O_flat rho2 E2 phi2 psi2 c_mov ∧
    c_mov.affHom.base 0 ≠ 0 ∧
    -- (3e) Coupled Lorentz reality involution with chartSwap (a, b) = (b, a)
    IsOpRealStructureV2 O_flat J_aff (fun p => (p.2, p.1)) JOp TOp ZOp jMod

end ProjectiveTwistorEinsteinGerms.Cards

end
