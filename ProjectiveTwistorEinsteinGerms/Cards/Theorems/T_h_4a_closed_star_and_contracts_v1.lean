module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Maps.Proper.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block A1: Unconditional Wave 2C Contract Discharges, Metric Closed-Star Refinements,
Sheaf-Local Inner Conjugation, Unitary Twisting, and Equivalence of `OpPhysicalHomEquivV2`
(`T_h_4a_closed_star_and_contracts_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing the first
unconditional foundation block for Theorem H.4 (the v1.1 manuscript,
L4703–4761):

1. **Unconditional discharge of all three Wave 2C contracts (`D_h_1`)**:
   `H2QuantTransportContract` (from `T_f_4`), `H2RelInnerContract` (from `T_f_8`), and
   `H3TangentModContract` (from `T_g_1` + `T_g_2`).
2. **Whole-diagram compact core, constructive metric closed-star refinement, and finite composite
   preimage shrinking (`eq:gg-quantization-whole-diagram-core`, L4711–4719)**:
   compactness of `h4DiagramCore`, Lebesgue-number closed-star cover `{W_a}` with radius
   `ρ = h4ClosedStarRadius λ d < min(λ/8, d/4)` and closed-star diameter `≤ 6 ρ < λ` giving
   pairwise/triple/quadruple containment in a single quantization parent `V_nbhd y`, and finite
   composite preimage shrinking `h4IsCompositeShrink` retaining compact cores `S_v^0` and passive
   compact `B_0`.
3. **Sheaf-local inner conjugation (`h4AdUnit`), unitary cocycle twisting (`h4TwistOpTuple`),
   identity physical comparison (`h4IdOpComparison`), and equivalence relation `OpPhysicalHomEquivV2`**:
   proves `h4AdUnit` is a sheaf-local operator automorphism, `h4TwistOpTuple` preserves
   `IsIndependentOperatorObjectV2` with identical `opToCalibratedAffine`, `h4IdOpComparison` is a
   valid `IsOpPhysicalComparisonV2` (for any spin label), and `OpPhysicalHomEquivV2` is reflexive,
   symmetric, and transitive on valid physical comparisons.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Appendix H.4 Block A1: unconditional discharge of all Wave 2C contracts, constructive metric
closed-star refinements and composite preimage shrinking, sheaf-local inner conjugation, unitary
cocycle twisting, identity physical comparison, and equivalence of `OpPhysicalHomEquivV2`. -/
def T_h_4a_closed_star_and_contracts_v1 : Prop :=
  -- (1) Unconditional discharge of all three Wave 2C contracts.
  (H2QuantTransportContract ∧ H2RelInnerContract ∧ H3TangentModContract) ∧
  -- (2) Whole-diagram compact core, constructive metric closed-star refinement, and composite shrink.
  ((∀ (V : Type) [Fintype V] (Y_tot : Type) [TopologicalSpace Y_tot]
      (S F : V → Type) [∀ v, TopologicalSpace (S v)] [∀ v, TopologicalSpace (F v)]
      (p : ∀ v, F v → S v) (q : ∀ v, F v → Y_tot) (S0 : ∀ v, Set (S v)),
      (∀ v, IsProperMap (p v)) → (∀ v, Continuous (q v)) → (∀ v, IsCompact (S0 v)) →
      IsCompact (h4DiagramCore S F p q S0)) ∧
   (∀ (Y ι : Type) [MetricSpace Y] [Fintype ι]
      (K Kplus : Set Y) (K_chart : ι → Set Y) (V_parent : Y → Set Y),
      IsCompact K → IsCompact Kplus → K ⊆ interior Kplus →
      (∀ i : ι, IsClosed (K_chart i)) → Kplus ⊆ ⋃ i : ι, K_chart i →
      (∀ y ∈ Kplus, y ∈ V_parent y ∧ IsOpen (V_parent y)) →
      let V_nbhd : Y → Set Y := fun y =>
        V_parent y \ ⋃ (j : {j : ι // y ∉ K_chart j}), K_chart j.1
      ∃ (lam d : ℝ) (N : ℕ) (W : Fin N → Set Y) (idx : Fin N → ι),
        let ρ : ℝ := h4ClosedStarRadius lam d
        0 < lam ∧ 0 < d ∧ 0 < ρ ∧ ρ < lam / 8 ∧ ρ < d / 4 ∧ 6 * ρ < lam ∧ 4 * ρ < d ∧
        h4IsClosedStarRefinement K Kplus K_chart V_nbhd W idx ∧
        (∀ a : Fin N, ∀ x ∈ h4ClosedStar W a, ∀ z ∈ h4ClosedStar W a, dist x z ≤ 6 * ρ) ∧
        (∀ a b : Fin N, (W a ∩ W b).Nonempty →
          ∃ y ∈ Kplus, closure (W a) ∪ closure (W b) ⊆ V_nbhd y ∧
            y ∈ K_chart (idx a) ∧ y ∈ K_chart (idx b)) ∧
        (∀ a b c : Fin N, (W a ∩ W b ∩ W c).Nonempty →
          ∃ y ∈ Kplus, closure (W a) ∪ closure (W b) ∪ closure (W c) ⊆ V_nbhd y ∧
            y ∈ K_chart (idx a) ∧ y ∈ K_chart (idx b) ∧ y ∈ K_chart (idx c)) ∧
        (∀ a b c d_ : Fin N, (W a ∩ W b ∩ W c ∩ W d_).Nonempty →
          ∃ y ∈ Kplus,
            closure (W a) ∪ closure (W b) ∪ closure (W c) ∪ closure (W d_) ⊆ V_nbhd y ∧
            y ∈ K_chart (idx a) ∧ y ∈ K_chart (idx b) ∧
            y ∈ K_chart (idx c) ∧ y ∈ K_chart (idx d_))) ∧
   (∀ (V E B : Type) [Fintype V] [Fintype E] [MetricSpace B]
      (X : V → Type) [∀ v, MetricSpace (X v)]
      (src tgt : E → V) (B0 : Set B) (S0 : ∀ v, Set (X v))
      (W_init : ∀ v, Set (B × X v))
      (f : ∀ e : E, B × X (src e) → B × X (tgt e)),
      IsCompact B0 → (∀ v, IsCompact (S0 v)) →
      (∀ v, IsOpen (W_init v) ∧ B0 ×ˢ S0 v ⊆ W_init v) →
      (∀ e, ContinuousOn (f e) (W_init (src e)) ∧
        ∀ p ∈ B0 ×ˢ S0 (src e), f e p ∈ W_init (tgt e)) →
      ∃ W_shr : ∀ v, Set (B × X v),
        h4IsCompositeShrink X src tgt B0 S0 W_init W_shr f)) ∧
  -- (3) Sheaf-local inner conjugation h4AdUnit, unitary cocycle twist h4TwistOpTuple,
  --     identity comparison h4IdOpComparison, and equivalence relation OpPhysicalHomEquivV2.
  ((∀ (D : Set F1PhasePt) (U : F1ZSym),
      IsOpen D → f1IsConic D → D ⊆ f1ConicSector →
      f1ZIsAnalytic 0 D U → f1FirstUnitClass D U →
      f1ZEqOn D (f1ZProd 0 0 (f1ZAdjoint 0 U) U) f1ZOne →
      f1ZEqOn D (f1ZProd 0 0 U (f1ZAdjoint 0 U)) f1ZOne →
      f1IsSheafLocalOpMap D D (h4AdUnit D U) id ∧
      (∀ (V : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen V → f1IsConic V → V ⊆ D → f1ZIsAnalytic m V P →
        f1ZEqOn V (h4AdUnit D U P)
          (f1ZProd m 0 (f1ZProd 0 m U P) (f1ZAdjoint 0 U)) ∧
        f1ZEqOn V (h4AdUnit D (f1ZAdjoint 0 U) (h4AdUnit D U P)) P ∧
        f1ZEqOn V (h4AdUnit D U (h4AdUnit D (f1ZAdjoint 0 U) P)) P)) ∧
   (∀ (Lam : ℂ) (ι : Type) (O : IndependentOperatorTuple ι) (W : ι → ι → F1ZSym),
      IsIndependentOperatorObjectV2 Lam O →
      (∀ i j,
        f1ZIsAnalytic 0 (O.OOp i j) (W i j) ∧
        f1FirstUnitClass (O.OOp i j) (W i j) ∧
        f1ZEqOn (O.OOp i j) (f1ZProd 0 0 (f1ZAdjoint 0 (W i j)) (W i j)) f1ZOne ∧
        f1ZEqOn (O.OOp i j) (f1ZProd 0 0 (W i j) (f1ZAdjoint 0 (W i j))) f1ZOne) →
      (∀ i, f1ZEqOn (O.OOp i i) (W i i) f1ZOne) →
      opToCalibratedAffine (h4TwistOpTuple O W) = opToCalibratedAffine O ∧
      IsIndependentOperatorObjectV2 Lam (h4TwistOpTuple O W)) ∧
   (∀ (Lam : ℂ) (ι : Type) (O : IndependentOperatorTuple ι)
      (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
      (spin : FullSpinGroup.Spin),
      IsIndependentOperatorObjectV2 Lam O →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O)
        rho2 E2 phi2 psi2 (idCalibratedAffineHom (opToCalibratedAffine O)) spin →
      (∀ i j, O.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY i j}) →
      (∀ i j k, O.O3Op i j k =
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY i j ∧
          O.phiY i j (f1PhaseToContact q) ∈ O.OY j k ∧ f1PhaseToContact q ∈ O.OY i k}) →
      (∀ i j k l, O.O4Op i j k l =
        {q ∈ O.O3Op i j k | q ∈ O.O3Op i k l ∧ q ∈ O.O3Op i j l ∧
          f1ContactSymplect (O.phiY i j) (O.cY i j) q ∈ O.O3Op j k l}) →
      IsOpPhysicalComparisonV2 O O rho2 E2 phi2 psi2 (h4IdOpComparison O spin)) ∧
   (∀ (Lam : ℂ) (ι κ : Type)
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point),
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      (∀ c : OpPhysicalComparison ι κ,
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c →
        OpPhysicalHomEquivV2 O1 O2 c c) ∧
      (∀ c1 c2 : OpPhysicalComparison ι κ,
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1 →
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2 →
        OpPhysicalHomEquivV2 O1 O2 c1 c2 →
        OpPhysicalHomEquivV2 O1 O2 c2 c1) ∧
      (∀ c1 c2 c3 : OpPhysicalComparison ι κ,
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1 →
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2 →
        IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c3 →
        OpPhysicalHomEquivV2 O1 O2 c1 c2 →
        OpPhysicalHomEquivV2 O1 O2 c2 c3 →
        OpPhysicalHomEquivV2 O1 O2 c1 c3)))

end ProjectiveTwistorEinsteinGerms.Cards

end
