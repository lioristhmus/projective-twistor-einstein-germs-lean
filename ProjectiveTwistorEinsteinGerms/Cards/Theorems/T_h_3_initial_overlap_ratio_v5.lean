module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- On any paired angular refinement the original physical module edge,
read in two fixed vertex coordinates, has one nonzero scalar ratio to
the actual transported edge. The narrower tubes need not match exactly.
Both original straightening maps restrict without being chosen anew. -/
def T_h_3_initial_overlap_ratio_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (i j : ι) (a b : H3JointVertexV5 (D × MPt)),
    H3VertexRealizesV5 O i a → H3VertexRealizesV5 O j b → ∀ p ∈ a.W, p ∈ b.W →
    let Y := O p.1
    OpIsLocallyStandardModuleAtV2 Y p.2 →
    let Ξ := f1ContactSymplect (Y.phiY i j) (Y.cY i j)
    f1IsSheafLocalOpMap (Y.UOp j) (Y.OOp i j) (Y.phiOp i j) Ξ →
    ∀ (It Is : Set H3ModQ) (zt zs : ℝ) (ut us : ℂ × ℂ)
      (F G H K Q : OpModSec → OpModSec),
    H1ChosenStraighteningV1 Y p.2 i ut It zt zt (a.f p) (a.up p) F G →
    H1ChosenStraighteningV1 Y p.2 j us Is zs zs (b.f p) (b.up p) H K →
    ∀ (Vt Vs : Set H3ModQ) (rt rs : ℝ) (qt qs : H3ModQ),
    IsOpen Vt → IsPreconnected Vt → qt ∈ Vt → Vt ⊆ It → Vt ⊆ a.V →
    IsOpen Vs → IsPreconnected Vs → qs ∈ Vs → Vs ⊆ Is → Vs ⊆ b.V →
    0 < rt → rt ≤ zt → rt ≤ a.z → rt ≤ a.θ →
    0 < rs → rs ≤ zs → rs ≤ b.z → rs ≤ b.θ →
    let Ws := h1SymbolCone Vs
    let Wt := h1SymbolCone Vt
    OpModOvPair Y p.2 i j Ws Wt → OpModOvPair Y p.2 j i Wt Ws →
    ∀ (Φ : F1PhasePt → F1PhasePt) (χ : H3ModQ → H3ModQ) (L J : H3ModQ → ℂ),
    MapsTo χ Vt Vs → AnalyticOnNhd ℂ Φ (h3Tube Vt rt rt) →
    (∀ w ∈ h3Tube Vt rt rt, ∀ c : ℂ, c ≠ 0 →
        Φ (w.1, c • w.2) = ((Φ w).1, c • (Φ w).2)) →
    (∀ w ∈ h3Tube Vt rt rt, a.f p w ∈ Y.OOp i j ∧ Ξ (a.f p w) = b.f p (Φ w)) →
    (∀ q ∈ Vt, L q ≠ 0 ∧ Φ (h1ChosenStraighteningAxisV1 q 1) =
      h1ChosenStraighteningAxisV1 (χ q) (L q)) →
    let ψ := fun P => a.up p (Y.phiOp i j (b.down p P))
    (∀ (B : Set H3ModQ) (s : ℝ), IsOpen B → B ⊆ Vt → 0 < s → s ≤ rt →
      MapsTo χ B Vs → MapsTo Φ (h3Tube B s s) (h3Tube Vs rs rs) →
      h4IsOpModSemiOn (h3Tube Vs rs rs) Ws (h1SymbolCone B)
        h4GermStdModAct h4GermStdModAct ψ Q) →
    (∀ q ∈ Vt, J q ≠ 0) →
    (∀ w ∈ Wt, opModPrincipal 0 (Q opModGen0) w.1 w.2 = J ![w.1.1,w.1.2]) →
    H1ChosenStraighteningV1 Y p.2 i (qt 0,qt 1) Vt rt rt (a.f p) (a.up p) F G ∧
    H1ChosenStraighteningV1 Y p.2 j (qs 0,qs 1) Vs rs rs (b.f p) (b.up p) H K ∧
    h4IsOpModSemiOn (h3Tube Vs rs rs) Ws Wt h4GermStdModAct h4GermStdModAct ψ Q ∧
    ∃ c : ℂ, c ≠ 0 ∧
      (∀ d v, opModIsAnalytic d Ws v →
        opModEqOn Wt (F (Y.tauMod p.2 i j (K v))) (opModSmul c (Q v))) ∧
      ∀ w ∈ Wt, opModPrincipal 0 (F (Y.tauMod p.2 i j (K opModGen0))) w.1 w.2 =
        c * J ![w.1.1,w.1.2]

end ProjectiveTwistorEinsteinGerms.Cards
end
