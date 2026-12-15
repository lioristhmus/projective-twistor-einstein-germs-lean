module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- H.1, H.4 and J.6. At any retained parameter and any valid original
root and angle, fix a moving standard frame before choosing the mixed
edge. For every edge through this phase, the original module acted on
through its symbol map has the joint standard formula and all its mixed
jets, on a common neighbourhood retaining the entire punctured ray.
Only the symbol input and the module input read in this frame must be
joint families. The operator can depend on the passive parameters alone. -/
def T_9_12_mixed_action_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (c : α) (s₀ : H1PassiveParameterV1 k) (q₀ : H3ModQ),
    let p := fun s : H1PassiveParameterV1 k => (s, (0 : MPt))
    let Q := fun s : H1PassiveParameterV1 k => O s.1 s.2
    let j := F.base.rootAtlas.index c
    let ray := fun s (q : H3ModQ) => h912LegCoordV1 (Q s) j (q 0,q 1)
    let x₀ := f1ContactToPhase (ray s₀ q₀) 1
    s₀ ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R →
    p s₀ ∈ F.base.rootAtlas.X c → q₀ ∈ F.base.rootAtlas.V c →
    ∃ (B₀ : Set (H1PassivePointV1 k)) (U₀ : Set F1PhasePt)
      (I : Thm912MovingModuleChartV1Projective F c (p s₀) q₀ B₀ U₀),
      IsOpen B₀ ∧ p s₀ ∈ B₀ ∧ B₀ ⊆ F.skyParent ∧
      IsOpen U₀ ∧ f1IsConic U₀ ∧ x₀ ∈ U₀ ∧ (∀ u ∈ B₀, U₀ ⊆ (Q u.1).UOp j) ∧
      ∀ {Ω : Set (H1PassiveParameterV1 k)} {S₀ T₀ V₀ D₀ : Set F1PhasePt}
        {G H : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt}
        {A K : H1PassiveParameterV1 k → F1ZSym → F1ZSym},
        h912InverseEdgeV1 Ω S₀ T₀ V₀ D₀ G H A K → s₀ ∈ Ω → x₀ ∈ D₀ →
        let act := fun s => h912RechartActV1 (Q s) 0 j (A s)
        let read := fun (Δ : Set (H1PassiveParameterV1 k)) (Y : Set H3ModQ)
            (z h : ℝ) (M N : Set F1PhasePt) =>
          (∀ s ∈ Δ, h912RechartedModuleV1 (Q s) 0 j (A s) M N (h1SymbolCone Y)) ∧
          ∀ (m d : ℤ) (P : H1PassiveParameterV1 k → F1ZSym) (v : H1PassiveParameterV1 k → OpModSec)
            {B₁ B₂ : Set (H1PassiveParameterV1 k)} {S : Set F1PhasePt} {Z : Set H3ModQ},
            let old := fun s => A s (P s)
            let st := fun s => I.straight (p s) (old s)
            let input := fun s => I.iso (p s) (v s)
            let actual := fun s => I.iso (p s) (act s (P s) (v s))
            let model := fun s => opStdModAct m d (st s) (input s)
            Δ ⊆ B₁ → N ⊆ S → Δ ⊆ B₂ → Y ⊆ Z →
            f4FamilyIsAnalytic m B₁ S P →
            (∀ s ∈ B₂, opModIsAnalytic d (h1SymbolCone Z) (v s)) →
            h4JointModuleFamilyV1 B₂ Z d input →
            f4FamilyIsAnalytic m Δ M old ∧ f4FamilyIsAnalytic m Δ (h3Tube Y z h) st ∧
            (∀ s ∈ Δ, opModEqOn (h1SymbolCone Y) (actual s) (model s)) ∧
            h4JointModuleFamilyV1 Δ Y (m+d) actual ∧ h4JointModuleFamilyV1 Δ Y (m+d) model ∧
            ∀ (l : ℤ) (n : ℕ) (x : H1PassiveParameterV1 k × H3ModPt), x ∈ Δ ×ˢ h3ConeDom Y →
              h5JetEq n x (fun u => actual u.1 l (u.2.1 0,u.2.1 1) u.2.2)
                (fun u => model u.1 l (u.2.1 0,u.2.1 1) u.2.2)
        ∀ (B : Set (H1PassiveParameterV1 k)) (Z : Set H3ModQ) (X S : Set F1PhasePt),
          IsOpen B → s₀ ∈ B → IsOpen Z → q₀ ∈ Z →
          IsOpen X → f1IsConic X → x₀ ∈ X → IsOpen S → f1IsConic S → G s₀ x₀ ∈ S →
          ∃ (Δ : Set (H1PassiveParameterV1 k)) (r z h : ℝ) (M N : Set F1PhasePt),
            let Y := Metric.ball q₀ r
            IsOpen Δ ∧ s₀ ∈ Δ ∧ Δ ⊆ B ∧ Δ ⊆ p ⁻¹' I.Ω ∧ Δ ⊆ Ω ∧
            0 < r ∧ Y ⊆ Z ∧ Y ⊆ Metric.ball q₀ I.rV ∧
            0 < z ∧ z ≤ I.rZ ∧ 0 < h ∧ h ≤ I.rTh ∧
            IsOpen M ∧ f1IsConic M ∧ x₀ ∈ M ∧ M ⊆ X ∧ M ⊆ I.U_rev ∧ M ⊆ D₀ ∧
            IsOpen N ∧ f1IsConic N ∧ G s₀ x₀ ∈ N ∧ N ⊆ S ∧ N ⊆ V₀ ∧
            (∀ s ∈ Δ, MapsTo (I.phi (p s)) (h3Tube Y z h) M) ∧ (∀ s ∈ Δ, MapsTo (G s) M N) ∧
            (∀ s ∈ Δ, ∀ q ∈ Y, ∀ t : ℂ, t ≠ 0 →
              let y := f1ContactToPhase (ray s q) t
              y ∈ M ∧ G s y ∈ N ∧ H s (G s y) = y) ∧
            read Δ Y z h M N ∧
            ∀ Δ' Y' z' h', IsOpen Δ' → Δ' ⊆ Δ → IsOpen Y' → Y' ⊆ Y →
              0 < z' → z' ≤ z → 0 < h' → h' ≤ h → read Δ' Y' z' h' M N

end ProjectiveTwistorEinsteinGerms.Cards
end
