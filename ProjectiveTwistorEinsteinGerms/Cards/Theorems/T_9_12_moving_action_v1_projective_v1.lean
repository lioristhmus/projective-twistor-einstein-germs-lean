module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_quantized_beta_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- H.1, H.4 and J.6. In a given moving standard frame, the actual
module action pulled back along the given quantizer has the joint
standard formula in all orders and mixed jets. All compatible restrictions
work. At any common incidence, construct such a restriction inside
prescribed parameter, angular, old and new phase neighbourhoods, keeping
the whole punctured ray. No regularity of the choice of frame as a raw
map on sections is required. -/
def T_9_12_moving_action_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {c : α} {w : Thm912QuantizedWindowV1 k ι}
    {s₀ : H1PassivePointV1 k} {q₀ : H3ModQ} {B₀ : Set (H1PassivePointV1 k)} {U₀ : Set F1PhasePt},
    Thm912ValidQuantizedWindowV1Projective Can β F c w →
    ∀ I : Thm912MovingModuleChartV1Projective F c s₀ q₀ B₀ U₀,
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let pack := @thm912PackPointV1 k
    let G := fun p => thm912WindowPhaseV1 w (pack p)
    let Ψ := fun p => thm912WindowPhaseInvV1 w (pack p)
    let A := fun p => w.kQ (pack p)
    let K := fun p => w.kInv (pack p)
    let act := fun p => h912RechartActV1 (Q p) p.2 i (A p)
    let read := fun (Δ : Set (H1PassivePointV1 k)) (Y : Set H3ModQ)
        (z h : ℝ) (M N : Set F1PhasePt) =>
      (∀ p ∈ Δ, h912RechartedModuleV1 (Q p) p.2 i (A p) M N (h1SymbolCone Y)) ∧
      ∀ (m d : ℤ) (P : H1PassivePointV1 k → F1ZSym) (v : H1PassivePointV1 k → OpModSec)
        {B₁ B₂ : Set (H1PassivePointV1 k)} {S : Set F1PhasePt} {Z : Set H3ModQ},
        let old := fun p => A p (P p)
        let st := fun p => I.straight p (old p)
        let input := fun p => I.iso p (v p)
        let actual := fun p => I.iso p (act p (P p) (v p))
        let model := fun p => opStdModAct m d (st p) (input p)
        Δ ⊆ B₁ → N ⊆ S → Δ ⊆ B₂ → Y ⊆ Z →
        f4FamilyIsAnalytic m B₁ S P →
        (∀ p ∈ B₂, opModIsAnalytic d (h1SymbolCone Z) (v p)) →
        h4JointModuleFamilyV1 B₂ Z d input →
        f4FamilyIsAnalytic m Δ M old ∧ f4FamilyIsAnalytic m Δ (h3Tube Y z h) st ∧
        (∀ p ∈ Δ, opModEqOn (h1SymbolCone Y) (actual p) (model p)) ∧
        h4JointModuleFamilyV1 Δ Y (m+d) actual ∧ h4JointModuleFamilyV1 Δ Y (m+d) model ∧
        ∀ (l : ℤ) (n : ℕ) (x : H1PassivePointV1 k × H3ModPt), x ∈ Δ ×ˢ h3ConeDom Y →
          h5JetEq n x (fun u => actual u.1 l (u.2.1 0,u.2.1 1) u.2.2)
            (fun u => model u.1 l (u.2.1 0,u.2.1 1) u.2.2)
    h912InverseEdgeV1 (pack ⁻¹' w.inner) w.src w.tgt w.rev w.inv G Ψ A K ∧
    (∀ (Δ : Set (H1PassivePointV1 k)) (Y : Set H3ModQ) (z h : ℝ) (M N : Set F1PhasePt),
      IsOpen Δ → Δ ⊆ I.Ω → Δ ⊆ pack ⁻¹' w.inner →
      IsOpen Y → Y ⊆ Metric.ball q₀ I.rV →
      0 < z → z ≤ I.rZ → 0 < h → h ≤ I.rTh →
      IsOpen M → f1IsConic M → M ⊆ I.U_rev → M ⊆ w.tgt →
      IsOpen N → f1IsConic N → N ⊆ w.src →
      (∀ p ∈ Δ, MapsTo (I.phi p) (h3Tube Y z h) M) →
      (∀ p ∈ Δ, MapsTo (G p) M N) → read Δ Y z h M N) ∧
    ∀ (s : H1PassivePointV1 k) (q : H3ModQ) (t : ℂ),
    let x := f1ContactToPhase (thm912WindowRayV1 w s q) t
    (s,q) ∈ thm912WindowDomainV1 w → s ∈ I.Ω → q ∈ Metric.ball q₀ I.rV → t ≠ 0 →
    ∀ (B : Set (H1PassivePointV1 k)) (Z : Set H3ModQ) (X S : Set F1PhasePt),
      IsOpen B → s ∈ B → IsOpen Z → q ∈ Z →
      IsOpen X → f1IsConic X → x ∈ X → IsOpen S → f1IsConic S → G s x ∈ S →
      ∃ (Δ : Set (H1PassivePointV1 k)) (r z h : ℝ) (M N : Set F1PhasePt),
        let Y := Metric.ball q r
        IsOpen Δ ∧ s ∈ Δ ∧ Δ ⊆ B ∧ Δ ⊆ I.Ω ∧ Δ ⊆ pack ⁻¹' w.inner ∧
        0 < r ∧ Y ⊆ Z ∧ Y ⊆ Metric.ball q₀ I.rV ∧ Δ ×ˢ Y ⊆ thm912WindowDomainV1 w ∧
        0 < z ∧ z ≤ I.rZ ∧ 0 < h ∧ h ≤ I.rTh ∧
        IsOpen M ∧ f1IsConic M ∧ x ∈ M ∧ M ⊆ X ∧ M ⊆ I.U_rev ∧ M ⊆ w.inv ∧
        IsOpen N ∧ f1IsConic N ∧ G s x ∈ N ∧ N ⊆ S ∧ N ⊆ w.rev ∧
        (∀ p ∈ Δ, MapsTo (I.phi p) (h3Tube Y z h) M) ∧ (∀ p ∈ Δ, MapsTo (G p) M N) ∧
        (∀ p ∈ Δ, ∀ u ∈ Y, ∀ b : ℂ, b ≠ 0 →
          let y := f1ContactToPhase (thm912WindowRayV1 w p u) b
          y ∈ M ∧ G p y ∈ N ∧ Ψ p (G p y) = y) ∧
        read Δ Y z h M N

end ProjectiveTwistorEinsteinGerms.Cards
end
