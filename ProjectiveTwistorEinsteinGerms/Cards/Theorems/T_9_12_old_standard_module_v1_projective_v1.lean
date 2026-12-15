module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- The actual transition on two fixed moving charts, over the given
operator word. A single inverse on all paired opens exists, and every
such inverse gives the two semilinear maps and all cancellation laws.
The forward generator reads the given root in its two original frames.
Both comparisons intertwine the original sections on paired opens. -/
def T_9_12_old_standard_module_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c d : α} {s : H1PassivePointV1 k} {q r : H3ModQ}
    {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F d s r Bj Uj)
    {b : β} {σ τ : P1P1Chart}
    {B Ω₀ : Set (H1PassivePointV1 k)} {W₀ Z₀ : Set H3ModQ}
    {P Uo V' W : Set F1PhasePt} {A' : H1PassivePointV1 k → F1ZSym → F1ZSym}
    (Ω : Set (H1PassivePointV1 k)) (p₀ : H1PassivePointV1 k)
    (Vt Vs : Set H3ModQ) (q₀ : H3ModQ) (zt ht zs hs : ℝ)
    {X Y M N : Set F1PhasePt},
    let Q := fun p : H1PassivePointV1 k => O p.1.1 p.1.2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let χ := h912OldAngleV1 σ τ
    let χ' := h912OldAngleV1 τ σ
    let Φ := h912OldPhaseV1 Q i j
    let Ψ := h912OldPhaseV1 Q j i
    let A := h912OldOpV1 Q i j
    let T₀ := h3Tube (Metric.ball q I.rV) I.rZ I.rTh
    let S₀ := h3Tube (Metric.ball r J.rV) J.rZ J.rTh
    let G := h912RechartPhaseV1 I.phi Φ J.phiInv
    let H := h912RechartPhaseV1 J.phi Ψ I.phiInv
    let K := h912RechartOpV1 I.straight A J.straightInv
    let K' := h912RechartOpV1 J.straight A' I.straightInv
    let tr := fun p => (Q p).tauMod p.2 i j
    let Lf := fun p v => I.iso p (tr p (J.isoInv p v))
    let m := fun p => h912OldMarkV1Projective F c d σ τ (p,q₀)
    let Inverse := fun Rv : H1PassivePointV1 k → OpModSec → OpModSec =>
      ∀ p ∈ Ω, ∀ U V, OpModOvPair (Q p) p.2 i j U V → OpModOvPair (Q p) p.2 j i V U →
        (∀ l w, opModIsAnalytic l V w →
          opModIsAnalytic l U (Rv p w) ∧ opModEqOn V (tr p (Rv p w)) w)
    H912OldModuleOverlapV1Projective F c d b σ τ Ω₀ W₀ Z₀ →
    (∀ p ∈ B, Uo ⊆ (Q p).OOp i j) →
    h912InverseEdgeV1 B P Uo V' W Φ Ψ A A' →
    IsOpen Ω → p₀ ∈ Ω → Ω ⊆ Ω₀ → Ω ⊆ B → Ω ⊆ I.Ω → Ω ⊆ J.Ω →
    IsOpen Vt → q₀ ∈ Vt → Vt ⊆ W₀ → Vt ⊆ Metric.ball q I.rV →
    IsOpen Vs → Vs ⊆ Z₀ → Vs ⊆ Metric.ball r J.rV → MapsTo χ Vt Vs →
    0 < zt → zt ≤ I.rZ → 0 < ht → ht ≤ I.rTh →
    0 < zs → zs ≤ J.rZ → 0 < hs → hs ≤ J.rTh →
    h912OldTubesV1 Ω T₀ S₀ (h3Tube Vt zt ht) (h3Tube Vs zs hs) X Y M N
      I.U_rev J.U_rev W V' I.phi I.phiInv J.phi J.phiInv Φ Ψ →
    (∀ p ∈ Ω, ∀ z ∈ Vt, ∃ a : ℂ, a ≠ 0 ∧
      G p (h1ChosenStraighteningAxisV1 z 1) = h1ChosenStraighteningAxisV1 (χ z) a) →
    AnalyticOnNhd ℂ m Ω ∧ (∀ p ∈ Ω, m p ≠ 0) ∧ (∃ Rv, Inverse Rv) ∧
    ∀ Rv, Inverse Rv →
    let Lb := fun p w => J.iso p (Rv p (I.isoInv p w))
    (∀ p ∈ Ω, ∀ R₀ : OpModSec → OpModSec, ∀ l w,
      opModIsAnalytic l (h1SymbolCone W₀) w →
      opModIsAnalytic l (h1SymbolCone Z₀) (R₀ w) →
      opModEqOn (h1SymbolCone W₀) (tr p (R₀ w)) w →
      opModEqOn (h1SymbolCone Z₀) (Rv p w) (R₀ w)) ∧
    (∀ p ∈ Ω, ∀ z ∈ Vt, ∀ t : ℂ, t ≠ 0 →
      opModPrincipal 0 (Lf p opModGen0) (z 0,z 1) t = h912OldMarkV1Projective F c d σ τ (p,z)) ∧
    (∀ p ∈ Ω, ∀ V1 V2, IsOpen V1 → V1 ⊆ Vs → IsOpen V2 → V2 ⊆ Vt →
      MapsTo χ V2 V1 → MapsTo χ' V1 V2 →
      (∀ l v, opModIsAnalytic l (h1SymbolCone V1) v →
        opModEqOn (h1SymbolCone V2) (Lf p (J.iso p v)) (I.iso p (tr p v))) ∧
      ∀ l w, opModIsAnalytic l (h1SymbolCone V2) w →
        opModEqOn (h1SymbolCone V1) (Lb p (I.iso p w)) (J.iso p (Rv p w))) ∧
    ∀ μ ∈ Ω,
      opModPrincipal 0 (Lf μ opModGen0) (q₀ 0,q₀ 1) 1 = m μ ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ Vs → IsOpen V2 → V2 ⊆ Vt →
        0 < rZ1 → rZ1 ≤ zs → 0 < rTh1 → rTh1 ≤ hs →
        0 < rZ2 → rZ2 ≤ zt → 0 < rTh2 → rTh2 ≤ ht →
        MapsTo χ V2 V1 →
        MapsTo (G μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
        h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
          h4GermStdModAct h4GermStdModAct (K μ) (Lf μ)) ∧
      (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
        IsOpen V1 → V1 ⊆ Vs → IsOpen V2 → V2 ⊆ Vt →
        0 < rZ1 → rZ1 ≤ zs → 0 < rTh1 → rTh1 ≤ hs →
        0 < rZ2 → rZ2 ≤ zt → 0 < rTh2 → rTh2 ≤ ht →
        MapsTo χ' V1 V2 →
        MapsTo (H μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
        h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
          h4GermStdModAct h4GermStdModAct (K' μ) (Lb μ)) ∧
      (∀ V1 V2, IsOpen V1 → V1 ⊆ Vs → IsOpen V2 → V2 ⊆ Vt →
        MapsTo χ V2 V1 → MapsTo χ' V1 V2 →
        (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v →
          opModEqOn (h1SymbolCone V1) (Lb μ (Lf μ v)) v) ∧
        ∀ d w, opModIsAnalytic d (h1SymbolCone V2) w →
          opModEqOn (h1SymbolCone V2) (Lf μ (Lb μ w)) w)

end ProjectiveTwistorEinsteinGerms.Cards
end
