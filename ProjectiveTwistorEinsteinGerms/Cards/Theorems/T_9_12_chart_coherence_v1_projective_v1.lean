module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joined_standards_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.4 and J.6 in the transported presentation. The two arms and the
inner return on the three coordinate sections suffice to exhibit the
literal unit one, including uniqueness on every smaller test. On the
same angular overlap the actual old section can be used before its
standardization. Joint regularity of an old family is read in its
given chart. The comparison with a separate physical leg uses its
own overlap units. -/
def T_9_12_chart_coherence_v1_projective_v1 : Prop :=
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {B Br Ω : Set E} {X J M Z N Nr Zr G : Set F1PhasePt}
      {Hi Φ Gj Hj r : E → F1PhasePt → F1PhasePt}
      {ki φ Aj kj R : E → F1ZSym → F1ZSym},
    h912RechartedEdgeV1 B X J M Z N Hi Φ Gj Hj ki φ Aj kj →
    h912ForwardEdgeV1 Br Nr Zr r R →
    IsOpen Ω → Ω ⊆ B → Ω ⊆ Br → IsOpen G → f1IsConic G → G ⊆ Z →
    let t := h912RechartPhaseV1 Hi Φ Gj
    let A := h912RechartOpV1 ki φ Aj
    (∀ P : E → F1ZSym, f4FamilyIsAnalytic 0 Ω (Z ∩ Nr) P →
      ∀ p ∈ Ω, f1ZEqOn G (A p (R p (P p))) (P p)) →
    let good (Δ : Set E) (U : Set F1PhasePt) :=
      IsOpen Δ ∧ Δ ⊆ Ω ∧ IsOpen U ∧ f1IsConic U ∧ U ⊆ G ∧ ∀ p ∈ Δ, MapsTo (t p) U Zr
    (∀ p ∈ Ω, ∀ q ∈ G, t p q ∈ Zr → ∃ Δ U, p ∈ Δ ∧ q ∈ U ∧ good Δ U) ∧
    ∀ Δ U, good Δ U →
      h912GaugedEdgeV1 Δ X J (N ∩ N) U N Hi Φ Gj Hj t ki φ Aj kj A (fun _ => f1ZOne)) ∧
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {c d : α} {si sj : H1PassivePointV1 k} {qi qj : H3ModQ}
    {Bi Bj : Set (H1PassivePointV1 k)} {Ui Uj : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c si qi Bi Ui)
    (J : Thm912MovingModuleChartV1Projective F d sj qj Bj Uj),
    let P := H1PassiveParameterV1 k
    let z := fun p : P => (p,(0 : MPt))
    let Q := fun p : P => O p.1 p.2
    let i := F.base.rootAtlas.index c
    let j := F.base.rootAtlas.index d
    let tr := fun p => (Q p).tauMod 0 i j
    let std := fun p v => I.iso (z p) (tr p (J.isoInv (z p) v))
    ∀ {Ω Ωi : Set P} {Ti Si Tj X Y : Set H3ModQ}
      {χi χj : P → H3ModQ → H3ModQ} {f g f' g' : P → OpModSec → OpModSec},
    let Yi := h912JoinedDomainV1 Ti χi X
    let Yj := h912JoinedDomainV1 Tj χj Y
    let Fi := fun p => f p ∘ I.iso (z p)
    let Fj := fun p => f' p ∘ J.iso (z p)
    let word := h912JoinedWordV1 f std g'
    h912JoinedChartV1 Ωi Ti Si χi f g → Ω ⊆ Ωi → MapsTo z Ω I.Ω → MapsTo z Ω J.Ω →
    IsOpen X → X ⊆ Metric.ball qi I.rV → X ⊆ Si → IsOpen Y → Y ⊆ Metric.ball qj J.rV →
    (∀ p ∈ Ω, OpModOvPair (Q p) 0 i j (h1SymbolCone Y) (h1SymbolCone X)) →
    h912JoinedOpenV1 Ω Ti χi X →
    h912JoinedEdgeV1 Ω X Y Tj Yi Yj χj f f' g' std →
    (∀ p ∈ Ω, ∀ m v, opModIsAnalytic m (h1SymbolCone Y) v →
      opModIsAnalytic m (h1SymbolCone (Yi p)) (Fi p (tr p v)) ∧
      opModEqOn (h1SymbolCone (Yi p)) (Fi p (tr p v)) (word p (Fj p v))) ∧
    ∀ Δ Z, IsOpen Δ → Δ ⊆ Ω → IsOpen Z → (∀ p ∈ Δ, Z ⊆ Yi p) →
      ∀ m (v : P → OpModSec), (∀ p ∈ Δ, opModIsAnalytic m (h1SymbolCone Y) (v p)) →
      h4JointModuleFamilyV1 Δ Y m (fun p => J.iso (z p) (v p)) →
      h912JoinedEquationV1 Δ Z m (fun p => Fi p (tr p (v p))) (fun p => word p (Fj p (v p)))

end ProjectiveTwistorEinsteinGerms.Cards
end
