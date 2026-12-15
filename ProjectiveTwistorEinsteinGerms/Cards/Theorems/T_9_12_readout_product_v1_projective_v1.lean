module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_joined_standards_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6. At a common direction in three open parents take the
specified old readings in X₀ and Y₀. Every lift of the first reading to
the moving chart lies in an open product on which the actual lifted
angle reads all three tags, with the second reading still in Y₀. Both
the product and its sky image respect prescribed neighbourhoods. -/
def T_9_12_readout_product_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a₁ : GenerationInput k} {Tin Rrad : ℝ} {D₀' : ConditionedDiagramData k V E U C}
    {Λ : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a₁ Tin Rrad D₀' Λ O sites)
    (B₀ : Set (H1PassiveParameterV1 k)),
    let P := H1PassiveParameterV1 k
    let Q := fun s : P => O s.1 s.2
    let z := fun s : P => (s,(0 : MPt))
    ∀ {Tag : Type} (label : Tag → α)
      {s : Tag → H1PassivePointV1 k} {r : Tag → H3ModQ}
      {B : Tag → Set (H1PassivePointV1 k)} {M : Tag → Set F1PhasePt}
      (ch : ∀ t, Thm912MovingModuleChartV1Projective F (label t) (s t) (r t) (B t) (M t))
      (Ω : Tag → Set P) (Tg Sg : Tag → Set H3ModQ)
      (χ : Tag → P → H3ModQ → H3ModQ) (f g : Tag → P → OpModSec → OpModSec)
      (Δ : Tag → Set P) (D₃ : Tag → Set F1PhasePt),
    let idx := fun t => F.base.rootAtlas.index (label t)
    let old := fun p t (q : H3ModQ) =>
      let σ := (Q p).modPatch (idx t)
      skySpinChart σ.1 σ.2 (q 0,q 1)
    let ray := fun p t (q : H3ModQ) => f1ContactToPhase (h912LegCoordV1 (Q p) (idx t) (q 0,q 1))
    let valid := fun p θ t (q : H3ModQ) =>
      old p t q = θ ∧ z p ∈ (ch t).Ω ∧ q ∈ Metric.ball (r t) (ch t).rV ∧
      p ∈ Ω t ∧ q ∈ Sg t ∧ p ∈ Δ t ∧ ray p t q 1 ∈ D₃ t
    let dom := fun i => h912JoinedDomainV1 (Tg i) (χ i)
    ∀ (parent : Tag → Set (P × SkySpinPoint)),
    (∀ t, IsOpen (parent t) ∧ ∀ x ∈ parent t, ∃ q, valid x.1 x.2 t q) →
    ∀ (i j k' : Tag) (Ω₀ : Set P) (X₀ Y₀ : Set H3ModQ)
      (p₀ : P) (θ₀ : SkySpinPoint) (qi qj : H3ModQ),
    h912JoinedChartV1 (Ω i) (Tg i) (Sg i) (χ i) (f i) (g i) →
    IsOpen B₀ → p₀ ∈ B₀ → IsOpen Ω₀ → p₀ ∈ Ω₀ →
    IsOpen X₀ → qi ∈ X₀ → IsOpen Y₀ → qj ∈ Y₀ →
    (p₀,θ₀) ∈ parent i → (p₀,θ₀) ∈ parent j → (p₀,θ₀) ∈ parent k' →
    valid p₀ θ₀ i qi → valid p₀ θ₀ j qj →
    (∃ w₀ ∈ Tg i, χ i p₀ w₀ = qi) ∧
    ∀ w₀ ∈ Tg i, χ i p₀ w₀ = qi →
    ∀ N ∈ 𝓝 (p₀,w₀), ∀ R ∈ 𝓝 (p₀,θ₀),
    ∃ (Δ' : Set P) (Z' : Set H3ModQ),
      IsOpen Δ' ∧ p₀ ∈ Δ' ∧ Δ' ⊆ B₀ ∩ Ω₀ ∧ IsOpen Z' ∧ w₀ ∈ Z' ∧ Δ' ×ˢ Z' ⊆ N ∧
      (∀ p ∈ Δ', Z' ⊆ dom i X₀ p) ∧
      (∀ p ∈ Δ', ∀ w ∈ Z',
        (p,old p i (χ i p w)) ∈ R ∩ parent i ∩ parent j ∩ parent k') ∧
      ∀ p ∈ Δ', ∀ w ∈ Z',
        let q := χ i p w
        let θ := old p i q
        valid p θ i q ∧ ∃ r' ∈ Y₀, valid p θ j r' ∧ ∃ u, valid p θ k' u

end ProjectiveTwistorEinsteinGerms.Cards
end
