module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

/-- H.2 and H.4, lines 4717–4731. Choose an inverse pair solely from the
given joint contact germ, in the original (possibly uncentred) coordinates.
The same totalizations both transport symbol families on subwindows and
give a conic pair for the moving-module comparison. The forward phase
maps W into V. The inverse phase need only carry V into the larger U. -/
def T_h_4_contact_chart_pair_v6 : Prop :=
  ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (p : D) (z : F1PhasePt) (Φ Ψ : D → P9Pt → P9Pt) (c : D → P9Pt → ℂ),
    let y := f1PhaseToContact z
    let f := fun b => f1ContactSymplect (Φ b) (c b)
    let g := fun b => f1ContactSymplect (Ψ b) (fun w => (c b (Ψ b w))⁻¹)
    z ∈ f1ConicSector →
    AnalyticAt ℂ (fun x : D × P9Pt => Φ x.1 x.2) (p,y) →
    AnalyticAt ℂ (fun x : D × P9Pt => Ψ x.1 x.2) (p,Φ p y) →
    AnalyticAt ℂ (fun x : D × P9Pt => c x.1 x.2) (p,y) →
    c p y ≠ 0 →
    (∀ᶠ x : D × P9Pt in 𝓝 (p,y), ∀ v,
      p81ContactForm (Φ x.1 x.2) (fderiv ℂ (Φ x.1) x.2 v) = c x.1 x.2 * p81ContactForm x.2 v) →
    (∀ᶠ x : D × P9Pt in 𝓝 (p,y), Ψ x.1 (Φ x.1 x.2) = x.2) →
    (∀ᶠ x : D × P9Pt in 𝓝 (p,Φ p y), Φ x.1 (Ψ x.1 x.2) = x.2) →
    ∃ (Ω : Set D) (S U V W : Set F1PhasePt) (k j : D → F1ZSym → F1ZSym),
      p ∈ Ω ∧ z ∈ W ∧ f p z ∈ V ∧ S ⊆ f1ConicSector ∧ U ⊆ f1ConicSector ∧
      h912InverseEdgeV1 Ω S U V W f g k j ∧
      H3ConicPairV5 Ω W V f g k j ∧
      ∀ b ∈ Ω, ∀ q ∈ V, f b (g b q) = q

end ProjectiveTwistorEinsteinGerms.Cards
end
