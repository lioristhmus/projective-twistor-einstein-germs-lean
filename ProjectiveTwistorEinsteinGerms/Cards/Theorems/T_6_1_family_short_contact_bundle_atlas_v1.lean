module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_transverse_domain
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Card 14 (Block E-5): Family-uniform convex parent disc, Hausdorff short-flow quotient,
maximal connected integral leaves, and contact + rank-6 tractor bundle atlas

Combines `T_4_2_short_family_graph`, `T_4_2_family_maximal_projected_leaf`,
`T_6_1_family_short_hausdorff_quotient_v1`, `T_6_1_family_short_holomorphic_atlas_v1`, and the
§4.2 contact/bundle/sky evaluation theorems into the exact Conjunct (6) interface of Proposition 6.1.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Topology WithLp
open scoped BigOperators

def T_6_1_family_short_contact_bundle_atlas_v1 : Prop :=
  ∀ (ρ₀ R K T : ℝ), 0 < R → 3 * R ≤ T → R < ρ₀ →
    ∃ (δGraph CGraph rQuot : ℝ),
      0 < δGraph ∧ δGraph ≤ R ∧ 0 ≤ CGraph ∧ (36 * δGraph) * CGraph < 1 / 2 ∧
      0 < rQuot ∧ rQuot ≤ δGraph / 5 ∧ rQuot ≤ T / 32 ∧
      (∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point),
        IsHitFlowData g F γ ρ₀ R K T →
        ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart δGraph c →
          let p := (p1Hat c.1, p1Hat c.2)
          let f := γ (hitBase c w) (canonDir F c w)
          ∃ θ : ℂ → ℂ, θ 0 = 0 ∧ DifferentiableOn ℂ θ (Metric.ball 0 δGraph) ∧
            (∀ u ∈ Metric.ball 0 δGraph, ‖θ u‖ < T / 2 ∧ f (θ u) p = u) ∧
            let G := fun u => (toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)
            (∀ u ∈ Metric.ball 0 δGraph, HasDerivAt G (deriv G u) u ∧
              HasDerivAt (deriv G) (deriv (deriv G) u) u ∧
              1 ≤ ‖deriv G u‖ ∧ ‖deriv (deriv G) u‖ ≤ CGraph ∧ ‖G u‖ ≤ 36 * δGraph) ∧
            ∀ r : ℝ, 0 < r →
              let sub := {u ∈ Metric.ball 0 δGraph | ‖G u‖ < r}
              let lift := fun u => (f (θ u), deriv f (θ u))
              Convex ℝ sub ∧ IsPreconnected (lift '' sub)) ∧
      (∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
        (γ : Point → Point → ℂ → Point)
        (P₀ : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ),
        IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P₀ →
        ∀ r : ℝ, 0 < r → r ≤ rQuot →
          let L := Relation.EqvGen.setoid (shortFlowStep g γ r R K T)
          let Qsp := Quotient L
          let e := Equiv.refl (Bool × Bool)
          let φ := hitTransition F γ T R e
          let sc := hitContactScale F γ T e φ
          IsClosed {b : ShortDirection g r × ShortDirection g r |
            shortFlowRelated g γ r R K T b.1 b.2} ∧
          IsOpenQuotientMap (Quotient.mk L) ∧
          T2Space Qsp ∧
          (∀ x : Point, ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
            let sky := {P : ShortDirection g r | ∃ k : Point, shortRep P x k}
            IsClosedEmbedding (fun P : sky => Quotient.mk L P.val)) ∧
          (∀ P₀' : ShortDirection g r,
            let integral := fun S' : Set (ShortDirection g r) =>
              IsPreconnected S' ∧ ∀ y : S',
                ∃ (V : Set ℂ) (c₀ k₀ : ℂ → Point) (em : V → S'),
                  IsOpen V ∧ IsPreconnected V ∧ Topology.IsOpenEmbedding em ∧ y ∈ Set.range em ∧
                  (∀ t : V, shortRep (em t).val (c₀ t) (k₀ t)) ∧
                  ∀ u ∈ V, AnalyticAt ℂ c₀ u ∧ AnalyticAt ℂ k₀ u ∧
                    ‖(toLp 2 (c₀ u) : EuclideanSpace ℂ Index)‖ < r ∧ k₀ u ≠ 0 ∧
                    metricPair (g (c₀ u)) (k₀ u) (k₀ u) = 0 ∧ deriv c₀ u ≠ 0 ∧
                    (∃ s₀ : ℂ, deriv c₀ u = s₀ • k₀ u) ∧
                    ∃ b₀ : ℂ, deriv k₀ u + christoffelAction g (c₀ u) (deriv c₀ u) (k₀ u) =
                      b₀ • k₀ u
            IsGreatest {S' | P₀' ∈ S' ∧ integral S'}
              {Q' | shortFlowRelated g γ r R K T P₀' Q'}) ∧
          ∃ (c : Qsp → Bool × Bool) (U : Qsp → Set (Fin 5 → ℂ)) (aMap : (A : Qsp) → U A → Qsp),
            let O := fun A B => {w | ∃ hw : w ∈ U A, aMap A ⟨w, hw⟩ ∈ Set.range (aMap B)}
            let ψ' := fun A B => φ (c A) (c B)
            let G := fun A B => tractorTransition F γ P₀ T e φ (c A) (c B)
            (∀ A, IsOpenEmbedding (aMap A) ∧ A ∈ Set.range (aMap A) ∧
              ∀ (w : U A) B, aMap A w = B ↔
                shortChartIncidence g F γ r R K T (c A) w.val B) ∧
            (∀ A B (w : U A) (z : U B), aMap A w = aMap B z ↔
              w.val ∈ O A B ∧ ψ' A B w.val = z.val) ∧
            IsHoloAtlas 5 U O ψ' ∧
            IsHoloContact U O ψ' (fun A => hilbertForm g F e (c A))
              (fun A B => sc (c A) (c B)) ∧
            IsHoloBundle U O ψ' 6 G ∧
            IsBundleQuadForm U O ψ' G tractorChartForm ∧
            IsBundleSectionOn O ψ' G U (tractorI Λ) ∧
            IsAffineLineSubbundle U O ψ' G tractorY (fun A => tractorT e (c A)) ∧
            (∀ A B, ∀ w ∈ O A B, ∃ τ : ℂ,
              canonHitAt F γ T (hitBase (c A) w) (canonDir F (c A) w)
                (c B) (ψ' A B w) (sc (c A) (c B) w)⁻¹ τ ∧
              ∀ u : Fin 6 → ℂ, trFrame (F (hitBase (c B) (ψ' A B w))) ((G A B w).mulVec u) =
                (P₀ (hitBase (c A) w) (canonDir F (c A) w) τ).mulVec
                  (trFrame (F (hitBase (c A) w)) u)) ∧
            ∀ (x : Point), ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
              let Q := skyFamily F γ T R e
              let G₀ := tractorTransition F γ P₀ T e φ
              let E := skyFrame F γ P₀ T R e φ
              let Ltr := skyTransl F γ T R e φ
              let O₀ := fun i j => hitOverlap F γ T R i j
              (∀ k₀ : Fin 6, IsSkyVecSection O₀ φ G₀ (Q x) 0 0 (E x k₀)) ∧
              IsSkyVecSection O₀ φ G₀ (Q x) 1 1 (Ltr x) ∧
              SkyNowhereZero O₀ (Q x) (Ltr x) ∧
              ∀ (a₀ b : Bool) (z : ℂ × ℂ), ∃ q₀ : ShortDirection g r,
                shortRep q₀ x ((F x).mulVec (nullDir (a₀, b) z)) ∧
                shortChartIncidence g F γ r R K T
                  (Q x a₀ b z).1 (Q x a₀ b z).2 (Quotient.mk L q₀) ∧
                ∀ A (w : U A), aMap A w = Quotient.mk L q₀ →
                  atlasCoord φ (Q x a₀ b z) (c A) = w.val ∧
                  LinearIndependent ℂ (fun k₀ => E x k₀ a₀ b z (c A)) ∧
                  (∀ k₀, DifferentiableAt ℂ (fun y : Point × (ℂ × ℂ) =>
                    E y.1 k₀ a₀ b y.2 (c A)) (x, z)) ∧
                  tractorI Λ (c A) w.val = ∑ k₀, trI Λ k₀ • E x k₀ a₀ b z (c A) ∧
                  (∃ t : ℂ, ∑ k₀, trX k₀ • E x k₀ a₀ b z (c A) =
                    tractorY (c A) w.val + t • tractorT e (c A) w.val) ∧
                  ∃ u : ℂ, Ltr x a₀ b z (c A) = u • tractorT e (c A) w.val)

end ProjectiveTwistorEinsteinGerms.Cards
