module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_retained_endpoint_root_from_bounded_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_designated_path_naturality_at_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The original atlas can also be restricted at a retained site outside
the central neighbourhood if the canonical transition laws hold there
or the actual slits are covered label by label. This test refers only
to the supplied fibre and its finite atlas. -/
def thm912RetainedSiteV2
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {G : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyV1 (α := α) (β := γ) a Tin R D L G sites)
    (p : H1PassiveParameterV1 k) (x : MPt) : Prop :=
  let Q := G p.1 p.2
  (p,x) ∈ F.pointCore ∧
    (h4EndpointCanonicalRootFactorsV1 Q x ∨
      ∀ i (q : H3ModQ), ((q 0,q 1),(1 : ℂ)) ∈ Q.modDom x i →
        ∃ u, F.rootAtlas.index u = i ∧ (p,x) ∈ F.rootAtlas.X u ∧ q ∈ F.rootAtlas.V u)

/-- One retained fibre at each vertex, with possibly different parameter
charts and index sets. Any prescribed original root at zero extends to one
choice of original roots shared by all paths. The normal radii, central
neighbourhoods and edge parents precede the paths. A site in the central
neighbourhood needs no extra test. The optional retained-site alternative
also covers designated images away from this neighbourhood.

The edge parent is tested with a positive buffer in the given physical
representative. Each such parent contains a neighbourhood of zero.
The conclusion retains the actual prefix images, gives a common positive
buffer on a source ball and lifts all four sides with the chosen roots. -/
def Thm912RetainedPathsAtV2
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ (Λ : ℂ) {V : Type} [Fintype V]
    {k : V → ℕ} {ι α γ V₀ E U C₀ : V → Type}
    [∀ v, Fintype (ι v)] [∀ v, Fintype (α v)] [∀ v, Fintype (γ v)]
    [∀ v, Fintype (V₀ v)] [∀ v, Fintype (E v)] [∀ v, Fintype (U v)] [∀ v, Fintype (C₀ v)]
    {a : ∀ v, GenerationInput (k v)} {Tin R : V → ℝ}
    {D : ∀ v, ConditionedDiagramData (k v) (V₀ v) (E v) (U v) (C₀ v)}
    {L : ∀ v, GenerationParam (k v) → ℂ → ℂ}
    {G : ∀ v, GenerationParam (k v) → ℂ → IndependentOperatorTuple (ι v)}
    {sites : ∀ v, Set (H1PassivePointV1 (k v))}
    (F : ∀ v, H1BoundedIndependentFamilyV1 (α := α v) (β := γ v)
      (a v) (Tin v) (R v) (D v) (L v) (G v) (sites v))
    (p : ∀ v, H1PassiveParameterV1 (k v)),
    (∀ v, p v ∈ (a v).retained ×ˢ Metric.closedBall (0 : ℂ) (R v)) →
    (∀ v, L v (p v).1 (p v).2 = Λ) →
    let O := fun v => G v (p v).1 (p v).2
    let C := fun v => opToCalibratedAffine (O v)
    ∃ (hO : ∀ v, IsIndependentOperatorObjectV2 Λ (O v)) (W : V → Set MPt),
      (∀ v, IsOpen (W v) ∧ 0 ∈ W v) ∧
      (∃ root : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (O v) 0,
        ∀ v, h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p v,0) (root v)) ∧
      ∀ (root : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (O v) 0),
        (∀ v, h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p v,0) (root v)) →
        let B := fun v => β Λ (O v) (root v) (hO v)
        let M := fun v => Can Λ (B v).gE (B v).hgE
        let r := fun v => (B v).data.ρ_O
        let Y := fun v => W v ∪ {x | x ∈ (B v).data.W_beta ∧ thm912RetainedSiteV2 (F v) (p v) x}
        let edge := fun u v (h : CalibratedAffineHom (ι u) (ι v)) (A : FullSpinGroup.Spin) =>
          {x | j6ePathParent (C u) (C v) (M u) (M v) (r u) (r v) h A x}
        ∃ (δ : V → ℝ)
          (old : ∀ v x, x ∈ Y v → H4OriginalRootAtEndpointV1 (α := α v) (O v) x),
          (∀ v, 0 < δ v ∧ δ v ≤ r v ∧
            (∀ h0 : (0 : MPt) ∈ Y v, old v 0 h0 = root v) ∧
            (∀ x (hx : x ∈ Y v), (p v,x) ∈ (F v).pointParent ∧
              h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p v,x) (old v x hx)) ∧
            ∃ b > 0, Metric.ball (0 : MPt) b ⊆ W v ∧
              MapsTo (M v).ψ_can (Metric.ball (0 : MPt) b) (Metric.ball (0 : Point) (δ v))) ∧
          (∀ u v (h : CalibratedAffineHom (ι u) (ι v)) (A : FullSpinGroup.Spin),
            IsCalibratedAffinePhysicalArrow (C u) (C v) (r v) (M v).E_can (M v).φ_can (M v).ψ_can h A →
            ∃ b > 0, Metric.ball (0 : MPt) b ⊆ edge u v h A) ∧
          ∀ (n : ℕ) (v : Fin (n+1) → V)
            (h : ∀ i : Fin n, CalibratedAffineHom (ι (v i.castSucc)) (ι (v i.succ)))
            (A : Fin n → FullSpinGroup.Spin),
            let X := j6ePathBase (fun i => (h i).base)
            let P := fun i : Fin n => edge (v i.castSucc) (v i.succ) (h i) (A i)
            (∀ i : Fin n, IsCalibratedAffinePhysicalArrow (C (v i.castSucc)) (C (v i.succ))
              (r (v i.succ)) (M (v i.succ)).E_can (M (v i.succ)).φ_can (M (v i.succ)).ψ_can
              (h i) (A i)) →
            (∀ i : Fin n, ∃ b > 0, Metric.ball (X i.castSucc 0) b ⊆ P i) →
            (∀ i, (X i 0 ∈ W (v i) ∨ thm912RetainedSiteV2 (F (v i)) (p (v i)) (X i 0)) ∧
              (M (v i)).ψ_can (X i 0) ∈ Metric.ball (0 : Point) (δ (v i))) →
            ∃ (H : ∀ i : Fin (n+1), CalibratedAffineHom (ι (v 0)) (ι (v i)))
              (S : Fin (n+1) → FullSpinGroup.Spin),
              J6ePathComposite (fun i => C (v i)) (fun i => M (v i)) (fun i => r (v i)) h A H S ∧
              (∀ i, J6ePathSquare (B (v 0)) (B (v i)) (H i) (S i) ∧
                J6eNormalizedPathLift Λ (O (v 0)) (O (v i)) (r (v i))
                  (M (v i)).E_can (M (v i)).φ_can (M (v i)).ψ_can
                  (root (v 0)) (Y (v i)) (old (v i)) (H i) (S i)) ∧
              ∃ b > 0, ∀ z ∈ Metric.ball (0 : MPt) b,
                (∀ i, (∀ x ∈ Metric.ball (X i z) b, (p (v i),x) ∈ (F (v i)).pointParent) ∧
                  Metric.ball ((M (v i)).ψ_can (X i z)) b ⊆ Metric.ball (0 : Point) (δ (v i))) ∧
                (∀ i : Fin n, Metric.ball (X i.castSucc z) b ⊆ P i)

end ProjectiveTwistorEinsteinGerms.Cards
end
