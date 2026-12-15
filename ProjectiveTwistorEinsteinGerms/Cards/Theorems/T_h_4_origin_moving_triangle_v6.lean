module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_live_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_side_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_triangle_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- H.4 on moving triples. The old transition functions and the
quantizers are fixed *before* choosing the common neighbourhoods.
The comparison acts on all small sections and on analytic families,
including their mixed jets. -/
def T_h_4_origin_moving_triangle_v6 : Prop :=
  ∀ {D ι β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (R : ∀ d, H3GeometricRootV4 (O d))
    (G : Set (D × MPt)) (H : H3OriginAtlasV6 D ι β E),
    (∀ i, H3VertexRealizesV5 O (H.lab i) (H.N i) ∧ H3OriginActionLawsV6 (H.N i)) →
    (∀ e, H.edge O R G e) → (∀ e, H.liveEdge O e) → H.liveTriangles O →
    ∀ e f g, H.left f = H.left e → H.left g = H.right f → H.right g = H.right e →
    let i := H.left e
    let j := H.right f
    let k := H.right e
    let M := fun x y (p : D × MPt) => h3FibreMoveV5 (O p.1) (H.lab x) (H.lab y)
    let F := fun x y t => f1ContactSymplect ((O t).phiY (H.lab x) (H.lab y))
      ((O t).cY (H.lab x) (H.lab y))
    let A := fun x y t => (O t).phiOp (H.lab x) (H.lab y)
    ∀ p ∈ (H.tile e).W, p ∈ (H.tile f).W → p ∈ (H.tile g).W →
    ∀ q ∈ (H.tile e).X, q ∈ (H.tile f).X →
    let y := M i j p q
    let w := M i k p q
    let z := (H.N i).f p (![0,q 0,q 1], ![1,0,0])
    y ∈ (H.tile g).X →
    ∀ Ω W I L a b c U V R' Ct, p.1 ∈ Ω → z ∈ W → F i j p.1 z ∈ I → F i k p.1 z ∈ L →
    H4OriginTriangleV6 O (H.lab i) (H.lab j) (H.lab k) Ω W I L a b c U V R' Ct →
    M j k p y = w ∧
    ∀ δ : ℝ, 0 < δ → ∃ (N : Set (D × MPt)) (r t u : ℝ),
      let X := ball q r
      let Y := ball y t
      let Z := ball w u
      let T := (H.tile f).send
      let B := (H.tile g).send
      let J := (H.tile e).send
      let K := fun d => (O d).COp (H.lab i) (H.lab j) (H.lab k)
      let act := h3OriginActionV6 (H.N i)
      let T' := h4OriginTwistV6 (H.N i) U T
      let B' := h4OriginTwistV6 (H.N j) V B
      let J' := h4OriginTwistV6 (H.N i) R' J
      IsOpen N ∧ p ∈ N ∧ N ⊆ (H.tile e).W ∩ (H.tile f).W ∩ (H.tile g).W ∧
      0 < r ∧ 0 < t ∧ 0 < u ∧ r ≤ δ ∧ t ≤ δ ∧ u ≤ δ ∧
      (∀ m ∈ N, m.1 ∈ Ω ∧ MapsTo ((H.N i).f m) (h3Tube X r r) W ∧
        MapsTo ((H.N j).f m) (h3Tube Y t t) I ∧ MapsTo ((H.N k).f m) (h3Tube Z u u) L ∧
        MapsTo (M i j m) X Y ∧ MapsTo (M j k m) Y Z ∧ MapsTo (M i k m) X Z) ∧
      H4OriginSideV6 (H.N i) (H.N j) N X Y r t (F i j) (A i j) a U T ∧
      H4OriginSideV6 (H.N j) (H.N k) N Y Z t u (F j k) (A j k) b V B ∧
      H4OriginSideV6 (H.N i) (H.N k) N X Z r u (F i k) (A i k) c R' J ∧
      (∀ m ∈ N, ∀ d v, opModIsAnalytic d (h1SymbolCone Z) v →
        opModEqOn (h1SymbolCone X) (T m (B m v)) (act m (K m.1) (J m v)) ∧
        opModEqOn (h1SymbolCone X) (T' m (B' m v)) (act m (Ct m.1) (J' m v))) ∧
      ∀ d v, h4JointModuleFamilyV1 N Z d v →
        H4OriginModuleEquationV6 N X d (fun m => T m (B m (v m)))
          (fun m => act m (K m.1) (J m (v m))) ∧
        H4OriginModuleEquationV6 N X d (fun m => T' m (B' m (v m)))
          (fun m => act m (Ct m.1) (J' m (v m)))

end ProjectiveTwistorEinsteinGerms.Cards

end
