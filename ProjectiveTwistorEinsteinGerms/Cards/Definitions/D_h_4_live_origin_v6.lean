module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_atlas_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


variable {D ι β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- The original phase map really is the map between these charts,
including the homogeneous lift of the whole moving fibre. -/
def H3OriginAtlasV6.liveEdge (H : H3OriginAtlasV6 D ι β E)
    (O : D → IndependentOperatorTuple ι) (e : E) : Prop :=
  let a := H.left e
  let b := H.right e
  let i := H.lab a
  let j := H.lab b
  let A := H.N a
  let B := H.N b
  let Z := H.tile e
  let χ := fun p : D × MPt => h3FibreMoveV5 (O p.1) i j
  let Ξ := fun p : D × MPt => f1ContactSymplect ((O p.1).phiY i j) ((O p.1).cY i j)
  let Φ := fun p z => B.r p (Ξ p (A.f p z))
  h3Tube Z.T Z.z Z.t ⊆ h3Tube A.V A.z A.θ ∧
  h3Tube Z.S Z.u Z.v ⊆ h3Tube B.V B.z B.θ ∧
  ∀ p ∈ Z.W,
    (∀ x ∈ h3Tube Z.T Z.z Z.t, A.f p x ∈ (O p.1).OOp i j ∧
      Ξ p (A.f p x) = B.f p (Φ p x)) ∧
    ∀ q ∈ Z.T, ∃ l : ℂ, l ≠ 0 ∧ ∀ d : ℂ, d ≠ 0 →
      Φ p (![0,q 0,q 1], ![d,0,0]) = (![0,χ p q 0,χ p q 1], ![l*d,0,0])

/-- For each moving triple one can test every small input germ,
simultaneously in all three chosen charts, without changing the
transition operators or the geometric half-density. -/
def H3OriginAtlasV6.liveTriangles (H : H3OriginAtlasV6 D ι β E)
    (O : D → IndependentOperatorTuple ι) : Prop :=
  let move := fun a b (p : D × MPt) => h3FibreMoveV5 (O p.1) (H.lab a) (H.lab b)
  let phase := fun a b (p : D × MPt) z => (H.N b).r p
    (f1ContactSymplect ((O p.1).phiY (H.lab a) (H.lab b))
      ((O p.1).cY (H.lab a) (H.lab b)) ((H.N a).f p z))
  ∀ e f g, H.left f = H.left e → H.left g = H.right f → H.right g = H.right e →
    let Z := H.tile e
    let F := H.tile f
    let L := H.tile g
    let i := H.left e
    let j := H.right f
    let k := H.right e
    ∀ p ∈ Z.W, p ∈ F.W → p ∈ L.W → ∀ q ∈ Z.X, q ∈ F.X →
    let y := move i j p q
    let w := move i k p q
    y ∈ L.X → move j k p y = w ∧
    ∀ δ : ℝ, 0 < δ →
    ∃ (N : Set (D × MPt)) (r s t u : ℝ),
      let U := ball q r
      let V := ball q s
      let T := ball y t
      let S := ball w u
      IsOpen N ∧ p ∈ N ∧ N ⊆ Z.W ∩ F.W ∩ L.W ∧
      0 < r ∧ r ≤ s ∧ 0 < s ∧ 0 < t ∧ 0 < u ∧
      V ⊆ Z.T ∧ V ⊆ F.T ∧ T ⊆ L.T ∧ S ⊆ Z.S ∧
      T ⊆ F.S ∧ S ⊆ L.S ∧ s ≤ δ ∧ t ≤ δ ∧ u ≤ δ ∧
      s ≤ Z.z ∧ s ≤ Z.t ∧ s ≤ F.z ∧ s ≤ F.t ∧ t ≤ L.z ∧ t ≤ L.t ∧
      t ≤ F.u ∧ t ≤ F.v ∧ u ≤ Z.u ∧ u ≤ Z.v ∧ u ≤ L.u ∧ u ≤ L.v ∧
      ∀ μ ∈ N,
        let C := (O μ.1).COp (H.lab i) (H.lab j) (H.lab k)
        MapsTo (move i j μ) V T ∧ MapsTo (move j k μ) T S ∧ MapsTo (move i k μ) V S ∧
        MapsTo (phase i j μ) (h3Tube V s s) (h3Tube T t t) ∧
        MapsTo (phase j k μ) (h3Tube T t t) (h3Tube S u u) ∧
        MapsTo (phase i k μ) (h3Tube V s s) (h3Tube S u u) ∧
        g5IsNormalizedUnitary (h3Tube V s s) ((H.N i).up μ C) ∧
        (∀ x ∈ U, opModPrincipal 0 (F.send μ (L.send μ opModGen0)) (x 0,x 1) 1 =
          H.symbol O i k μ x) ∧
        ∀ d v, opModIsAnalytic d (h1SymbolCone S) v →
          opModEqOn (h1SymbolCone U) (F.send μ (L.send μ v))
            (h3OriginActionV6 (H.N i) μ C (Z.send μ v))

end ProjectiveTwistorEinsteinGerms.Cards

end
