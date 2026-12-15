module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_recovery_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Metric
open scoped Matrix

/-- One selected transition with its inverse and nested test domains.
The input is on S. The output is restricted to X inside T. -/
structure H3OriginTileV6 (D : Type) where
  W : Set (D × MPt)
  T : Set H3ModQ
  S : Set H3ModQ
  X : Set H3ModQ
  z : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  r : ℝ
  send : (D × MPt) → OpModSec → OpModSec
  back : (D × MPt) → OpModSec → OpModSec

/-- Raw choices on the refined sky. Indices are shared by the support,
the actual operators, the chosen square roots and the transition maps. -/
structure H3OriginAtlasV6 (D ι β E : Type) where
  lab : β → ι
  N : β → H3JointVertexV5 (D × MPt)
  U : β → Set ((D × MPt) × H3ModQ)
  g : β → (D × MPt) → H3ModQ → ℂ
  M : ℕ
  slot : Fin M → β
  angle : Fin M → P1P1Chart
  core : Fin M → Set ((D × MPt) × H3ModQ)
  left : E → β
  right : E → β
  tile : E → H3OriginTileV6 D

variable {D ι β E : Type}

/-- The geometric scalar in the actual two root frames. -/
def H3OriginAtlasV6.symbol (H : H3OriginAtlasV6 D ι β E)
    (O : D → IndependentOperatorTuple ι) (a b : β) (p : D × MPt) (q : H3ModQ) : ℂ :=
  let Y := O p.1
  let s := Y.modPatch (H.lab a)
  Y.rootTrans (H.lab a) (H.lab b) p.2 s.1 s.2 (q 0,q 1) *
    H.g a p q / H.g b p (h3FibreMoveV5 Y (H.lab a) (H.lab b) q)

variable [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- The physical transition on its actual conic images, its root law,
the two inverse tests, and the joint estimates for both directions.
The phase compatibility tests also apply on arbitrarily small windows. -/
def H3OriginAtlasV6.edge (H : H3OriginAtlasV6 D ι β E)
    (O : D → IndependentOperatorTuple ι) (R : ∀ b, H3GeometricRootV4 (O b))
    (G : Set (D × MPt)) (e : E) : Prop :=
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
  let J := H.symbol O a b
  IsOpen Z.W ∧ Z.W ⊆ G ∧ IsOpen Z.T ∧ IsOpen Z.S ∧ IsOpen Z.X ∧ Z.X ⊆ Z.T ∧
  0 < Z.z ∧ 0 < Z.t ∧ 0 < Z.u ∧ 0 < Z.v ∧ 0 < Z.r ∧ Z.r ≤ Z.z ∧ Z.r ≤ Z.t ∧
  (Z.W ×ˢ Z.T ⊆ H.U a) ∧
  MapsTo (fun p => (p.1,χ p.1 p.2)) (Z.W ×ˢ Z.T) (H.U b) ∧
  AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => J p.1 p.2) (Z.W ×ˢ Z.T) ∧
  (∀ p ∈ Z.W,
    let Y := O p.1
    let s := Y.modPatch i
    p ∈ A.W ∧ p ∈ B.W ∧
    (∀ q ∈ Z.T, J p q ≠ 0 ∧
      J p q ^ 2 =
        fderiv ℂ (fun w => χ p w 0) q ![1,0] * fderiv ℂ (fun w => χ p w 1) q ![0,1] -
        fderiv ℂ (fun w => χ p w 0) q ![0,1] * fderiv ℂ (fun w => χ p w 1) q ![1,0] ∧
      Y.totalCanonCocycle i j p.2 s.1 s.2 (q 0,q 1) * (R p.1).squareCoord p.2 i (q 0,q 1) =
        J p q ^ 2 * (R p.1).squareCoord p.2 j (χ p q 0,χ p q 1) * Y.baseCanonFactor i j p.2) ∧
    (∀ y ∈ h1SymbolCone Z.T,
      opModPrincipal 0 (Z.send p opModGen0) y.1 y.2 = J p ![y.1.1,y.1.2]) ∧
    MapsTo (χ p) Z.X Z.S ∧ MapsTo (Φ p) (h3Tube Z.X Z.r Z.r) (h3Tube Z.S Z.u Z.v) ∧
    (∀ d v, opModIsAnalytic d (h1SymbolCone Z.S) v →
      opModEqOn (h1SymbolCone Z.S) (Z.back p (Z.send p v)) v) ∧
    (∀ d v, opModIsAnalytic d (h1SymbolCone Z.T) v →
      opModEqOn (h1SymbolCone Z.X) (Z.send p (Z.back p v)) v) ∧
    ∀ V L z t u v, IsOpen V → V ⊆ Z.T → IsOpen L → L ⊆ Z.S →
      0 < z → z ≤ Z.z → 0 < t → t ≤ Z.t → 0 < u → u ≤ Z.u → 0 < v → v ≤ Z.v →
      MapsTo (χ p) V L → MapsTo (Φ p) (h3Tube V z t) (h3Tube L u v) →
      H3OriginSemilinearV6 A p B p V L z t u v (Ξ p) (Y.phiOp i j) (Z.send p) ∧
      h4IsOpModSemiOn (h3Tube L u v) (h1SymbolCone L) (h1SymbolCone V)
        h4GermStdModAct h4GermStdModAct (fun P => A.up p (Y.phiOp i j (B.down p P))) (Z.send p)) ∧
  (∀ d v, h4JointModuleFamilyV1 Z.W Z.S d v →
    h4JointModuleFamilyV1 Z.W Z.X d (fun p => Z.send p (v p))) ∧
  (∀ d v, h4JointModuleFamilyV1 Z.W Z.T d v →
    h4JointModuleFamilyV1 Z.W Z.S d (fun p => Z.back p (v p))) ∧
  ∀ C, IsOpen C → C ⊆ Z.W → ∀ V L z t u v, IsOpen V → V ⊆ Z.T → IsOpen L → L ⊆ Z.S →
    0 < z → z ≤ Z.z → 0 < t → t ≤ Z.t → 0 < u → u ≤ Z.u → 0 < v → v ≤ Z.v →
    (∀ p ∈ C, MapsTo (χ p) V L) → (∀ p ∈ C, MapsTo (Φ p) (h3Tube V z t) (h3Tube L u v)) →
    ∀ d w, h4JointModuleFamilyV1 C L d w →
      h4JointModuleFamilyV1 C V d (fun p => Z.send p (w p))

/-- The joint triple equation uses the very same three tiles. In
particular the operator on the right is the original C, acting in the
moving coordinates of the left vertex. -/
def H3OriginAtlasV6.triples (H : H3OriginAtlasV6 D ι β E)
    (O : D → IndependentOperatorTuple ι) : Prop :=
  let move := fun a b (p : D × MPt) => h3FibreMoveV5 (O p.1) (H.lab a) (H.lab b)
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
    ∃ (N : Set (D × MPt)) (r s t u : ℝ),
      let U := ball q r
      let V := ball q s
      let T := ball y t
      let S := ball w u
      IsOpen N ∧ p ∈ N ∧ N ⊆ Z.W ∩ F.W ∩ L.W ∧
      0 < r ∧ r ≤ s ∧ 0 < s ∧ 0 < t ∧ 0 < u ∧
      V ⊆ Z.T ∧ V ⊆ F.T ∧ T ⊆ L.T ∧ S ⊆ Z.S ∧
      ∀ μ ∈ N,
        let C := (O μ.1).COp (H.lab i) (H.lab j) (H.lab k)
        MapsTo (move i j μ) V T ∧ MapsTo (move j k μ) T S ∧ MapsTo (move i k μ) V S ∧
        g5IsNormalizedUnitary (h3Tube V s s) ((H.N i).up μ C) ∧
        (∀ x ∈ U, opModPrincipal 0 (F.send μ (L.send μ opModGen0)) (x 0,x 1) 1 =
          H.symbol O i k μ x) ∧
        ∀ d v, opModIsAnalytic d (h1SymbolCone S) v →
          opModEqOn (h1SymbolCone U) (F.send μ (L.send μ v))
            (h3OriginActionV6 (H.N i) μ C (Z.send μ v))

/-- Recover the given simple over the entire cone. Choose the one
scalar at a chart over the calibrated cone point after solving the
root problem. All tiles through an overlap satisfy both squares. -/
def H3OriginAtlasV6.recovery (H : H3OriginAtlasV6 D ι β E)
    (O : D → IndependentOperatorTuple ι) (s : D) : Prop :=
  let p : D × MPt := (s,0)
  let Y := O s
  ∃ (α : Type) (_ : Fintype α) (slot : α → Fin H.M) (A : α → H3FibreWindowV5)
    (Z : α → Set F1QuadricPt) (o : α),
    let l := H.slot ∘ slot
    let lab := H.lab ∘ l
    let U := fun i => f1SkyConeSet ∩ Z i
    let q := fun i z => (h1FrameConePointV1 (Y.modPatch (lab i),false) z).1
    let J := fun i j => H.symbol O (l i) (l j) p
    let ratio := fun i j z =>
      h3FibreRatioV5 Y 0 (lab i) (lab j) (A i) (A j) (J i j) (q i z)
    let solves := fun b : α → ℂ => ∀ i j, ∀ z ∈ U i ∩ U j, b i * ratio i j z = b j
    f1CalibratedConePt ∈ U o ∧
    (∀ i, H3FibreWindowFitsV5 O p (lab i) (H.N (l i)) (A i) ∧
      IsOpen (Z i) ∧ (U i).Nonempty ∧ IsPreconnected (U i) ∧
      ContinuousOn (q i) (U i) ∧ ∀ z ∈ U i, z ∈ f1SkyConeChartDom (Y.modPatch (lab i)) ∧
        q i z ∈ (A i).V ∧ (p,q i z) ∈ H.core (slot i)) ∧
    (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) ∧
    (∀ i j, ∀ z ∈ U i ∩ U j, h3FibreMoveV5 Y (lab i) (lab j) (q i z) = q j z) ∧
    (∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, ratio i j z * ratio j k z = ratio i k z) ∧
    ∀ target : ℂ, target ≠ 0 → ∃ b : α → ℂ,
      b o * Y.coneFrame 0 = target ∧
      (∀ i, b i ≠ 0) ∧ solves b ∧
      (∀ f, solves f → f o * Y.coneFrame 0 = target → f = b) ∧
      (∀ i, H3OriginRecoveryV6 O p (lab i) (H.N (l i)) (A i) (b i)) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, ∀ e, H.left e = l i → H.right e = l j →
        p ∈ (H.tile e).W → q i z ∈ (H.tile e).X →
        ∀ X₀ V₀ : Set H3ModQ, IsOpen X₀ → q i z ∈ X₀ → IsOpen V₀ → q j z ∈ V₀ →
          ∃ X V : Set H3ModQ, IsOpen X ∧ q i z ∈ X ∧ X ⊆ X₀ ∩ (A i).V ∧
            IsOpen V ∧ q j z ∈ V ∧ V ⊆ V₀ ∩ (A j).V ∧
            OpModOvPair Y 0 (lab i) (lab j) (h1SymbolCone V) (h1SymbolCone X) ∧
            OpModOvPair Y 0 (lab j) (lab i) (h1SymbolCone X) (h1SymbolCone V) ∧
            H3OriginDescentSquaresV6 Y 0 (lab i) (lab j) (A i) (A j) (b i) (b j)
              ((H.tile e).send p) X V

/-- A common finite atlas with positive angular and overlap margins.
The same maps are tested at every point in the shaft and on common
neighbourhoods. Central identification uses the original simple. -/
def H3OriginAtlasV6.valid (H : H3OriginAtlasV6 D ι β E)
    (O : D → IndependentOperatorTuple ι) (R : ∀ b, H3GeometricRootV4 (O b))
    (G : Set (D × MPt)) (B : Set D) (r η t : ℝ) : Prop :=
  let shaft := B ×ˢ closedBall (0 : MPt) r
  let meets := fun (γ : P1P1Chart) w (l : Fin H.M) (u : H3ModQ) =>
    P1P1Same γ.1 γ.2 w (H.angle l).1 (H.angle l).2 (u 0,u 1)
  0 < r ∧ 0 < η ∧ 0 < t ∧ shaft ⊆ G ∧
  (∀ a, H3VertexRealizesV5 O (H.lab a) (H.N a) ∧ H3OriginActionLawsV6 (H.N a) ∧
    IsOpen (H.U a) ∧ AnalyticOnNhd ℂ (fun y => H.g a y.1 y.2) (H.U a) ∧
    ∀ y ∈ H.U a, y.1 ∈ G ∧ y.1 ∈ (H.N a).W ∧ y.2 ∈ (H.N a).V ∧
      H.g a y.1 y.2 ≠ 0 ∧
      H.g a y.1 y.2 ^ 2 = (R y.1.1).squareCoord y.1.2 (H.lab a) (y.2 0,y.2 1)) ∧
  (∀ l, IsCompact (H.core l) ∧ ∀ y ∈ H.core l,
    y ∈ H.U (H.slot l) ∧ (O y.1.1).modPatch (H.lab (H.slot l)) = H.angle l) ∧
  (∀ p ∈ shaft, ∀ (γ : P1P1Chart) w, ∃ l, ∃ u : H3ModQ, meets γ w l u ∧
    closedBall (p,u) η ⊆ H.core l) ∧
  (∀ a b, ∀ y ∈ H.core a, ∀ v, (y.1,v) ∈ H.core b →
    meets (H.angle a) (y.2 0,y.2 1) b v → ∃ e,
    H.left e = H.slot a ∧ H.right e = H.slot b ∧
    closedBall y t ⊆ (H.tile e).W ×ˢ (H.tile e).X) ∧
  (∀ e, H.edge O R G e) ∧ H.triples O ∧
  (∀ e f, H.left e = H.left f → H.right e = H.right f →
    let z := H.tile e
    let w := H.tile f
    let move := fun p : D × MPt => h3FibreMoveV5 (O p.1) (H.lab (H.left e)) (H.lab (H.right e))
    ∀ μ₀ ∈ z.W ∩ w.W, ∀ q₀ ∈ z.X ∩ w.X,
    let u := move μ₀ q₀
    ∀ X Y : Set H3ModQ, IsOpen X → q₀ ∈ X → IsOpen Y → u ∈ Y →
    ∃ (N : Set (D × MPt)) (X' Y' : Set H3ModQ),
      IsOpen N ∧ μ₀ ∈ N ∧ N ⊆ z.W ∩ w.W ∧
      IsOpen X' ∧ q₀ ∈ X' ∧ X' ⊆ X ∧ X' ⊆ z.X ∩ w.X ∧
      IsOpen Y' ∧ u ∈ Y' ∧ Y' ⊆ Y ∧ Y' ⊆ z.S ∩ w.S ∧
      ∀ μ ∈ N, MapsTo (move μ) X' Y' ∧
        ∀ d v, opModIsAnalytic d (h1SymbolCone Y') v →
          opModEqOn (h1SymbolCone X') (z.send μ v) (w.send μ v)) ∧
  ∀ b ∈ B, H.recovery O b

end ProjectiveTwistorEinsteinGerms.Cards
end
