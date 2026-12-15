module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_live_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_side_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_triangle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- The retained moving comparison, written in common old contact
coordinates. The labels may repeat. The marked triple retains the
originally chosen inverses, directions, and sections, on its own
buffered parent. Only the two module transition systems differ.
The new operator arrows are chosen on the contact side before the
old arrows enter the comparison (the universal clause in choice). -/
def H4OriginCoverV6 {D ι β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (s : RelativeContactSeed D ι) (Ω : Set D) (O : D → IndependentOperatorTuple ι)
    (H : H3OriginAtlasV6 D ι β E) : Prop :=
    let meets := fun l m (q w : H3ModQ) =>
      P1P1Same (H.angle l).1 (H.angle l).2 (q 0,q 1) (H.angle m).1 (H.angle m).2 (w 0,w 1)
    let pair := fun l m => {y | y ∈ H.core l ∧ ∃ w, (y.1,w) ∈ H.core m ∧ meets l m y.2 w}
    let K := fun l m n => pair l m ∩ pair l n
    let M := fun x y (p : D × MPt) => h3FibreMoveV5 (O p.1) (H.lab x) (H.lab y)
    let F := fun x y t => f1ContactSymplect ((O t).phiY (H.lab x) (H.lab y))
      ((O t).cY (H.lab x) (H.lab y))
    let A := fun x y t => (O t).phiOp (H.lab x) (H.lab y)
    let jets := fun (Δ : Set D) (A : Set F1PhasePt) (U : D → F1ZSym) =>
      h912SymbolEquationV1 0 Δ A (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (U p)) (U p))
        (fun _ => f1ZOne) ∧
      h912SymbolEquationV1 0 Δ A (fun p => f1ZProd 0 0 (U p) (f1ZAdjoint 0 (U p)))
        (fun _ => f1ZOne) ∧
      ∀ L G, IsOpen L → L ⊆ Δ → IsOpen G → f1IsConic G → G ⊆ A →
        ∀ Q : D → F1ZSym, (∀ p ∈ L, f1ZEqOn G (Q p) (U p)) →
          h912SymbolEquationV1 0 L G U Q ∧ h912SymbolEquationV1 0 L G
            (fun p => f1ZAdjoint 0 (U p)) (fun p => f1ZAdjoint 0 (Q p))
    let choice := fun (b : D) (i j : ι) (z : F1PhasePt) (T : Set D)
        (S N V W : Set F1PhasePt) (k l : D → F1ZSym → F1ZSym) =>
      let f := fun p => f1ContactSymplect (s.phi p i j) (s.c p i j)
      let g := fun p => f1ContactSymplect (s.phi p j i) (fun w => (s.c p i j (s.phi p j i w))⁻¹)
      b ∈ T ∧ T ⊆ Ω ∧ z ∈ W ∧ f b z ∈ V ∧ S ⊆ f1ConicSector ∧ N ⊆ f1ConicSector ∧
      h912InverseEdgeV1 T S N V W f g k l ∧ H3ConicPairV5 T W V f g k l ∧
      (∀ p ∈ T, ∀ q ∈ V, f p (g p q) = q) ∧
      ∀ (O : D → IndependentOperatorTuple ι) (back : D → ι → ι → F1ZSym → F1ZSym),
        (∀ p ∈ Ω, (O p).phiY = s.phi p ∧ (O p).cY = s.c p) →
        H3PassiveInvertibleEdgesV5 Ω O back → z ∈ (O b).OOp i j →
        let F := fun p => f1ContactSymplect ((O p).phiY i j) ((O p).cY i j)
        ∃ (Δ : Set D) (A B : Set F1PhasePt) (U : D → F1ZSym),
          b ∈ Δ ∧ Δ ⊆ T ∧ z ∈ A ∧ A ⊆ W ∧ B ⊆ V ∧
          (∀ p ∈ Δ, A ⊆ (O p).OOp i j ∧ B ⊆ (O p).OOp j i) ∧
          H4OriginGaugeV6 Δ B A F (fun p => (O p).phiOp i j) k U ∧ jets Δ A U
    let retained := fun (p : D) (u v : ι) (x : F1PhasePt) (Δ : Set D) (A B : Set F1PhasePt)
        (a : D → F1ZSym → F1ZSym) (U : D → F1ZSym) =>
      (∃ T S N Y X l, choice p u v x T S N Y X a l ∧ Δ ⊆ T ∧ A ⊆ X ∧ B ⊆ Y) ∧
      (∀ q ∈ Δ, A ⊆ (O q).OOp u v ∧ B ⊆ (O q).OOp v u) ∧ jets Δ A U

    let fits := fun (l m n : Fin H.M) (δ : ℝ) (window : Set ((D × MPt) × H3ModQ)) =>
      ∃ x ∈ K l m n, ∃ e f g,
        H.left e = H.slot l ∧ H.right e = H.slot n ∧ H.left f = H.slot l ∧
        H.right f = H.slot m ∧ H.left g = H.slot m ∧ H.right g = H.slot n ∧
        let p := x.1
        let q := x.2
        let i := H.left e
        let j := H.right f
        let k := H.right e
        let y := M i j p q
        let w := M i k p q
        let z := (H.N i).f p (![0,q 0,q 1], ![1,0,0])
        (p,y) ∈ H.core m ∧ (p,w) ∈ H.core n ∧ M j k p y = w ∧
        ∃ a b c U V R' Δ W I L Ct,
          p.1 ∈ Δ ∧ z ∈ W ∧ F i j p.1 z ∈ I ∧ F i k p.1 z ∈ L ∧ Δ ⊆ Ω ∧
          H4OriginTriangleV6 O (H.lab i) (H.lab j) (H.lab k) Δ W I L a b c U V R' Ct ∧
          retained p.1 (H.lab i) (H.lab j) z Δ W I a U ∧
          retained p.1 (H.lab j) (H.lab k) (F i j p.1 z) Δ I L b V ∧
          retained p.1 (H.lab i) (H.lab k) z Δ W L c R' ∧
          ∃ (N : Set (D × MPt)) (r t u : ℝ), window = N ×ˢ ball q r ∧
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
            (∀ m ∈ N, m.1 ∈ Δ ∧ MapsTo ((H.N i).f m) (h3Tube X r r) W ∧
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

    ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ l m n, ∃ pools : Finset (Set ((D × MPt) × H3ModQ)),
      (∀ window ∈ pools, IsOpen window ∧ fits l m n δ window) ∧
      ∀ x ∈ K l m n, ∃ window ∈ pools, closedBall x ρ ⊆ window

end ProjectiveTwistorEinsteinGerms.Cards

end
