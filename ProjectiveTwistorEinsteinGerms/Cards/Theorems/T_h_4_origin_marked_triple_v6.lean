module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_triangle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4, lines 4711–4756. Around a marked point of the given open
total operator triple, retain its original associator and compare it
with the one for the three geometric lifts. Each lift comes with its
chosen inverse on larger parents and can be compared there locally
with every old lift of the same geometry. Test the three actual gauges
and all finite jets after passing to the common triangle. -/
def T_h_4_origin_marked_triple_v6 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι) (Ω : Set D), IsOpen Ω → Ω ⊆ s.V →
    ∀ (Λ : D → ℂ) (O : D → IndependentOperatorTuple ι)
      (back : D → ι → ι → F1ZSym → F1ZSym),
      (∀ p ∈ Ω, (O p).UY = s.U p ∧ (O p).OY = s.O p ∧ (O p).phiY = s.phi p ∧
        (O p).alphaY = s.alpha p ∧ (O p).cY = s.c p) →
      (∀ p ∈ Ω, H3OriginAlgebraV4 (Λ p) (O p)) →
      H3PassiveInvertibleEdgesV5 Ω O back →
      ∀ p ∈ Ω, ∀ i j k, IsOpen {x : D × F1PhasePt | x.1 ∈ Ω ∧ x.2 ∈ (O x.1).O3Op i j k} →
      ∀ z ∈ (O p).O3Op i j k,
    let f := fun q => f1ContactSymplect ((O q).phiY i j) ((O q).cY i j)
    let h := fun q => f1ContactSymplect ((O q).phiY i k) ((O q).cY i k)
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
    let retained := fun (u v : ι) (x : F1PhasePt) (Δ : Set D) (A B : Set F1PhasePt)
        (a : D → F1ZSym → F1ZSym) (U : D → F1ZSym) =>
      (∃ T S N Y X l, choice p u v x T S N Y X a l ∧ Δ ⊆ T ∧ A ⊆ X ∧ B ⊆ Y) ∧
      (∀ q ∈ Δ, A ⊆ (O q).OOp u v ∧ B ⊆ (O q).OOp v u) ∧ jets Δ A U
    ∃ a b c U V R Δ W I L Ct, p ∈ Δ ∧ z ∈ W ∧ f p z ∈ I ∧ h p z ∈ L ∧ Δ ⊆ Ω ∧
      H4OriginTriangleV6 O i j k Δ W I L a b c U V R Ct ∧
      retained i j z Δ W I a U ∧ retained j k (f p z) Δ I L b V ∧ retained i k z Δ W L c R

end ProjectiveTwistorEinsteinGerms.Cards
end
