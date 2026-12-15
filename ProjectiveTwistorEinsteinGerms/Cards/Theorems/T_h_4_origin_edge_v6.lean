module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_gauge_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4, lines 4717–4756, one original overlap. Choose an inverse pair
from the passive Darboux contact atlas before specifying any operator.
The pair compares with every old lift on the same geometric charts.
For the original H.3 algebra the Darboux and sector conditions follow
from its own data. Both the comparison and its finite restrictions use
this very choice on common parameter and phase windows. -/
def T_h_4_origin_edge_v6 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι) (Ω : Set D), IsOpen Ω → Ω ⊆ s.V →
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
    ((∀ p ∈ Ω, ∀ i, ∀ y ∈ s.U p i, ∀ v, s.alpha p i y v = p81ContactForm y v) →
      ∀ b ∈ Ω, ∀ i j, ∀ z ∈ f1ConicSector, f1PhaseToContact z ∈ s.O b i j →
        ∃ T S N V W k l, choice b i j z T S N V W k l) ∧
    ∀ (L : D → ℂ) (O : D → IndependentOperatorTuple ι) (back : D → ι → ι → F1ZSym → F1ZSym),
      (∀ p ∈ Ω, (O p).UY = s.U p ∧ (O p).OY = s.O p ∧ (O p).phiY = s.phi p ∧
        (O p).alphaY = s.alpha p ∧ (O p).cY = s.c p) →
      (∀ p ∈ Ω, H3OriginAlgebraV4 (L p) (O p)) →
      H3PassiveInvertibleEdgesV5 Ω O back →
      ∀ b ∈ Ω, ∀ i j, ∀ z ∈ (O b).OOp i j,
        let f := fun p => f1ContactSymplect ((O p).phiY i j) ((O p).cY i j)
        ∃ (Δ : Set D) (A B : Set F1PhasePt) (k : D → F1ZSym → F1ZSym) (U : D → F1ZSym),
          b ∈ Δ ∧ Δ ⊆ Ω ∧ z ∈ A ∧
          (∀ p ∈ Δ, A ⊆ (O p).OOp i j ∧ B ⊆ (O p).OOp j i) ∧
          H4OriginGaugeV6 Δ B A f (fun p => (O p).phiOp i j) k U ∧
          (∃ T S N V W l, choice b i j z T S N V W k l ∧ Δ ⊆ T ∧ A ⊆ W ∧ B ⊆ V) ∧
          jets Δ A U

end ProjectiveTwistorEinsteinGerms.Cards
end
