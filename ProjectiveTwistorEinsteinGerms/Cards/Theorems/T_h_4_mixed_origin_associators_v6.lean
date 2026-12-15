module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_gauge_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4, second overlap comparison between two given presentations.
The three mixed squares use shared vertical quantizers and the actual
horizontal transitions. Through the marked incidence there is one
product with six conic windows. Both original associators and all
three comparison units are retained. Both products implement the
same action on arbitrary local sections and analytic families in every
order. The products themselves and their adjoints agree in all jets. -/
def T_h_4_mixed_origin_associators_v6 : Prop :=
  ∀ {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (Z : D → IndependentOperatorTuple κ)
    (i j k : ι) (u v w : κ)
    {Λo Λz : D → ℂ} {Bo Bz Δ₁ Δ₂ Δ₃ : Set D}
    {Po Pz A₁ M₁ N₁ S₁ A₂ M₂ N₂ S₂ A₃ M₃ N₃ S₃ : Set F1PhasePt}
    {gi gj gk : D → F1PhasePt → F1PhasePt}
    {ki kj kk : D → F1ZSym → F1ZSym} {U V R : D → F1ZSym},
    let fo := fun a b p => f1ContactSymplect ((O p).phiY a b) ((O p).cY a b)
    let fz := fun a b p => f1ContactSymplect ((Z p).phiY a b) ((Z p).cY a b)
    let φo := fun a b p => (O p).phiOp a b
    let φz := fun a b p => (Z p).phiOp a b
    let square := fun Δ A M N S a b c d g g' h h' T =>
      h912ForwardEdgeV1 Δ M A g h ∧ h912ForwardEdgeV1 Δ S M (fz c d) (φz c d) ∧
      h912ForwardEdgeV1 Δ N A (fo a b) (φo a b) ∧ h912ForwardEdgeV1 Δ S N g' h' ∧
      (∀ p ∈ Δ, ∀ x ∈ A, fz c d p (g p x) = g' p (fo a b p x)) ∧
      H4OriginGaugeV6 Δ S A (fun p x => fz c d p (g p x))
        (fun p P => h p (φz c d p P)) (fun p P => φo a b p (h' p P)) T
    let Co := fun p => (O p).COp i j k
    let Cz := fun p => (Z p).COp u v w
    (∀ p ∈ Bo, H3OriginAlgebraV4 (Λo p) (O p)) →
    (∀ p ∈ Bz, H3OriginAlgebraV4 (Λz p) (Z p)) →
    (∀ p ∈ Bo, Po ⊆ (O p).O3Op i j k) → f4FamilyIsAnalytic 0 Bo Po Co →
    (∀ p ∈ Bz, Pz ⊆ (Z p).O3Op u v w) → f4FamilyIsAnalytic 0 Bz Pz Cz →
    square Δ₁ A₁ M₁ N₁ S₁ i j u v gi gj ki kj U →
    square Δ₂ A₂ M₂ N₂ S₂ j k v w gj gk kj kk V →
    square Δ₃ A₃ M₃ N₃ S₃ i k u w gi gk ki kk R →
    (∀ p ∈ Δ₃, N₃ ⊆ (O p).UOp k) → (∀ p ∈ Δ₃, S₃ ⊆ (Z p).UOp w) →
    ∀ b ∈ Bo, b ∈ Bz → b ∈ Δ₁ → b ∈ Δ₂ → b ∈ Δ₃ →
    ∀ z ∈ Po, gi b z ∈ Pz → z ∈ A₁ → fo i j b z ∈ A₂ → z ∈ A₃ →
    let X := fun p => f1ZProd 0 0 (f1ZProd 0 0 (U p) (φo i j p (V p))) (Co p)
    let Y := fun p => f1ZProd 0 0 (ki p (Cz p)) (R p)
    ∃ Δ A M N S L H,
      b ∈ Δ ∧ z ∈ A ∧ gi b z ∈ M ∧ fo i j b z ∈ N ∧ fz u v b (gi b z) ∈ S ∧
      fo i k b z ∈ L ∧ fz u w b (gi b z) ∈ H ∧
      Δ ⊆ Bo ∩ Bz ∩ Δ₁ ∩ Δ₂ ∩ Δ₃ ∧ A ⊆ Po ∩ A₁ ∩ A₃ ∧ M ⊆ Pz ∩ M₁ ∩ M₃ ∧
      N ⊆ N₁ ∩ A₂ ∧ S ⊆ S₁ ∩ M₂ ∧ L ⊆ N₂ ∩ N₃ ∧ H ⊆ S₂ ∩ S₃ ∧
      square Δ A M N S i j u v gi gj ki kj U ∧
      square Δ N S L H j k v w gj gk kj kk V ∧
      square Δ A M L H i k u w gi gk ki kk R ∧
      (∀ p ∈ Δ, (∀ x ∈ A, fo j k p (fo i j p x) = fo i k p x) ∧
        (∀ x ∈ M, fz v w p (fz u v p x) = fz u w p x)) ∧
      f4FamilyIsAnalytic 0 Δ A Co ∧ f4FamilyIsAnalytic 0 Δ M Cz ∧
      f4FamilyIsAnalytic 0 Δ A (fun p => ki p (Cz p)) ∧
      (∀ p ∈ Δ, g5IsNormalizedUnitary A (Co p) ∧ g5IsNormalizedUnitary M (Cz p) ∧
        g5IsNormalizedUnitary A (ki p (Cz p)) ∧ g5IsNormalizedUnitary A (X p) ∧
        g5IsNormalizedUnitary A (Y p)) ∧
      h912SymbolEquationV1 0 Δ A X Y ∧
      h912SymbolEquationV1 0 Δ A (fun p => f1ZAdjoint 0 (X p)) (fun p => f1ZAdjoint 0 (Y p)) ∧
      let law := fun T => h912GaugeLawV1 Δ H A (fun p x => fz u w p (gi p x))
        (fun p P => ki p (φz u v p (φz v w p P))) (fun p P => φo i k p (kk p P)) T
      law X ∧ law Y

end ProjectiveTwistorEinsteinGerms.Cards
end
