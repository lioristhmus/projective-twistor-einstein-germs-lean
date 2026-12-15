module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_gauged_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- H.4 and J.6, second equation for the three given comparison units.
The transported triangle and three gauged edges may have different
parents. The independent triangle is used only on local sections of
order zero, with a fibrewise normalized associator. Obtain a conic
product through the specified point and the comparison on every such
restriction, including mixed jets and the joint regularity of the
independent associator itself. -/
def T_9_12_gauged_triangle_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω B₁ B₂ B₃ A₁ A₂ A₃ : Set E}
    {T Z X₁ J₁ S₁ G₁ N₁ X₂ J₂ S₂ G₂ N₂ X₃ J₃ S₃ G₃ N₃
     L₁ D₁ L₂ D₂ L₃ D₃ : Set F1PhasePt}
    {Ψi Ψj Ψl Φij Φjl Φil Gj Gl χ η ξ : E → F1PhasePt → F1PhasePt}
    {ki kj kl Aj Al φij φjl φil a b c : E → F1ZSym → F1ZSym}
    {Cs Ct Uij Ujl Uil : E → F1ZSym},
    h912RechartedTriangleLawsV1 Ω T Z (h912RechartPhaseV1 Ψi Φil Gl)
      (h912RechartOpV1 ki φij Aj) (h912RechartOpV1 kj φjl Al)
      (h912RechartOpV1 ki φil Al) ki Cs →
    h912GaugedEdgeV1 B₁ X₁ J₁ S₁ G₁ N₁ Ψi Φij Gj Ψj χ ki φij Aj kj a Uij →
    h912GaugedEdgeV1 B₂ X₂ J₂ S₂ G₂ N₂ Ψj Φjl Gl Ψl η kj φjl Al kl b Ujl →
    h912GaugedEdgeV1 B₃ X₃ J₃ S₃ G₃ N₃ Ψi Φil Gl Ψl ξ ki φil Al kl c Uil →
    h912ForwardEdgeV1 A₁ L₁ D₁ χ a →
    h912ForwardEdgeV1 A₂ L₂ D₂ η b →
    h912ForwardEdgeV1 A₃ L₃ D₃ ξ c →
    ∀ (B : Set E) (D N L : Set F1PhasePt),
    IsOpen B → IsOpen D → f1IsConic D → IsOpen N → f1IsConic N → IsOpen L → f1IsConic L →
    B ⊆ Ω → B ⊆ B₁ → B ⊆ B₂ → B ⊆ B₃ → B ⊆ A₁ → B ⊆ A₂ → B ⊆ A₃ →
    D ⊆ Z → D ⊆ G₁ → D ⊆ G₃ → D ⊆ D₁ → D ⊆ D₃ →
    N ⊆ S₁ → N ⊆ G₂ → N ⊆ L₁ → N ⊆ D₂ →
    L ⊆ T → L ⊆ S₂ → L ⊆ S₃ → L ⊆ L₂ → L ⊆ L₃ →
    (∀ p ∈ B, ∀ z ∈ D,
      η p (χ p z) = ξ p z ∧ h912RechartPhaseV1 Ψi Φil Gl p z = ξ p z) →
    (∀ p ∈ B, g5IsNormalizedUnitary D (Ct p)) →
    (∀ p ∈ B, ∀ V W, IsOpen V → f1IsConic V → V ⊆ L →
      IsOpen W → f1IsConic W → W ⊆ D → MapsTo (ξ p) W V →
      ∀ P, f1ZIsAnalytic 0 V P → f1ZEqOn W (a p (b p P)) (g5Ad (Ct p) 0 (c p P))) →
    ∀ p₀ ∈ B, ∀ z₀ ∈ D, χ p₀ z₀ ∈ N → ξ p₀ z₀ ∈ L →
    let window (Δ : Set E) (W I : Set F1PhasePt) :=
      IsOpen Δ ∧ Δ ⊆ B ∧ IsOpen W ∧ f1IsConic W ∧ W ⊆ D ∧
      IsOpen I ∧ f1IsConic I ∧ I ⊆ N ∧
      ∀ p ∈ Δ, MapsTo (χ p) W I ∧ MapsTo (η p) I L ∧ MapsTo (ξ p) W L
    let M := fun p => f1ZProd 0 0 (Uij p) (a p (Ujl p))
    let X := fun p => f1ZProd 0 0 (M p) (Ct p)
    let Y := fun p => f1ZProd 0 0 (ki p (Cs p)) (Uil p)
    (∃ Δ W I, p₀ ∈ Δ ∧ z₀ ∈ W ∧ χ p₀ z₀ ∈ I ∧ window Δ W I) ∧
    ∀ Δ W I, window Δ W I →
      (∀ p ∈ Δ, g5IsNormalizedUnitary W (X p) ∧ g5IsNormalizedUnitary W (Y p)) ∧
      h912SymbolEquationV1 0 Δ W X Y ∧
      h912SymbolEquationV1 0 Δ W (fun p => f1ZAdjoint 0 (X p)) (fun p => f1ZAdjoint 0 (Y p)) ∧
      h912SymbolEquationV1 0 Δ W Ct (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (M p)) (Y p)) ∧
      f4FamilyIsAnalytic 0 Δ W (fun p => f1ZAdjoint 0 (Ct p))

end ProjectiveTwistorEinsteinGerms.Cards
end
