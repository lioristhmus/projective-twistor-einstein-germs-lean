module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_operator_comparison_windows_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Transition of symbols from the new chart j to the new chart i.
A transports back to the old chart j, k transports out of the old chart i. -/
def h912RechartOpV1 (k φ A : E → F1ZSym → F1ZSym) : E → F1ZSym → F1ZSym :=
  fun p P => k p (φ p (A p P))

/-- The phase of the recharted transition, read in the opposite direction. -/
def h912RechartPhaseV1 (Ψ Φ G : E → F1PhasePt → F1PhasePt) : E → F1PhasePt → F1PhasePt :=
  fun p q => G p (Φ p (Ψ p q))

/-- H.4 and J.6, first equation in transported coordinates (unit one).
X is the old j symbol source and J its inner window for cancellation.
M lies in the old i overlap. Z and N are the new i and j windows.
The formula applies also to sections defined only on smaller sources.
Existence of these windows through prescribed points is a separate assertion. -/
structure h912RechartedEdgeV1 (Ω : Set E) (X J M Z N : Set F1PhasePt)
    (Ψi Φ Gj Ψj : E → F1PhasePt → F1PhasePt)
    (ki φ Aj kj : E → F1ZSym → F1ZSym) : Prop where
  sub : J ⊆ X
  old : h912ForwardEdgeV1 Ω J M Φ φ
  outI : h912ForwardEdgeV1 Ω M Z Ψi ki
  backJ : h912ForwardEdgeV1 Ω N J Gj Aj
  outJ : h912ForwardEdgeV1 Ω X N Ψj kj
  transition : h912ForwardEdgeV1 Ω N Z (h912RechartPhaseV1 Ψi Φ Gj) (h912RechartOpV1 ki φ Aj)
  phaseAnalytic : AnalyticOnNhd ℂ
    (fun u : E × F1PhasePt => h912RechartPhaseV1 Ψi Φ Gj u.1 u.2) (Ω ×ˢ Z)
  phaseEq : ∀ p ∈ Ω, ∀ q ∈ Z, Ψj p (h912RechartPhaseV1 Ψi Φ Gj p q) = Φ p (Ψi p q)
  left : h912ForwardEdgeV1 Ω X Z (fun p q => Φ p (Ψi p q)) (fun p P => ki p (φ p P))
  right : h912ForwardEdgeV1 Ω X Z (fun p q => Ψj p (h912RechartPhaseV1 Ψi Φ Gj p q))
    (fun p P => h912RechartOpV1 ki φ Aj p (kj p P))
  sections : ∀ p ∈ Ω, ∀ S U, IsOpen S → f1IsConic S → S ⊆ X →
    IsOpen U → f1IsConic U → U ⊆ Z → MapsTo (fun q => Φ p (Ψi p q)) U S →
    ∀ m P, f1ZIsAnalytic m S P →
      f1ZEqOn U (ki p (φ p P)) (h912RechartOpV1 ki φ Aj p (kj p P))
  families : ∀ Δ S U, IsOpen Δ → Δ ⊆ Ω → IsOpen S → f1IsConic S → S ⊆ X →
    IsOpen U → f1IsConic U → U ⊆ Z → (∀ p ∈ Δ, MapsTo (fun q => Φ p (Ψi p q)) U S) →
    ∀ m P, f4FamilyIsAnalytic m Δ S P →
      h912SymbolEquationV1 m Δ U (fun p => ki p (φ p (P p)))
        (fun p => h912RechartOpV1 ki φ Aj p (kj p (P p)))

end ProjectiveTwistorEinsteinGerms.Cards
end
