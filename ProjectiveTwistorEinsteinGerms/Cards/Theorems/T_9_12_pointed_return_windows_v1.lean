module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_operator_comparison_windows_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- Start at a prescribed phase point in G. The two paths read the same
classical map on G. Their single edges transport analytic families and
the two reference edges have local inverses. Form a return window through
the point, keeping the given outer symbol source and both intermediate
images. Further open restrictions are allowed on the parameter and the
inner target. The identity edge handles a missing step on either path. -/
def T_9_12_pointed_return_windows_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E],
  (∀ (B : Set E) (S : Set F1PhasePt), IsOpen B → IsOpen S → f1IsConic S →
    h912InverseEdgeV1 B S S S S (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => id)) ∧
  ∀ {B : Set E} {Ss Us Si Ui S Uj Vj Wj St Ut Vt Wt : Set F1PhasePt}
    {s i j t j' t' : E → F1PhasePt → F1PhasePt}
    {φs ki kj φt kjInv φtInv : E → F1ZSym → F1ZSym},
    h912ForwardEdgeV1 B Ss Us s φs →
    h912ForwardEdgeV1 B Si Ui i ki →
    h912InverseEdgeV1 B S Uj Vj Wj j j' kj kjInv →
    h912InverseEdgeV1 B St Ut Vt Wt t t' φt φtInv →
    ∀ (G : Set F1PhasePt), IsOpen G → f1IsConic G → G ⊆ f1ConicSector →
      (∀ p ∈ B, ∀ q ∈ G, s p (i p q) = j p (t p q)) →
      ∀ p₀ ∈ B, ∀ q₀ ∈ G, q₀ ∈ Ui → i p₀ q₀ ∈ Us → q₀ ∈ Wt → t p₀ q₀ ∈ Wj →
      ∃ (Ω : Set E) (U : Set F1PhasePt),
        IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ IsOpen U ∧ f1IsConic U ∧ q₀ ∈ U ∧ U ⊆ G ∧
        (∀ p ∈ Ω, MapsTo (i p) U Us ∧ MapsTo (t p) U Wj ∧
          MapsTo (fun q => j p (t p q)) U S) ∧
        ∀ (Δ : Set E) (D : Set F1PhasePt), IsOpen Δ → Δ ⊆ Ω →
          IsOpen D → f1IsConic D → D ⊆ U →
          h912ReturnWindowsV1 Δ S D (fun p q => j p (t p q)) φs φt ki kj

end ProjectiveTwistorEinsteinGerms.Cards
end
