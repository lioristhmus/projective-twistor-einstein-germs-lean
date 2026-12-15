module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_genuine_mixed_relative_contact_read_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Keep both local maps and parameter/spatial family restrictions of
the exact chosen action. The pair below has no selection in its proof. -/
structure H4UncenterFamilyOnEdgeV1
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω₀ : Set E) (Us Ut : Set F1PhasePt) (K : E → F1ZSym → F1ZSym)
    (P : E → F1PhasePt → F1PhasePt) : Prop where
  sheaf : ∀ p ∈ Ω₀, f1IsSheafLocalOpMap Us Ut (K p) (P p)
  family : ∀ (Ω : Set E) (N W : Set F1PhasePt) (m : ℤ) (X : E → F1ZSym),
    IsOpen Ω → Ω ⊆ Ω₀ →
    IsOpen N → f1IsConic N → N ⊆ Us →
    IsOpen W → f1IsConic W → W ⊆ Ut →
    (∀ p ∈ Ω, MapsTo (P p) W N) →
    h2FamilyIsAnalytic m Ω N X → h2FamilyIsAnalytic m Ω W (fun p => K p (X p))

/-- Same source-center choice, unchanged k/kInv. Upgrade the known
uncentering of the local sheaf maps by retaining the corresponding
restricted analytic families on those exact same phase windows. -/
def T_h_4c2d_enriched_pair_native_uncenter_family_v1 : Prop :=
  ∀
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω₀ : Set E) (a : H2ContactPt) (Us U0 Ur : Set F1PhasePt)
    (k kInv : E → F1ZSym → F1ZSym) (P Pinv : E → F1PhasePt → F1PhasePt)
    (_hU0 : U0 ⊆ f1ConicSector)
    (_hK : H4UncenterFamilyOnEdgeV1 Ω₀ Us U0 k P)
    (_hKi : H4UncenterFamilyOnEdgeV1 Ω₀ U0 Ur kInv Pinv),
    let aInv : H2ContactPt :=
      (-a.1 - (a.2.2 0 * a.2.1 0 + a.2.2 1 * a.2.1 1), fun i => -a.2.1 i, fun i => -a.2.2 i)
    let Ut := h2ContactTransPhase aInv ⁻¹' U0
    H4UncenterFamilyOnEdgeV1 Ω₀ Us Ut (fun p X => h2ContactTransOpLift aInv (k p X))
      (fun p q => P p (h2ContactTransPhase aInv q)) ∧
    H4UncenterFamilyOnEdgeV1 Ω₀ Ut Ur (fun p X => kInv p (h2ContactTransOpLift a X))
      (fun p q => h2ContactTransPhase a (Pinv p q))

end ProjectiveTwistorEinsteinGerms.Cards
end
