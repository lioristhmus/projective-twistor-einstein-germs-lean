module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The fixed π normal-symbol reference preserves the factorial bound uniformly
on compact passive parameter sets and compact phase sets in the actual overlap. -/
def T_h_5_pi_reference_gevrey_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (U V : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
    f4FamilyIsAnalytic m Ω U P →
    (∀ q ∈ V, q.1 2 ≠ 0 ∧ h5PiRefPhase q ∈ U) →
    ∀ (S : Set E) (K : Set F1PhasePt), IsCompact S → S ⊆ Ω → IsCompact K → K ⊆ V →
      ∃ M A : ℝ, f1DropHasUniformGevrey S K (fun μ => f1ToDrop m (h5PiRefOp m (P μ))) M A

end ProjectiveTwistorEinsteinGerms.Cards
end
