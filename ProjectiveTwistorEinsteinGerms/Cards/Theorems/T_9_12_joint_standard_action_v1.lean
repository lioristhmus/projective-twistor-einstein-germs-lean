module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- G.1, H.4 and J.6. On any open angular tube, the standard action
of joint families of orders m and d is joint of order m+d, including
the compact factorial estimates. The action defined on germs and every
representative agreeing on the entire punctured cone give the same
mixed finite jets as the explicit normal form. -/
def T_9_12_joint_standard_action_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (V : Set H3ModQ) (z h : ℝ) (m d : ℤ)
    (P : E → F1ZSym) (v : E → OpModSec),
    let model := fun p => opStdModAct m d (P p) (v p)
    let agrees := fun w : E → OpModSec =>
      ∀ p ∈ Ω, opModEqOn (h1SymbolCone V) (w p) (model p)
    let regular := fun w : E → OpModSec =>
      h4JointModuleFamilyV1 Ω V (m+d) w ∧
      ∀ (a : ℤ) (n : ℕ) (x : E × H3ModPt), x ∈ Ω ×ˢ h3ConeDom V →
        h5JetEq n x (fun y => w y.1 a (y.2.1 0,y.2.1 1) y.2.2)
          (fun y => model y.1 a (y.2.1 0,y.2.1 1) y.2.2)
    let germ := fun p => h4GermStdModAct (P p) (v p)
    IsOpen V → 0 < z → 0 < h →
    f4FamilyIsAnalytic m Ω (h3Tube V z h) P → h4JointModuleFamilyV1 Ω V d v →
    h4JointModuleFamilyV1 Ω V (m+d) model ∧ agrees germ ∧ regular germ ∧
    ∀ w, agrees w → regular w

end ProjectiveTwistorEinsteinGerms.Cards
end
