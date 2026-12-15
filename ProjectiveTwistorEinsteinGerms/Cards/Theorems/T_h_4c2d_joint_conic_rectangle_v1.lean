module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- An actual homogeneous phase map takes a full conic product
neighbourhood of a prescribed incidence into the prescribed source.
Shrinking the parameter window avoids assuming a uniform rectangle for
all parameters far from the incidence. -/
def T_h_4c2d_joint_conic_rectangle_v1 : Prop :=
  ∀ {E : Type} [TopologicalSpace E] (Ω : Set E) (Vt Vs : Set F1PhasePt)
    (Φ : E → F1PhasePt → F1PhasePt),
    IsOpen Ω → IsOpen Vt → f1IsConic Vt → IsOpen Vs → f1IsConic Vs →
    ContinuousOn (fun x : E × F1PhasePt => Φ x.1 x.2) (Ω ×ˢ Vt) →
    (∀ p ∈ Ω, ∀ q ∈ Vt, ∀ c : ℂ, c ≠ 0 →
       Φ p (q.1,c • q.2) = ((Φ p q).1,c • (Φ p q).2)) →
    ∀ p ∈ Ω, ∀ q ∈ Vt, Φ p q ∈ Vs →
    ∃ (Ω' : Set E) (W : Set F1PhasePt),
      IsOpen Ω' ∧ p ∈ Ω' ∧ Ω' ⊆ Ω ∧
      IsOpen W ∧ f1IsConic W ∧ q ∈ W ∧ W ⊆ Vt ∧
      ∀ s ∈ Ω', MapsTo (Φ s) W Vs

end ProjectiveTwistorEinsteinGerms.Cards
end
