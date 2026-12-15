module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_edge_tangent_generator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Homogeneous lift of a contact map in the fixed three-factor Darboux coordinates. -/
def h4CentralContactLiftV1 (J : H2ContactPt → H2ContactPt) (d : H2ContactPt → ℂ) :
    F1PhasePt → F1PhasePt :=
  f1ContactSymplect (h2ToP9Pt ∘ J ∘ p9ToH2Pt) (d ∘ p9ToH2Pt)

/-- The two sheaf maps for one specified fixed central chart and its actual inverse,
restricted to a matched pair of phase windows. -/
structure H4CentralChartQuantizationV1 (J Inv : H2ContactPt → H2ContactPt) (d : H2ContactPt → ℂ)
    (U X : Set F1PhasePt) where
  k : F1ZSym → F1ZSym
  kInv : F1ZSym → F1ZSym
  forward_maps : MapsTo (h4CentralContactLiftV1 J d) U X
  inverse_maps : MapsTo (h4CentralContactLiftV1 Inv (fun y => (d (Inv y))⁻¹)) X U
  left_phase : LeftInvOn (h4CentralContactLiftV1 Inv (fun y => (d (Inv y))⁻¹))
    (h4CentralContactLiftV1 J d) U
  right_phase : LeftInvOn (h4CentralContactLiftV1 J d)
    (h4CentralContactLiftV1 Inv (fun y => (d (Inv y))⁻¹)) X
  forward : f1IsSheafLocalOpMap X U k (h4CentralContactLiftV1 J d)
  inverse : f1IsSheafLocalOpMap U X kInv (h4CentralContactLiftV1 Inv (fun y => (d (Inv y))⁻¹))
  left_op : ∀ U' X', IsOpen U' → f1IsConic U' → U' ⊆ U →
    IsOpen X' → f1IsConic X' → X' ⊆ X →
    MapsTo (h4CentralContactLiftV1 J d) U' X' →
    MapsTo (h4CentralContactLiftV1 Inv (fun y => (d (Inv y))⁻¹)) X' U' →
    ∀ m P, f1ZIsAnalytic m U' P → f1ZEqOn U' (k (kInv P)) P
  right_op : ∀ U' X', IsOpen U' → f1IsConic U' → U' ⊆ U →
    IsOpen X' → f1IsConic X' → X' ⊆ X →
    MapsTo (h4CentralContactLiftV1 J d) U' X' →
    MapsTo (h4CentralContactLiftV1 Inv (fun y => (d (Inv y))⁻¹)) X' U' →
    ∀ m P, f1ZIsAnalytic m X' P → f1ZEqOn X' (kInv (k P)) P

end ProjectiveTwistorEinsteinGerms.Cards
