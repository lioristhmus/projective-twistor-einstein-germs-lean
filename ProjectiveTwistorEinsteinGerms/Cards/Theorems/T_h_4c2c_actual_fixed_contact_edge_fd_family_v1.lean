module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- On actual open conic windows around a marked contact point in centered Darboux
coordinates, the given sheaf-local edge carries finite-dimensional complex families of
analytic symbols with compact-uniform Gevrey-1 estimates. The operator is fixed before
the parameter domain, all filtration bounds, and all input families are chosen. -/
def T_h_4c2c_actual_fixed_contact_edge_fd_family_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Phi PhiInv : H2ContactPt → H2ContactPt) (c : H2ContactPt → ℂ)
    (r : ℝ) (U_src U_tgt : Set F1PhasePt) (φ : F1ZSym → F1ZSym) (t : ℂ),
    let Φ := f1ContactSymplect (fun x => h2ToP9Pt (Phi (p9ToH2Pt x))) (fun x => c (p9ToH2Pt x))
    let Ψ := f1ContactSymplect (fun x => h2ToP9Pt (PhiInv (p9ToH2Pt x)))
      (fun x => (c (PhiInv (p9ToH2Pt x)))⁻¹)
    let q₀ := f1ContactToPhase (h2ToP9Pt 0) t
    0 < r → t ≠ 0 →
    AnalyticOnNhd ℂ Phi (Metric.ball 0 r) →
    AnalyticOnNhd ℂ PhiInv (Metric.ball (Phi 0) r) →
    AnalyticOnNhd ℂ c (Metric.ball 0 r) →
    c 0 ≠ 0 →
    (∀ x ∈ Metric.ball 0 r, ∀ v, h2Alpha (Phi x) (fderiv ℂ Phi x v) = c x * h2Alpha x v) →
    (∀ᶠ x in 𝓝 (0 : H2ContactPt), PhiInv (Phi x) = x) →
    (∀ᶠ x in 𝓝 (Phi 0), Phi (PhiInv x) = x) →
    IsOpen U_src → f1IsConic U_src → IsOpen U_tgt → f1IsConic U_tgt →
    q₀ ∈ U_tgt → Φ q₀ ∈ U_src →
    f1IsSheafLocalOpMap U_src U_tgt φ Φ →
    ∃ V W : Set F1PhasePt,
      IsOpen V ∧ f1IsConic V ∧ IsOpen W ∧ f1IsConic W ∧
      V ⊆ U_src ∧ W ⊆ U_tgt ∧ V ⊆ f1ConicSector ∧ W ⊆ f1ConicSector ∧
      Φ q₀ ∈ V ∧ q₀ ∈ W ∧
      MapsTo Φ W V ∧ MapsTo Ψ V W ∧
      LeftInvOn Ψ Φ W ∧ LeftInvOn Φ Ψ V ∧
      ∀ V' W' : Set F1PhasePt,
        IsOpen V' → f1IsConic V' → V' ⊆ V →
        IsOpen W' → f1IsConic W' → W' ⊆ W → MapsTo Φ W' V' →
        ∀ (D : Set E) (m : ℤ) (P : E → F1ZSym),
          f4FamilyIsAnalytic m D V' P →
          f4FamilyIsAnalytic m D W' (fun a => φ (P a))

end ProjectiveTwistorEinsteinGerms.Cards

end
