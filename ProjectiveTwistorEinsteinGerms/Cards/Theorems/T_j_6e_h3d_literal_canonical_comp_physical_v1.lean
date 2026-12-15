module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- The literal composition of the two chosen moving affine arrows is physical on
a uniform neighborhood of the middle mark. The outgoing arrow is chosen before
the neighborhood and the incoming arrow after it. The supplied raw composite
uses the very same base function and specifies its full spin, so that the
metric/differential data are transported literally, while the affine data are
composed directly, without choosing any operator lift or root. -/
def T_j_6e_h3d_literal_canonical_comp_physical_v1 : Prop :=
  ∀ {Λ : ℂ} {κ₂ κ₃ : Type}
    (C₂ : CalibratedAffineTuple κ₂) (C₃ : CalibratedAffineTuple κ₃)
    (g₂ g₃ hN₂ hN₃ : MetricField)
    (ρ₂ R₂ ρ₃ R₃ : ℝ)
    (E₂ E₃ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ φ₃ ψ₃ : Point → Point)
    (hg : CalibratedAffineHom κ₂ κ₃) (Ag : FullSpinGroup.Spin),
    IsCalibratedAffineObject Λ C₂ →
    j6eCalPullbackAdm Λ C₂ g₂ hN₂ R₂ E₂ φ₂ ψ₂ →
    j6eCalPullbackAdm Λ C₃ g₃ hN₃ R₃ E₃ φ₃ ψ₃ →
    ρ₂ ≤ R₂ → ρ₃ ≤ R₃ →
    IsCalibratedAffinePhysicalArrow C₂ C₃ ρ₃ E₃ φ₃ ψ₃ hg Ag →
    ∃ W : Set MPt, IsOpen W ∧ (0 : MPt) ∈ W ∧
      ∀ {κ₁ ι₁ ι₃ : Type}
        (C₁ : CalibratedAffineTuple κ₁)
        (Craw₁ : CalibratedAffineTuple ι₁) (Craw₃ : CalibratedAffineTuple ι₃)
        (hf : CalibratedAffineHom κ₁ κ₂) (hraw : CalibratedAffineHom ι₁ ι₃)
        (Af K : FullSpinGroup.Spin),
        IsCalibratedAffineObject Λ C₁ →
        IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E₂ φ₂ ψ₂ hf Af →
        hf.base 0 ∈ W →
        hraw.base = (fun x => hg.base (hf.base x)) →
        IsCalibratedAffinePhysicalArrow Craw₁ Craw₃ ρ₃ E₃ φ₃ ψ₃ hraw K →
        IsCalibratedAffinePhysicalArrow C₁ C₃ ρ₃ E₃ φ₃ ψ₃ (h4CompAffHom C₂ hf hg) K

end ProjectiveTwistorEinsteinGerms.Cards

end
