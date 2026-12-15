module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H4e2: moving physical arrows composed with fixed-mark comparisons whose base is
not the identity.
(1) Right composition with a comparison `h₂ : C₂ → C₂'` whose base is a fixed-mark isometry
`g → g'` carries a physical arrow into `C₂` (chart of `g`) to a physical arrow into `C₂'` read in
the chart of `g'`, on a uniform small ball, with `ψ' (h₂.base (h.base 0)) = ψ (h.base 0)`.
(2) Left composition with an arbitrary fixed-mark comparison preserves physicality in the same
chart and the base point.
(3) Enlarging or shrinking the radius only requires the base point to stay in the ball. -/
def T_j_6e_h4e2_eta_physical_comp_v1 : Prop :=
  (∀ (Λ : ℂ) {ι₂ κ₂ : Type} (C₂ : CalibratedAffineTuple ι₂) (C₂' : CalibratedAffineTuple κ₂)
      (g g' hN hN' : MetricField) (ρ ρ' : ℝ) (E E' : Point → Matrix Index Index ℂ)
      (φ ψ φ' ψ' : Point → Point) (h₂ : CalibratedAffineHom ι₂ κ₂),
    IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ g' →
    IsCalibratedAffineObject Λ C₂ → IsCalibratedAffineObject Λ C₂' →
    j6eCalPullbackAdm Λ C₂ g hN ρ E φ ψ → j6eCalPullbackAdm Λ C₂' g' hN' ρ' E' φ' ψ' →
    0 < ρ → 0 < ρ' →
    IsCalibratedAffineComparison C₂ C₂' h₂ →
    IsFixedMarkIsometryVia h₂.base g g' →
    ∃ δ > 0, δ ≤ ρ ∧ δ ≤ ρ' ∧
      ∀ {ι₁ : Type} (C₁ : CalibratedAffineTuple ι₁) (ρ₁ : ℝ)
        (h : CalibratedAffineHom ι₁ ι₂) (A : FullSpinGroup.Spin),
        IsCalibratedAffineObject Λ C₁ → ρ₁ ≤ ρ →
        IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₁ E φ ψ h A →
        ψ (h.base 0) ∈ Metric.ball (0 : Point) δ →
        ψ' (h₂.base (h.base 0)) = ψ (h.base 0) ∧
        ∀ ρ₂ : ℝ, ρ₂ ≤ ρ' → ψ (h.base 0) ∈ Metric.ball (0 : Point) ρ₂ →
          IsCalibratedAffinePhysicalArrow C₁ C₂' ρ₂ E' φ' ψ' (h4CompAffHom C₂ h h₂) A) ∧
  (∀ (Λ : ℂ) {ι₁ ι₁' ι₂ : Type} (C₁ : CalibratedAffineTuple ι₁)
      (C₁' : CalibratedAffineTuple ι₁') (C₂ : CalibratedAffineTuple ι₂)
      (g hN : MetricField) (ρ ρ₁ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
      (h₁ : CalibratedAffineHom ι₁ ι₁') (h : CalibratedAffineHom ι₁' ι₂) (A : FullSpinGroup.Spin),
    IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₁' →
    IsCalibratedAffineComparison C₁ C₁' h₁ →
    j6eCalPullbackAdm Λ C₂ g hN ρ E φ ψ → ρ₁ ≤ ρ →
    IsCalibratedAffinePhysicalArrow C₁' C₂ ρ₁ E φ ψ h A →
    (h4CompAffHom C₁' h₁ h).base 0 = h.base 0 ∧
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₁ E φ ψ (h4CompAffHom C₁' h₁ h) A) ∧
  (∀ {ι κ : Type} (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
      (ρ₁ ρ₂ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
      (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₁ E φ ψ h A →
    ψ (h.base 0) ∈ Metric.ball (0 : Point) ρ₂ →
    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ₂ E φ ψ h A)

end ProjectiveTwistorEinsteinGerms.Cards

end
