module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix
open scoped Topology BigOperators Matrix Classical
open scoped Topology BigOperators Matrix Classical Nat


/-- Quantize an actual full-spin physical arrow on source balls subordinate to
given parents and on the actual overlaps against target balls subordinate to
the given target parents. The selected target balls cover both the original
marked sky and the actual target because the same restricted object serves
as the target of the moving arrow. -/
def T_h_4c2c_quantize_prescribed_moving_cells_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ α β : Type)
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A →
    h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 0 →
    h4HasLocalSkyModuleDataV1 O2 (h.base 0) →
    (∀ a b z i, AtlasInChart O1.OY (O1.Q 0 a b z) i →
      atlasCoord O1.phiY (O1.Q 0 a b z) i ∈ h.Vsrc i) →
    (∀ a b z j, AtlasInChart O2.OY (O2.Q (h.base 0) a b z) j →
      atlasCoord O2.phiY (O2.Q (h.base 0) a b z) j ∈ h.Vtgt j) →
    ∀ (parent1 : α → ι) (U : α → Set P9Pt), (∀ a, IsOpen (U a)) →
    h4c2c_chartsCoverSky O1 0 parent1 U →
    ∀ (parent2 : β → κ) (V : β → Set P9Pt),
    (∀ b, IsOpen (V b)) → (∀ b, V b ⊆ O2.UY (parent2 b)) →
    h4c2c_chartsCoverSky O2 0 parent2 V → h4c2c_chartsCoverSky O2 (h.base 0) parent2 V →
    ∃ (m n : ℕ) (p₁ : Fin m → α) (p₂ : Fin n → β)
      (c₁ : Fin m → P9Pt) (c₂ : Fin n → P9Pt) (r₁ : Fin m → ℝ) (r₂ : Fin n → ℝ)
      (k : Fin m → Fin n → F1ZSym → F1ZSym),
      let U₁ := fun a => Metric.ball (c₁ a) (r₁ a)
      let U₂ := fun b => Metric.ball (c₂ b) (r₂ b)
      (∀ a, 0 < r₁ a ∧ Metric.closedBall (c₁ a) (r₁ a) ⊆ U (p₁ a) ∧
        Metric.closedBall (c₁ a) (r₁ a) ⊆ h.Vsrc (parent1 (p₁ a))) ∧
      (∀ b, 0 < r₂ b ∧ Metric.closedBall (c₂ b) (r₂ b) ⊆ V (p₂ b)) ∧
      h4c2c_chartsCoverSky O1 0 (parent1 ∘ p₁) U₁ ∧
      h4c2c_chartsCoverSky O2 0 (parent2 ∘ p₂) U₂ ∧
      h4c2c_chartsCoverSky O2 (h.base 0) (parent2 ∘ p₂) U₂ ∧
      ∀ a b, f1IsSheafLocalOpMap (O1.UOp (parent1 (p₁ a)))
        (h4c2c_cellPhase O1 O2 h (parent1 (p₁ a)) (parent2 (p₂ b)) (U₁ a) (U₂ b))
        (k a b) (opCompPhaseMap O1 h (parent1 (p₁ a)) (parent2 (p₂ b)))


end ProjectiveTwistorEinsteinGerms.Cards
