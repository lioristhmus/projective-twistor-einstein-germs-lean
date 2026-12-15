module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_stored_affine_shift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- The same v10 stored affine maps supply the full translation cocycle and
joint analytic zero-height evaluations on their actual parents. -/
def T_h_1_stored_affine_shift_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationInput a → IsLaunchAnalyticNormalization P a W B →
    (∀ i j, IsOpen (h1StoredAffineShiftParentV1 B i j) ∧
      AnalyticOnNhd ℂ
        (fun s => h1StoredAffineShiftV1 (B.Y s.1 s.2.1) i j s.2.2) (h1StoredAffineShiftParentV1 B i j)) ∧
    ∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc,
      match B.ray p ε with
      | (U,O,φ,_,c,_,_,_,_,_,_) =>
        let aB := h1StoredAffineShiftV1 (B.Y p ε)
        IsCalibratedAffineTorsor U O φ c aB ∧
        ∀ i j, ∀ z ∈ O i j,
          (ε ∈ ball (0 : ℂ) B.Tc → (p,ε,z) ∈ h1StoredAffineShiftParentV1 B i j) ∧
          ∀ t ∈ ball (0 : ℂ) B.D.affineRadius,
            storedAffine (B.Y p ε) i j (z,t) = (φ i j z,(c i j z)⁻¹ * t + aB i j z)

end ProjectiveTwistorEinsteinGerms.Cards

end
