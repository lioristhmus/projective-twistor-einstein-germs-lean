module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- The inverse affine translation of the actual stored overlap is the
upper-right entry of the adapted matrix of the same optical Cauchy states.
It has a joint analytic readout from the stored multiplier and the affine
slot evaluated at fibre coordinate zero. -/
def T_9_7_stored_inverse_affine_translation_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
    let Y := B.Y p ε
    let S := B.ray p ε
    ∀ i j, ∀ z ∈ S.2.1 i j,
      let c := Y (.multiplier i j false) z
      let read := fun x : GenerationParam k × ℂ × P9Pt =>
        -B.Y x.1 x.2.1 (.multiplier i j false) x.2.2 *
          (storedAffine (B.Y x.1 x.2.1) i j (x.2.2, 0)).2
      let b := read (p, ε, z)
      let w := storedPoint Y i j z
      AnalyticAt ℂ read (p, ε, z) ∧ c ≠ 0 ∧
      (∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
        storedAffine Y i j (z, t) = (w, c⁻¹ * t - c⁻¹ * b) ∧
        c * (storedAffine Y i j (z, t)).2 + b = t) ∧
      ∃ (si sj : P9Pt → P57State ℂ),
        p57Column (si z) = (fun q => Y (.cauchy i q) z) ∧
        p57Column (sj w) = (fun q => Y (.cauchy j q) w) ∧
        b = (p57Adapt (S.2.2.1 i j) sj si (storedOptical Y i j false) z) 0 1

end ProjectiveTwistorEinsteinGerms.Cards

end
