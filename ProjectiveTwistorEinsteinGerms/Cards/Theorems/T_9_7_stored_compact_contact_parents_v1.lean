module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- A common parameter parent and fixed spatial actual overlap parents for
all retained parameters, compact model overlap cores, and a smaller disk. -/
def T_9_7_stored_compact_contact_parents_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ R : ℝ, 1 < R → R < B.Tc →
    let A := fun (i j : K5Chart) (x : (GenerationParam k × ℂ) × P9Pt) =>
      storedPoint (B.Y x.1.1 x.1.2) i j x.2
    let c := fun (i j : K5Chart) (x : (GenerationParam k × ℂ) × P9Pt) =>
      B.Y x.1.1 x.1.2 (.multiplier i j false) x.2
    ∃ (Ω : Set (GenerationParam k)) (O : K5Chart → K5Chart → Set P9Pt),
      IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
      ∀ i j,
        IsOpen (O i j) ∧ {z | CompactModelSkyOverlap i j z} ⊆ O i j ∧
        let D := Ω ×ˢ Metric.closedBall (0 : ℂ) R
        AnalyticOnNhd ℂ (A i j) (D ×ˢ O i j) ∧ AnalyticOnNhd ℂ (c i j) (D ×ˢ O i j) ∧
        (∀ p ∈ Ω,
          EqOn (fun z => A i j ((p, 0), z)) (k5Transition i j) (O i j) ∧
          EqOn (fun z => c i j ((p, 0), z)) (k5Multiplier i j) (O i j)) ∧
        ∀ p ∈ Ω, ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ z ∈ O i j,
          let S := B.ray p t
          let w := A i j ((p, t), z)
          z ∈ S.2.1 i j ∧ S.2.2.1 i j z = w ∧ S.2.2.2.2.1 i j z = c i j ((p, t), z) ∧
          w ∈ S.2.1 j i ∧ A j i ((p, t), w) = z ∧
          c j i ((p, t), w) * c i j ((p, t), z) = 1 ∧
          (CompactModelSkyOverlap i j z → w = k5Transition i j z)

end ProjectiveTwistorEinsteinGerms.Cards

end
