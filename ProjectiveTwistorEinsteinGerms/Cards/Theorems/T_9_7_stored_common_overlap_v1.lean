module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

/-- A fixed open overlap in both orientations of the actual normalized
atlas, uniform on any smaller closed amplitude disk about zero and on an
open neighborhood of a retained parameter. The coordinate maps, multipliers,
and inverse laws are those read from the same stored normalization. -/
def T_9_7_stored_common_overlap_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ (p₀ : GenerationParam k), p₀ ∈ B.nearby →
    ∀ (R : ℝ), 1 < R → R < B.Tc → ∀ (i j : K5Chart) (z : P9Pt),
    ModelSkyOverlap B.D i j z →
    let w := k5Transition i j z
    let ΩR := fun Ω : Set (GenerationParam k) => Ω ×ˢ Metric.closedBall (0 : ℂ) R
    let X := fun (u v : K5Chart) (x : (GenerationParam k × ℂ) × P9Pt) =>
      storedPoint (B.Y x.1.1 x.1.2) u v x.2
    let M := fun (u v : K5Chart) (inv : Bool) (x : (GenerationParam k × ℂ) × P9Pt) =>
      B.Y x.1.1 x.1.2 (.multiplier u v inv) x.2
    ∃ (Ω : Set (GenerationParam k)) (r r' : ℝ),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B.nearby ∧ 0 < r ∧ 0 < r' ∧
      let U := Metric.ball z r
      let V := Metric.ball w r'
      AnalyticOnNhd ℂ (X i j) (ΩR Ω ×ˢ U) ∧ AnalyticOnNhd ℂ (X j i) (ΩR Ω ×ˢ V) ∧
      (∀ inv, AnalyticOnNhd ℂ (M i j inv) (ΩR Ω ×ˢ U) ∧
        AnalyticOnNhd ℂ (M j i inv) (ΩR Ω ×ˢ V)) ∧
      ∀ (p : GenerationParam k), p ∈ Ω → ∀ ε ∈ Metric.closedBall (0 : ℂ) R,
        let S := B.ray p ε
        IsRayObjectT (ε * a.label p) S ∧ X i j ((p, ε), z) = w ∧ X j i ((p, ε), w) = z ∧
        let Read := fun (u v : K5Chart) (D : Set P9Pt) =>
          ∀ y ∈ D,
            y ∈ S.2.1 u v ∧ S.2.2.1 u v y = X u v ((p, ε), y) ∧
            S.2.2.2.2.1 u v y = M u v false ((p, ε), y) ∧
            let y' := X u v ((p, ε), y)
            y' ∈ S.2.1 v u ∧ X v u ((p, ε), y') = y ∧
            M u v false ((p, ε), y) * M u v true ((p, ε), y) = 1 ∧
            M v u false ((p, ε), y') * M u v false ((p, ε), y) = 1
        Read i j U ∧ Read j i V

end ProjectiveTwistorEinsteinGerms.Cards

end
