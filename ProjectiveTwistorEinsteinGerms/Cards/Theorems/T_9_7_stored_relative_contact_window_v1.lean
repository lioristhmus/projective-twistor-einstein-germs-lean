module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- Around a compact sky overlap, simultaneous source and target parents for
relative transport can be cut out of the actual stored contact overlaps. -/
def T_9_7_stored_relative_contact_window_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ p₀ ∈ B.nearby, ∀ R : ℝ, 1 < R → R < B.Tc →
    ∀ (i j : K5Chart) (z : P9Pt), CompactModelSkyOverlap i j z →
    let w := k5Transition i j z
    let A := fun (u v : K5Chart) (x : (GenerationParam k × ℂ) × P9Pt) =>
      storedPoint (B.Y x.1.1 x.1.2) u v x.2
    let c := fun (u v : K5Chart) (x : (GenerationParam k × ℂ) × P9Pt) =>
      B.Y x.1.1 x.1.2 (.multiplier u v false) x.2
    ∃ (Ω : Set (GenerationParam k)) (U_big U_tgt V V_src : Set P9Pt),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B.nearby ∧
      IsOpen U_big ∧ IsOpen U_tgt ∧ IsOpen V ∧ IsOpen V_src ∧
      z ∈ U_tgt ∧ w ∈ V_src ∧ U_tgt ⊆ U_big ∧ V_src ⊆ V ∧
      let D := Ω ×ˢ Metric.ball (0 : ℂ) R
      AnalyticOnNhd ℂ (A i j) (D ×ˢ U_big) ∧ AnalyticOnNhd ℂ (A j i) (D ×ˢ V) ∧
      AnalyticOnNhd ℂ (c i j) (D ×ˢ U_big) ∧ AnalyticOnNhd ℂ (c j i) (D ×ˢ V) ∧
      (∀ p ∈ Ω,
        EqOn (fun y => A i j ((p, 0), y)) (k5Transition i j) U_big ∧
        EqOn (fun y => c i j ((p, 0), y)) (k5Multiplier i j) U_big ∧
        EqOn (fun y => A j i ((p, 0), y)) (k5Transition j i) V ∧
        EqOn (fun y => c j i ((p, 0), y)) (k5Multiplier j i) V) ∧
      ∀ p ∈ Ω, ∀ t ∈ Metric.closedBall (0 : ℂ) R,
        let S := B.ray p t
        let Read := fun (u v : K5Chart) (G : Set P9Pt) =>
          ∀ y ∈ G, y ∈ S.2.1 u v ∧ S.2.2.1 u v y = A u v ((p, t), y) ∧
            S.2.2.2.2.1 u v y = c u v ((p, t), y) ∧
            let y' := A u v ((p, t), y)
            y' ∈ S.2.1 v u ∧ A v u ((p, t), y') = y ∧
            c v u ((p, t), y') * c u v ((p, t), y) = 1
        IsRayObjectT (t * a.label p) S ∧ Read i j U_big ∧ Read j i V ∧
        MapsTo (fun y => A i j ((p, t), y)) U_big V ∧
        MapsTo (fun y => A i j ((p, t), y)) U_tgt V_src ∧
        MapsTo (fun y => A j i ((p, t), y)) V_src U_big

end ProjectiveTwistorEinsteinGerms.Cards

end
