module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

/-- Two levels of parents for each actual double overlap, all on one
parameter neighborhood containing the retained set. Every parent contains
its compact central sky core. The forward and inverse arrows are the
stored transitions at the same time. -/
def T_9_7_stored_two_level_contact_parents_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (ℓ ℓMax K Cc : ℝ),
    IsGenerationInput a → IsGenerationPresentation P → IsCartanGenerationWitness P a W →
    IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc →
    ∀ R : ℝ, 1 < R → R < B.Tc →
    let A := fun (u v : K5Chart) (x : (GenerationParam k × ℂ) × P9Pt) =>
      storedPoint (B.Y x.1.1 x.1.2) u v x.2
    let c := fun (u v : K5Chart) (x : (GenerationParam k × ℂ) × P9Pt) =>
      B.Y x.1.1 x.1.2 (.multiplier u v false) x.2
    let C := fun (u v : K5Chart) => {z : P9Pt | CompactModelSkyOverlap u v z}
    ∃ (Ω : Set (GenerationParam k)),
      IsOpen Ω ∧ a.retained ⊆ Ω ∧ Ω ⊆ B.nearby ∧
      ∀ i j : K5Chart, ∃ U_big U_mid U_tgt V_big V_mid V_src : Set P9Pt,
        (∀ U ∈ ({U_big, U_mid, U_tgt} : Set (Set P9Pt)), IsOpen U ∧ C i j ⊆ U) ∧
        (∀ V ∈ ({V_big, V_mid, V_src} : Set (Set P9Pt)), IsOpen V ∧ C j i ⊆ V) ∧
        U_tgt ⊆ U_mid ∧ U_mid ⊆ U_big ∧ V_src ⊆ V_mid ∧ V_mid ⊆ V_big ∧
        let D := Ω ×ˢ Metric.closedBall (0 : ℂ) R
        AnalyticOnNhd ℂ (A i j) (D ×ˢ U_big) ∧ AnalyticOnNhd ℂ (A j i) (D ×ˢ V_big) ∧
        AnalyticOnNhd ℂ (c i j) (D ×ˢ U_big) ∧ AnalyticOnNhd ℂ (c j i) (D ×ˢ V_big) ∧
        (∀ p ∈ Ω,
          EqOn (fun y => A i j ((p, 0), y)) (k5Transition i j) U_big ∧
          EqOn (fun y => c i j ((p, 0), y)) (k5Multiplier i j) U_big ∧
          EqOn (fun y => A j i ((p, 0), y)) (k5Transition j i) V_big ∧
          EqOn (fun y => c j i ((p, 0), y)) (k5Multiplier j i) V_big) ∧
        ∀ p ∈ Ω, ∀ t ∈ Metric.closedBall (0 : ℂ) R,
          let S := B.ray p t
          let Read := fun (u v : K5Chart) (G : Set P9Pt) =>
            ∀ z ∈ G,
              let w := A u v ((p, t), z)
              z ∈ S.2.1 u v ∧ S.2.2.1 u v z = w ∧ S.2.2.2.2.1 u v z = c u v ((p, t), z) ∧
              w ∈ S.2.1 v u ∧ A v u ((p, t), w) = z ∧
              c v u ((p, t), w) * c u v ((p, t), z) = 1
          let F := fun z => A i j ((p, t), z)
          let G := fun z => A j i ((p, t), z)
          IsRayObjectT (t * a.label p) S ∧ Read i j U_big ∧ Read j i V_big ∧
          MapsTo F U_big V_big ∧ MapsTo G V_mid U_big ∧ MapsTo F U_mid V_mid ∧
          MapsTo G V_src U_mid ∧ MapsTo F U_tgt V_src

end ProjectiveTwistorEinsteinGerms.Cards

end
