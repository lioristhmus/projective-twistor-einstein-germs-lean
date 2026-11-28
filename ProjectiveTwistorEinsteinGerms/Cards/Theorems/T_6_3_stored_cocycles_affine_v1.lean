module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_milestone_interfaces_v1

/-!
# Theorem 6.3 Helper H2: Stored Identities, Inverses, Cocycles, and Affine Nested Fiber Radius

Extracts chart identities, overlap two-sided inverses, triple-overlap cocycles (for contact
transitions, contact multipliers, optical matrices, and nested affine transitions), and a uniform
non-vacuous nested fiber radius `rAff > 0` around `CompactModelSkyOverlap i j × {0}` from
`IsLaunchAnalyticNormalization P a W B`.

Manuscript: `source/paper-v1.0/manuscript.md`, §5.7 Prop 5.7 (L1119), §6.3 (L1290, L1305),
App D.9 (L3509–3540).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- Identities, two-sided inverses, triple-overlap cocycles, and uniform central nested fiber
radius for the stored contact, multiplier, optical, and affine transitions of `B`. -/
def T_6_3_stored_cocycles_affine_v1 : Prop :=
  ∀ (k : ℕ) (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsGenerationInput a →
    IsLaunchAnalyticNormalization P a W B →
    (∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      let O := (B.ray p ε).2.1
      (∀ i, ∀ z ∈ B.D.chart i,
        storedPoint (B.Y p ε) i i z = z ∧
        B.Y p ε (.multiplier i i false) z = 1 ∧
        storedOptical (B.Y p ε) i i false z = 1 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
          storedAffine (B.Y p ε) i i (z, t) = (z, t)) ∧
      (∀ i j, ∀ z ∈ O i j,
        let w := storedPoint (B.Y p ε) i j z
        w ∈ O j i ∧
        storedPoint (B.Y p ε) j i w = z ∧
        B.Y p ε (.multiplier i j false) z * B.Y p ε (.multiplier i j true) z = 1 ∧
        B.Y p ε (.multiplier j i false) w * B.Y p ε (.multiplier i j false) z = 1 ∧
        storedOptical (B.Y p ε) i j false z * storedOptical (B.Y p ε) i j true z = 1 ∧
        storedOptical (B.Y p ε) i j true z * storedOptical (B.Y p ε) i j false z = 1 ∧
        storedOptical (B.Y p ε) j i false w * storedOptical (B.Y p ε) i j false z = 1 ∧
        storedOptical (B.Y p ε) i j false z * storedOptical (B.Y p ε) j i false w = 1 ∧
        ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
          (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius →
          storedAffine (B.Y p ε) j i (storedAffine (B.Y p ε) i j (z, t)) = (z, t)) ∧
      ∀ i j l, ∀ z ∈ O i j, storedPoint (B.Y p ε) i j z ∈ O j l →
        let w := storedPoint (B.Y p ε) i j z
        z ∈ O i l ∧
        storedPoint (B.Y p ε) j l w = storedPoint (B.Y p ε) i l z ∧
        B.Y p ε (.multiplier j l false) w * B.Y p ε (.multiplier i j false) z =
          B.Y p ε (.multiplier i l false) z ∧
        storedOptical (B.Y p ε) j l false w * storedOptical (B.Y p ε) i j false z =
          storedOptical (B.Y p ε) i l false z ∧
        ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
          (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius →
          storedAffine (B.Y p ε) j l (storedAffine (B.Y p ε) i j (z, t)) =
            storedAffine (B.Y p ε) i l (z, t)) ∧
    (∃ rAff : ℝ, 0 < rAff ∧ rAff ≤ B.D.affineRadius ∧
      ∃ Wset : K5Chart → K5Chart → Set P9Pt,
        (∀ i j, IsOpen (Wset i j) ∧ {z | CompactModelSkyOverlap i j z} ⊆ Wset i j) ∧
        ∀ p ∈ a.retained, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i j,
          ∀ z ∈ Wset i j ∩ (B.ray p ε).2.1 i j, ∀ t ∈ Metric.ball (0 : ℂ) rAff,
            (storedAffine (B.Y p ε) i j (z, t)).2 ∈ Metric.ball (0 : ℂ) B.D.affineRadius)

end ProjectiveTwistorEinsteinGerms.Cards

end
