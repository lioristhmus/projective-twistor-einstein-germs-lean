module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Algebraic step of the converse: if the ordered covariant jet `∇^r R` of `g` at the mark,
contracted with any `v` of sup norm at most one in all derivative slots, has all components at
most `B`, then both free records of order `r` have evaluation norm at most `4·6^r (B + |Λ|)`
(polarization of the derivative slots, the Weyl readout and the averaged projection). -/
def T_4_1_record_bound_of_ray_jets : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (r : ℕ) (B : ℝ),
    (∀ v : Point, ‖v‖ ≤ 1 → ∀ a b c d : Index,
      ‖∑ w : Fin r → Index, (∏ i : Fin r, v (w i)) *
          ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a, b, c, d])‖ ≤ B) →
      residueEvNormPlus r (germPlusRecord Λ g r) ≤ 4 * 6 ^ r * (B + ‖Λ‖) ∧
      residueEvNormMinus r (germMinusRecord Λ g r) ≤ 4 * 6 ^ r * (B + ‖Λ‖)

end ProjectiveTwistorEinsteinGerms.Cards
