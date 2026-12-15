module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

/-- The four joint launch charts remain injectively immersed and full
submersions in a common neighbourhood of the compact passive core.
Injectivity is global on the prescribed closed bidisc, by a derivative
bound on its projection. -/
def T_h_1_joint_sky_immersion_submersion_v1 : Prop :=
  ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (M : Set A) (W : Set (A × MPt)) (r : ℝ)
    (π : P9Pt →L[ℂ] (ℂ × ℂ))
    (Y : K5Chart → A × MPt → ℂ × ℂ → P9Pt),
    let I := closedBall (0 : ℂ × ℂ) r
    IsCompact M → IsOpen W → M ×ˢ {(0 : MPt)} ⊆ W →
    (∀ i, ∀ s ∈ W, ∀ q ∈ I,
      AnalyticAt ℂ (fun t : (A × MPt) × (ℂ × ℂ) => Y i t.1 t.2) (s,q)) →
    (∀ i, ∀ p ∈ M, ∀ q ∈ I,
      (∀ᶠ w in 𝓝 q, π (Y i (p,0) w) = w) ∧
      Function.Surjective
        (fderiv ℂ (fun t : MPt × (ℂ × ℂ) => Y i (p,t.1) t.2) (0,q))) →
    ∃ W' : Set (A × MPt), IsOpen W' ∧ M ×ˢ {(0 : MPt)} ⊆ W' ∧ W' ⊆ W ∧
      ∀ s ∈ W', ∀ i, Set.InjOn (Y i s) I ∧
        ∀ q ∈ I, Function.Injective (fderiv ℂ (Y i s) q) ∧
          Function.Surjective
            (fderiv ℂ (fun t : MPt × (ℂ × ℂ) => Y i (s.1,t.1) t.2) (s.2,q))

end ProjectiveTwistorEinsteinGerms.Cards
end
