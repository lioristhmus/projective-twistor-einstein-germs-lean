module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Contact-Shift Coboundary Identity (M2 Part 1, FT13)

Statement card for `ft13_contact_shift_coboundary`:
a highest-order contact-vector shift induces the exact weighted `O(1, 1)` graph coboundary.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

def T_5_ft13_contact_coboundary_v1 : Prop :=
  ∀ {N : ℕ}
    (trial next : GenerationStage (N + 1))
    {r_pt r_dir : ℝ}, 0 < r_pt → 1 < r_dir →
    IsFiniteContactStage trial →
    IsFiniteContactStage next →
    FT4FiveCoordinateLaw trial trial.graph (ball (0 : MPt) r_pt) r_dir →
    FT4FiveCoordinateLaw next next.graph (ball (0 : MPt) r_pt) r_dir →
    (∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => trial.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir)) →
    (∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => next.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir)) →
    (∀ i, ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (trial.graph i x q) = ft2FlatScalar i x q) →
    (∀ i, ∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (next.graph i x q) = ft2FlatScalar i x q) →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir,
      restriction N (next.graph i x q) = restriction N (trial.graph i x q)) →
    (∀ i j, ∀ z ∈ trial.overlap i j,
      (fun d => residue (N + 1) (trial.point i j z d)) = k5Transition i j z) →
    (∀ i j, next.overlap i j ⊆ trial.overlap i j) →
    ∀ {x : MPt}, x ∈ ball (0 : MPt) r_pt →
    ∀ (σ τ : P1P1Chart) (H : P9Pt → ℂ),
    (∀ z ∈ next.overlap σ.swap τ.swap, ∀ d : Fin 5,
      next.point σ.swap τ.swap z d - trial.point σ.swap τ.swap z d =
        -(p81ContactVector H (k5Transition σ.swap τ.swap z) d) • highestGenerator N) →
    AnalyticOnNhd ℂ H (next.overlap τ.swap σ.swap) →
    ∀ {p : ℂ × ℂ}, p ∈ p1p1Overlap r_dir σ τ →
    k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ next.overlap σ.swap τ.swap →
    k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ k5Overlap σ.swap τ.swap →
    k5Transition σ.swap τ.swap (k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2]) ∈
      next.overlap τ.swap σ.swap →
    let i := σ.swap
    let j := τ.swap
    let q : K5Dir := ![p.1, p.2]
    let q' : K5Dir := ![(p1p1Coord σ τ p).1, (p1p1Coord σ τ p).2]
    let z₀ : P9Pt := k5Jet1 (ft2FlatScalar i x) q
    k5Multiplier i j z₀ *
        (jetCoeff (N + 1) (next.graph i x q) (N + 1) -
          jetCoeff (N + 1) (trial.graph i x q) (N + 1)) -
      (jetCoeff (N + 1) (next.graph j x q') (N + 1) -
        jetCoeff (N + 1) (trial.graph j x q') (N + 1)) =
      H (k5Transition i j z₀)

end ProjectiveTwistorEinsteinGerms.Cards
