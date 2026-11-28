module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1

/-!
# Radius-free linear S-1 repair operator and thin interface lemmas (FT13)

Statement card bundling the 4 thin interface lemmas (`FT13RepairOpInterface`) together with
the existence of the `ℂ`-linear repair operator `K : ft13RepairSubspace →ₗ[ℂ] ...`
extending `ft13RepairOpFun` and satisfying `FT13RepairOpSpec ft13RepairSubspace K`
(`FT13RepairOpAny` + `FT13RepairSuccBridgeOp`).
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

def T_5_ft13_repair_op_v1 : Prop :=
  (∀ {i j : K5Chart} {z : P9Pt},
    ((k5Transition i j z) 2, (k5Transition i j z) 4) = p1p1Coord i.swap j.swap (z 2, z 4)) ∧
  (∀ (δ R : ℝ) (i j k : K5Chart), IsOpen (ft13SuccTripleTube δ R i j k)) ∧
  (∀ {δ₁ δ₂ r₁ r₂ : ℝ}, δ₁ ≤ δ₂ → 0 < r₁ → r₁ ≤ r₂ → ∀ (i j : K5Chart),
    ft13SuccOverlapTube δ₁ r₁ i j ⊆ ft13SuccOverlapTube δ₂ r₂ i j) ∧
  (∀ {δ r : ℝ}, 1 < r → ∀ (i j : K5Chart),
    {z : P9Pt | z ∈ k5Tube δ r ∧ z ∈ k5Overlap i j ∧ k5Transition i j z ∈ k5Tube δ r} ⊆
      ft13SuccOverlapTube δ r i j) ∧
  (∃ K : ft13RepairSubspace →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ),
    (∀ h, K h = ft13RepairOpFun h) ∧ FT13RepairOpSpec ft13RepairSubspace K)

end ProjectiveTwistorEinsteinGerms.Cards
