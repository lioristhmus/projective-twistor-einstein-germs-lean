module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology

/-- Equal amplitude jets near the mark identify the residue metrics as
germs. The ordinary Ricci equation and normal-coordinate condition on the
Cartan residue therefore hold on an open ball for the finite residue. -/
def T_6_3_finite_residue_marked_normal_of_metric_jets : Prop :=
  ∀ (N : ℕ), ∀ (Λ : ℂ), ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ {ρ : ℝ}, (IsMarkedNormalEinsteinOn Λ (g 0) ρ) → (∀ᶠ x in 𝓝 (0 : Point), ∀ i j,
      jetTrunc N (fun ε => h ε x i j) = jetTrunc N (fun ε => g ε x i j)) → ∃ r : ℝ, 0 < r ∧ IsMarkedNormalEinsteinOn Λ (h 0) r

end ProjectiveTwistorEinsteinGerms.Cards
