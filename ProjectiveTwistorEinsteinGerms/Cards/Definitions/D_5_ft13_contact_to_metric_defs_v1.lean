module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model

/-!
# Definitions for Contact-to-Metric Identification (M2, FT13/FT14)

Pure definition card (zero `C_*` imports) providing:
* `ctmHomTaylorPoly`: homogeneous spatial Taylor polynomial of `f : MPt → ℂ` at `0`,
* `FT14ContactToMetricSpec`: the M2 contact-to-metric contract (with `lower : C1HomogeneousPartial`
  quantified universally, defeq by proof irrelevance to `C_5_poly_pderiv_hom`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped NNReal Topology BigOperators

/-- The degree-`d` homogeneous spatial Taylor polynomial of `f : MPt → ℂ` at `0`. -/
def ctmHomTaylorPoly (f : MPt → ℂ) (d : ℕ) : D5Poly :=
  Classical.epsilon fun P : D5Poly =>
    P ∈ d5Hom d ∧ ∀ x : MPt, MvPolynomial.eval x P = ampTaylorCoeff (fun t : ℂ => f (t • x)) d

/-- **M2 contract (`FT14ContactToMetricSpec`)**: top-order contact-shift series identification
of the auxiliary metric shift class in `D5C (m + 2)` on `trialMetricOfGraph`. -/
def FT14ContactToMetricSpec : Prop :=
  ∀ {N : ℕ}
    (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (R_guard : ℝ≥0) (lower : C1HomogeneousPartial),
    P.liftCorrection = (appendixCGuardedC1Presentation P lower R_guard).liftCorrection →
    ∀ (trial next : GenerationStage (N + 1))
      (H : K5Chart → K5Chart → P9Pt → ℂ)
      (Δc : (m : ℕ) → D5C (m + 2))
      {e r r_pt r_dir : ℝ}, 0 < e → 1 < r → r < R_guard → 0 < r_pt → 1 < r_dir →
      (∀ i j, next.overlap i j =
        {x | x ∈ k5Tube e r ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube e r}) →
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
      (∀ i j, ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
        next.point i j z d - trial.point i j z d =
          -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N) →
      (∀ i j, H i j ∈ k5CubicGauge (next.overlap j i)) →
      (∀ i j, P.independent i j → ∀ w ∈ next.overlap j i,
        HasSum (fun m : ℕ => P.liftCorrection (m + 2) (Δc m) i j w) (H i j w)) →
      (∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
        jetTrunc (N + 1) (fun ε => ft14LightStageEik
          (fun p : MPt × K5Dir => ft4GraphLift trial.graph ε (false, false) p.1 p.2)
          (trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε y)⁻¹ y q) = 0) →
      (∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
        jetTrunc (N + 1) (fun ε => ft14LightStageEik
          (fun p : MPt × K5Dir => ft4GraphLift next.graph ε (false, false) p.1 p.2)
          (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε y)⁻¹ y q) = 0) →
      let A_t := trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false))
      let A_n := trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false))
      let δA : MPt → Matrix Index Index ℂ := fun x a b =>
        ampTaylorCoeff (fun ε => A_n ε x a b - A_t ε x a b) (N + 1)
      ∀ m : ℕ,
        let δA_poly : D5Tensor := fun a b => ctmHomTaylorPoly (fun x => δA x a b) (m + 2)
        ∃ hmem : δA_poly ∈ d5SymTF (m + 2),
          (Submodule.Quotient.mk ⟨δA_poly, hmem⟩ : D5C (m + 2)) = Δc m

end ProjectiveTwistorEinsteinGerms.Cards

end
