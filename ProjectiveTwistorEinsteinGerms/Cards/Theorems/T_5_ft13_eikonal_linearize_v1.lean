module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Eikonal Linearization and 9-Direction Null Quadric Rigidity (M2 Part 2, FT13)

Statement card bundling `ft13_sym_tf_zero_of_null_quad` and `ft13_eikonal_linearize`, ported natively onto registered `nineDirectionGrid`
and `trialMetricOfGraph`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped Topology BigOperators

def T_5_ft13_eikonal_linearize_v1 : Prop :=
  -- (1) ft13_sym_tf_zero_of_null_quad
  (∀ (M : Matrix Index Index ℂ),
    (∀ a b : Index, M a b = M b a) →
    (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * M a b) = 0 →
    (∀ j : Fin 9,
      let u := nineDirectionGrid (K := ℂ) j
      let k := ft2RayDir (false, false) ![0, 0, u.1, 0, u.2]
      metricPair M k k = 0) →
    M = 0) ∧
  -- (2) ft13_eikonal_linearize
  (∀ {N : ℕ}
    (trial next : GenerationStage (N + 1))
    {r_pt r_dir : ℝ}, 0 < r_pt → 1 < r_dir →
    (∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => trial.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir)) →
    (∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => next.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir)) →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (trial.graph (false, false) x q) = ft2FlatScalar (false, false) x q) →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (next.graph (false, false) x q) = ft2FlatScalar (false, false) x q) →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      restriction N (next.graph (false, false) x q) = restriction N (trial.graph (false, false) x q)) →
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
    let δG : MPt → K5Dir → ℂ := fun x q =>
      jetCoeff (N + 1) (next.graph (false, false) x q) (N + 1) -
        jetCoeff (N + 1) (trial.graph (false, false) x q) (N + 1)
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index,
      jetTrunc N (fun ε => A_n ε x a b - A_t ε x a b) = 0) ∧
    (∀ a b : Index, AnalyticOnNhd ℂ (fun x => δA x a b) (ball (0 : MPt) r_pt)) ∧
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ a b : Index, δA x a b = δA x b a) ∧
    (∀ x ∈ ball (0 : MPt) r_pt,
      (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * δA x a b) = 0) ∧
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      let k : MPt := ft2RayDir (false, false) ![0, 0, q 0, 0, q 1]
      2 * fderiv ℂ (fun y => δG y q) x k = metricPair (δA x) k k))

end ProjectiveTwistorEinsteinGerms.Cards
