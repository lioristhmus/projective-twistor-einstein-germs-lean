module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1

/-!
# Strict Contact Pullback Multiplier, Cocycle, Velocity Scaling, and S-5 Optical Defect (Section 5, v1)

Standard lemma statement card bundling the Stage 2 M2 results for `strictContactMultiplier`:
1. `strictContactMultiplier_analyticAt`: joint analyticity in `(ε, z)` on every overlap;
2. `strictContactMultiplier_zero_eq`: flat value `strictContactMultiplier C 0 i j z = k5Multiplier i j z`;
3. `strictContactMultiplier_isStrict_of_graphHyp`: full `IsStrictSourceContactMultiplierV2 C R`
   (analyticity, flat limit, pullback law `φ* α ≡ c α`, diagonal/triple cocycle, overlap inclusion
   and flat transition agreement) for any `(N + 1)`-stage with `FT14LightStageGraphHyp`;
4. `strict_overlap_ray_velocity_scaling`: source ray tangent velocity scaling at overlap landing
   points by `strictContactMultiplier`;
5. `strict_s5_optical_with_contact_multiplier`: rebundling with `strictContactMultiplier` yields
   both `IsStrictSourceContactMultiplierV2` and vanishing `finiteSourceOpticalDefect` mod `ε^(N+2)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter
open scoped Topology

def T_5_7_strict_contact_multiplier_v1 : Prop :=
  -- (1) strictContactMultiplier_analyticAt
  (∀ {N : ℕ} (C : GenerationStage N), IsFiniteContactStage C →
    ∀ (i j : K5Chart) {z : P9Pt}, z ∈ C.overlap i j →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => strictContactMultiplier C v.1 i j v.2) (0, z)) ∧
  -- (2) strictContactMultiplier_zero_eq
  (∀ {N : ℕ} (C : GenerationStage N), IsFiniteContactStage C →
    ∀ (i j : K5Chart) {z : P9Pt}, z ∈ C.overlap i j → z ∈ k5Overlap i j →
    (∀ w ∈ C.overlap i j, ft4PolyTransition C.point 0 i j w = k5Transition i j w) →
      strictContactMultiplier C 0 i j z = k5Multiplier i j z) ∧
  -- (3) strictContactMultiplier_isStrict_of_graphHyp (V2)
  (∀ {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (R : SourceStageReadout),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
    (∀ i j m, C.logCoeff i j m ∈ k5CubicGauge (C.overlap j i)) →
    (∀ ε i j z, (match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z) =
      ft4PolyTransition C.point ε i j z) →
    (∀ ε i j z, (match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z) =
      strictContactMultiplier C ε i j z) →
    IsStrictSourceContactMultiplierV2 C R) ∧
  -- (4) strict_overlap_ray_velocity_scaling
  (∀ {N : ℕ} {P : GenerationPresentation} (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n →
    (∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i)) →
    ∀ (K_base : SourceStageReadout),
    FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base →
    ∀ {i j : K5Chart} {z : P9Pt}, z ∈ next.overlap i j → ∀ (a : Index),
    jetTrunc (N + 1) (fun ε =>
        deriv (K_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 a) =
      jetTrunc (N + 1) (fun ε =>
        strictContactMultiplier next ε i j z *
          deriv (K_base.lift.rayPoint ε i z) (K_base.lift.hitTime ε i j z) a)) ∧
  -- (5) strict_s5_optical_with_contact_multiplier (V2)
  (∀ {N : ℕ} {P : GenerationPresentation} (next : GenerationStage (N + 1)) {r_pt_n r_dir_n ρ₀_n : ℝ}
    (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n →
    (∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i)) →
    FT14LightStageDensityHyp { next with density := den_pre } r_pt_n d_pre →
    (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten
        (ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre ε) x b c) = 0) →
    ∀ (K_base : SourceStageReadout),
    FT14CanonicalReadoutData { next with density := den_pre } r_pt_n r_dir_n ρ₀_n
      d_pre ft14LightConstBundle K_base →
    let before0 : GenerationStage (N + 1) := { next with density := den_pre }
    let c_pre := strictContactMultiplier next
    let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := c_pre }
    let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
    (∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => c_pre v.1 i j v.2) (0, z) ∧
      c_pre 0 i j z = k5Multiplier i j z) ∧
    IsStrictSourceContactMultiplierV2 before0 K ∧
    ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
