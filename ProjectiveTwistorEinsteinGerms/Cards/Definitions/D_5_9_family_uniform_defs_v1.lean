module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_finite_source_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1

/-!
# Block I-A Family-Uniform §5 Definitions (Section 5, Prop 5.9 / Option B-2, v1)

Pure definition card (zero proof terms) supporting Block I-A (`T_5_9_family_uniform_transcript_v1`):
* `IsP59RepairPresentation`: certifies a generation presentation `P` whose S-1 linear repair
  operator agrees pointwise with the explicit C.1 contour series `ft13RepairRaw r s h` on a
  uniform overlap tube `ft13OverlapTube δ'' r j i` (with `δ''` and geometric constant `C_bd`
  depending only on `(r, s, R₀, δ)`, independent of `h` and `M`), avoiding the arbitrary Hamel
  complement `ft13GermSection` of `ft14MainPresentation`.
* `IsFamilyUniformContactData`, `IsFamilyUniformGraphData`, and `IsFamilyUniformStageData`:
  stage-wise `p`-uniform paired-tube domains and joint `(p, z)` / `(p, x, q)` / `(p, ε, x)`
  analyticity invariants propagated inductively across Block I-A steps S-1, Moser, S-4, S-5, S-6.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric
open scoped Topology BigOperators

/-- Contract for a generation presentation `P` with a `ft13GermSection`-free uniform linear S-1
repair operator matching `ft13RepairRaw` pointwise with uniform geometric bounds, cubic gauge,
and exact K5 coboundary identity on a tube radius `δ''` depending only on `(r, s, R₀, δ)`. -/
def IsP59RepairPresentation (P : GenerationPresentation) : Prop :=
  IsGenerationPresentation P ∧
  IsFixedSec5CochainOperations P ∧
  P.repair 0 = 0 ∧
  (∀ lower : C1HomogeneousPartial,
    P.liftCorrection = (appendixCGuardedC1Presentation P lower 3).liftCorrection) ∧
  (∀ m, 2 ≤ m → P.liftCorrection m 0 = 0) ∧
  (∃ (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
      (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)),
    FT13RepairOpSpec W K ∧ P.repair = ft12ExtendRepair W K) ∧
  ∀ {r s R₀ δ : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ →
    ∃ δ'' C_bd : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧ 0 ≤ C_bd ∧
      ∀ {M : ℝ}, 0 ≤ M →
      ∀ {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
        (∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R₀ i j k)) →
        (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖h i j k w‖ ≤ M) →
        ft13IsK5CocycleOn δ R₀ h →
        (∀ (i j : K5Chart), ∀ w ∈ ft13OverlapTube δ'' r j i,
          P.repair h i j w = ft13RepairRaw r s h i j w ∧
          ∀ n : ℕ,
            ‖ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) h)) i j w‖ ≤
              C_bd * M * (1 / 2 : ℝ) ^ n) ∧
        ((∀ i j k, h i j k ∈ k5CubicGauge (ft13TripleTube δ R₀ i j k)) →
          let U := ft13OverlapTube δ'' r
          (∀ i j, AnalyticOnNhd ℂ (P.repair h i j) (U j i)) ∧
          (∀ i j, P.repair h i j ∈ k5CubicGauge (U j i)) ∧
          (∀ i j k, ∀ z ∈ U i j, z ∈ U i k → k5Transition i j z ∈ U j k →
            P.repair h j k (k5Transition i k z) +
                k5Multiplier j k (k5Transition i j z) * P.repair h i j (k5Transition i j z) -
              P.repair h i k (k5Transition i k z) =
                h i j k (k5Transition i k z)))

/-- Family-uniform finite contact atlas data on a common paired tube `(δ, r)` over an open
parameter set `V`. -/
def IsFamilyUniformContactData {k M : ℕ} (P : GenerationPresentation)
    (V : Set (GenerationParam k)) (δ r : ℝ)
    (S : GenerationParam k → GenerationStage M) : Prop :=
  0 < δ ∧ 1 < r ∧
  (∀ p ∈ V, (S p).chart = (fun _ => k5Tube δ r) ∧ (S p).overlap = supplementTubeOverlap δ r) ∧
  (∀ p ∈ V, IsFiniteContactStage (S p)) ∧
  (∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (S p).overlap i j, ∀ q,
    (S p).point i j z q = generationPointFromLog M ((S p).logCoeff i j) i j z q) ∧
  (∀ p ∈ V, ∀ i j m, (S p).logCoeff i j m ∈ k5CubicGauge ((S p).overlap j i)) ∧
  (∀ p ∈ V, ∀ i j, ∀ z ∈ (S p).overlap i j,
    (fun q => residue M ((S p).point i j z q)) = k5Transition i j z) ∧
  (∀ i j, ∀ m ≤ M,
    DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => (S v.1).logCoeff i j m v.2)
      (V ×ˢ supplementTubeOverlap δ r j i)) ∧
  (∀ i j, ∀ q : Fin 5, ∀ l ≤ M,
    DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff M ((S v.1).point i j v.2 q) l)
      (V ×ˢ supplementTubeOverlap δ r i j))

/-- Family-uniform contact atlas plus Moser-normalized scalar graph data on a common spatial
and angular product `V × ball 0 rPt × ball 0 rDir`. -/
def IsFamilyUniformGraphData {k N : ℕ} (P : GenerationPresentation)
    (V : Set (GenerationParam k)) (δ r rPt rDir ρ₀ : ℝ)
    (S : GenerationParam k → GenerationStage (N + 1)) : Prop :=
  IsFamilyUniformContactData P V δ r S ∧
  0 < rPt ∧ 1 < rDir ∧ 0 < ρ₀ ∧
  (∀ p ∈ V, FT14LightStageGraphHyp P (S p) rPt rDir ρ₀) ∧
  (∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) rPt, ∀ a₁ b₁ : Bool,
    (S p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
      algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
  (∀ i, ∀ l ≤ N + 1,
    DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt × K5Dir => jetCoeff (N + 1) ((S v.1).graph i v.2.1 v.2.2) l)
      (V ×ˢ (Metric.ball (0 : MPt) rPt ×ˢ Metric.ball (0 : K5Dir) rDir)))

/-- Full stage-`N` family-uniform invariant propagated by Block I-A induction over an open
parameter neighborhood `V ⊆ a.base` containing `closure U₀`. -/
def IsFamilyUniformStageData {k N : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (V : Set (GenerationParam k)) (δ R rPt rDir η : ℝ)
    (S : GenerationParam k → GenerationStage N × SourceStageReadout) : Prop :=
  IsOpen V ∧ V ⊆ a.base ∧
  0 < δ ∧ 1 < R ∧ R < 3 ∧ 0 < rPt ∧ 1 < rDir ∧ 0 < η ∧
  (∀ p ∈ V, IsFT14MoserStageInvariant P a p (S p).1 (S p).2 ∧
    IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (S p).1 (S p).2) ∧
  (∀ p ∈ V, rPt ≤ (S p).2.pointRadius ∧ rDir ≤ (S p).2.directionRadius) ∧
  (∀ p ∈ V, (∀ i, k5Tube δ R ⊆ (S p).1.chart i) ∧
    (∀ i j, supplementTubeOverlap δ R i j ⊆ (S p).1.overlap i j)) ∧
  (1 ≤ N → ∀ p ∈ V, (S p).1.chart = (fun _ => k5Tube δ R) ∧
    (S p).1.overlap = supplementTubeOverlap δ R) ∧
  (∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) rPt,
    residue N ((S p).1.density x) = 1 ∧ (S p).2.lift.density 0 x = 1) ∧
  (∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) rPt, ∀ i : K5Chart, ∀ q : K5Dir,
    residue N ((S p).1.graph i x q) = ft2FlatScalar i x q) ∧
  (∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) rPt, ∀ a₁ b₁ : Bool,
    (S p).1.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
      algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
  (∀ i j, ∀ m ≤ N,
    DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => (S v.1).1.logCoeff i j m v.2)
      (V ×ˢ supplementTubeOverlap δ R j i)) ∧
  (∀ i j, ∀ q : Fin 5, ∀ l ≤ N,
    DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff N ((S v.1).1.point i j v.2 q) l)
      (V ×ˢ supplementTubeOverlap δ R i j)) ∧
  (∀ i, ∀ l ≤ N,
    DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt × K5Dir => jetCoeff N ((S v.1).1.graph i v.2.1 v.2.2) l)
      (V ×ˢ (Metric.ball (0 : MPt) rPt ×ˢ Metric.ball (0 : K5Dir) rDir))) ∧
  (∀ l ≤ N,
    DifferentiableOn ℂ (fun v : GenerationParam k × MPt => jetCoeff N ((S v.1).1.density v.2) l)
      (V ×ˢ Metric.ball (0 : MPt) rPt)) ∧
  (∀ a₁ b₁ : Index,
    AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => (S v.1).2.lift.rawMetric v.2.1 v.2.2 a₁ b₁)
      (V ×ˢ (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) rPt))) ∧
  AnalyticOnNhd ℂ
    (fun v : GenerationParam k × ℂ × MPt => (S v.1).2.lift.density v.2.1 v.2.2)
    (V ×ˢ (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) rPt))

end ProjectiveTwistorEinsteinGerms.Cards

end
