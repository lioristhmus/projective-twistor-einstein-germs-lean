module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology

/-- The finite source overlap and its actual stored normalized overlap
intertwine on the good cone over a source point in the actual open overlap. -/
def T_9_7_actual_local_finite_phase_square_v1 : Prop :=
  ∀ (N : ℕ) (C : GenerationStage N) (Q : SourceStageReadout)
    (L : FiniteSourceMetricLift) (Y : ℂ → StoredRayTuple ℂ) (S : ℂ → RayTuple K5Chart)
    (i j : K5Chart) (z : P9Pt),
    let Z := fun k ε w => storedMoser (Y ε) k true (L.chartToPhysical ε k w)
    let c := fun k ε w => generationHilbertFrameSign k /
      (L.affineSlope ε k w * Y ε (.moserMultiplier k false) (Z k ε w))
    let raw := fun ε => (L.raw ε).2.2.1 i j
    let rawC := fun ε => (L.raw ε).2.2.2.2.1 i j
    let P := fun ε => storedPoint (Y ε) i j
    let d := fun ε => Y ε (.multiplier i j false)
    IsFiniteContactStage C →
    IsSourceStageReadout C Q → IsStrictSourceContactMultiplierV2 C Q →
    L.toRawSourceOpticalLift = Q.lift →
    z ∈ C.overlap i j → k5Transition i j z ∈ C.chart j →
    (∀ k, ∀ w ∈ C.chart k,
      AnalyticAt ℂ (fun p : ℂ × P9Pt => Z k p.1 p.2) (0, w) ∧
      Z k 0 =ᶠ[𝓝 w] id ∧
      AnalyticAt ℂ (fun p : ℂ × P9Pt => c k p.1 p.2) (0, w) ∧ c k 0 w = 1 ∧
      ∀ v : P9Pt, jetTrunc N (fun ε => k5Alpha (Z k ε w) (fderiv ℂ (Z k ε) w v)) =
        jetTrunc N (fun ε => c k ε w) * algebraMap ℂ (JetAlgebra N) (k5Alpha w v)) →
    AnalyticAt ℂ (fun u : ℂ × P9Pt => P u.1 u.2) (0, z) →
    AnalyticAt ℂ (fun u : ℂ × P9Pt => d u.1 u.2) (0, z) →
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0, z),
      (S u.1).2.2.1 i j u.2 = P u.1 u.2 ∧ d u.1 u.2 ≠ 0 ∧
      ∀ v : P9Pt, k5AlphaCLM (P u.1 u.2) (fderiv ℂ (P u.1) u.2 v) =
        d u.1 u.2 * k5AlphaCLM u.2 v) →
    (∀ᶠ y in 𝓝 z, jetTruncVec N (fun ε => Z j ε (raw ε y)) =
      jetTruncVec N (fun ε => (S ε).2.2.1 i j (Z i ε y))) →
    ∀ q : F1PhasePt, q ∈ f1ConicSector → f1PhaseToContact q = z →
      let left := fun ε => f1ContactSymplect (Z j ε) (c j ε)
        (f1ContactSymplect (raw ε) (rawC ε) q)
      let right := fun ε => f1ContactSymplect (P ε) (d ε) (f1ContactSymplect (Z i ε) (c i ε) q)
      (∀ a : Fin 3, jetTrunc N (fun ε => (left ε).1 a) = jetTrunc N (fun ε => (right ε).1 a)) ∧
      (∀ a : Fin 3, jetTrunc N (fun ε => (left ε).2 a) = jetTrunc N (fun ε => (right ε).2 a))

end ProjectiveTwistorEinsteinGerms.Cards

end
