module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Metric FixedTangent CoordinateFields Amplitude
open scoped Topology

/-- A directional spatial derivative in the target chart holds its true image
angle fixed. The contact multiplier is determined by the generated point map. -/
def T_5_moser_native_stage_conormal_v1 : Prop :=
  ∀ {N : ℕ} (C : GenerationStage N) (_stage : IsFiniteContactStage C) (i j : K5Chart)
    (_logs : ∀ m < N, ∀ y ∈ C.overlap j i, AnalyticAt ℂ (C.logCoeff i j (m + 1)) y)
    (_points : ∀ z ∈ C.overlap i j, C.point i j z = generationPointFromLog N (C.logCoeff i j) i j z)
    (q : K5Dir) (x : MPt),
    let g := fun s e y b => jetLift N (C.graph s y b) e
    let S := fun z : ℂ × MPt => k5Jet1 (g i z.1 z.2) q
    let T := fun z : ℂ × P9Pt => fun d => jetLift N (C.point i j z.2 d) z.1
    let B := fun z : ℂ × MPt => T (z.1, S z)
    let Q := fun z : ℂ × MPt => k5GraphQ (B z)
    let J := fun z : ℂ × MPt => k5Jet1 (g j z.1 z.2) (Q z)
    let A := fun u => jetTrunc N (fun e => fderiv ℂ (fun y => g i e y q) x u)
    let H := fun u => jetTrunc N (fun e => fderiv ℂ (fun y => g j e y (Q (e, x))) x u)
    S (0, x) ∈ C.overlap i j → S (0, x) ∈ k5Overlap i j →
    k5Transition i j (S (0, x)) ∈ C.overlap j i →
    AnalyticAt ℂ (fun z : (ℂ × MPt) × K5Dir => g i z.1.1 z.1.2 z.2) ((0, x), q) →
    AnalyticAt ℂ (fun z : (ℂ × MPt) × K5Dir => g j z.1.1 z.1.2 z.2) ((0, x), Q (0, x)) →
    (∀ᶠ y in 𝓝 x, jetTruncVec N (fun e => B (e, y)) = jetTruncVec N (fun e => J (e, y))) →
    ∃ c : JetAlgebra N, IsUnit c ∧ residue N c = k5Multiplier i j (S (0, x)) ∧ ∀ v, H v = c * A v

end ProjectiveTwistorEinsteinGerms.Cards
