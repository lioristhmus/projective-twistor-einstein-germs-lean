module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

/-!
# Amplitude analyticity of the §5 readouts (supplement to `D_2_4_generation_interfaces_v2`)

The readout predicates of `D_2_4_generation_interfaces_v2` compare the representative `L` with the
stage only through `jetTrunc`, which reads `iteratedDeriv` at `ε = 0`. For a family that is not
holomorphic in `ε` (for instance `x + |ε|² w`) the truncation keeps at most the first-order
coefficient, so the incidence, velocity, hit, nine-direction, graph-action, optical-defect and
tractor congruences lose their content from the second order on.

The manuscript has no `ε`-representatives: a finite stage is an object over `A_N` built by finite
nilpotent operations (L727). The clauses below encode that the readouts are such operations on
analytic representatives, so that `jetTrunc` commutes with them. Support: graph inverses are
finite analytic operations (L810); the nine-direction metric is read by one unit matrix inverse
(L815–825); the ray construction uses only regular incidence and the unit conformal metric, commutes
with finite parameter reduction and applies to the trial stage (L850–852); the Cauchy transitions
are natural under finite parameter restriction (L858); the direction projection is a unit at the
reference and therefore invertible at each finite stage (L777); the trial rule lifts the selected
representatives and recomputes all unit inverses, scale changes, incidence and optical data from
them before Theorem 5.5 is applied (L1084). L1084 states the rule for the trial stage only; the
pre-constant stage is an intermediate stage of Theorem 5.5 applied to that trial stage and is not
named there. L1080 concerns analyticity in the spatial variables.

`IsAnalyticSourceReadout C R` requires analyticity at `ε = 0`, exactly at the points where the
readout clauses of `D_2_4_generation_interfaces_v2` evaluate the fields of `R.lift`:
* rays, directions and fundamental matrices in `(ε, t)` for a fixed base point, and graphs and the
  auxiliary metric at the ray points, for every base point of the ray clauses (chart and overlap
  points; the pre-constant stage is not a contact stage, so its overlaps need not lie in its
  charts);
* rays in `(ε, z, t)` and the density at the ray point only at the start `t = 0`, for the base
  points and their `ε = 0` images `φ_0 j i z`, because R5 and the optical defect read the target
  ray at the moving point `φ_ε j i z` (v2:737, v2:754, v2:847);
* graphs on the point ball times direction disc, and at the projected direction of the graph action
  (v2:716); the auxiliary metric on the point ball;
* hit times, and the raw components `c, G` on overlaps and `H, I, Y, T` on charts.

`HasAnalyticSec5Readouts a E` asks this for the three readouts stored in the transcript `E`
(`readout`, `trialReadout`, `beforeConstantReadout`); these are all readouts that
`HasSec5ExecutionTranscript` uses, and they are fields of `E`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- Base points at which the readout clauses read rays of chart `i` for a fixed base point:
chart points (v2:722) and overlap points (v2:723). -/
def readoutRayEvalBase {N : ℕ} (C : GenerationStage N) (i : K5Chart) : Set P9Pt :=
  C.chart i ∪ ⋃ j, C.overlap i j

/-- Base points at which the readout clauses read the start of a ray of chart `i`: the fixed base
points and the `ε = 0` images `φ_0 j i z` of overlap points (R5 and the optical defect read the
target ray at the moving point `φ_ε j i z`, v2:737, v2:754, v2:847). -/
def readoutRayBase {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout) (i : K5Chart) :
    Set P9Pt :=
  readoutRayEvalBase C i ∪
    ⋃ j, {w | ∃ z ∈ C.overlap j i, w = match R.lift.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) => φ j i z}

/-- Amplitude analyticity of one stage readout at `ε = 0`, at the points used by the readout
clauses of `D_2_4_generation_interfaces_v2`. -/
def IsAnalyticSourceReadout {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout) : Prop :=
  (∀ i, ∀ x ∈ Metric.ball (0 : MPt) R.pointRadius, ∀ q : K5Dir, ‖q‖ < R.directionRadius →
    AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2) (0, x, q)) ∧
  (∀ i j, ∀ x ∈ Metric.ball (0 : MPt) R.pointRadius, ∀ q : K5Dir, ‖q‖ < R.directionRadius →
    k5Jet1 (R.lift.graph 0 i x) q ∈ C.overlap i j →
    AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 j v.2.1 v.2.2)
      (0, x, match R.lift.raw 0 with
        | (_, _, φ, _, _, _, _, _, _, _, _) => k5DirProj (φ i j) (R.lift.graph 0 i x) q)) ∧
  (∀ x ∈ Metric.ball (0 : MPt) R.pointRadius, ∀ a b : Index,
    AnalyticAt ℂ (fun v : ℂ × MPt => R.lift.auxMetric v.1 v.2 a b) (0, x)) ∧
  (∀ i, ∀ z ∈ readoutRayEvalBase C i, ∀ t ∈ R.rayDomain i z,
    (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayPoint v.1 i z v.2 b) (0, t)) ∧
    AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.rayDir v.1 i z v.2) (0, t) ∧
    (∀ q r, AnalyticAt ℂ (fun v : ℂ × ℂ => R.lift.fundamental v.1 i v.2 z q r) (0, t)) ∧
    AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir => R.lift.graph v.1 i v.2.1 v.2.2)
      (0, R.lift.rayPoint 0 i z t, ![(R.lift.rayDir 0 i z t).1, (R.lift.rayDir 0 i z t).2]) ∧
    ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => R.lift.auxMetric v.1 v.2 a b)
      (0, R.lift.rayPoint 0 i z t)) ∧
  (∀ i, ∀ z ∈ readoutRayBase C R i,
    (∀ b : Index, AnalyticAt ℂ
      (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, z, 0)) ∧
    AnalyticAt ℂ (fun v : ℂ × MPt => R.lift.density v.1 v.2) (0, R.lift.rayPoint 0 i z 0)) ∧
  (∀ i j, ∀ z ∈ C.overlap i j,
    AnalyticAt ℂ (fun ε => R.lift.hitTime ε i j z) 0 ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with
      | (_, _, _, _, c, _, _, _, _, _, _) => c i j v.2) (0, z) ∧
    ∀ q r : Fin 6, AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with
      | (_, _, _, _, _, _, G, _, _, _, _) => G i j v.2 q r) (0, z)) ∧
  ∀ i, ∀ z ∈ C.chart i, ∀ q : Fin 6,
    (∀ r : Fin 6, AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with
      | (_, _, _, _, _, _, _, H, _, _, _) => H i v.2 q r) (0, z)) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with
      | (_, _, _, _, _, _, _, _, I, _, _) => I i v.2 q) (0, z) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with
      | (_, _, _, _, _, _, _, _, _, Y, _) => Y i v.2 q) (0, z) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => match R.lift.raw v.1 with
      | (_, _, _, _, _, _, _, _, _, _, T) => T i v.2 q) (0, z)

/-- Every readout stored in the transcript is amplitude analytic: the corrected readouts of all
stages, the trial readouts and the readouts before the constant correction. -/
def HasAnalyticSec5Readouts {k : ℕ} (a : GenerationInput k) (E : Sec5ExecutionTranscript k) :
    Prop :=
  ∀ p ∈ a.base, ∀ N : ℕ,
    IsAnalyticSourceReadout (E.stage N p) (E.readout N p) ∧
    IsAnalyticSourceReadout (E.trial N p) (E.trialReadout N p) ∧
    IsAnalyticSourceReadout (E.beforeConstant N p) (E.beforeConstantReadout N p)

end ProjectiveTwistorEinsteinGerms.Cards
