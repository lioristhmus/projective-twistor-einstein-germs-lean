module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_ray_optics_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_ray_clock_defs_v1

/-!
# Block I-C Rehit & Physical Transport Definitions (Section 5, Prop 5.9 / Option B-2 N2, v1)

Pure definition card (zero proof terms) supporting Block I-C (Checkpoint 3):
* `p59ShrinkStageTubes`, `p59ShrinkTranscriptTubes`: monotone tube shrinking of stage charts and
  overlaps preserving `E.readout` and all V2 strict / family-uniform transcript predicates;
* `p59FderivMatrix`, `p59ChartToPhysical`, `p59PhysicalHitTime`, `p59PhysicalAffineParam`,
  `p59BundleToPhysical`: explicit constructions of the 7 restored v9 fields of
  `FiniteSourceMetricLift` (`IsFinitePhysicalRayTransport`);
* `p59RehitTimeChange`, `p59RehitAngle`, `p59UnitOrOne`: explicit witnesses for direct raw-stage
  rehit optical comparison (`IsFiniteRehitOpticalComparison`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology BigOperators

/-- Shrink the chart and overlap domains of a finite stage `C` to `k5Tube δ R` and
`supplementTubeOverlap δ R`, leaving all data fields unchanged. -/
def p59ShrinkStageTubes {N : ℕ} (C : GenerationStage N) (δ R : ℝ) : GenerationStage N :=
  { C with
    chart := fun i => C.chart i ∩ k5Tube δ R
    overlap := fun i j => C.overlap i j ∩ supplementTubeOverlap δ R i j }

/-- Shrink the chart and overlap domains of every stage `N` (and matching `beforeConstant N`) of a
§5 execution transcript `E` along `(δ N, R N)`, keeping all readouts and trial/zeroLift stages
identically unchanged. -/
def p59ShrinkTranscriptTubes {k : ℕ} (E : Sec5ExecutionTranscript k) (δ R : ℕ → ℝ) :
    Sec5ExecutionTranscript k :=
  { E with
    stage := fun N p => p59ShrinkStageTubes (E.stage N p) (δ N) (R N)
    beforeConstant := fun N p => p59ShrinkStageTubes (E.beforeConstant N p) (δ (N + 1)) (R (N + 1)) }

/-- Jacobian matrix `J(x)_{a, b} = (Df(x) e_b)_a` of a map `f : MPt → MPt`. -/
def p59FderivMatrix (f : MPt → MPt) (x : MPt) : Matrix Index Index ℂ :=
  Matrix.of fun a b => fderiv ℂ f x (Pi.single b 1) a

/-- Projected physical hit-chart coordinates `w_i` read from a point `y` on the hit hyperplane
`y (p1Hat c.1, p1Hat c.2) = 0` and frame-pullback null velocity `u = F(y)⁻¹ · v`. -/
def p59ChartToPhysical (c : Bool × Bool) (y u : MPt) : P9Pt :=
  let v := u (p1Hat c.1, p1Hat c.2)
  ![y (p1Other c.1, p1Hat c.2),
    y (p1Hat c.1, p1Other c.2),
    y (p1Other c.1, p1Other c.2),
    u (p1Other c.1, p1Hat c.2) / v,
    u (p1Hat c.1, p1Other c.2) / v]

/-- Physical hit time of a raw source ray pushed forward by `toNormal`, selected in `ball 0 ρ` on
the hit hyperplane `{y (p1Hat c.1, p1Hat c.2) = 0}`. -/
def p59PhysicalHitTime (c : Bool × Bool) (ρ : ℝ) (toNormal : ℂ → MPt → MPt)
    (rayPoint : ℂ → ℂ → MPt) (ε : ℂ) : ℂ :=
  Classical.epsilon fun t : ℂ =>
    t ∈ Metric.ball (0 : ℂ) ρ ∧
      toNormal ε (rayPoint ε t) (p1Hat c.1, p1Hat c.2) = 0

/-- Physical affine parameter along the pushed-forward source ray, vanishing at `hitT ε i z` and
calibrated to unit physical chart velocity `canonDir` at `t = hitT ε i z`. -/
def p59PhysicalAffineParam (R : SourceStageReadout) (slope hitT : ℂ → K5Chart → P9Pt → ℂ)
    (ε : ℂ) (i : K5Chart) (z : P9Pt) (t : ℂ) : ℂ :=
  slope ε i z * (sourceReadoutAffineOffset R ε i z t - sourceReadoutAffineOffset R ε i z (hitT ε i z))

/-- Canonical tractor frame transition `B_i(ε, z) = M(F_hit(y_*))⁻¹ · M(J(x_*)) · U_i(ε, t_*)`
identifying the source parallel tractor fiber with the physical hit-chart tractor fiber. -/
def p59BundleToPhysical (P : GenerationPresentation)
    (F_hit : ℂ → Point → Matrix Index Index ℂ) (toNormal : ℂ → MPt → MPt)
    (rayPoint : ℂ → K5Chart → P9Pt → ℂ → MPt) (hitT : ℂ → K5Chart → P9Pt → ℂ)
    (wPhys : ℂ → K5Chart → P9Pt → P9Pt)
    (U : K5Chart → P9Pt → ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ε : ℂ) (i : K5Chart) (z : P9Pt) : Matrix (Fin 6) (Fin 6) ℂ :=
  (trFrameMat (F_hit ε (hitBase (P.physicalChart i) (wPhys ε i z))))⁻¹ *
    trFrameMat (p59FderivMatrix (toNormal ε) (rayPoint ε i z (hitT ε i z))) *
    U i z ε (hitT ε i z)

/-- Explicit rehit clock map `timeChange ε i z t` mapping raw ray time `t` to the normalized
stored optical clock parameter `u` with `timeChange ε i z (L.physicalHitTime ε i z) = 0`. -/
def p59RehitTimeChange (P : GenerationPresentation)
    (F_hit : ℂ → Point → Matrix Index Index ℂ) (γ_hit : ℂ → Point → Point → ℂ → Point)
    (Y : ℂ → StoredRayTuple ℂ) (L : FiniteSourceMetricLift) (R : SourceStageReadout)
    (ε : ℂ) (i : K5Chart) (z : P9Pt) (t : ℂ) : ℂ :=
  let sz := storedMoser (Y ε) i true (L.chartToPhysical ε i z)
  an20ChartUnit (Y ε) i sz *
    an20Clock1
      (an20Rate (Y ε) (an20PhysRay P.physicalChart (F_hit ε) (γ_hit ε) (Y ε) i sz))
      (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z t)

/-- Explicit rehit sky angle `angle ε i z t` matching the normalized tangent-sky graph along the
pushed-forward source ray. -/
def p59RehitAngle (P : GenerationPresentation)
    (F_hit : ℂ → Point → Matrix Index Index ℂ) (γ_hit : ℂ → Point → Point → ℂ → Point)
    (L : FiniteSourceMetricLift) (R : SourceStageReadout)
    (ε : ℂ) (i : K5Chart) (z : P9Pt) (t : ℂ) : ℂ × ℂ :=
  -an49Lab (F_hit ε) (γ_hit ε) (P.physicalChart i) (L.chartToPhysical ε i z)
    (p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z t)

/-- Convert a complex scalar to a unit in `ℂˣ`, defaulting to `1` at `0`. -/
def p59UnitOrOne (z : ℂ) : ℂˣ :=
  if h : z = 0 then 1 else Units.mk0 z h

end ProjectiveTwistorEinsteinGerms.Cards

end
