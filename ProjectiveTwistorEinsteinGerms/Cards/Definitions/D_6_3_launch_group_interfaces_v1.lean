module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

/-!
# Group interfaces of Theorem 6.3

Each section gives one component interface.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section LaunchFiniteMetricStorageInterface

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Successor of `JointFiniteMetricFromItsStorage`: the same conclusion from the
successor amplitude germ (seven conjuncts, as in `IsLaunchFiniteSourceNormalization`). -/
def LaunchJointFiniteMetricFromItsStorage : Prop :=
  ∀ (P : GenerationPresentation) (_present : IsGenerationPresentation P) {N : ℕ} {Λ : ℂ}
    {D : GenerationDomains}
    {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (Y : ℂ → StoredRayTuple ℂ) (normalized : ℂ → RayTuple K5Chart)
    (_dom : HasCommonSkyBuffer D)
    (_transport : IsLaunchFiniteMetricTransport N P Λ D L A)
    (_center : IsActualCentralStorage D (Y 0) (normalized 0))
    (_regularity : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (_stored : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε)),
    ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0)

end LaunchFiniteMetricStorageInterface

section LaunchMoserGroupInterface

/-! Block TC: the statement of group 1 (Moser maps and multipliers) alone, so that later
groups can take it as a hypothesis without importing its proof. Same text as the
definition in `LaunchMoserGroup` (truncation-commutation/v003). -/
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Group 1 of `hSlices` for the successor normalizations: the Moser components (forward
and inverse) and the Moser multipliers, as germs at every point of the stored sky core. -/
def LaunchMoserGroupSlices : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    IsGenerationPresentation P → IsLaunchFiniteSourceNormalization P a E F →
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    ∀ N p, p ∈ storedJetComparisonBase F B →
      (∀ (i : K5Chart) (inv : Bool) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i inv j) →
        F.X N p (.moser i inv j) =ᶠ[𝓝 x]
          fun y => jetTrunc N (fun ε => B.Y p ε (.moser i inv j) y)) ∧
      ∀ (i : K5Chart) (inv : Bool) (x : P9Pt), x ∈ StoredSkyCore (.moserMultiplier i inv) →
        F.X N p (.moserMultiplier i inv) =ᶠ[𝓝 x]
          fun y => jetTrunc N (fun ε => B.Y p ε (.moserMultiplier i inv) y)

end LaunchMoserGroupInterface

section LaunchContactGroupInterface

/-! Block TG: the statement of group 2 (contact transitions and interchart multipliers)
alone, with the same text as the definition in `LaunchContactGroup`
(truncation-commutation/v009), so that later groups can take it as a hypothesis without
importing its proof. -/
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- Group 2 of `hSlices` for the successor normalizations: the stored contact transitions
and the interchart multipliers, as germs at every point of the stored sky core. -/
def LaunchContactGroupSlices : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    IsGenerationPresentation P → IsLaunchFiniteSourceNormalization P a E F →
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    ∀ N p, p ∈ storedJetComparisonBase F B →
      (∀ (i j : K5Chart) (s : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.contact i j s) →
        F.X N p (.contact i j s) =ᶠ[𝓝 x]
          fun y => jetTrunc N (fun ε => B.Y p ε (.contact i j s) y)) ∧
      ∀ (i j : K5Chart) (inv : Bool) (x : P9Pt), x ∈ StoredSkyCore (.multiplier i j inv) →
        F.X N p (.multiplier i j inv) =ᶠ[𝓝 x]
          fun y => jetTrunc N (fun ε => B.Y p ε (.multiplier i j inv) y)

end LaunchContactGroupInterface

section LaunchGraphDensityGroupInterface

/-! Block TG: the statements of groups 3 and 4 of `hSlices` (Theorem 6.3, L1287–1310) on the
successor normalizations, in the same form as the groups of block TC
(`LaunchMoserGroupSlices`, `LaunchContactGroupSlices`).

* `LaunchPreEvaluationGroupSlices`: the pre-evaluation graphs `.graphBeforeEvaluation i` and the
  direction inverses `.graphDirectionInverse i s` (L1242, L1266: graph projection of the
  complete skies sent through `M_i⁻¹`, direction projection inverted).
* `LaunchGraphDensityGroupSlices`: all of groups 3 and 4: those two, the evaluated graphs
  `.graph i`, the evaluations `.evaluation inv s` and the densities `.density inv`. -/
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- The pre-evaluation graphs and the direction inverses, as germs at every point of the
stored sky core. -/
def LaunchPreEvaluationGroupSlices : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    IsGenerationPresentation P → IsLaunchFiniteSourceNormalization P a E F →
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    ∀ N p, p ∈ storedJetComparisonBase F B →
      (∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graphBeforeEvaluation i) →
        F.X N p (.graphBeforeEvaluation i) =ᶠ[𝓝 x]
          fun y => jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) y)) ∧
      ∀ (i : K5Chart) (s : Fin 2) (x : MPt × K5Dir),
        x ∈ StoredSkyCore (.graphDirectionInverse i s) →
        F.X N p (.graphDirectionInverse i s) =ᶠ[𝓝 x]
          fun y => jetTrunc N (fun ε => B.Y p ε (.graphDirectionInverse i s) y)

/-- Groups 3 and 4 of `hSlices`: graphs, direction inverses, evaluations and densities. -/
def LaunchGraphDensityGroupSlices : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    IsGenerationPresentation P → IsLaunchFiniteSourceNormalization P a E F →
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    ∀ N p, p ∈ storedJetComparisonBase F B →
      (∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graphBeforeEvaluation i) →
        F.X N p (.graphBeforeEvaluation i) =ᶠ[𝓝 x]
          fun y => jetTrunc N (fun ε => B.Y p ε (.graphBeforeEvaluation i) y)) ∧
      (∀ (i : K5Chart) (s : Fin 2) (x : MPt × K5Dir),
        x ∈ StoredSkyCore (.graphDirectionInverse i s) →
        F.X N p (.graphDirectionInverse i s) =ᶠ[𝓝 x]
          fun y => jetTrunc N (fun ε => B.Y p ε (.graphDirectionInverse i s) y)) ∧
      (∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graph i) →
        F.X N p (.graph i) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y)) ∧
      (∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
        F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
          fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y)) ∧
      ∀ (inv : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv) →
        F.X N p (.density inv) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv) y)

end LaunchGraphDensityGroupInterface

section MaterialPositionInterface

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- The position part of the existing material branch comparison, on its
actual four-chart box, for a single pair of witnesses and finite order. -/
def MaterialPositionComparison {k : ℕ} (N : ℕ) (P : GenerationPresentation)
    (A : FinitePhysicalRayFlow) (W : CartanGenerationWitness k) (p : GenerationParam k) : Prop :=
  ∃ α r : ℝ, 0 < α ∧ 0 < r ∧ ∀ j : K5Chart,
    let c := P.physicalChart j
    let f := fun u : ℂ × (Point × (ℂ × ℂ)) =>
      skyBranch (A.frame u.1) (A.geodesic u.1) A.timeRadius A.chartRadius u.2.1 c u.2.2
    let g := fun u : ℂ × (Point × (ℂ × ℂ)) =>
      skyBranch (W.frame p u.1) (W.geodesic p u.1) W.timeRadius W.chartRadius u.2.1 c u.2.2
    let D := {u : ℂ × (Point × (ℂ × ℂ)) | u.1 ∈ ball (0:ℂ) α ∧
      ‖u.2.1‖ < r/5 ∧ ‖u.2.2.1‖ < 5/4 ∧ ‖u.2.2.2‖ < 5/4}
    AnalyticOnNhd ℂ f D ∧ AnalyticOnNhd ℂ g D ∧
    ∀ (x : Point) (q : ℂ × ℂ), ‖x‖ < r/5 → ‖q.1‖ < 5/4 → ‖q.2‖ < 5/4 →
      jetTruncVec N (fun e => (f (e,x,q)).1) = jetTruncVec N (fun e => (g (e,x,q)).1)

/-- Material comparison for the position coordinates of the two initialized sky hits. -/
def MaterialPositionFromSelectedMetric : Prop :=
  ∀ {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {J : CartanMetricJets k}
    {D : GenerationDomains}
    {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (p : GenerationParam k) (_hp : p ∈ a.base)
    (_hW : IsCartanGenerationWitness P a W) (_hJ : IsCartanMetricJets a W J)
    (_transport : IsLaunchFiniteMetricTransport N P (a.label p) D L A)
    (H : FormalNormalMetric.Metric (JetAlgebra N))
    (_finite : IsFiniteGenerationMetric N (a.label p) (a.input p) H)
    (_finiteRead : ∀ i j b, ∃ U : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ q, U ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) q) ∧
      MvPowerSeries.coeff b (H i j) = jetTrunc N (fun ε => MvPowerSeries.coeff b (U ε i j)))
    (_analyticL : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0)),
    MaterialPositionComparison N P A W p

end MaterialPositionInterface

section LaunchRayJetInterface

/-!
# Block TO5, group 5: the interface of the optical ray (definitions only)

The optical ray `x(u)` of a stored chart point `z` of chart `i` is a witness inside the fresh
optics (`IsLaunchFreshStoredOptics`, conjuncts 1, 7 and 16). Its velocity solves
`g_aux(x)(x', v) = skyKod(x, v)` (seventh conjunct). By the bridges K1–K3 the right side is
`∂ₓ f_i(x, q_z)(v)` with `q_z = (z 2, z 4)`, so the ray is the flow of the stored ray field

`V(x) = (g_aux(x)ᵀ)⁻¹ ∇ₓ f_i(x, q_z)`

from the stored start `x₀ = E(hitBase_i(M_i z))`. The components `.hitTime`, `.cauchy i 1` and
`.optical` are read on this ray. This module fixes, as propositions:

* `launchRayStart`, `launchRayAngle`, `launchRayField`: the stored start, angle and field;
* `IsLaunchOpticsRay`: the ray conjuncts of one optics witness (no stored component is read);
* `IsLaunchStoredRay`: a flow of the stored field from the stored start on the disc `‖u‖ < ρ`;
* `LaunchRayJetAgreement`: for two amplitude families (finite and analytic side), stored rays
  that are jointly analytic, agree with every optics ray on `U ∩ ball 0 ρ`, and have the same
  `N`-jets in the amplitude.

Manuscript: L1243 (actual ray generators recomputed for the normalized incidence), L1271 (parent
ray discs of length `ℓ`), L1302 (the same finite ODE uniqueness). Convention (not in the
manuscript): the field is written with the auxiliary metric of `generationAuxMetric` and the
angle `q_z` read from the chart coordinates `2` and `4`.
-/
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- The stored start of the optical ray of the chart point `z` of chart `i`:
`x₀ = E(hitBase_i(M_i z))`. -/
def launchRayStart (P : GenerationPresentation) (Y : StoredRayTuple ℂ) (i : K5Chart)
    (z : P9Pt) : MPt :=
  storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))

/-- The graph angle `q_z = (z 2, z 4)` of a chart point (the coordinates `ϱ`, `ζ` of
`k5Jet1`). -/
def launchRayAngle (z : P9Pt) : K5Dir :=
  ![z 2, z 4]

/-- The stored ray field of chart `i` at the angle `q`:
`V(x) = (g_aux(x)ᵀ)⁻¹ ∇ₓ f_i(x, q)`, so that `metricPair (g_aux x) (V x) v = ∂ₓ f_i(x, q) v`
whenever `g_aux x` is invertible. -/
def launchRayField (Y : StoredRayTuple ℂ) (g : MetricField) (i : K5Chart) (q : K5Dir)
    (x : MPt) : MPt :=
  (Matrix.transpose (generationAuxMetric Y g x))⁻¹.mulVec
    (fun k => fderiv ℂ (fun y : MPt => Y (.graph i) (y, q)) x (Pi.single k 1))

/-- The ray conjuncts of one fresh-optics witness at the chart point `z` of chart `i`: the
tangent-sky graph along `(x, w)` through `z` on the open convex domain `U ∋ 0`, the start at the
stored start, and the ray equation (seventh conjunct of `IsLaunchFreshStoredOptics`). -/
def IsLaunchOpticsRay (P : GenerationPresentation) (Y : StoredRayTuple ℂ)
    (S : RayTuple K5Chart) (g : MetricField) (i : K5Chart) (z : P9Pt) (x : ℂ → MPt)
    (U : Set ℂ) : Prop :=
  match S with
  | (_, O, φ, α, _, Q, _, _, _, _, _) =>
    ∃ (A B : Bool) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → P9Pt) (G : ℂ → Fin 2 → Fin 2 → ℂ),
      IsTangentSkyGraph O φ α Q i z A B x w e f U G ∧ (0 : ℂ) ∈ U ∧ Convex ℝ U ∧
      x 0 = launchRayStart P Y i z ∧
      ∀ t ∈ U, ∀ v : MPt,
        metricPair (generationAuxMetric Y g (x t)) (deriv x t) v = skyKod φ α Q (x t) v A B (w t) i

/-- A stored ray: a flow of the stored ray field of chart `i` at the angle of `z`, from the
stored start, on the disc `‖u‖ < ρ`. -/
def IsLaunchStoredRay (P : GenerationPresentation) (Y : StoredRayTuple ℂ) (g : MetricField)
    (i : K5Chart) (z : P9Pt) (ρ : ℝ) (X : ℂ → MPt) : Prop :=
  X 0 = launchRayStart P Y i z ∧
    ∀ u ∈ Metric.ball (0 : ℂ) ρ, HasDerivAt X (launchRayField Y g i (launchRayAngle z) (X u)) u

/-- The ray statement of group 5 for two amplitude families (`F`: finite side, `B`: analytic
side), at the chart point `z` of chart `i`. There are a radius `ρ > 0` and stored rays
`X_F(ε, z', u)`, `X_B(ε, z', u)` such that:
1. for `(ε, z')` near `(0, z)` both are stored rays, and every optics ray `x` on `U` of the same
   side agrees with them on `U ∩ ball 0 ρ`;
2. both are jointly analytic in `(ε, z', u)` at `(0, z, u)` for `‖u‖ < ρ`;
3. for `z'` near `z` and `‖u‖ < ρ`, their `N`-jets in `ε` agree componentwise. -/
def LaunchRayJetAgreement (P : GenerationPresentation) (N : ℕ)
    (YF YB : ℂ → StoredRayTuple ℂ) (SF SB : ℂ → RayTuple K5Chart) (gF gB : ℂ → MetricField)
    (i : K5Chart) (z : P9Pt) : Prop :=
  ∃ (ρ : ℝ) (XF XB : ℂ → P9Pt → ℂ → MPt), 0 < ρ ∧
    (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
      IsLaunchStoredRay P (YF y.1) (gF y.1) i y.2 ρ (XF y.1 y.2) ∧
      IsLaunchStoredRay P (YB y.1) (gB y.1) i y.2 ρ (XB y.1 y.2) ∧
      (∀ (x : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (YF y.1) (SF y.1) (gF y.1) i y.2 x U →
        Set.EqOn x (XF y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ)) ∧
      ∀ (x : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (YB y.1) (SB y.1) (gB y.1) i y.2 x U →
        Set.EqOn x (XB y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ)) ∧
    (∀ u ∈ Metric.ball (0 : ℂ) ρ,
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => XF y.1 y.2.1 y.2.2) ((0 : ℂ), z, u) ∧
      AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2) ((0 : ℂ), z, u)) ∧
    ∀ᶠ z' in 𝓝 z, ∀ u ∈ Metric.ball (0 : ℂ) ρ, ∀ k : Index,
      jetTrunc N (fun ε => XF ε z' u k) = jetTrunc N (fun ε => XB ε z' u k)

end LaunchRayJetInterface

section TR4RayCoreInterface

/-!
# Block TR4: statements only (definitions, no proofs)

* `TR4FiniteWitness`: the finite witness of `IsLaunchFiniteSourceNormalization` at `(N, p)` — the
  body of its existential, copied unchanged from the successor definition v010 (SHA `6caebb08…`).
  `(hF.2.2 N p hp).2.2` is literally `∃ L A normalized Y, TR4FiniteWitness P a E F N p L A normalized Y`.
* `TR4RayCoreStatement`: the statement of TR3's `tr3_launchRayJetAgreement_core` (v014) without
  the card arguments, so that later blocks can take it as a hypothesis without importing the
  ray-flow modules (the overlay bound of one check). It is proved in `TR4RayCoreProof`.
Manuscript: L1243, L1271, L1287–1310.
-/
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- The finite witness at `(N, p)`: the body of the existential in the last conjunct of
`IsLaunchFiniteSourceNormalization` (v010), unchanged. -/
def TR4FiniteWitness {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k) (N : ℕ)
    (p : GenerationParam k) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (normalized : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ) : Prop :=
  let physical := generationPhysicalRay P (a.label p) L A
  L.toRawSourceOpticalLift = (E.readout N p).lift ∧
  (F.domain N p).pointRadius ≤ (E.readout N p).pointRadius ∧
  (F.domain N p).directionRadius ≤ (E.readout N p).directionRadius ∧
  IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A ∧
  IsActualCentralStorage (F.domain N p) (Y 0) (normalized 0) ∧
  (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 (F.domain N p)
    (fun _ => Y) s) ∧
  (∀ᶠ ε in 𝓝 (0 : ℂ),
    IsPrescribedMoser P (generationRayForms (physical ε)) (F.domain N p) (Y ε) ∧
    IsLaunchChartNormalization P (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
    IsPrescribedAuxiliaryMetric (F.domain N p) (Y ε) (L.metric ε) ∧
    IsStoredRayGeometry (F.domain N p) (Y ε) (normalized ε) ∧
    IsLaunchFreshStoredOptics P (F.domain N p) (Y ε) (normalized ε) (L.metric ε) ∧
    IsActualCentralStorage (F.domain N p) (Y ε) (normalized ε) ∧
    IsPushedForwardSkies (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
    IsConjugateNormalizedOverlaps (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
    CentralDirectionStorage (Y ε) ∧
    CentralHitTimeStorage (F.domain N p) (Y ε)) ∧
  (∀ i j d,
    ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
      MvPowerSeries.coeff d (F.formalMetric N p i j) =
        jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) ∧
  ∀ s x, x ∈ (F.domain N p).core s → F.X N p s x = jetTrunc N (fun ε => Y ε s x)

/-- The statement of `tr3_launchRayJetAgreement_core` (TR3, v014) without its card arguments. -/
def TR4RayCoreStatement : Prop :=
  ∀ (N Nst : ℕ) (P : GenerationPresentation) (Λ : ℂ)
    (D : GenerationDomains) (L : FiniteSourceMetricLift)
    (A : FinitePhysicalRayFlow) (normalized : ℂ → RayTuple K5Chart)
    (Y : ℂ → StoredRayTuple ℂ),
    IsGenerationPresentation P → LaunchJointFiniteMetricFromItsStorage →
    IsLaunchFiniteMetricTransport Nst P Λ D L A → HasCommonSkyBuffer D →
    IsActualCentralStorage D (Y 0) (normalized 0) →
    (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) →
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsConjugateNormalizedOverlaps D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      CentralDirectionStorage (Y ε) ∧ CentralHitTimeStorage D (Y ε)) →
    ∀ (k : ℕ) (a : GenerationInput k) (W : CartanGenerationWitness k)
      (B : AnalyticGenerationNormalization k),
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    ∀ (p : GenerationParam k), p ∈ B.nearby → ∀ (i : K5Chart),
    (∀ q : K5Dir, ‖q‖ < D.directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) →
    (∀ q : K5Dir, ‖q‖ < B.D.directionRadius →
      generationLaunchLabel (B.Y p 0) i 0 q = (q 0, q 1)) →
    ∀ (z₀ : P9Pt), CompactModelSky z₀ →
    (∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match B.ray p w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u') →
    (∀ᶠ w : K5Dir × MPt in 𝓝 (launchRayAngle z₀, (0 : MPt)),
      ∀ k ≤ N, ampTaylorCoeff (fun ε => launchRayField (Y ε) (L.metric ε) i w.1 w.2 -
        launchRayField (B.Y p ε) (W.metric p ε) i w.1 w.2) k = 0) →
    (∀ᶠ z' in 𝓝 z₀, ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      launchRayStart P (Y ε) i z' - launchRayStart P (B.Y p ε) i z') k = 0) →
    LaunchRayJetAgreement P N Y (B.Y p) normalized (B.ray p) L.metric (W.metric p) i z₀

end TR4RayCoreInterface

section TVRayJetSlicesInterface

/-!
# Block TV: the ray statement of group 5 as an interface (definitions only)

`TVRayJetSlicesStatement` is the statement of TR4's `tr4_launchRayJetAgreement_slices` (v018)
without its card arguments: at every point of the compact model sky and for every finite witness,
`LaunchRayJetAgreement` follows from the germs of groups 1, 3 and 4, the metric comparison
`TVLaunchMetricComparison`, the metric interface `LaunchJointFiniteMetricFromItsStorage` and
`IsGenerationPresentation`. Later groups take it as a hypothesis; it is proved in
`TVRayJetSlicesProof`.
-/
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- The metric comparison of block TO8 (the hypothesis `metric` of v018): for every finite
physical ray transport and metric lift whose Taylor coefficients give the formal metric and whose
metric is analytic at the origin, the finite and the analytic physical metric are jointly analytic
on a common ball and have the same `N`-jets there. -/
def TVLaunchMetricComparison {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (_E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (N : ℕ) (p : GenerationParam k) : Prop :=
  ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
    IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A →
    (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
      MvPowerSeries.coeff d (F.formalMetric N p i j) =
        jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
    (∀ i j, AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (0, 0)) →
    ∃ r : ℝ, 0 < r ∧
      (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j)
          (ball 0 r ×ˢ ball 0 r) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => W.metric p u.1 u.2 i j)
          (ball 0 r ×ˢ ball 0 r)) ∧
      ∀ x ∈ ball (0 : PlaneWaves.Point) r, ∀ i j,
        jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j)

/-- The statement of `tr4_launchRayJetAgreement_slices` (v018) without its card arguments. -/
def TVRayJetSlicesStatement : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
    IsGenerationPresentation P → LaunchJointFiniteMetricFromItsStorage →
    IsLaunchFiniteSourceNormalization P a E F → IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ (N : ℕ) (p : GenerationParam k), p ∈ storedJetComparisonBase F B →
    (∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y)) →
    (∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graph i) →
      F.X N p (.graph i) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y)) →
    (∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y)) →
    (∀ (inv : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv) →
      F.X N p (.density inv) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv) y)) →
    TVLaunchMetricComparison P a E F W N p →
    ∀ (i : K5Chart) (x : P9Pt), CompactModelSky x →
    ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow) (Q : ℂ → RayTuple K5Chart)
      (Y : ℂ → StoredRayTuple ℂ), TR4FiniteWitness P a E F N p L A Q Y →
      LaunchRayJetAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x

end TVRayJetSlicesInterface

section TZGroupFiveInterface

/-!
# Block TZ: the statements of group 5 of `hSlices` (Theorem 6.3, L1287–1310)

Definitions only. Same form as the group interfaces of groups 1–4
(`LaunchMoserGroupSlices`, `LaunchContactGroupSlices`, `LaunchGraphDensityGroupSlices`): for the
successor normalizations, the germ of `F.X N p s` at every point of the stored sky core is the
`N`-jet of `B.Y p · s`. Group 5 has the components `.hit`, `.cauchy · 0` (value), `.cauchy · 1`
(slope), `.hitTime`, `.optical` (both orientations) and `.affine`.

Residual premises that are not consequences of the predicates (yet), named here:
* `TZMetricComparison` — the metric comparison of block TO8 (same text as
  `TVLaunchMetricComparison` of block TV and as the hypothesis `metric` of
  `to8_launchCauchySlopeSlices`); used by the slope, the hit time, and through the hit time by the
  optical matrices and the affine transitions.
* a premise `native : TZNativePremise` for the optical matrices, kept abstract: the block that
  proves the optical matrix chooses it (block TP3: the fixed-frame agreement
  `TP3NativeOpticalAgreement`).

`TZCauchySlopeStatement` is the statement of `to8_launchCauchySlopeSlices` (block TO8, v052)
without its card arguments.
-/
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- The metric comparison of block TO8 for one order `N` and parameter `p` (the same text as
`TVLaunchMetricComparison`). -/
def TZMetricComparison {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (_E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (N : ℕ) (p : GenerationParam k) : Prop :=
  ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
    IsLaunchFiniteMetricTransport N P (a.label p) (F.domain N p) L A →
    (∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
      MvPowerSeries.coeff d (F.formalMetric N p i j) =
        jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) →
    (∀ i j, AnalyticAt ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j) (0, 0)) →
    ∃ r : ℝ, 0 < r ∧
      (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => L.metric u.1 u.2 i j)
          (ball 0 r ×ˢ ball 0 r) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => W.metric p u.1 u.2 i j)
          (ball 0 r ×ˢ ball 0 r)) ∧
      ∀ x ∈ ball (0 : PlaneWaves.Point) r, ∀ i j,
        jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j)

/-- The type of the premise of the optical matrices at a chart `i` and a core point `x`. -/
abbrev TZNativePremise : Type :=
  (k : ℕ) → GenerationPresentation → GenerationInput k → Sec5ExecutionTranscript k →
    FiniteGenerationNormalization k → CartanGenerationWitness k →
    AnalyticGenerationNormalization k → ℕ → GenerationParam k → K5Chart → P9Pt → Prop

/-- Group 5, `.hit i j s`. -/
def TZHitGroupSlices : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    IsGenerationPresentation P → IsLaunchFiniteSourceNormalization P a E F →
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    ∀ N p, p ∈ storedJetComparisonBase F B →
      ∀ (i j : K5Chart) (s : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.hit i j s) →
        F.X N p (.hit i j s) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.hit i j s) y)

/-- Group 5, the value of the Cauchy state `.cauchy i 0`. -/
def TZCauchyValueGroupSlices : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    IsGenerationPresentation P → IsLaunchFiniteSourceNormalization P a E F →
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    ∀ N p, p ∈ storedJetComparisonBase F B →
      ∀ (i : K5Chart) (x : P9Pt), x ∈ StoredSkyCore (.cauchy i 0) →
        F.X N p (.cauchy i 0) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy i 0) y)

/-- Group 5, the slope of the Cauchy state `.cauchy i 1`, under the metric comparison. -/
def TZCauchySlopeGroupSlices : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    IsGenerationPresentation P → IsLaunchFiniteSourceNormalization P a E F →
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    ∀ N p, p ∈ storedJetComparisonBase F B → TZMetricComparison P a E F W N p →
      ∀ (i : K5Chart) (x : P9Pt), x ∈ StoredSkyCore (.cauchy i 1) →
        F.X N p (.cauchy i 1) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy i 1) y)

/-- Group 5, the hit times `.hitTime i j`, under the metric comparison. -/
def TZHitTimeGroupSlices : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    IsGenerationPresentation P → IsLaunchFiniteSourceNormalization P a E F →
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    ∀ N p, p ∈ storedJetComparisonBase F B → TZMetricComparison P a E F W N p →
      ∀ (i j : K5Chart) (x : P9Pt), x ∈ StoredSkyCore (.hitTime i j) →
        F.X N p (.hitTime i j) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y)

/-- Group 5, the optical matrices `.optical i j inv m n` (both orientations), under the metric
comparison and the premise `native` at every core point of every chart. -/
def TZOpticalGroupSlices (native : TZNativePremise) : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    IsGenerationPresentation P → IsLaunchFiniteSourceNormalization P a E F →
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    ∀ N p, p ∈ storedJetComparisonBase F B → TZMetricComparison P a E F W N p →
      (∀ (i j : K5Chart) (x : P9Pt), CompactModelSkyOverlap i j x →
        native k P a E F W B N p i x) →
      ∀ (i j : K5Chart) (inv : Bool) (m n : Fin 2) (x : P9Pt),
        x ∈ StoredSkyCore (.optical i j inv m n) →
        F.X N p (.optical i j inv m n) =ᶠ[𝓝 x]
          fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j inv m n) y)

/-- Group 5, the affine transitions `.affine i j s`, under the same premises as the optical
matrices. -/
def TZAffineGroupSlices (native : TZNativePremise) : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    IsGenerationPresentation P → IsLaunchFiniteSourceNormalization P a E F →
    IsCartanGenerationWitness P a W → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    ∀ N p, p ∈ storedJetComparisonBase F B → TZMetricComparison P a E F W N p →
      (∀ (i j : K5Chart) (x : P9Pt), CompactModelSkyOverlap i j x →
        native k P a E F W B N p i x) →
      ∀ (i j : K5Chart) (s : Fin 6) (z : P9Pt × ℂ), z ∈ StoredSkyCore (.affine i j s) →
        F.X N p (.affine i j s) =ᶠ[𝓝 z]
          fun w => jetTrunc N (fun ε => B.Y p ε (.affine i j s) w)

/-- The statement of `to8_launchCauchySlopeSlices` (block TO8, v052) without its card
arguments. -/
def TZCauchySlopeStatement : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k},
    IsGenerationPresentation P → LaunchJointFiniteMetricFromItsStorage →
    IsLaunchFiniteSourceNormalization P a E F → IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ (N : ℕ) (p : GenerationParam k), p ∈ storedJetComparisonBase F B →
    (∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y)) →
    (∀ (i : K5Chart) (x : MPt × K5Dir), x ∈ StoredSkyCore (.graph i) →
      F.X N p (.graph i) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y)) →
    (∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y)) →
    (∀ (inv : Bool) (x : MPt), x ∈ StoredSkyCore (.density inv) →
      F.X N p (.density inv) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.density inv) y)) →
    TZMetricComparison P a E F W N p →
    ∀ (i : K5Chart) (x : P9Pt), x ∈ StoredSkyCore (.cauchy i 1) →
      F.X N p (.cauchy i 1) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.cauchy i 1) y)

end TZGroupFiveInterface

end ProjectiveTwistorEinsteinGerms.Cards
