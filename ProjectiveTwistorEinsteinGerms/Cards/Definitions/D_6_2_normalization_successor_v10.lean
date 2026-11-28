module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import Mathlib.Analysis.Convex.Basic

/-!
# Successor of the stored normalization interfaces (block NZ)

The definitions `IsStoredChartNormalization`, `IsAnalyticGenerationNormalization`,
`IsFiniteSourceNormalization` and the three premises of the conditional assembly of
Theorem 2.4 are kept unchanged.
This module states their successors.

* P1. The old graph clause put the local graph angle `q` into the standard projective
  label of the normalized sky. Here the normalized sky is read at the marked physical
  launch label `ℓ_i(x,q) = -w_i(x,q)`, where `w_i` is the stored
  `graphDirectionInverse`, and it is glued to `(i, j¹f_{i,x}(q))` by `AtlasSame`.
* P7 (v003). The fresh optics `IsFreshStoredOptics` left the optical ray unconstrained, so
  a ray outside the retained ball could carry other Cauchy states and another hit time.
  `IsLaunchFreshStoredOptics` adds one clause; both normalizations use it in the same
  position. All other text is that of v002.
* P6. On the finite side the stored overlaps and the normalized skies away from the
  retained graph region were unconstrained for nonzero amplitude, so `F.X` was not
  determined. Two clauses are added inside the amplitude germ: the central storage
  (as on the analytic side) and the pushforward of the complete physical skies.
* P8 (v005). On the finite side the normalized overlaps were only required to be contained
  in the Moser conjugates of the physical overlaps. Pushed-forward sky points that are one
  physical point could then stay unglued in the normalized atlas, and the inverse Moser
  map was not known to be injective on the physical points it reads (block TO2, bridge
  K1). `IsConjugateNormalizedOverlaps` requires the normalized overlaps to be exactly
  those conjugates. It is the last conjunct of the finite amplitude germ; all other
  conjuncts keep their positions and texts (v004).
* P9 (v006). The graph clause only required the stored direction inverse `w_i` to solve
  its equation, not to be the branch through the central sky. A far branch could then be
  stored (block TA, notes §1). `CentralDirectionStorage` fixes the central value
  `w_i(0,0) = 0`. It is the last conjunct of the finite amplitude germ and of the analytic
  amplitude block; all other conjuncts keep their positions and texts (v005).
* P10 (v007). The confinement clause of the fresh optics (sixteenth conjunct, P7) kept the
  ray in the retained ball but let its parameter domain `U` be any preconnected open set.
  Its conclusion now also requires `U` to be convex (L1271: parent ray discs). All other text
  is that of v006.
* P11 (v008). The hit time was fixed only as some parameter `τ ∈ U` at which the ray reaches
  its target. On the marked model sky both endpoints are the mark for every amplitude, so the
  stored hit time there is a return time of the ray to the mark; the local argument determines it
  only once it is known to be small at amplitude zero, which needs the ray field on the whole
  retained ball. `CentralHitTimeStorage` fixes the central value `0`. It is the last conjunct of
  the finite amplitude germ and of the analytic amplitude block; all other conjuncts keep their
  positions and texts (v007).
* P12 (v009). The analytic amplitude block did not contain the pushforward of the complete
  physical skies (P6) and the conjugated overlaps (P8), which the finite amplitude germ has.
  The uniform compatibility and label injectivity of the normalized skies on the retained ball
  then followed on the finite side only (block TO7). Both clauses are added, with the physical
  tuple `W.ray p ε`, as the last two conjuncts of the analytic amplitude block; all other
  conjuncts keep their positions and texts (v008). L1240, L1242, L1302.

Manuscript: `source/paper-v1.0/manuscript.md` (SHA-256 `ae3292b7…`), §6.2 L1226–1269,
§6.3 L1287–1310, §4.2 L581–598, §5.2 L768–777, L812–813.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- The marked physical launch label `ℓ_i(x,q) = -w_i(x,q)` of the retained graph point
`(x,q)` in chart `i`. Here `w_i(x,q)` is the stored `graphDirectionInverse`, the
physical launch direction at `E⁻¹x` in the physical chart label `P.physicalChart i`
whose ray, sent through `M_i⁻¹`, has graph angle `q`.
Manuscript: L1242 (complete physical skies sent through `M_i⁻¹`, their scalar graphs),
L1266 (direction projection inverted separately), L596 (a sky is the set of all
launch directions at one point). Convention (not in the manuscript): the normalized
standard label `(a,b,u)` corresponds to the physical label `(!a,!b,-u)`. This agrees
with the central storage `Q 0 i.2 i.1 q ↦ (0,0,q 0,0,q 1)` and with
`generationFlatToPhysical`, and it preserves `P1P1Same`. -/
def generationLaunchLabel (Y : StoredRayTuple ℂ) (i : K5Chart) (x : MPt) (q : K5Dir) :
    ℂ × ℂ :=
  (-Y (.graphDirectionInverse i 0) (x, q), -Y (.graphDirectionInverse i 1) (x, q))

/-- Successor of `IsStoredChartNormalization`. The first two blocks and the four
evaluation and density clauses are copied unchanged:
* contact form equal to the fixed model form (L1240: `M_i^*α_g` is a unit multiple of `α_0`);
* normalized overlaps `M_j⁻¹ Φ_ij M_i` and their multipliers (L1240; Lean order is
  source-to-target);
* `E(E⁻¹x) = x`, the fixed four evaluations of the pre-evaluation north-north graph,
  density and inverse, density one at the mark (L1242, L1266).

In the graph clause only the label of the normalized sky changes. Its conjuncts in order:
1. the physical representative `old = Q₀(E⁻¹x, P.physicalChart i, w)` lies in chart `i`
   (unchanged);
2. **changed (P1)**: the normalized sky at the launch label, `Q x i.2 i.1 ℓ_i(x,q)`, is
   the same atlas point as `(i, M_i⁻¹ old)` (L1242: complete skies sent through
   `M_i⁻¹`). The old version used `q` itself as this label;
3. the physical representative is in the physical chart (unchanged);
4. and in every coordinate core of `M_i⁻¹` (unchanged);
5. the pre-evaluation graph core contains `(E⁻¹x, q)` (unchanged);
6. scalar after evaluation = scalar before evaluation at `E⁻¹x` (unchanged; L1242,
   L1266 `f(E_4⁻¹(x,ε),ε)`);
7. the same five coordinates `M_i⁻¹ old = j¹f_{i,x}(q)` (unchanged; L770–774 Legendrian
   graph `j¹f`).
Conjuncts 1 and 3–6 keep the positions they had in the old clause. -/
def IsLaunchChartNormalization (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (physical normalized : RayTuple K5Chart) : Prop :=
  match physical, normalized with
  | (U₀, O₀, φ₀, _, c₀, Q₀, _, _, _, _, _), (U, O, φ, α, c, Q, _, _, _, _, _) =>
    (∀ i, ∀ z ∈ U i, α i z = k5AlphaCLM z) ∧
    (∀ i j, ∀ z ∈ O i j,
      let w := storedMoser Y i false z
      w ∈ O₀ i j ∧
        (∀ s, φ₀ i j w ∈ D.core (.moser j true s)) ∧
        φ i j z = storedMoser Y j true (φ₀ i j w) ∧
        c i j z = (generationHilbertFrameSign j / generationHilbertFrameSign i) *
          c₀ i j w * Y (.moserMultiplier i false) z * Y (.moserMultiplier j true) (φ i j z)) ∧
    ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius,
      storedEval Y false (storedEval Y true x) = x ∧
      storedEval Y false x = generationEvaluation
        (fun q => Y (.graphBeforeEvaluation (false, false)) (x, q)) ∧
      Y (.density false) x * Y (.density true) x = 1 ∧
      (x = 0 → Y (.density false) x = 1) ∧
      ∀ i (q : K5Dir), ‖q‖ < D.directionRadius →
        let w := fun s => Y (.graphDirectionInverse i s) (x, q)
        let label := P.physicalChart i
        let old := Q₀ (storedEval Y true x) label.1 label.2 (w 0, w 1)
        let model := storedMoser Y i true (atlasCoord φ₀ old i)
        AtlasInChart O₀ old i ∧
        AtlasSame O φ (Q x i.2 i.1 (generationLaunchLabel Y i x q)) (i, model) ∧
        atlasCoord φ₀ old i ∈ U₀ i ∧
        (∀ s, atlasCoord φ₀ old i ∈ D.core (.moser i true s)) ∧
        (storedEval Y true x, q) ∈ D.core (.graphBeforeEvaluation i) ∧
        Y (.graph i) (x, q) = Y (.graphBeforeEvaluation i) (storedEval Y true x, q) ∧
        model = k5Jet1 (fun q' => Y (.graph i) (x, q')) q

/-- The normalized skies are the pushforwards of the complete physical skies by the
same inverse Moser maps. For every point `x` of the retained ball and every standard
label `(a, b, u)` of `ℙ¹ × ℙ¹`, there is a physical chart `j` and a model point `z`
with `M_j z` equal to the physical representative of `Q₀(E⁻¹x, !a, !b, -u)` there.
The normalized `Q x a b u` is then the atlas point `(j, z)`.
Manuscript: L1242 ("send the actual complete skies through these same inverse maps
`M_i⁻¹`"), L596 (the sky of a point is all of `ℙ(S) × ℙ(S')`), L1245 (the finite version
is defined by the same maps). The label correspondence `(a,b,u) ↦ (!a,!b,-u)` is the
convention of `generationLaunchLabel`. The physical `Q₀` of `generationRayTupleWithFrame`
puts every label in its normalized `p1Normal` chart, so no bound on `u` is needed. -/
def IsPushedForwardSkies (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (physical normalized : RayTuple K5Chart) : Prop :=
  match physical, normalized with
  | (_, O₀, φ₀, _, _, Q₀, _, _, _, _, _), (_, O, φ, _, _, Q, _, _, _, _, _) =>
    ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (a b : Bool) (u : ℂ × ℂ),
      let old := Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)
      ∃ j, ∃ z ∈ D.chart j, AtlasInChart O₀ old j ∧
        atlasCoord φ₀ old j = storedMoser Y j false z ∧
        AtlasSame O φ (Q x a b u) (j, z)

/-- **Added (P8, v005).** The normalized point overlaps are exactly the physical overlaps
conjugated by the stored Moser maps `M_i = storedMoser Y i false` on the fixed model charts:
`z ∈ O i j` iff `z ∈ D.chart i`, `M_i z` lies in the physical overlap `O₀ i j`, and the
physical transition `φ₀ i j (M_i z)` is `M_j` of a point of `D.chart j`. Together with the
overlap conjunct of `IsLaunchChartNormalization` (`φ i j z = M_j⁻¹ (φ₀ i j (M_i z))` on
`O i j`), the normalized atlas is the conjugated atlas `M_j⁻¹ Φ_ij M_i`.

Manuscript: L1240 ("Use its inverse … The normalized point overlaps are
`M_i⁻¹ Φ_ij^geom M_j`"; Lean order is source-to-target), L1245 (the finite version is
defined by the same maps). Convention (not in the manuscript): the overlap is gated by the
fixed model charts `D.chart`, on the source side and through `M_j '' D.chart j` on the
target side. The set is definitionally `moserConjugateOverlap D.chart (O₀ i) (φ₀ i j) M_i i j
M_j` (registered definition `D_6_2_moser_overlap_domain`), which is the overlap of block
AN's analytic construction (`launchConjugateOverlap Y B.D.chart O₀ φ₀`). -/
def IsConjugateNormalizedOverlaps (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (physical normalized : RayTuple K5Chart) : Prop :=
  match physical, normalized with
  | (_, O₀, φ₀, _, _, _, _, _, _, _, _), (_, O, _, _, _, _, _, _, _, _, _) =>
    ∀ i j, O i j = {z | z ∈ D.chart i ∧ storedMoser Y i false z ∈ O₀ i j ∧
      φ₀ i j (storedMoser Y i false z) ∈ storedMoser Y j false '' D.chart j}

/-- Successor of `IsFreshStoredOptics` (D_2_4). The fifteen conjuncts of the old body are
copied unchanged and keep their positions. **Added (P7)** as the sixteenth conjunct: when both
ray endpoints of the stored overlap point `z` lie well inside the retained point ball (norm
below half its radius), the whole optical ray `x` on its parameter domain `U` stays in the
retained ball.

Reason: in the old predicate the ray `x` and its domain `U` were unconstrained, so a ray
outside the retained ball, where the normalized skies `Q`, the evaluation inverse and the
density are not fixed, could carry other Cauchy states and another hit time (block TO,
counterexample F2). Inside the retained ball the evaluation is invertible, the auxiliary
metric is nondegenerate and the skies are the prescribed ones, so the ray, its tangent-sky
graph, potential, hit time and Cauchy states are the actual ones.

Manuscript: L1243 (recompute the actual ray generators, tangent-sky potentials, hit
times and Cauchy matrices of Proposition 5.3 for the normalized incidence), L1271 (the
tangent-sky graph on parent ray discs of length `ℓ`), L1264 (a spatial restriction changes
space, not the amplitude disk), L1302 (the same finite ODE uniqueness). Convention (not in the manuscript): the hypothesis on the endpoints and the
factor `1/2`. The clause is required only for overlap points whose two endpoints are well
inside the ball, because the pushed-forward skies of every point of the ball (R3) put into
the charts short rays whose hit bases lie outside the ball; for those an unconditional
clause could not hold. The factor leaves room for the bending of the actual rays.

**Changed (P10, v007).** Under the same hypothesis on the endpoints, the conclusion of the
sixteenth conjunct also requires the parameter domain `U` to be convex. Reason: with `U` only
preconnected and open, the hit time `τ ∈ U` is the stored one only if the ray `x` is injective
on `U`. A domain winding inside the ball could let another parameter on the same actual ray,
reached along a long path, serve as the hit time; excluding this would need a global estimate of
the ray field on the whole retained ball, which the finite side does not control away from the
mark (block TO3). No counterexample has been constructed. With `U` convex the segment `[0, τ]`
lies in `U`, so the hit time is read on the short ray near the mark by the local inverse.
Manuscript: L1271 (the tangent-sky graph on parent ray **discs** of length `ℓ`: the parameter
domain of a ray is a disc, hence convex), L1302 (the same finite ODE uniqueness). The intended
witnesses take `U` to be a ray disc or a thin convex neighbourhood of the segment `[0, τ]`. -/
def IsLaunchFreshStoredOptics (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (physicalMetric : MetricField) : Prop :=
  match S with
  | (_, O, φ, α, c, Q, _, _, _, _, _) =>
    ∀ i j, ∀ z ∈ O i j,
      ∃ (A B : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ)
        (e f : Fin 2 → P9Pt) (U : Set ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ)
        (F : ℂ → P57Matrix ℂ) (unit : ℂˣ)
        (si sj : P9Pt → P57State ℂ),
        let τ := Y (.hitTime i j) z
        let σ := Y (.density false)
        let gAux := generationAuxMetric Y physicalMetric
        IsTangentSkyGraph O φ α Q i z A B x w e f U G ∧
        τ ∈ U ∧ IsPreconnected U ∧ IsOpticalFundamentalOn U (opticalPotential G) F ∧
        storedEval Y true (x 0) = hitBase (P.physicalChart i) (storedMoser Y i false z) ∧
        storedEval Y true (x τ) =
          hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)) ∧
        (∀ t ∈ U, ∀ v : MPt,
          metricPair (gAux (x t)) (deriv x t) v = skyKod φ α Q (x t) v A B (w t) i) ∧
        (unit : ℂ) = c i j z ∧
        (∀ s, Y (.hit i j s) z = atlasCoord φ (Q (x τ) A B (w τ)) j s) ∧
        storedOptical Y i j false z = opticalHitMatrix (fun _ : P9Pt => unit)
          (fun _ => τ) (fun t _ => F t) z ∧
        p57Column (si z) = opticalCauchyJet (σ ∘ x) 0 ∧
        p57Column (si z) = (fun q => Y (.cauchy i q) z) ∧
        p57Column (sj (φ i j z)) = (fun q => Y (.cauchy j q) (φ i j z)) ∧
        (p57Adapt (φ i j) sj si (storedOptical Y i j false) z) 0 1 =
          generationAffineDisplacement (F τ) (si z).1 (sj (φ i j z)).1 ∧
        (∀ t ∈ Metric.ball (0 : ℂ) D.affineRadius,
          let M := p57Adapt (φ i j) sj si (storedOptical Y i j false) z
          let affine := p57AffineMap (φ i j) (fun _ => unit)
            (fun _ => p57Translation (M 0 1) unit) (z, t)
          (∀ q : Fin 5, Y (.affine i j q.castSucc) (z, t) = affine.1 q) ∧
          Y (.affine i j (Fin.last 5)) (z, t) = affine.2) ∧
        (‖storedEval Y false (hitBase (P.physicalChart i) (storedMoser Y i false z))‖ <
            D.pointRadius / 2 →
          ‖storedEval Y false (hitBase (P.physicalChart j) (storedMoser Y j false (φ i j z)))‖ <
            D.pointRadius / 2 →
          Convex ℝ U ∧ ∀ u ∈ U, x u ∈ Metric.ball (0 : MPt) D.pointRadius)

/-- **Added (P9, v006).** The stored direction inverse of every chart takes its central
value `0` at the marked point and the label `0`: `w_i(0,0) = 0`.

Reason: the seventh graph conjunct of `IsLaunchChartNormalization` only requires
`w_i(x,q)` to solve `M_i⁻¹(Q₀(E⁻¹x, ·, w)) = j¹f_{i,x}(q)`, not to be the branch of this
equation through the central sky. Away from the north chart a far branch (`‖w_i(0,q)‖ ≥ r`
for all `q`) was not excluded by the chart normalization, the central storage and the
geometry (block TA, notes §1). Fixing the value at `(0,0)` is the choice of the implicit
function branch; with the central storage and the connectedness of the direction ball it
gives `w_i(0,q) = -q` on the whole ball.

Manuscript: L1242 (complete physical skies sent through `M_i⁻¹`, their scalar graphs),
L1266 ("Direction projection for the pulled-back skies and the four-point map `E_4` have
their fixed invertible derivatives at the central sky for all amplitudes. The finite
implicit theorem supplies common inverses."). Convention (not in the manuscript): the
branch is fixed by its value at the marked point and label `0`. -/
def CentralDirectionStorage (Y : StoredRayTuple ℂ) : Prop :=
  ∀ (i : K5Chart) (s : Fin 2), Y (.graphDirectionInverse i s) (0, 0) = 0

/-- **Added (P11, v008).** The stored hit time vanishes on the marked model sky overlaps:
`τ_ij(z) = 0` whenever `ModelSkyOverlap D i j z`.

Reason: on these points the central storage puts both ray endpoints at the mark for every
amplitude (`M_i z` is the flat physical point, whose hit base is `0`, and `E(0) = 0`), so the
fresh optics only say that the stored hit time is some parameter `τ ∈ U` at which the ray returns
to the mark. The local argument (convex `U`, P10; the ray equals the local flow of the stored ray
field on `U ∩ B(0, ρ)`; the flow is injective there) identifies `τ` with the actual hit time only
if `τ` is small at amplitude zero. Excluding another hit time, at which an amplitude-zero ray
winds once inside the retained ball (around a zero of the ray field on its null leaf, or around a
hole of the leaf in the evaluation preimage of the ball) and returns to the mark, would need the
amplitude-zero data on the whole retained ball; on the finite side the physical skies are
controlled only near the mark (block TO4). No counterexample has been constructed. Fixing the
value on the central sky is the choice of the branch of the hit time, as P9 fixes the branch of
the direction inverse; it is the actual value, since the actual short ray from the mark to the
mark has hit time `0`.

Manuscript: L1240 ("The construction fixes that sky and its first jets"), L1243 (recompute the
actual ray generators and hit times for the normalized incidence), L1271 (the tangent-sky graph
on parent ray discs of length `ℓ`: short rays), L1302 (the same finite ODE uniqueness).
Convention (not in the manuscript): the branch is fixed by its value on the model sky overlaps
`ModelSkyOverlap D i j`. -/
def CentralHitTimeStorage (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  ∀ (i j : K5Chart) (z : P9Pt), ModelSkyOverlap D i j z → Y (.hitTime i j) z = 0

/-- Successor of `IsAnalyticGenerationNormalization`. Only the third conjunct of the
amplitude block changes, to `IsLaunchChartNormalization`. All other conjuncts and
their positions are those of the old definition (Proposition 6.2, L1249–1251; the
witness of Proposition 6.1). In v003 the fresh optics conjunct (eighth in the amplitude
block) is `IsLaunchFreshStoredOptics`, in the same position. In v006 the central value
of the direction inverse `CentralDirectionStorage` (P9; L1242, L1266) is added as the last
conjunct of the amplitude block; the other conjuncts keep their positions. In v008 the central
hit time `CentralHitTimeStorage` (P11; L1240, L1243, L1271) is added after it as the last
conjunct. In v009 the pushforward of the complete physical skies `IsPushedForwardSkies` and the
conjugated overlaps `IsConjugateNormalizedOverlaps` (P12) are added after it, in this order, as
the last two conjuncts, with the physical tuple `W.ray p ε`. They are the clauses P6 and P8 of the
finite amplitude germ. Reason: the analytic side gave the compatibility of the normalized sky
charts and the injectivity of the sky labels only through `IsRayObjectT` for each amplitude
(an `∀ᶠ x in 𝓝 0` whose neighbourhood depends on `ε`), so they were not uniform in the amplitude
on the retained point ball, as they are on the finite side (block TO7). The manuscript applies
the same normalization on both sides: L1240 ("The normalized point overlaps are
`M_i⁻¹ Φ_ij^geom M_j`"), L1242 ("send the actual complete skies through these same inverse
maps `M_i⁻¹`"), L1302 ("Apply the same `P` on both sides"). -/
def IsLaunchAnalyticNormalization {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) : Prop :=
  (IsOpen B.nearby ∧ a.retained ⊆ B.nearby ∧ B.nearby ⊆ a.base) ∧
  HasCommonSkyBuffer B.D ∧ 1 < B.Tc ∧ B.Tc < W.Tb ∧
  (∀ s, StoredSkyCore s ⊆ B.D.core s) ∧
  (∀ s, StoredRayAnalyticOn B.nearby B.Tc B.D B.Y s) ∧
  (∀ p ∈ B.nearby, ∀ s x, x ∈ B.D.parent s →
    DifferentiableOn ℂ (fun ε => B.Y p ε s x) (Metric.ball 0 B.Tc) ∧
    ContinuousOn (fun ε => B.Y p ε s x) (Metric.closedBall 0 B.Tc)) ∧
  (∀ p ∈ a.retained, ∀ s x, x ∈ B.D.parent s →
    ∀ ε : ℂ, ‖ε‖ = B.Tc → ‖B.Y p ε s x‖ ≤ B.bound) ∧
  ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
    IsPresentationRayAtlas P (W.ray p ε) ∧
    IsPrescribedMoser P (generationRayForms (W.ray p ε)) B.D (B.Y p ε) ∧
    IsLaunchChartNormalization P B.D (B.Y p ε) (W.ray p ε) (B.ray p ε) ∧
    IsPrescribedAuxiliaryMetric B.D (B.Y p ε) (W.metric p ε) ∧
    IsStoredRayGeometry B.D (B.Y p ε) (B.ray p ε) ∧
    IsStoredCauchySection (B.Y p ε) (B.ray p ε) ∧
    IsActualCentralStorage B.D (B.Y p ε) (B.ray p ε) ∧
    IsLaunchFreshStoredOptics P B.D (B.Y p ε) (B.ray p ε) (W.metric p ε) ∧
    IsRayObjectT (ε * a.label p) (B.ray p ε) ∧
    IsRayComparisonT (B.ray p ε) (W.ray p ε) (B.comparison p ε) ∧
    (RayHom.base (B.comparison p ε)) =ᶠ[𝓝 (0 : MPt)] storedEval (B.Y p ε) true ∧
    CentralDirectionStorage (B.Y p ε) ∧
    CentralHitTimeStorage B.D (B.Y p ε) ∧
    IsPushedForwardSkies B.D (B.Y p ε) (W.ray p ε) (B.ray p ε) ∧
    IsConjugateNormalizedOverlaps B.D (B.Y p ε) (W.ray p ε) (B.ray p ε)

/-- (v010) The metric part of the finite transport: conjuncts (a)(b)(c) of
`IsFinitePhysicalRayTransport` (D_2_4), copied unchanged. (a) the hit flow data, tractor
transport and hit transitions of `L.metric ε`; (b) the raw geodesic flow, `fromNormal ≡ exp_0`
and the two inverses, mark values, derivative `id`; (c) `rawMetric ≡ toNormal^* L.metric` on the
retained point ball. It does not mention the stage or the readout (manuscript L1228–1231:
the normalizer develops the reconstructed metric into normal coordinates and forms the short-ray
charts there; L1172: its finite jets need only finite jets of that derived metric). -/
def IsLaunchFiniteMetricTransport (N : ℕ) (P : GenerationPresentation) (Λ : ℂ)
    (D : GenerationDomains) (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow) : Prop :=
  (∀ᶠ ε in 𝓝 (0 : ℂ),
    IsHitFlowData (L.metric ε) (A.frame ε) (A.geodesic ε) A.ambientRadius A.chartRadius
      A.velocityBound A.timeRadius ∧
    IsTractorTransportOn (ε * Λ) (L.metric ε) A.chartRadius A.velocityBound A.timeRadius
      (A.geodesic ε) (A.parallelTractor ε) ∧
    IsHitTransition (A.frame ε) (A.geodesic ε) A.timeRadius A.chartRadius P.physicalChart
      (hitTransition (A.frame ε) (A.geodesic ε) A.timeRadius A.chartRadius P.physicalChart)) ∧
  (∃ ρ K T : ℝ, 0 < ρ ∧ D.pointRadius ≤ K ∧ 1 < T ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsGeodesicFlowOn (L.rawMetric ε) ρ K T (L.rawGeodesic ε)) ∧
    (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ q : Index,
      jetTrunc N (fun ε => L.fromNormal ε x q) =
        jetTrunc N (fun ε => L.rawGeodesic ε 0 x 1 q) ∧
      jetTrunc N (fun ε => L.toNormal ε (L.fromNormal ε x) q) = algebraMap ℂ _ (x q) ∧
      jetTrunc N (fun ε => L.fromNormal ε (L.toNormal ε x) q) = algebraMap ℂ _ (x q)) ∧
    (∀ q : Index, jetTrunc N (fun ε => L.fromNormal ε 0 q) = 0 ∧
      jetTrunc N (fun ε => L.toNormal ε 0 q) = 0) ∧
    ∀ v : MPt, ∀ q : Index,
      jetTrunc N (fun ε => fderiv ℂ (L.fromNormal ε) 0 v q) = algebraMap ℂ _ (v q) ∧
      jetTrunc N (fun ε => fderiv ℂ (L.toNormal ε) 0 v q) = algebraMap ℂ _ (v q)) ∧
  (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ a b : Index,
    jetTrunc N (fun ε => L.rawMetric ε x a b) =
      jetTrunc N (fun ε => ActualNonlinearMetricPullback.pullback
        (L.toNormal ε) (L.metric ε) x a b))

/-- Successor of `IsFiniteSourceNormalization`. Changes:
* the chart normalization in the amplitude germ is `IsLaunchChartNormalization` (P1);
* **added (P6)** in the same amplitude germ: `IsActualCentralStorage` for every
  amplitude near zero, not only at zero. The analytic side already requires it on the
  whole amplitude disc. Manuscript: L1240 ("The construction fixes that sky and its
  first jets"), L1266 (fixed invertible derivatives at the central sky "for all
  amplitudes"), L1245 (the finite version by the same ODEs and unit inverses). It puts
  the marked model overlaps into every stored overlap, so that the contact maps and
  multipliers there are the prescribed `M_j⁻¹ Φ_ij M_i`;
* **added (P6)** in the same amplitude germ: `IsPushedForwardSkies`. The normalized
  skies at every label are the `M⁻¹` images of the complete physical skies (L1242).
  Before, normalized skies outside the retained graph region were free. The fresh
  optical data (tangent-sky graph, potential, hit) could then be read from a
  substituted surface.
* (v003) the fresh optics conjunct of the amplitude germ is `IsLaunchFreshStoredOptics`,
  in the same position.
* **added (P8, v005)** as the last conjunct of the same amplitude germ:
  `IsConjugateNormalizedOverlaps` (L1240: the normalized overlaps are the Moser conjugates
  of the physical ones).
* **added (P9, v006)** as the last conjunct of the same amplitude germ:
  `CentralDirectionStorage` (L1242, L1266: the direction inverse is the implicit function
  branch through the central sky, for all amplitudes).
* **added (P11, v008)** as the last conjunct of the same amplitude germ:
  `CentralHitTimeStorage` (L1240, L1243, L1271: the hit time on the central sky is the actual
  value `0`).
* **weakened (v010)** in the witness: the transport conjunct is `IsLaunchFiniteMetricTransport`
  (conjuncts (a)(b)(c) of the old transport), and the conjuncts `IsFiniteRehitOpticalComparison`
  and `IsFiniteStoredCauchySection` are removed. The removed conjuncts identified the raw ray
  tuple of the stage with the physical rays on the stage charts; no checked proof of the
  comparison or of the assembly projected them, and the manuscript normalizer uses only the
  reconstructed metric (L1172, L1228–1231). Version 9 implies this version. The statement that the
  normalization retains the selected section of the stage (L1274, L1281–1283) is no longer part of
  this predicate. The positions of the later conjuncts of the witness shift by two.
The old ε = 0 central-storage conjunct is kept, and all other conjuncts are copied
unchanged. -/
def IsLaunchFiniteSourceNormalization {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (F : FiniteGenerationNormalization k) : Prop :=
  (IsOpen F.nearby ∧ a.retained ⊆ F.nearby ∧ F.nearby ⊆ a.base) ∧
  (∀ N s, IsOpen (F.jointCore N s) ∧ F.nearby ×ˢ StoredSkyCore s ⊆ F.jointCore N s ∧
    ∀ z ∈ F.jointCore N s, z.1 ∈ F.nearby ∧ z.2 ∈ (F.domain N z.1).core s) ∧
  ∀ N p, p ∈ F.nearby →
    HasCommonSkyBuffer (F.domain N p) ∧
    IsFiniteGenerationMetric N (a.label p) (a.input p) (F.formalMetric N p) ∧
    ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow) (normalized : ℂ → RayTuple K5Chart)
      (Y : ℂ → StoredRayTuple ℂ),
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

/-- Successor of `FiniteSourceConstruction`: the same fixed presentation and cochain
rule, with the successor finite normalization (§6.3 L1281–1283: `X_N = 𝒩_P(𝒞_N)`). -/
def LaunchFiniteSourceConstruction : Prop :=
  ∃ P : GenerationPresentation,
    IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
        HasSec5ExecutionTranscript P a E ∧ IsLaunchFiniteSourceNormalization P a E F

/-- Successor of `DirectAnalyticNormalization` (Proposition 6.2, L1249–1251). -/
def LaunchDirectAnalyticNormalization : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∃ (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
        IsCartanGenerationWitness P a W ∧ IsLaunchAnalyticNormalization P a W B

/-- Successor of `NormalizedJetComparison` (Theorem 6.3, L1287–1290 and its proof
L1299–1302: `X_N = j^N_ε Y_C`, as germs at the marked compact sky). The statement is
the old one with the successor normalizations. -/
def LaunchNormalizedJetComparison (P : GenerationPresentation) : Prop :=
  ∀ (k : ℕ) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (W : CartanGenerationWitness k) (F : FiniteGenerationNormalization k)
    (B : AnalyticGenerationNormalization k) (J : CartanMetricJets k),
    HasSec5ExecutionTranscript P a E → IsCartanGenerationWitness P a W →
    IsLaunchFiniteSourceNormalization P a E F → IsLaunchAnalyticNormalization P a W B →
    IsCartanMetricJets a W J →
    (∀ N p, p ∈ storedJetComparisonBase F B → ∀ i j d,
      MvPowerSeries.coeff d (F.formalMetric N p i j) = MvPowerSeries.coeff d (J N p i j)) →
    ∀ N p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ StoredSkyCore s →
      F.X N p s =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε s y)

/-- Successor of `GeneratedFamilyConclusion`: the same final assertions, with the
successor normalizations. -/
def LaunchGeneratedFamilyConclusion {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) : Prop :=
  ∃ (E : Sec5ExecutionTranscript k) (W : CartanGenerationWitness k)
    (F : FiniteGenerationNormalization k) (B : AnalyticGenerationNormalization k)
    (X : (N : ℕ) → GenerationParam k → StoredRayTuple (JetAlgebra N)),
    HasSec5ExecutionTranscript P a E ∧ IsCartanGenerationWitness P a W ∧
    IsLaunchFiniteSourceNormalization P a E F ∧ IsLaunchAnalyticNormalization P a W B ∧
    IsOpen (storedJetComparisonBase F B) ∧ a.retained ⊆ storedJetComparisonBase F B ∧
    IsStoredJetExtension F B X ∧
    (∀ n m (h : n ≤ m) p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ B.D.core s →
      truncate h (X m p s x) = X n p s x) ∧
    (∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc → ∀ p ∈ a.retained, ∀ s x, x ∈ B.D.core s →
      HasSum (ampTaylorCoeff (fun ε => B.Y p ε s x)) (B.Y p 1 s x) ∧
      ∀ N : ℕ, ‖B.Y p 1 s x - polynomialValueAtOne N (X N p s x)‖ ≤
        B.bound * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹)) ∧
    ∀ p ∈ storedJetComparisonBase F B,
      IsRayObjectT (a.label p) (B.ray p 1) ∧
      IsRayComparisonT (B.ray p 1) (W.ray p 1) (B.comparison p 1) ∧
      (RayHom.base (B.comparison p 1)) =ᶠ[𝓝 (0 : MPt)] storedEval (B.Y p 1) true ∧
      ∃ g : MetricField, RayRecoversT (B.ray p 1) g ∧ IsMarkedEinsteinGerm (a.label p) g ∧
        FixedMarkIsometric g (W.metric p 1) ∧
        germPlusRecord (a.label p) g = generationPlus (a.input p) ∧
        germMinusRecord (a.label p) g = generationMinus (a.input p) ∧
        (∃ δ ρ : ℝ, IsOriginalInput (germInput (a.label p) g δ ρ) ∧
          OriginalInputEquiv (germInput (a.label p) g δ ρ) (a.input p)) ∧
        ∀ g' : MetricField, IsMarkedEinsteinGerm (a.label p) g' →
          germPlusRecord (a.label p) g' = generationPlus (a.input p) →
          germMinusRecord (a.label p) g' = generationMinus (a.input p) →
          FixedMarkIsometric g g'

end ProjectiveTwistorEinsteinGerms.Cards
