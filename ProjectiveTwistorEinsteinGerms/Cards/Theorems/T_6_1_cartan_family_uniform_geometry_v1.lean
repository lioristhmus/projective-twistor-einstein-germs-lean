module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_original_family_defs_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_transverse_domain
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Analysis.UniformOriginalEinsteinMetric
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeQuotientMetric

/-!
# Frozen Milestone Statement Candidate (`v002`): Proposition 6.1 Plan B (Direct 10D Cartan
Realization, Family-Uniform 10D → 4D Vertical-Flow Quotient Submersion, Uniform Normal Coordinates,
Finite-Order Derivative/Inverse Bounds, and Uniform Hausdorff Ray Geometry)

1. Universal quantification over arbitrary amplitude radii `1 < Tb < Tin`, arbitrary presentation
   `P : GenerationPresentation`, and arbitrary bounded holomorphic original input family (or single
   original input `k = 0`) `IsGenerationInput a`.
2. Direct 10-dimensional Cartan realization (`UniformNativeTenSystem`, 4 horizontal indices `0..3` +
   6 vertical indices `4..9`) with step-by-step finite matrix ODEs (`StandardExtensionLaw`),
   joint holomorphy of `U`, columns, coframe `α`, and inverse `α⁻¹`, family-uniform bounds
   `‖α - 1‖ ≤ 1/2` and `‖α⁻¹‖ ≤ 2`, literal Cartan structure equations `HasStructure`
   (`dθ + ω ∧ θ = 0`, `dω + ω ∧ ω = ½ R_U(θ, θ)`), all-polynomial anchor `df(U) = ρ(θ, ω) f(U)`,
   6-dimensional vertical kernel `ker θ`, family-uniform 6-vertical-generator complex flows `ΦVert`,
   their jointly holomorphic local diffeomorphism `eQuot` and inverse `eQuotInv`, the resulting
   family-uniform 10D → 4D vertical-flow quotient submersion `qQuot = thetaProjection ∘ eQuotInv`
   with horizontal section `qQuot (q, embedding z) = z`, exact vertical kernel `ker (D qQuot) = ker θ`,
   annihilation of all vertical fields, and exact metric descent `nativeMetric = qQuot^*(actualMetric C)`,
   together with `HasLeviCivita`, `HasOriginalCurvature`, `HasEinstein`, and exact full free-record
   recovery on the 4D horizontal slice `actualMetric C`.
3. Marked geodesic normal coordinates `χ` and two-sided holomorphic inverse `ψ = χ⁻¹` on common
   domains, with `W.metric p ε = pullback (χ (p, ε)) (actualMetric C)` (no disconnect between the
   10D Cartan coframe and `W.metric`), `g_ε(0) = η`, `∂_x g_ε(0) = 0`, radial orthonormal frame
   `W.frame`, geodesic flow `W.geodesic`, tractor parallel transport `W.parallelTractor` (and its
   inverse), canonical ray geometry `W.ray`, and full `IsCartanGenerationWitness` /
   `IsOriginalPhysicalFamily` compatibility for every `1 < t < Tin`.
4. Explicit uniform bounds on all fixed finite-order derivatives `iteratedFDeriv ℂ d` (both
   `(ε, spatial)` derivatives uniformly over `a.base × closedBall 0 Tb` and full joint
   `(p, ε, spatial)` derivatives uniformly over `a.retained × closedBall 0 Tb`) for all 14 direct
   objects and inverses: `α, α⁻¹, eQuot, eQuotInv, qQuot, χ, ψ, g, g⁻¹, F, F⁻¹, γ, P, P⁻¹`.
5. Canonical tractor sections `I_ε = (1, 0, -εΛ/6)`, `X = (0, 0, 1)`, scale-plane Gram determinant
   `-1`, parallel invariance of `I_ε`, and the affine line of `X` (`D_k² X = 0`) along every null
   geodesic.
6. Uniform convex parent disc `ball 0 δGraph` with fixed Hessian margin `(36 * δGraph) * CGraph < 1/2`
   and convex connected inner-ball graph sublevels, plus a single family-uniform inner spatial
   radius `rQuot > 0` yielding: relatively closed short-flow equivalence relation, open Hausdorff
   quotient `T2Space`, maximal connected integral leaves, closed sky embeddings, and the Hausdorff
   holomorphic contact + rank-6 canonical tractor bundle atlas with point-evaluation sky frames.

Reuses registered `D_*` definitions and `Analysis.*` modules exclusively (zero new `D_6_1_*` cards).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields FiniteCurvature Set Filter Topology WithLp
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open OriginalCartanTransport OriginalFlowPolynomialEvaluation OriginalFiniteWords
open OriginalCartanStandardExtension OriginalCartanNativePrimitives
open OriginalNativeCartanChart OriginalNativeCartanCoframe OriginalNativeCartanInverse
open OriginalNativeCartanForms OriginalNativeCartanStructure
open OriginalNativeVerticalBasicness OriginalNativeSpatialIsomorphisms
open OriginalNativeSixVerticalGenerators OriginalNativeSixFlowChart
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain
open OriginalHorizontalLeviCivita OriginalHorizontalCurvature OriginalHorizontalEinstein
open OriginalHorizontalFreeRecord
open UniformNativeCartanFamily DirectionalDerivatives SpinConnectionAlgebra
open scoped BigOperators

/-- Frozen milestone statement (`v002`) for Proposition 6.1 (Plan 6.1-B; manuscript L1187–1223,
`6.3-D`, plus family-uniform 10D → 4D vertical-flow quotient submersion). -/
def T_6_1_cartan_family_uniform_geometry_v1 : Prop :=
  ∀ (Tb Tin : ℝ), 1 < Tb → Tb < Tin →
    ∀ (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      let Ω : Set (GenerationParam k × ℂ) := a.base ×ˢ Metric.ball (0 : ℂ) Tin
      let Kbase : Set (GenerationParam k × ℂ) := a.retained ×ˢ Metric.closedBall (0 : ℂ) Tb
      ∃ (r₀ M : ℝ)
        (X : GenerationParam k → Record r₀)
        (S : UniformNativeTenSystem r₀ (Tin * M))
        (ρSlice rVertFlow rChart rSubm rSliceSubm : ℝ)
        (ΦVert : VerticalIndex → (GenerationParam k × ℂ) × (Column × ℂ) → Column)
        (eQuot eQuotInv : (GenerationParam k × ℂ) × Column → Column)
        (qQuot : (GenerationParam k × ℂ) × Column → Point)
        (W : CartanGenerationWitness k)
        (χ ψ : (GenerationParam k × ℂ) × Point → Point)
        (rNorm rInv : ℝ)
        (δGraph CGraph rQuot : ℝ),
        let Z : GenerationParam k × ℂ → Record r₀ := fun q => q.2 • X q.1
        let αJoint : (GenerationParam k × ℂ) × Column → End :=
          fun v => jointCoframe S.columns (Z v.1, v.2)
        let αInvJoint : (GenerationParam k × ℂ) × Column → End :=
          fun v => jointInverseCoframe S.columns (Z v.1, v.2)
        -- (1) Bounded original record family and amplitude scaling (L1187–1189, L1197–1198)
        0 < r₀ ∧ 0 ≤ M ∧
        AnalyticOnNhd ℂ X a.base ∧
        (∀ p ∈ a.base,
          ‖X p‖ ≤ M ∧
          scalarField (toFamily r₀ (X p)) = a.label p ∧
          ∀ r : ℕ, freeFields (toFamily r₀ (X p)) r =
            (generationPlus (a.input p) r, generationMinus (a.input p) r)) ∧
        (∀ q ∈ Ω, ‖Z q‖ ≤ Tin * M) ∧
        -- (2) Direct 10D Cartan coframe (4 horizontal + 6 vertical), structure equations,
        --     uniform invertibility bounds, vertical kernel ker θ, family-uniform 10D → 4D
        --     vertical-flow quotient submersion qQuot, and derived 4D slice Einstein metric
        --     (6.3-D, L1195, L1199–1206)
        0 < ρSlice ∧ ρSlice ≤ S.invRadius ∧ S.invRadius ≤ S.radius ∧
        0 < rVertFlow ∧ rVertFlow ≤ S.invRadius ∧
        0 < rChart ∧ rChart ≤ rVertFlow ∧
        0 < rSubm ∧ rSubm ≤ S.invRadius ∧
        0 < rSliceSubm ∧ rSliceSubm ≤ ρSlice ∧ rSliceSubm ≤ rChart ∧ rSliceSubm ≤ rSubm ∧
        AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × Column => S.U (Z v.1, v.2))
          (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
        AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × Column => S.columns (Z v.1, v.2))
          (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
        AnalyticOnNhd ℂ αJoint (Ω ×ˢ Metric.ball (0 : Column) S.radius) ∧
        AnalyticOnNhd ℂ αInvJoint (Ω ×ˢ Metric.ball (0 : Column) S.invRadius) ∧
        (∀ s : VerticalIndex,
          AnalyticOnNhd ℂ (ΦVert s) (Ω ×ˢ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow)) ∧
        AnalyticOnNhd ℂ eQuot (Ω ×ˢ Metric.ball (0 : Column) rChart) ∧
        AnalyticOnNhd ℂ eQuotInv (Ω ×ˢ Metric.ball (0 : Column) rSubm) ∧
        AnalyticOnNhd ℂ qQuot (Ω ×ˢ Metric.ball (0 : Column) rSubm) ∧
        (∀ (q : GenerationParam k × ℂ) (_hq : q ∈ Ω) (hZq : ‖Z q‖ ≤ Tin * M),
          let C := S.chart (Z q) hZq
          Constructed C ∧ HasCoframe C ∧ C.radius = S.radius ∧ coframe C 0 = 1 ∧
          (∀ (m : ℕ) (hm : m < 10),
            StandardExtensionLaw ⟨m, hm⟩
              (fun x => evaluation (outputRadius (S.stagePlan (m + 1) hm))
                (S.stageU (m + 1) hm (Z q, x)))
              (fun x => S.stageColumns m (Nat.le_of_lt hm) (Z q, x))
              (fun x => S.stageColumns (m + 1) hm (Z q, x))
              S.radius) ∧
          (∀ x ∈ Metric.ball (0 : Column) S.radius,
            ‖C.U x‖ ≤ outputBound S.plan ∧ coframe C x = αJoint (q, x)) ∧
          (∀ x ∈ Metric.ball (0 : Column) S.invRadius,
            ‖coframe C x - 1‖ ≤ (1 / 2 : ℝ) ∧
            coframe C x * inverseCoframe C x = 1 ∧
            inverseCoframe C x * coframe C x = 1 ∧
            ‖inverseCoframe C x‖ ≤ 2 ∧
            inverseCoframe C x = αInvJoint (q, x)) ∧
          HasStructure C S.radius ∧
          (∀ x v, EtaSkew (omega C x v)) ∧
          (∀ x ∈ Metric.ball (0 : Column) S.radius, ∀ (v : Column) (p : RecordPolynomial),
            directional v (fun y => evaluation (outputRadius C.plan) (C.U y) p) x =
              evaluation (outputRadius C.plan) (C.U x)
                (OriginalActualDataJacobiR1.actualrho (theta C x v, omega C x v) p)) ∧
          (∀ x ∈ Metric.ball (0 : Column) S.invRadius,
            (∀ s : Fin 3 ⊕ Fin 3, theta C x (frameColumn C x (verticalIndex s)) = 0) ∧
            LinearIndependent ℂ (fun s : Fin 3 ⊕ Fin 3 => frameColumn C x (verticalIndex s)) ∧
            Submodule.span ℂ (Set.range (fun s : Fin 3 ⊕ Fin 3 =>
              frameColumn C x (verticalIndex s))) = LinearMap.ker (theta C x).toLinearMap ∧
            Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6) ∧
          (∀ s : VerticalIndex,
            (∀ x ∈ Metric.ball (0 : Column) rVertFlow, ΦVert s (q, (x, 0)) = x) ∧
            ∀ p ∈ Metric.ball ((0 : Column), (0 : ℂ)) rVertFlow,
              ΦVert s (q, p) ∈ Metric.ball (0 : Column) S.invRadius ∧
              HasDerivAt (fun t : ℂ => ΦVert s (q, (p.1, t)))
                (verticalField C (generator s) (ΦVert s (q, p))) p.2 ∧
              ∀ u v : Column,
                nativeMetric C (ΦVert s (q, p))
                  (spatialDerivative (fun w => ΦVert s (q, w)) p u)
                  (spatialDerivative (fun w => ΦVert s (q, w)) p v) =
                  nativeMetric C p.1 u v) ∧
          (∀ x : Column,
            eQuot (q, x) = composite (fun s p => ΦVert s (q, p)) verticalOrder x) ∧
          (∀ y : Column, qQuot (q, y) = thetaProjection (eQuotInv (q, y))) ∧
          eQuot (q, 0) = 0 ∧
          HasFDerivAt (fun z => eQuot (q, z)) (ContinuousLinearMap.id ℂ Column) 0 ∧
          eQuotInv (q, 0) = 0 ∧
          HasFDerivAt (fun z => eQuotInv (q, z)) (ContinuousLinearMap.id ℂ Column) 0 ∧
          qQuot (q, 0) = 0 ∧
          (∀ x ∈ Metric.ball (0 : Column) rChart,
            Admissible (fun s p => ΦVert s (q, p)) rVertFlow verticalOrder x) ∧
          (∀ y ∈ Metric.ball (0 : Column) rSubm,
            eQuotInv (q, y) ∈ Metric.ball (0 : Column) rChart ∧
            eQuot (q, eQuotInv (q, y)) = y) ∧
          (∀ x ∈ Metric.ball (0 : Column) rSliceSubm,
            eQuot (q, x) ∈ Metric.ball (0 : Column) rSubm ∧
            eQuotInv (q, eQuot (q, x)) = x ∧
            qQuot (q, eQuot (q, x)) = thetaProjection x) ∧
          (∀ z ∈ Metric.ball (0 : Point) rSliceSubm,
            embedding z ∈ Metric.ball (0 : Column) rSubm ∧
            qQuot (q, embedding z) = z) ∧
          (∀ y ∈ Metric.ball (0 : Column) rSubm,
            qQuot (q, y) ∈ Metric.ball (0 : Point) ρSlice ∧
            Function.Surjective (fderiv ℂ (fun z => qQuot (q, z)) y) ∧
            (∀ u : Column, fderiv ℂ (fun z => qQuot (q, z)) y u = 0 ↔ theta C y u = 0) ∧
            (∀ B : Matrix Index Index ℂ, EtaSkew B →
              fderiv ℂ (fun z => qQuot (q, z)) y (verticalField C B y) = 0) ∧
            ∀ u v : Column,
              nativeMetric C y u v =
                MetricFrameOperations.pair (actualMetric C (qQuot (q, y)))
                  (fderiv ℂ (fun z => qQuot (q, z)) y u)
                  (fderiv ℂ (fun z => qQuot (q, z)) y v)) ∧
          MetricDomain C ρSlice ∧
          HasLeviCivita C ρSlice ∧
          HasOriginalCurvature C ρSlice ∧
          HasEinstein C ρSlice ∧
          recoveredFamily C = toFamily r₀ (Z q)) ∧
        -- (3) Marked normal coordinates χ, two-sided inverse ψ = χ⁻¹, radial orthonormal frame,
        --     exact bridge W.metric = χ*(actualMetric C), and full CartanGenerationWitness /
        --     IsOriginalPhysicalFamily compatibility (L1208–1210)
        0 < rNorm ∧ rNorm ≤ W.radius ∧ 0 < rInv ∧ rInv ≤ ρSlice ∧
        W.Tb = Tb ∧ W.Tin = Tin ∧
        IsCartanGenerationWitness P a W ∧
        (∀ t : ℝ, 1 < t → t < Tin → IsCartanGenerationWitness P a {W with Tb := t}) ∧
        AnalyticOnNhd ℂ χ (Ω ×ˢ Metric.ball (0 : Point) W.radius) ∧
        AnalyticOnNhd ℂ ψ (Ω ×ˢ Metric.ball (0 : Point) rInv) ∧
        AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
          W.geodesic v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2)
          (Ω ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius) ∧
        (∀ l m, AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
          W.parallelTractor v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2 l m)
          (Ω ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius)) ∧
        (∀ l m, AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
          (W.parallelTractor v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2)⁻¹ l m)
          (Ω ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius)) ∧
        (∀ (q : GenerationParam k × ℂ) (_hq : q ∈ Ω) (hZq : ‖Z q‖ ≤ Tin * M),
          let C := S.chart (Z q) hZq
          χ (q, 0) = 0 ∧
          HasFDerivAt (fun z => χ (q, z)) (ContinuousLinearMap.id ℂ Point) 0 ∧
          ψ (q, 0) = 0 ∧
          HasFDerivAt (fun z => ψ (q, z)) (ContinuousLinearMap.id ℂ Point) 0 ∧
          (∀ y ∈ Metric.ball (0 : Point) rInv,
            ψ (q, y) ∈ Metric.ball (0 : Point) W.radius ∧ χ (q, ψ (q, y)) = y) ∧
          (∀ x ∈ Metric.ball (0 : Point) rNorm,
            χ (q, x) ∈ Metric.ball (0 : Point) rInv ∧ ψ (q, χ (q, x)) = x) ∧
          (∀ x ∈ Metric.ball (0 : Point) W.radius,
            χ (q, x) ∈ Metric.ball (0 : Point) ρSlice ∧
            W.metric q.1 q.2 x =
              ActualNonlinearMetricPullback.pullback (fun z => χ (q, z)) (actualMetric C) x) ∧
          W.metric q.1 q.2 0 = FixedTangent.metric ∧
          (∀ b c : Index, fderiv ℂ (fun y => W.metric q.1 q.2 y b c) 0 = 0) ∧
          IsHitFlowData (W.metric q.1 q.2) (W.frame q.1 q.2) (W.geodesic q.1 q.2)
            W.radius W.chartRadius W.velocityBound W.timeRadius ∧
          IsTractorTransportOn (q.2 * a.label q.1) (W.metric q.1 q.2)
            W.chartRadius W.velocityBound W.timeRadius
            (W.geodesic q.1 q.2) (W.parallelTractor q.1 q.2) ∧
          ∀ u ∈ flowDom W.chartRadius W.velocityBound W.timeRadius,
            (W.parallelTractor q.1 q.2 u.1 u.2.1 u.2.2).det ≠ 0) ∧
        -- (4) Uniform bounds on fixed finite-order derivatives and inverses (L1195, L1203–1204, L1210)
        (∀ d : ℕ, ∃ Cd : ℝ, 0 ≤ Cd ∧
          -- (4a) (ε, spatial) derivatives uniformly over a.base × closedBall 0 Tb
          (∀ p ∈ a.base, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tb,
            (∀ x ∈ Metric.ball (0 : Column) (S.invRadius / 2),
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Column => αJoint ((p, v.1), v.2)) (ε, x)‖ ≤ Cd ∧
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Column => αInvJoint ((p, v.1), v.2)) (ε, x)‖ ≤ Cd) ∧
            (∀ x ∈ Metric.ball (0 : Column) (rChart / 2),
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Column => eQuot ((p, v.1), v.2)) (ε, x)‖ ≤ Cd) ∧
            (∀ y ∈ Metric.ball (0 : Column) (rSubm / 2),
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Column => eQuotInv ((p, v.1), v.2)) (ε, y)‖ ≤ Cd ∧
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Column => qQuot ((p, v.1), v.2)) (ε, y)‖ ≤ Cd) ∧
            (∀ x ∈ Metric.ball (0 : Point) (rNorm / 2),
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => χ ((p, v.1), v.2)) (ε, x)‖ ≤ Cd) ∧
            (∀ y ∈ Metric.ball (0 : Point) (rInv / 2),
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => ψ ((p, v.1), v.2)) (ε, y)‖ ≤ Cd) ∧
            (∀ x ∈ Metric.ball (0 : Point) (W.radius / 2), ∀ i j : Index,
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => W.metric p v.1 v.2 i j) (ε, x)‖ ≤ Cd ∧
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => (W.metric p v.1 v.2)⁻¹ i j) (ε, x)‖ ≤ Cd ∧
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => W.frame p v.1 v.2 i j) (ε, x)‖ ≤ Cd ∧
              ‖iteratedFDeriv ℂ d (fun v : ℂ × Point => (W.frame p v.1 v.2)⁻¹ i j) (ε, x)‖ ≤ Cd) ∧
            (∀ u ∈ flowDom (W.chartRadius / 2) (W.velocityBound / 2) (W.timeRadius / 2),
              ‖iteratedFDeriv ℂ d (fun v : ℂ × (Point × Point × ℂ) =>
                W.geodesic p v.1 v.2.1 v.2.2.1 v.2.2.2) (ε, u)‖ ≤ Cd ∧
              ∀ l m : Fin 6,
                ‖iteratedFDeriv ℂ d (fun v : ℂ × (Point × Point × ℂ) =>
                  W.parallelTractor p v.1 v.2.1 v.2.2.1 v.2.2.2 l m) (ε, u)‖ ≤ Cd ∧
                ‖iteratedFDeriv ℂ d (fun v : ℂ × (Point × Point × ℂ) =>
                  (W.parallelTractor p v.1 v.2.1 v.2.2.1 v.2.2.2)⁻¹ l m) (ε, u)‖ ≤ Cd)) ∧
          -- (4b) full joint (p, ε, spatial) derivatives uniformly over a.retained × closedBall 0 Tb
          (∀ q ∈ Kbase,
            (∀ x ∈ Metric.ball (0 : Column) (S.invRadius / 2),
              ‖iteratedFDeriv ℂ d αJoint (q, x)‖ ≤ Cd ∧
              ‖iteratedFDeriv ℂ d αInvJoint (q, x)‖ ≤ Cd) ∧
            (∀ x ∈ Metric.ball (0 : Column) (rChart / 2),
              ‖iteratedFDeriv ℂ d eQuot (q, x)‖ ≤ Cd) ∧
            (∀ y ∈ Metric.ball (0 : Column) (rSubm / 2),
              ‖iteratedFDeriv ℂ d eQuotInv (q, y)‖ ≤ Cd ∧
              ‖iteratedFDeriv ℂ d qQuot (q, y)‖ ≤ Cd) ∧
            (∀ x ∈ Metric.ball (0 : Point) (rNorm / 2),
              ‖iteratedFDeriv ℂ d χ (q, x)‖ ≤ Cd) ∧
            (∀ y ∈ Metric.ball (0 : Point) (rInv / 2),
              ‖iteratedFDeriv ℂ d ψ (q, y)‖ ≤ Cd) ∧
            (∀ x ∈ Metric.ball (0 : Point) (W.radius / 2), ∀ i j : Index,
              ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point =>
                W.metric v.1.1 v.1.2 v.2 i j) (q, x)‖ ≤ Cd ∧
              ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point =>
                (W.metric v.1.1 v.1.2 v.2)⁻¹ i j) (q, x)‖ ≤ Cd ∧
              ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point =>
                W.frame v.1.1 v.1.2 v.2 i j) (q, x)‖ ≤ Cd ∧
              ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × Point =>
                (W.frame v.1.1 v.1.2 v.2)⁻¹ i j) (q, x)‖ ≤ Cd) ∧
            (∀ u ∈ flowDom (W.chartRadius / 2) (W.velocityBound / 2) (W.timeRadius / 2),
              ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
                W.geodesic v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2) (q, u)‖ ≤ Cd ∧
              ∀ l m : Fin 6,
                ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
                  W.parallelTractor v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2 l m) (q, u)‖ ≤ Cd ∧
                ‖iteratedFDeriv ℂ d (fun v : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
                  (W.parallelTractor v.1.1 v.1.2 v.2.1 v.2.2.1 v.2.2.2)⁻¹ l m) (q, u)‖ ≤ Cd))) ∧
        -- (5) Canonical tractor sections I_ε, X, scale-plane Gram det = -1,
        --     parallelism of I_ε, and affine line of X along null geodesics (L1212–1222)
        (∀ q ∈ Ω,
          let Λ := q.2 * a.label q.1
          trForm (trI Λ) (trI Λ) = -Λ / 3 ∧
          trForm (trI Λ) trX = 1 ∧
          trForm trX trX = 0 ∧
          trForm (trI Λ) (trI Λ) * trForm trX trX -
            trForm (trI Λ) trX * trForm trX (trI Λ) = -1 ∧
          ∀ u ∈ flowDom W.chartRadius W.velocityBound W.timeRadius,
            metricPair (W.metric q.1 q.2 u.1) u.2.1 u.2.1 = 0 →
            (W.parallelTractor q.1 q.2 u.1 u.2.1 u.2.2).mulVec (trI Λ) = trI Λ ∧
            (W.parallelTractor q.1 q.2 u.1 u.2.1 u.2.2).mulVec (trTheta u.2.1) =
              trTheta (deriv (W.geodesic q.1 q.2 u.1 u.2.1) u.2.2) ∧
            (W.parallelTractor q.1 q.2 u.1 u.2.1 u.2.2).mulVec
              (trX + u.2.2 • trTheta u.2.1) = trX) ∧
        -- (6) Uniform convex parent disc, connected-fiber margin, and uniform Hausdorff
        --     short-flow quotient / contact + tractor bundle atlas / sky embeddings (L1222)
        0 < δGraph ∧ δGraph ≤ W.chartRadius ∧ 0 ≤ CGraph ∧ (36 * δGraph) * CGraph < 1 / 2 ∧
        0 < rQuot ∧ rQuot ≤ δGraph / 5 ∧ rQuot ≤ W.timeRadius / 32 ∧
        -- (6a) Convex parent disc and convex connected inner-ball graph sublevels
        (∀ q ∈ Ω, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart δGraph c →
          let p := (p1Hat c.1, p1Hat c.2)
          let f := W.geodesic q.1 q.2 (hitBase c w) (canonDir (W.frame q.1 q.2) c w)
          ∃ θ : ℂ → ℂ, θ 0 = 0 ∧ DifferentiableOn ℂ θ (Metric.ball 0 δGraph) ∧
            (∀ u ∈ Metric.ball 0 δGraph, ‖θ u‖ < W.timeRadius / 2 ∧ f (θ u) p = u) ∧
            let G := fun u => (toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)
            (∀ u ∈ Metric.ball 0 δGraph, HasDerivAt G (deriv G u) u ∧
              HasDerivAt (deriv G) (deriv (deriv G) u) u ∧
              1 ≤ ‖deriv G u‖ ∧ ‖deriv (deriv G) u‖ ≤ CGraph ∧ ‖G u‖ ≤ 36 * δGraph) ∧
            ∀ r : ℝ, 0 < r →
              let sub := {u ∈ Metric.ball 0 δGraph | ‖G u‖ < r}
              let lift := fun u => (f (θ u), deriv f (θ u))
              Convex ℝ sub ∧ IsPreconnected (lift '' sub)) ∧
        -- (6b) Family-uniform Hausdorff short-flow quotient, contact + rank-6 tractor atlas,
        --      sky embeddings, and maximal connected integral leaves on ball 0 rQuot
        (∀ q ∈ Ω, ∀ r : ℝ, 0 < r → r ≤ rQuot →
          let g := W.metric q.1 q.2
          let F := W.frame q.1 q.2
          let γ := W.geodesic q.1 q.2
          let P₀ := W.parallelTractor q.1 q.2
          let Λ := q.2 * a.label q.1
          let L := Relation.EqvGen.setoid
            (shortFlowStep g γ r W.chartRadius W.velocityBound W.timeRadius)
          let Qsp := Quotient L
          let e := Equiv.refl (Bool × Bool)
          let φ := hitTransition F γ W.timeRadius W.chartRadius e
          let sc := hitContactScale F γ W.timeRadius e φ
          IsClosed {b : ShortDirection g r × ShortDirection g r |
            shortFlowRelated g γ r W.chartRadius W.velocityBound W.timeRadius b.1 b.2} ∧
          IsOpenQuotientMap (Quotient.mk L) ∧
          T2Space Qsp ∧
          (∀ x : Point, ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
            let sky := {P : ShortDirection g r | ∃ k : Point, shortRep P x k}
            IsClosedEmbedding (fun P : sky => Quotient.mk L P.val)) ∧
          (∀ P₀' : ShortDirection g r,
            let integral := fun S' : Set (ShortDirection g r) =>
              IsPreconnected S' ∧ ∀ y : S',
                ∃ (V : Set ℂ) (c₀ k₀ : ℂ → Point) (em : V → S'),
                  IsOpen V ∧ IsPreconnected V ∧ Topology.IsOpenEmbedding em ∧ y ∈ Set.range em ∧
                  (∀ t : V, shortRep (em t).val (c₀ t) (k₀ t)) ∧
                  ∀ u ∈ V, AnalyticAt ℂ c₀ u ∧ AnalyticAt ℂ k₀ u ∧
                    ‖(toLp 2 (c₀ u) : EuclideanSpace ℂ Index)‖ < r ∧ k₀ u ≠ 0 ∧
                    metricPair (g (c₀ u)) (k₀ u) (k₀ u) = 0 ∧ deriv c₀ u ≠ 0 ∧
                    (∃ s₀ : ℂ, deriv c₀ u = s₀ • k₀ u) ∧
                    ∃ b₀ : ℂ, deriv k₀ u + christoffelAction g (c₀ u) (deriv c₀ u) (k₀ u) =
                      b₀ • k₀ u
            IsGreatest {S' | P₀' ∈ S' ∧ integral S'}
              {Q' | shortFlowRelated g γ r W.chartRadius W.velocityBound W.timeRadius P₀' Q'}) ∧
          ∃ (c : Qsp → Bool × Bool) (U : Qsp → Set (Fin 5 → ℂ)) (aMap : (A : Qsp) → U A → Qsp),
            let O := fun A B => {w | ∃ hw : w ∈ U A, aMap A ⟨w, hw⟩ ∈ Set.range (aMap B)}
            let ψ' := fun A B => φ (c A) (c B)
            let G := fun A B => tractorTransition F γ P₀ W.timeRadius e φ (c A) (c B)
            (∀ A, IsOpenEmbedding (aMap A) ∧ A ∈ Set.range (aMap A) ∧
              ∀ (w : U A) B, aMap A w = B ↔
                shortChartIncidence g F γ r W.chartRadius W.velocityBound W.timeRadius
                  (c A) w.val B) ∧
            (∀ A B (w : U A) (z : U B), aMap A w = aMap B z ↔
              w.val ∈ O A B ∧ ψ' A B w.val = z.val) ∧
            IsHoloAtlas 5 U O ψ' ∧
            IsHoloContact U O ψ' (fun A => hilbertForm g F e (c A))
              (fun A B => sc (c A) (c B)) ∧
            IsHoloBundle U O ψ' 6 G ∧
            IsBundleQuadForm U O ψ' G tractorChartForm ∧
            IsBundleSectionOn O ψ' G U (tractorI Λ) ∧
            IsAffineLineSubbundle U O ψ' G tractorY (fun A => tractorT e (c A)) ∧
            (∀ A B, ∀ w ∈ O A B, ∃ τ : ℂ,
              canonHitAt F γ W.timeRadius (hitBase (c A) w) (canonDir F (c A) w)
                (c B) (ψ' A B w) (sc (c A) (c B) w)⁻¹ τ ∧
              ∀ u : Fin 6 → ℂ, trFrame (F (hitBase (c B) (ψ' A B w))) ((G A B w).mulVec u) =
                (P₀ (hitBase (c A) w) (canonDir F (c A) w) τ).mulVec
                  (trFrame (F (hitBase (c A) w)) u)) ∧
            ∀ (x : Point), ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
              let Q := skyFamily F γ W.timeRadius W.chartRadius e
              let G₀ := tractorTransition F γ P₀ W.timeRadius e φ
              let E := skyFrame F γ P₀ W.timeRadius W.chartRadius e φ
              let Ltr := skyTransl F γ W.timeRadius W.chartRadius e φ
              let O₀ := fun i j => hitOverlap F γ W.timeRadius W.chartRadius i j
              (∀ k₀ : Fin 6, IsSkyVecSection O₀ φ G₀ (Q x) 0 0 (E x k₀)) ∧
              IsSkyVecSection O₀ φ G₀ (Q x) 1 1 (Ltr x) ∧
              SkyNowhereZero O₀ (Q x) (Ltr x) ∧
              ∀ (a₀ b : Bool) (z : ℂ × ℂ), ∃ q₀ : ShortDirection g r,
                shortRep q₀ x ((F x).mulVec (nullDir (a₀, b) z)) ∧
                shortChartIncidence g F γ r W.chartRadius W.velocityBound W.timeRadius
                  (Q x a₀ b z).1 (Q x a₀ b z).2 (Quotient.mk L q₀) ∧
                ∀ A (w : U A), aMap A w = Quotient.mk L q₀ →
                  atlasCoord φ (Q x a₀ b z) (c A) = w.val ∧
                  LinearIndependent ℂ (fun k₀ => E x k₀ a₀ b z (c A)) ∧
                  (∀ k₀, DifferentiableAt ℂ (fun y : Point × (ℂ × ℂ) =>
                    E y.1 k₀ a₀ b y.2 (c A)) (x, z)) ∧
                  tractorI Λ (c A) w.val = ∑ k₀, trI Λ k₀ • E x k₀ a₀ b z (c A) ∧
                  (∃ t : ℂ, ∑ k₀, trX k₀ • E x k₀ a₀ b z (c A) =
                    tractorY (c A) w.val + t • tractorT e (c A) w.val) ∧
                  ∃ u : ℂ, Ltr x a₀ b z (c A) = u • tractorT e (c A) w.val)

end ProjectiveTwistorEinsteinGerms.Cards
