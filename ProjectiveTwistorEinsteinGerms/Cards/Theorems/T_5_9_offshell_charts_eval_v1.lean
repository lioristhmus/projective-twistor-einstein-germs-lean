module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1

/-!
# Block I-B Card B4b1: `W`-Free Family-Uniform Chart & Evaluation Supply (`T_5_9_offshell_charts_eval_v1`)

General-metric, `W`-free counterpart of `T_6_2_an30_chart_supply_v2`: given a compact subset `C` of
an open parameter set `Ω`, jointly analytic hit-flow data `(g, F, γ)` and Moser contact endpoints
`(M, μ)` on `Ω ×ˢ k5Tube nR dR`, and any upper direction cap `1 < rDir_cap`, constructs the
uniform four-evaluation pair `(I, E4)` on `A₀ ×ˢ ball 0 ρE` and, for every `cap > 0`, capped
`an11Domains` parameters with `Rd ≤ rDir_cap`, `δ₁ ≤ cap`, `12 * δ₁ ≤ ρE`, `R₁ ≤ 1 + cap`,
inverse Moser maps `J`, graph/evaluation tuple `G`, multiplier lower bounds, overlap-core gap,
and pointwise evaluation/graph/sky blocks.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Topology

/-- `W`-free chart, evaluation, overlap-core, and sky-readout supply around compact `C ⊆ Ω`. -/
def T_5_9_offshell_charts_eval_v1 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] [ProperSpace E]
    (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (Ω C : Set E), IsOpen Ω → IsCompact C → C ⊆ Ω →
    ∀ (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ)
      (γ : E × (Point × Point × ℂ) → Point) (ρ₀ R K T : ℝ),
      0 < R →
      (∀ p ∈ Ω,
        IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => γ (p, x, k, t)) ρ₀ R K T ∧
        IsHitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t)) T R P.physicalChart
          (hitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t)) T R P.physicalChart)) →
      (∀ a b, AnalyticOnNhd ℂ (fun q => F q a b) (Ω ×ˢ ball (0 : Point) R)) →
      AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T) →
      (∀ i, AnalyticOnNhd ℂ (materialSkyBranch F γ T R (P.physicalChart i))
        (materialSkyDomain Ω R)) →
    ∀ (nR dR : ℝ) (M : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ),
      0 < nR → 1 < dR →
      (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR)) →
      (∀ i, AnalyticOnNhd ℂ (μ i) (Ω ×ˢ k5Tube nR dR)) →
      IsJointPhysicalContactEndpoint (P := P) (F := F) (M := M)
        (O := fun _ => Ω ×ˢ k5Tube nR dR) g μ →
      (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
        M i (p, z) = generationFlatToPhysical z ∧
        fderiv ℂ (fun w => M i (p, w)) z = fderiv ℂ generationFlatToPhysical z) →
    ∀ rDir_cap : ℝ, 1 < rDir_cap →
    ∃ (A₀ : Set E) (I E4 : E × MPt → MPt) (ρE : ℝ),
      IsOpen A₀ ∧ C ⊆ A₀ ∧ 0 < ρE ∧
      (∀ p ∈ A₀, ∀ y ∈ ball (0 : MPt) ρE,
        AnalyticAt ℂ I (p, y) ∧ AnalyticAt ℂ E4 (p, y) ∧
        AnalyticAt ℂ I (p, E4 (p, y)) ∧ AnalyticAt ℂ E4 (p, I (p, y)) ∧
        I (p, E4 (p, y)) = y ∧ E4 (p, I (p, y)) = y) ∧
      (∀ p ∈ A₀,
        I (p, 0) = 0 ∧ E4 (p, 0) = 0 ∧
        HasFDerivAt (fun x => I (p, x)) (ContinuousLinearMap.id ℂ MPt) 0 ∧
        HasFDerivAt (fun x => E4 (p, x)) (ContinuousLinearMap.id ℂ MPt) 0) ∧
      ∀ cap : ℝ, 0 < cap →
      ∃ (A : Set E) (δ Rd r rg aff δ₁ R₁ η m : ℝ)
        (J : K5Chart → E × P9Pt → P9Pt)
        (G : (E × MPt → ℂ) → E → StoredRayTuple ℂ),
        A ⊆ A₀ ∧ A ⊆ Ω ∧ IsOpen A ∧ C ⊆ A ∧
        0 < δ ∧ δ ≤ nR ∧ 1 < Rd ∧ Rd ≤ dR ∧ Rd ≤ 5 / 4 ∧ Rd ≤ rDir_cap ∧
        0 < r ∧ r ≤ rg ∧ 0 < aff ∧ 0 < m ∧ 0 < δ₁ ∧ 1 < R₁ ∧ η < 1 ∧ 3 / 4 < η - m ∧
        δ₁ ≤ cap ∧ 12 * δ₁ ≤ ρE ∧ δ₁ ≤ R ∧ R₁ ≤ 1 + cap ∧ δ + m < nR ∧ Rd + m < dR ∧
        (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R c) ∧
        (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
        (∀ dens p x, storedEval (G dens p) true x = I (p, x) ∧
          storedEval (G dens p) false x = E4 (p, x)) ∧
        (∀ dens p x, G dens p (.density false) x = dens (p, x) ∧
          G dens p (.density true) x = (dens (p, x))⁻¹) ∧
        (∃ lam : ℝ, 0 < lam ∧ ∀ p ∈ A, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
          lam < ‖μ i (p, z)‖) ∧
        (∀ p ∈ A, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
          (i.2 ≠ j.2 → 1 / 2 < ‖M i (p, z) 3‖) ∧ (i.1 ≠ j.1 → 1 / 2 < ‖M i (p, z) 4‖)) ∧
        (∀ p ∈ A, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
          M j (p, J j (p, hitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
            T R P.physicalChart i j (M i (p, z)))) =
            hitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
              T R P.physicalChart i j (M i (p, z))) ∧
        (∀ p ∈ A, ∀ z ∈ thickening m (k5Tube δ Rd), (p, z) ∈ Ω ×ˢ k5Tube nR dR) ∧
        (∀ p ∈ A, ∀ i, ∀ w ∈ thickening m (launchPhysicalTube δ₁ R₁),
          AnalyticAt ℂ (J i) (p, w)) ∧
        (∀ p ∈ A, ∀ i, ∀ z ∈ k5Tube δ Rd, J i (p, M i (p, z)) = z) ∧
        (∀ p ∈ A, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
          M i (p, z) ∈ launchPhysicalTube δ₁ R₁) ∧
        (∀ p ∈ A, ∀ dens i, ∀ x ∈ ball (0 : MPt) r, ∀ v : K5Dir, ‖v‖ < Rd + m →
          AnalyticAt ℂ (fun w : E × (MPt × K5Dir) => G dens w.1 (.graph i) w.2) (p, (x, v)) ∧
          ∀ s, AnalyticAt ℂ (fun w : E × (MPt × K5Dir) =>
            G dens w.1 (.graphDirectionInverse i s) w.2) (p, (x, v))) ∧
        (∀ p ∈ A, ∀ dens i, ∀ x ∈ ball (0 : MPt) (2 * rg), ∀ v : K5Dir, ‖v‖ < Rd + m →
          AnalyticAt ℂ (fun w : E × (MPt × K5Dir) =>
            G dens w.1 (.graphBeforeEvaluation i) w.2) (p, (x, v))) ∧
        (∀ p ∈ A, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
          AnalyticAt ℂ (fun w : E × P9Pt => J j (w.1, hitTransition (fun y => F (w.1, y))
            (fun x k t => γ (w.1, x, k, t)) T R P.physicalChart i j (M i w))) (p, z) ∧
          (p, J j (p, hitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
            T R P.physicalChart i j (M i (p, z)))) ∈ Ω ×ˢ k5Tube nR dR ∧
          AnalyticAt ℂ (fun w : E × P9Pt => hitContactScale (fun y => F (w.1, y))
            (fun x k t => γ (w.1, x, k, t)) T P.physicalChart
            (hitTransition (fun y => F (w.1, y)) (fun x k t => γ (w.1, x, k, t))
              T R P.physicalChart) i j (M i w)) (p, z) ∧
          hitContactScale (fun y => F (p, y)) (fun x k t => γ (p, x, k, t)) T P.physicalChart
            (hitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
              T R P.physicalChart) i j (M i (p, z)) ≠ 0) ∧
        (∀ p ∈ A, ∀ (Y : E → StoredRayTuple ℂ),
          (∀ q l z, storedMoser (Y q) l false z = M l (q, z)) →
          ∀ i j,
            launchConjugateOverlap (Y p) (fun _ => k5Tube δ Rd)
              (fun i j => hitOverlap (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
                T R (P.physicalChart i) (P.physicalChart j))
              (hitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
                T R P.physicalChart) i j ⊆
            launchOverlapCore δ Rd η i j) ∧
        ∀ p ∈ A, ∀ r' m' : ℝ, 0 < r' → r' ≤ r → 0 < m' → m' ≤ m →
          ∀ (dens : E × MPt → ℂ), (∀ x, dens (p, x) ≠ 0) → dens (p, 0) = 1 →
          ∀ (μ' : K5Chart → E × P9Pt → ℂ) (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt),
            let D := an11Domains δ Rd r' rg aff δ₁ R₁ η m'
            let Yp := launchMoserFields M J μ' φ₀ (G dens p) p
            AN12EvaluationBlock D Yp ∧
            AN49GraphClause P D Yp D.chart
              (fun i j => hitOverlap (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
                T R (P.physicalChart i) (P.physicalChart j))
              (hitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
                T R P.physicalChart)
              (skyFamily (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
                T R P.physicalChart) ∧
            (∀ x ∈ ball (0 : MPt) r', ∀ i (q : K5Dir), ‖q‖ < Rd →
              atlasCoord (hitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
                T R P.physicalChart)
                (launchOldPoint P Yp (skyFamily (fun y => F (p, y))
                  (fun x k t => γ (p, x, k, t)) T R P.physicalChart) i x q) i ∈
                canonChart R (P.physicalChart i) ∧
              (∀ s, atlasCoord (hitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
                T R P.physicalChart)
                (launchOldPoint P Yp (skyFamily (fun y => F (p, y))
                  (fun x k t => γ (p, x, k, t)) T R P.physicalChart) i x q) i ∈
                D.core (.moser i true s)) ∧
              (storedEval Yp true x, q) ∈ D.core (.graphBeforeEvaluation i) ∧
              Yp (.graph i) (x, q) = Yp (.graphBeforeEvaluation i) (storedEval Yp true x, q) ∧
              ∃ u ∈ D.chart i, storedMoser Yp i false u =
                atlasCoord (hitTransition (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
                  T R P.physicalChart)
                  (launchOldPoint P Yp (skyFamily (fun y => F (p, y))
                    (fun x k t => γ (p, x, k, t)) T R P.physicalChart) i x q) i) ∧
            ∀ y ∈ ball (0 : MPt) r', ∀ (c : Bool × Bool) (u : ℂ × ℂ),
              ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
              ∃ v ∈ k5Tube δ Rd, storedMoser Yp (P.physicalChart.symm c) false v =
                (skyBranch (fun y => F (p, y)) (fun x k t => γ (p, x, k, t))
                  T R (storedEval Yp true y) c u).1

end ProjectiveTwistorEinsteinGerms.Cards

end
