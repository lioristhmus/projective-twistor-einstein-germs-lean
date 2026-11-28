module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential

/-!
# Uniform physical Jacobi graph with zero optical potential on a witness (Section 6.2, block AN26)

for a Cartan generation witness with `W.Tb = 2`, jointly analytic geodesics, a compact retained
parameter set `K₁ ⊆ a.base`, and compact hit-chart subsets `S c ⊆ canonChart W.chartRadius c`,
there exist open neighborhoods `N' ⊇ K₁`, `V c ⊇ S c`, and a single time radius `δ ∈ (0, W.timeRadius]`
carrying a parallel null frame and normalized screen Jacobi pair along every physical ray whose
Jacobi graph `Y⁻¹ * Z` is regular, analytic, and has zero optical potential on `‖t‖ < δ`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1238–1256 (Prop. 5.3 / notes §14).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Uniform physical Jacobi graph with zero optical potential along the canonical rays of a
Cartan generation witness on a compact parameter and hit-chart set. -/
def T_6_2_an26_witness_uniform_graph : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}, IsOpen a.base →
    a.base.Nonempty → ∀ {W : CartanGenerationWitness k},
    IsCartanGenerationWitness P a W → W.Tb = 2 →
    AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ Metric.ball (0 : ℂ) 3) ×ˢ
        flowDom W.chartRadius W.velocityBound W.timeRadius) →
    ∀ {K₁ : Set (GenerationParam k)}, IsCompact K₁ → K₁ ⊆ a.base →
    ∀ {S : Bool × Bool → Set (Fin 5 → ℂ)}, (∀ c, IsCompact (S c)) →
    (∀ c, S c ⊆ canonChart W.chartRadius c) →
    ∃ (N' : Set (GenerationParam k)) (V : Bool × Bool → Set (Fin 5 → ℂ)) (δ : ℝ),
      IsOpen N' ∧ K₁ ⊆ N' ∧ (∀ c, IsOpen (V c) ∧ S c ⊆ V c) ∧
      0 < δ ∧ δ ≤ W.timeRadius ∧
      ∀ c, ∃ (B : (GenerationParam k × ℂ) × (Fin 5 → ℂ) → Matrix Index Index ℂ)
        (H : ((GenerationParam k × ℂ) × (Fin 5 → ℂ)) × ℂ → Matrix Index Index ℂ)
        (Y Vy Z Wz : ((GenerationParam k × ℂ) × (Fin 5 → ℂ)) × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ q ∈ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ canonChart W.chartRadius c,
          (B q).col (0, 0) = canonDir (W.frame q.1.1 q.1.2) c q.2) ∧
        (∀ q ∈ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ canonChart W.chartRadius c, H (q, 0) = B q ∧
          (∀ t : ℂ, ‖t‖ < W.timeRadius →
            (H (q, t)).col (0, 0) = deriv (fun s : ℂ =>
              W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) s) t ∧
            (H (q, t)).det ≠ 0 ∧
            (H (q, t)).transpose * W.metric q.1.1 q.1.2
                (W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) t) * H (q, t) =
              Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) ∧
            ∀ i : Index, HasDerivAt (fun s => (H (q, s)).col i)
              (-christoffelAction (W.metric q.1.1 q.1.2)
                (W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) t)
                (deriv (fun s : ℂ =>
                  W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) s) t)
                ((H (q, t)).col i)) t) ∧
          IsNormalizedScreenJacobiPair W.timeRadius
            (fun t => opticalScreenCurvature (W.metric q.1.1 q.1.2)
              (W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) t)
              (deriv (fun s : ℂ =>
                W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) s) t)
              (fun l => (H (q, t)).col (1, l)))
            (fun t => Y (q, t)) (fun t => Vy (q, t)) (fun t => Z (q, t)) (fun t => Wz (q, t))) ∧
        ∀ p ∈ N', ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ w ∈ V c,
          p ∈ a.base ∧ w ∈ canonChart W.chartRadius c ∧
          ∀ t : ℂ, ‖t‖ < δ →
            H (((p, ε), w), 0) = B ((p, ε), w) ∧
            (H (((p, ε), w), t)).col (0, 0) =
              deriv (fun s : ℂ =>
                W.geodesic p ε (hitBase c w) ((B ((p, ε), w)).col (0, 0)) s) t ∧
            (Y (((p, ε), w), t)).det ≠ 0 ∧
            (∀ i j, AnalyticAt ℂ (fun u => ((Y u)⁻¹ * Z u) i j) (((p, ε), w), t)) ∧
            (matDeriv 1 (fun s => (Y (((p, ε), w), s))⁻¹ * Z (((p, ε), w), s)) t).det ≠ 0 ∧
            opticalPotential (fun s => (Y (((p, ε), w), s))⁻¹ * Z (((p, ε), w), s)) t = 0

end ProjectiveTwistorEinsteinGerms.Cards
