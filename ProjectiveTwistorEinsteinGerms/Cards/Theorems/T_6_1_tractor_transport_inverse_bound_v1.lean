module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

/-!
# Block C-1: Joint Tractor Transport, Uniform Grönwall Bound, Invertibility, and Analytic Inverse `P⁻¹`

Constructs jointly holomorphic tractor parallel transport `P` for a bounded family of metrics and
geodesic flows, proves a family-uniform Grönwall entry bound `‖P‖ ≤ C_P`, derives `P.det ≠ 0` and
the explicit algebraic inverse `P⁻¹ = H_x⁻¹ * Pᵀ * H_{γ(t)}` (via `T_4_2_tractor_transport_parallel`),
and establishes joint holomorphy and a uniform entry bound on `P⁻¹`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Topology

/-- Block C-1 milestone helper: given a jointly analytic family of metrics `G` (bounded with `G⁻¹`
by `B` on `ball 0 ρ`), frames `F`, geodesic flows `γ` satisfying `IsHitFlowData` on `(ρ, R, K, T)`
with `‖γ‖ < ρ / 2`, and bounded analytic cosmological constants `Λ` (`‖Λ‖ ≤ MΛ`), there exists
jointly analytic tractor parallel transport `P` with `det ≠ 0`, jointly analytic `P⁻¹`, and
family-uniform entry bounds on both `P` and `P⁻¹`. -/
def T_6_1_tractor_transport_inverse_bound_v1 : Prop :=
  ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]
    (Ω : Set Q) (Λ : Q → ℂ) (G F : Q × Point → Matrix Index Index ℂ)
    (γ : Q × (Point × Point × ℂ) → Point) (ρ R K T B MΛ : ℝ),
    IsOpen Ω → 0 < ρ → 0 < R → 0 < K → 0 < T → 0 ≤ B → 0 ≤ MΛ →
    AnalyticOnNhd ℂ Λ Ω → (∀ q ∈ Ω, ‖Λ q‖ ≤ MΛ) →
    (∀ a b, AnalyticOnNhd ℂ (fun p => G p a b) (Ω ×ˢ Metric.ball (0 : Point) ρ)) →
    (∀ a b, AnalyticOnNhd ℂ (fun p => (G p)⁻¹ a b) (Ω ×ˢ Metric.ball (0 : Point) ρ)) →
    (∀ q ∈ Ω, ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ a b,
      ‖G (q, x) a b‖ ≤ B ∧ ‖(G (q, x))⁻¹ a b‖ ≤ B) →
    AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T) →
    (∀ q ∈ Ω, IsHitFlowData (fun x => G (q, x)) (fun x => F (q, x))
      (fun x k t => γ (q, x, k, t)) ρ R K T) →
    (∀ q ∈ Ω, ∀ u ∈ flowDom R K T, ‖γ (q, u)‖ < ρ / 2) →
    ∃ (P : Q × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (CP : ℝ),
      0 ≤ CP ∧
      (∀ l m, AnalyticOnNhd ℂ (fun p => P p l m) (Ω ×ˢ flowDom R K T)) ∧
      (∀ l m, AnalyticOnNhd ℂ (fun p => (P p)⁻¹ l m) (Ω ×ˢ flowDom R K T)) ∧
      (∀ q ∈ Ω, ∀ u ∈ flowDom R K T,
        (P (q, u)).det ≠ 0 ∧
        ∀ l m, ‖P (q, u) l m‖ ≤ CP ∧ ‖(P (q, u))⁻¹ l m‖ ≤ CP) ∧
      ∀ q ∈ Ω, IsTractorTransportOn (Λ q) (fun x => G (q, x)) R K T
        (fun x k t => γ (q, x, k, t)) (fun x k t => P (q, x, k, t))

end ProjectiveTwistorEinsteinGerms.Cards
