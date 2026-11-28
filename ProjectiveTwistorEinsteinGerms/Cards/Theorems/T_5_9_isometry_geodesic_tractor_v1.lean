module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1

/-!
# Block I-C Card C2: Isometry Naturality for Geodesics, Tractors, and Flat Moser (`T_5_9_isometry_geodesic_tractor_v1`)

Pure statement card (zero `T_*` / `C_*` imports).
Provides the four geometric transport bridges needed by Block I-C (N2):
1. Exact pointwise isometry pushforward of velocity, Levi-Civita geodesic acceleration,
   canonical tractor connection `trConn`, and tractor bilinear form `trFormMatAt` under
   `g_raw = pullback χ g_off`;
2. Modulo-`ε^(N+1)` conformal null-geodesic pushforward and ODE uniqueness identifying
   `χ ε (x ε t)` with `γ_hit ε (y_* ε) (k_* ε) (s ε t)` along an open preconnected time domain `U`;
3. Modulo-`ε^(N+1)` tractor parallel-transport intertwining identifying
   `trFrameMat (p59FderivMatrix (χ ε) (x ε t)) * U_tr ε t` with
   `A_tr ε (y_* ε) (k_* ε) (s ε t) * trFrameMat (p59FderivMatrix (χ ε) (x ε t₀)) * U_tr ε t₀`;
4. Flat-limit Moser identity: for `g = FixedTangent.metric` and `F = 1`, `IsPrescribedMoser`
   forces `storedMoser Y i false z = generationFlatToPhysical z` and
   `storedMoser Y i true (generationFlatToPhysical z) = z` everywhere on `D.chart i`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Isometry naturality for geodesics, canonical tractor transport, and flat Moser identity
(Block I-C Card C2). -/
def T_5_9_isometry_geodesic_tractor_v1 : Prop :=
  -- (1) Exact pointwise isometry pushforward of velocity, geodesic acceleration, `trConn`, and `trFormMatAt`
  (∀ (Λ : ℂ) (g_off g_raw : MetricField) (χ : MPt → MPt) (x : ℂ → MPt) (t : ℂ),
    AnalyticAt ℂ χ (x t) →
    (∀ p q : Index, AnalyticAt ℂ (fun y => g_off y p q) (χ (x t))) →
    (∀ᶠ y in 𝓝 (χ (x t)), ∀ p q : Index, g_off y p q = g_off y q p) →
    (∀ᶠ y in 𝓝 (x t), ∀ a b : Index,
      g_raw y a b = ActualNonlinearMetricPullback.pullback χ g_off y a b) →
    (g_raw (x t)).det ≠ 0 →
    AnalyticAt ℂ x t →
    HasDerivAt (fun s => χ (x s)) ((p59FderivMatrix χ (x t)).mulVec (deriv x t)) t ∧
    (deriv (deriv (fun s => χ (x s))) t +
        christoffelAction g_off (χ (x t)) (deriv (fun s => χ (x s)) t) (deriv (fun s => χ (x s)) t) =
      (p59FderivMatrix χ (x t)).mulVec
        (deriv (deriv x) t + christoffelAction g_raw (x t) (deriv x t) (deriv x t))) ∧
    ((trFrameMat (p59FderivMatrix χ (x t))).transpose * trFormMatAt (g_off (χ (x t))) *
        trFrameMat (p59FderivMatrix χ (x t)) = trFormMatAt (g_raw (x t))) ∧
    (trFrameMat (p59FderivMatrix χ (x t))).det ≠ 0 ∧
    ∀ (u : ℂ → Fin 6 → ℂ) (u' : Fin 6 → ℂ),
      HasDerivAt u u' t →
      HasDerivAt (fun s => (trFrameMat (p59FderivMatrix χ (x s))).mulVec (u s))
        ((trFrameMat (p59FderivMatrix χ (x t))).mulVec
            (u' + trConn Λ g_raw (x t) (deriv x t) (u t)) -
          trConn Λ g_off (χ (x t)) (deriv (fun s => χ (x s)) t)
            ((trFrameMat (p59FderivMatrix χ (x t))).mulVec (u t))) t) ∧
  -- (2) Modulo-`ε^(N+1)` conformal null-geodesic pushforward & ODE uniqueness
  (∀ (N : ℕ) (U : Set ℂ) (t₀ : ℂ) (η r ρ₀ R_hit T_hit : ℝ)
    (g_aux g_raw g_off : ℂ → MetricField) (σ : ℂ → MPt → ℂ) (χ : ℂ → MPt → MPt)
    (γ_hit : ℂ → Point → Point → ℂ → Point)
    (x : ℂ → ℂ → MPt) (s : ℂ → ℂ → ℂ) (y_star k_star : ℂ → MPt) (c_slope v_scale : ℂ → ℂ),
    IsOpen U → IsPreconnected U → t₀ ∈ U →
    0 < η → 0 < r → 0 < R_hit → R_hit < ρ₀ → 0 < T_hit →
    (∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀)) →
    (∀ y ∈ ball (0 : Point) ρ₀, g_off 0 y = FixedTangent.metric) →
    (∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : Point) ρ₀, ∀ a b : Index, g_off ε y a b = g_off ε y b a) →
    (∀ ε ∈ ball (0 : ℂ) η, IsGeodesicFlowOn (g_off ε) R_hit 5 T_hit (γ_hit ε)) →
    AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit) →
    AnalyticOnNhd ℂ (fun v : ℂ × MPt => χ v.1 v.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) r) →
    (∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      g_raw ε y a b = ActualNonlinearMetricPullback.pullback (χ ε) (g_off ε) y a b) →
    (∀ y ∈ ball (0 : MPt) r, (g_raw 0 y).det ≠ 0) →
    (∀ y ∈ ball (0 : MPt) r, ∀ a b : Index, AnalyticAt ℂ (fun v : ℂ × MPt => g_aux v.1 v.2 a b) (0, y)) →
    (∀ y ∈ ball (0 : MPt) r, AnalyticAt ℂ (fun v : ℂ × MPt => σ v.1 v.2) (0, y) ∧ σ 0 y ≠ 0) →
    (∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      jetTrunc N (fun ε => g_aux ε y a b) = jetTrunc N (fun ε => σ ε y ^ 2 * g_raw ε y a b)) →
    (∀ t ∈ U, (∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
      x 0 t ∈ ball (0 : MPt) r ∧ χ 0 (x 0 t) ∈ ball (0 : Point) ρ₀ ∧ s 0 t ∈ ball (0 : ℂ) T_hit) →
    (∀ a : Index, AnalyticAt ℂ (fun ε => y_star ε a) 0 ∧ AnalyticAt ℂ (fun ε => k_star ε a) 0) →
    ‖y_star 0‖ < R_hit → ‖k_star 0‖ < 5 →
    AnalyticAt ℂ c_slope 0 → c_slope 0 ≠ 0 →
    AnalyticAt ℂ v_scale 0 → v_scale 0 ≠ 0 →
    (∀ t ∈ U,
      jetTrunc N (fun ε => metricPair (g_aux ε (x ε t)) (deriv (x ε) t) (deriv (x ε) t)) = 0 ∧
      (∀ m : Index, jetTrunc N (fun ε =>
        deriv (fun τ => deriv (x ε) τ m) t +
          christoffelAction (g_aux ε) (x ε t) (deriv (x ε) t) (deriv (x ε) t) m) = 0) ∧
      jetTrunc N (fun ε => deriv (s ε) t) =
        jetTrunc N (fun ε => c_slope ε * (σ ε (x ε t))⁻¹ ^ 2)) →
    jetTrunc N (fun ε => s ε t₀) = 0 →
    (∀ a : Index, jetTrunc N (fun ε => χ ε (x ε t₀) a) = jetTrunc N (fun ε => y_star ε a)) →
    (∀ a : Index, jetTrunc N (fun ε => deriv (fun τ => χ ε (x ε τ)) t₀ a) =
      jetTrunc N (fun ε => v_scale ε * k_star ε a)) →
    jetTrunc N (fun ε => deriv (s ε) t₀) = jetTrunc N v_scale →
    ∀ t ∈ U, ∀ a : Index,
      jetTrunc N (fun ε => χ ε (x ε t) a) =
        jetTrunc N (fun ε => γ_hit ε (y_star ε) (k_star ε) (s ε t) a) ∧
      jetTrunc N (fun ε => deriv (fun τ => χ ε (x ε τ)) t a) =
        jetTrunc N (fun ε => deriv (s ε) t * deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t) a)) ∧
  -- (3) Modulo-`ε^(N+1)` tractor parallel-transport intertwining
  (∀ (N : ℕ) (Λ : ℂ) (U : Set ℂ) (t₀ : ℂ) (η r ρ₀ R_hit T_hit : ℝ)
    (g_raw g_off : ℂ → MetricField) (χ : ℂ → MPt → MPt)
    (γ_hit : ℂ → Point → Point → ℂ → Point)
    (A_tr : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (x : ℂ → ℂ → MPt) (s : ℂ → ℂ → ℂ) (y_star k_star : ℂ → MPt)
    (U_tr : ℂ → ℂ → Matrix (Fin 6) (Fin 6) ℂ),
    IsOpen U → IsPreconnected U → t₀ ∈ U →
    0 < η → 0 < r → 0 < R_hit → R_hit < ρ₀ → 0 < T_hit →
    (∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η ×ˢ ball (0 : Point) ρ₀)) →
    (∀ y ∈ ball (0 : Point) ρ₀, (g_off 0 y).det ≠ 0) →
    (∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : Point) ρ₀, ∀ a b : Index, g_off ε y a b = g_off ε y b a) →
    (∀ ε ∈ ball (0 : ℂ) η, IsGeodesicFlowOn (g_off ε) R_hit 5 T_hit (γ_hit ε) ∧
      IsTractorTransportOn (ε * Λ) (g_off ε) R_hit 5 T_hit (γ_hit ε) (A_tr ε) ∧
      ∀ (p k : Point) (u : ℂ), ‖p‖ < R_hit → ‖k‖ < 5 → ‖u‖ < T_hit → ‖γ_hit ε p k u‖ < ρ₀) →
    AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => γ_hit v.1 v.2.1 v.2.2.1 v.2.2.2)
      (ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit) →
    (∀ l m : Fin 6, AnalyticOnNhd ℂ (fun v : ℂ × (Point × Point × ℂ) => A_tr v.1 v.2.1 v.2.2.1 v.2.2.2 l m)
      (ball (0 : ℂ) η ×ˢ flowDom R_hit 5 T_hit)) →
    AnalyticOnNhd ℂ (fun v : ℂ × MPt => χ v.1 v.2) (ball (0 : ℂ) η ×ˢ ball (0 : MPt) r) →
    (∀ ε ∈ ball (0 : ℂ) η, ∀ y ∈ ball (0 : MPt) r, ∀ a b : Index,
      g_raw ε y a b = ActualNonlinearMetricPullback.pullback (χ ε) (g_off ε) y a b) →
    (∀ y ∈ ball (0 : MPt) r, (g_raw 0 y).det ≠ 0) →
    (∀ t ∈ U, (∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => x v.1 v.2 a) (0, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
      (∀ a b : Fin 6, AnalyticAt ℂ (fun v : ℂ × ℂ => U_tr v.1 v.2 a b) (0, t)) ∧
      x 0 t ∈ ball (0 : MPt) r ∧ χ 0 (x 0 t) ∈ ball (0 : Point) ρ₀ ∧ s 0 t ∈ ball (0 : ℂ) T_hit ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0, t), ∀ u : Fin 6 → ℂ,
        HasDerivAt (fun τ => (U_tr p.1 τ).mulVec u)
          (-trConn (p.1 * Λ) (g_raw p.1) (x p.1 p.2) (deriv (x p.1) p.2) ((U_tr p.1 p.2).mulVec u)) p.2) →
    (∀ a : Index, AnalyticAt ℂ (fun ε => y_star ε a) 0 ∧ AnalyticAt ℂ (fun ε => k_star ε a) 0) →
    ‖y_star 0‖ < R_hit → ‖k_star 0‖ < 5 →
    jetTrunc N (fun ε => s ε t₀) = 0 →
    (∀ t ∈ U, ∀ a : Index,
      jetTrunc N (fun ε => χ ε (x ε t) a) =
        jetTrunc N (fun ε => γ_hit ε (y_star ε) (k_star ε) (s ε t) a) ∧
      jetTrunc N (fun ε => deriv (fun τ => χ ε (x ε τ)) t a) =
        jetTrunc N (fun ε => deriv (s ε) t * deriv (γ_hit ε (y_star ε) (k_star ε)) (s ε t) a)) →
    ∀ t ∈ U, ∀ a b : Fin 6,
      jetTrunc N (fun ε => (trFrameMat (p59FderivMatrix (χ ε) (x ε t)) * U_tr ε t) a b) =
        jetTrunc N (fun ε =>
          (A_tr ε (y_star ε) (k_star ε) (s ε t) *
            trFrameMat (p59FderivMatrix (χ ε) (x ε t₀)) * U_tr ε t₀) a b)) ∧
  -- (4) Flat-limit Moser identity on all of `D.chart i`
  (∀ (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ),
    IsGenerationPresentation P →
    IsPrescribedMoser P (hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart) D Y →
    ∀ i, ∀ z ∈ D.chart i,
      storedMoser Y i false z = generationFlatToPhysical z ∧
      storedMoser Y i true (generationFlatToPhysical z) = z)

end ProjectiveTwistorEinsteinGerms.Cards

end
