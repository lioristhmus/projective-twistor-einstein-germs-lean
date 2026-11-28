module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

/-!
# Proposition 5.9 Block I-D Helper Card D4c-1: Cauchy, Launch Ray, and Hit-Time Prefix Propagation

Pure statement card (zero `T_*` / `C_*` imports) splitting the first half of D4c so that each
Block I-D solution card compiles cleanly within the standard 2 GB memory profile. Propagates
order-`(N, D)` spatial/normal jet agreements of `L.metric` and the D4b components through the
auxiliary metric, launch ray field, launch ray start, `.cauchy`, stored rays `X`, and `.hitTime`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Block I-D Helper Card D4c-1: finite-jet propagation from metric/Moser/graph/evaluation/density
data through `.cauchy`, `launchRayStart`, graph analyticity, flat-slice equalities, overlap germs,
stored null rays `X_k`, and `.hitTime`. -/
def T_5_9_normalizer_ray_cauchy_hitTime_prefix_v1 : Prop :=
  ∀ (N d : ℕ), ∃ D : ℕ,
    ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (Λ : ℂ) (D₁ D₂ : GenerationDomains)
      (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
      (normalized₁ normalized₂ : ℂ → RayTuple K5Chart)
      (Y₁ Y₂ : ℂ → StoredRayTuple ℂ),
      HasCommonSkyBuffer D₁ → HasCommonSkyBuffer D₂ →
      IsLaunchFiniteMetricTransport N P Λ D₁ L₁ A₁ →
      IsLaunchFiniteMetricTransport N P Λ D₂ L₂ A₂ →
      IsActualCentralStorage D₁ (Y₁ 0) (normalized₁ 0) →
      IsActualCentralStorage D₂ (Y₂ 0) (normalized₂ 0) →
      (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s) →
      (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s) →
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
        IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (normalized₁ ε) ∧
        IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
        IsStoredRayGeometry D₁ (Y₁ ε) (normalized₁ ε) ∧
        IsLaunchFreshStoredOptics P D₁ (Y₁ ε) (normalized₁ ε) (L₁.metric ε) ∧
        IsActualCentralStorage D₁ (Y₁ ε) (normalized₁ ε) ∧
        IsPushedForwardSkies D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (normalized₁ ε) ∧
        IsConjugateNormalizedOverlaps D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (normalized₁ ε) ∧
        CentralDirectionStorage (Y₁ ε) ∧
        CentralHitTimeStorage D₁ (Y₁ ε)) →
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
        IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (normalized₂ ε) ∧
        IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
        IsStoredRayGeometry D₂ (Y₂ ε) (normalized₂ ε) ∧
        IsLaunchFreshStoredOptics P D₂ (Y₂ ε) (normalized₂ ε) (L₂.metric ε) ∧
        IsActualCentralStorage D₂ (Y₂ ε) (normalized₂ ε) ∧
        IsPushedForwardSkies D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (normalized₂ ε) ∧
        IsConjugateNormalizedOverlaps D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (normalized₂ ε) ∧
        CentralDirectionStorage (Y₂ ε) ∧
        CentralHitTimeStorage D₂ (Y₂ ε)) →
      (∀ a b : Index,
        AnalyticAt ℂ (fun u : ℂ × Point => L₁.metric u.1 u.2 a b) (0, 0) ∧
        AnalyticAt ℂ (fun u : ℂ × Point => L₂.metric u.1 u.2 a b) (0, 0)) →
      (∀ᶠ x in 𝓝 (0 : Point), L₁.metric 0 x = FixedTangent.metric ∧ L₂.metric 0 x = FixedTangent.metric) →
      (∀ a b : Index, SpatialJetEqAtMarkV2 N D
        (fun x => jetTrunc N (fun ε => L₁.metric ε x a b))
        (fun x => jetTrunc N (fun ε => L₂.metric ε x a b))) →
      (∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
        (∀ i, k5Tube δ R ⊆ D₁.chart i ∩ D₂.chart i) ∧
        ∀ i (q : Fin 5), ContactNormalJetEq N D (k5Tube δ R)
          (fun z => jetTrunc N (fun ε => Y₁ ε (.moser i false q) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.moser i false q) z))) →
      (∀ i j, ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
        U ⊆ (normalized₁ 0).2.1 i j ∩ (normalized₂ 0).2.1 i j ∧
        ∀ q : Fin 5, ContactNormalJetEq N D U
          (fun z => jetTrunc N (fun ε => Y₁ ε (.contact i j q) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.contact i j q) z))) →
      (∃ rε rPt R' : ℝ, 0 < rε ∧ 0 < rPt ∧ 1 < R' ∧
        rPt ≤ min D₁.pointRadius D₂.pointRadius ∧
        R' ≤ min D₁.directionRadius D₂.directionRadius ∧
        let U₆ : Set (Fin 6 → ℂ) :=
          {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
        ∀ i, ∀ l ≤ N,
          (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
            Y₁ ε (.graph i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
            Y₂ ε (.graph i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
            k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (D + 1) ∧
          ∀ q' : Fin 2,
            (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
              Y₁ ε (.graphDirectionInverse i q') (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
              Y₂ ε (.graphDirectionInverse i q') (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
              k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (D + 1)) →
      (∀ (inv : Bool) (q : Index),
        SpatialJetEqAtMarkV2 N D
          (fun x => jetTrunc N (fun ε => Y₁ ε (.evaluation inv q) x))
          (fun x => jetTrunc N (fun ε => Y₂ ε (.evaluation inv q) x))) →
      (∀ inv : Bool,
        SpatialJetEqAtMarkV2 N D
          (fun x => jetTrunc N (fun ε => Y₁ ε (.density inv) x))
          (fun x => jetTrunc N (fun ε => Y₂ ε (.density inv) x))) →
      -- (1) `.cauchy` analyticity, flat-slice eq, and `(N, d + N)`-jet eq on `k5Tube δ_c R_c`
      (∃ rε_c δ_c R_c : ℝ, 0 < rε_c ∧ 0 < δ_c ∧ 1 < R_c ∧
        (∀ k, ∀ z ∈ k5Tube δ_c R_c, Y₁ 0 (.cauchy k 0) z = Y₂ 0 (.cauchy k 0) z) ∧
        ∀ k (q : Fin 2),
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.cauchy k q) u.2) (ball 0 rε_c ×ˢ k5Tube δ_c R_c) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.cauchy k q) u.2) (ball 0 rε_c ×ˢ k5Tube δ_c R_c) ∧
          ∀ l ≤ N, (fun z : P9Pt => ampTaylorCoeff (fun ε => Y₁ ε (.cauchy k q) z - Y₂ ε (.cauchy k q) z) l) ∈
            k5LocIdeal k5NormalIdx (k5Tube δ_c R_c) (d + N + 1)) ∧
      -- (2) `launchRayStart` analyticity and flat-slice properties on `k5Tube δ_s R_s`
      (∃ rε_s δ_s R_s : ℝ, 0 < rε_s ∧ 0 < δ_s ∧ 1 < R_s ∧
        ∀ k : K5Chart,
          (∀ z ∈ k5Tube δ_s R_s, launchRayStart P (Y₁ 0) k z = launchRayStart P (Y₂ 0) k z) ∧
          (∀ z ∈ k5Tube δ_s R_s, z ∈ k5Sky → launchRayStart P (Y₁ 0) k z = 0) ∧
          ∀ a : Index,
            AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₁ u.1) k u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s) ∧
            AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => launchRayStart P (Y₂ u.1) k u.2 a) (ball 0 rε_s ×ˢ k5Tube δ_s R_s)) ∧
      -- (3) `.graph` joint analyticity and `(N, d + N + N*(N+1) + 3 + N)`-jet eq on `U₆g`
      (∃ rε_g rPt_g R'_g : ℝ, 0 < rε_g ∧ 0 < rPt_g ∧ 1 < R'_g ∧
        let U₆g : Set (Fin 6 → ℂ) := {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
        ∀ k : K5Chart,
          AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₁ u.1 (.graph k) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (ball 0 rε_g ×ˢ U₆g) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) => Y₂ u.1 (.graph k) (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)), ![u.2 4, u.2 5])) (ball 0 rε_g ×ˢ U₆g) ∧
          ∀ l ≤ N, (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
            Y₁ ε (.graph k) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
            Y₂ ε (.graph k) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
            k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆g (d + N + N * (N + 1) + 3 + N + 1)) ∧
      -- (4) Flat-slice equalities of `.contact`, `.multiplier`, `.graph` and overlap germs
      ((∀ i j (q : Fin 5) (z₀ : P9Pt), CompactModelSkyOverlap i j z₀ →
          ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.contact i j q) z = Y₂ 0 (.contact i j q) z) ∧
        (∀ i j (inv : Bool) (z₀ : P9Pt), CompactModelSkyOverlap i j z₀ →
          ∀ᶠ z in 𝓝 z₀, Y₁ 0 (.multiplier i j inv) z = Y₂ 0 (.multiplier i j inv) z) ∧
        (∀ k : K5Chart, ∀ q : K5Dir, ‖q‖ ≤ 1 →
          ∀ᶠ w : MPt × K5Dir in 𝓝 ((0 : MPt), q), Y₁ 0 (.graph k) w = Y₂ 0 (.graph k) w) ∧
        (∀ i j (z₀ : P9Pt), CompactModelSkyOverlap i j z₀ →
          (∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (normalized₁ u.1).2.1 i j) ∧
          (∀ᶠ u : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), u.2 ∈ (normalized₂ u.1).2.1 i j))) ∧
      -- (5) Local stored null ray `X_k` and `.hitTime i j` at every `(i, j, z₀)`
      (∀ i j (z₀ : P9Pt), CompactModelSkyOverlap i j z₀ →
        ∃ rε_x r_zx ρ_x : ℝ, ∃ X₁ X₂ : ℂ → P9Pt → ℂ → MPt,
          0 < rε_x ∧ 0 < r_zx ∧ 0 < ρ_x ∧
          (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
            IsLaunchStoredRay P (Y₁ y.1) (L₁.metric y.1) i y.2 ρ_x (X₁ y.1 y.2) ∧
            IsLaunchStoredRay P (Y₂ y.1) (L₂.metric y.1) i y.2 ρ_x (X₂ y.1 y.2) ∧
            (∀ x U, IsLaunchOpticsRay P (Y₁ y.1) (normalized₁ y.1) (L₁.metric y.1) i y.2 x U →
              ∀ t ∈ U ∩ ball (0 : ℂ) ρ_x, x t = X₁ y.1 y.2 t) ∧
            (∀ x U, IsLaunchOpticsRay P (Y₂ y.1) (normalized₂ y.1) (L₂.metric y.1) i y.2 x U →
              ∀ t ∈ U ∩ ball (0 : ℂ) ρ_x, x t = X₂ y.1 y.2 t)) ∧
          (let W₆ : Set (Fin 6 → ℂ) := {w | Fin.init w ∈ ball z₀ r_zx ∧ w (Fin.last 5) ∈ ball (0 : ℂ) ρ_x};
            (∀ w ∈ W₆, X₁ 0 (Fin.init w) (w 5) = X₂ 0 (Fin.init w) (w 5)) ∧
            (∀ w ∈ W₆, (∀ s ∈ ({0, 1, 3, 5} : Finset (Fin 6)), w s = 0) → X₁ 0 (Fin.init w) (w 5) = 0) ∧
            ∀ a : Index,
              AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₁ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆) ∧
              AnalyticOnNhd ℂ (fun q : ℂ × (Fin 6 → ℂ) => X₂ q.1 (Fin.init q.2) (q.2 5) a) (ball 0 rε_x ×ˢ W₆) ∧
              ∀ l ≤ N, (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
                X₁ ε (Fin.init w) (w 5) a - X₂ ε (Fin.init w) (w 5) a) l) ∈
                k5LocIdeal ({0, 1, 3, 5} : Finset (Fin 6)) W₆ (d + N + N * (N + 1) + 3 + N + 1)) ∧
          (∀ z ∈ ball z₀ r_zx, Y₁ 0 (.hitTime i j) z = Y₂ 0 (.hitTime i j) z) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₁ u.1 (.hitTime i j) u.2) (ball 0 rε_x ×ˢ ball z₀ r_zx) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => Y₂ u.1 (.hitTime i j) u.2) (ball 0 rε_x ×ˢ ball z₀ r_zx) ∧
          ∀ l ≤ N, (fun z : P9Pt => ampTaylorCoeff (fun ε => Y₁ ε (.hitTime i j) z - Y₂ ε (.hitTime i j) z) l) ∈
            k5LocIdeal k5NormalIdx (ball z₀ r_zx) (d + N + 1))

end ProjectiveTwistorEinsteinGerms.Cards

end
