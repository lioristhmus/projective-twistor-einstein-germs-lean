module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Appendix H.4 / S3 Helper Card S3.1b2a1: Local Jointly Holomorphic Hit-Chart-to-Sky Map `(H, τH)`, `5 × 5` Invertible Differential, Near-Origin Canonical Identification, and Central Sky Coverage
(`T_h_4c2d_lorentz_hit_sky_local_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1` and `D_4_2_hit_atlas`;
zero `T_*`, `C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`)
constructing the local jointly holomorphic hit-chart-to-sky map `(H, τH)` on the wider angular window
`V74 r_1 c := {w | ‖hitBase c w‖ < r_1 ∧ ‖w 3‖ < 7 / 4 ∧ ‖w 4‖ < 7 / 4}` around any `p₀ ∈ Ω_cov`,
with `5 × 5` invertible `D_w H`, exact `τH` affine-torsor overlap law, near-origin sky/`tau`/`skyKod`
and canonical `canonHitAt` biconditional identification, and central sky `Q_0(p)` coverage.
Consumed by `S3.1b2a` (`T_h_4c2d_lorentz_hit_sky_embedding_v1`) to upgrade to global `canonHitAt`
injectivity and radial hit-path continuation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.1b2a1: local jointly holomorphic hit-chart-to-sky immersion `(H, τH)` on
`ball p₀ (2 * δ_1) ×ˢ V74 r_1`, with `5 × 5` invertible `D_w H`, exact `τH` torsor overlap law,
near-origin canonical sky/`tau`/`skyKod`/`canonHitAt` identification, and central sky coverage. -/
def T_h_4c2d_lorentz_hit_sky_local_v1 : Prop :=
  ∀ {k : ℕ} {ι : Type} [Fintype ι]
    (B Ω_cov : Set (H1PassiveParameterV1 k)) (P_open : Set (H1PassivePointV1 k))
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (r_G ρ_N r_N Tm_N : ℝ)
    (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp : H1PassiveParameterV1 k × Point → Point)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point),
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => opToCalibratedAffine (O p.1 p.2)
    let V74 : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
      fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 7 / 4 ∧ ‖w 4‖ < 7 / 4}
    IsOpen B → IsOpen Ω_cov → Ω_cov ⊆ B →
    H1RelativeContactSkyCoordinatesV1 B P_open Cf (h1CanonicalHomogeneousSkyV1 O) →
    (∀ p ∈ Ω_cov, IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2)) →
    0 < r_G → 0 < ρ_N → 0 < r_N → 3 * r_N ≤ Tm_N → r_N < ρ_N →
    Ω_cov ×ˢ Metric.ball (0 : Point) r_G ⊆ P_open →
    (∀ a b, AnalyticOnNhd ℂ (fun q => G q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) r_G)) →
    (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) r_G, (G q).det ≠ 0 ∧ ∀ a b, G q a b = G q b a) →
    (∀ a b, AnalyticOnNhd ℂ (fun q => gN q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N)) →
    (∀ a b, AnalyticOnNhd ℂ (fun q => F_N q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) r_N)) →
    AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) →
    (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N, φ_exp q ∈ Metric.ball (0 : Point) r_G) →
    AnalyticOnNhd ℂ γ_N (Ω_cov ×ˢ flowDom r_N 5 Tm_N) →
    (∀ p ∈ Ω_cov,
      CalibratedAffineRecovers (Cf p) (fun x => G (p, x)) ∧
      IsMarkedEinsteinGerm (L p.1 p.2) (fun x => gN (p, x)) ∧
      φ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      IsFixedMarkIsometryVia (fun x => φ_exp (p, x)) (fun x => gN (p, x)) (fun x => G (p, x)) ∧
      IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
        (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N) →
    ∀ p₀ ∈ Ω_cov,
      ∃ (δ_1 r_1 : ℝ)
        (H : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
        (τH : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι → ℂ),
        -- (1) Positive radii & domain inclusion (with buffer 2 * δ_1 inside Ω_cov)
        0 < δ_1 ∧ Metric.ball p₀ (2 * δ_1) ⊆ Ω_cov ∧ 0 < r_1 ∧ r_1 < r_N / 200 ∧ 20 * r_1 < Tm_N ∧
        -- (2) Joint analyticity & 5×5 invertible D_w H on ball p₀ (2 * δ_1) ×ˢ V74 r_1
        (∀ p ∈ Metric.ball p₀ (2 * δ_1), ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ V74 r_1 c →
          (H p c w).2 ∈ (Cf p).U (H p c w).1 ∧
          ∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
            (∀ᶠ q in 𝓝 (p, w), AtlasInChart (Cf q.1).O (H q.1 c q.2) i) ∧
            AnalyticAt ℂ
              (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
                atlasCoord (Cf q.1).phi (H q.1 c q.2) i) (p, w) ∧
            AnalyticAt ℂ
              (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) => τH q.1 c q.2 i) (p, w) ∧
            (‖w 3‖ ≤ 3 / 2 → ‖w 4‖ ≤ 3 / 2 →
              ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
                HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H p c w') i)
                  (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w)) ∧
        -- (3) Exact τH affine-torsor overlap law
        (∀ p ∈ Metric.ball p₀ (2 * δ_1), ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ V74 r_1 c →
          ∀ i j : ι, AtlasInChart (Cf p).O (H p c w) i → AtlasInChart (Cf p).O (H p c w) j →
            let y := atlasCoord (Cf p).phi (H p c w) i
            τH p c w j = ((Cf p).c i j y)⁻¹ * τH p c w i + (Cf p).a i j y) ∧
        -- (4) Near-origin sky, tau, skyKod, and biconditional canonHitAt identification
        (∀ p ∈ Metric.ball p₀ (2 * δ_1), ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_1 ∧
          (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ V74 r_loc c →
            let x := hitBase c w
            let y := φ_exp (p, x)
            ∃ (a b : Bool) (z : ℂ × ℂ),
              AtlasSame (Cf p).O (Cf p).phi (H p c w) ((Cf p).Q y a b z) ∧
              (∀ i : ι, AtlasInChart (Cf p).O (H p c w) i → τH p c w i = (Cf p).tau y a b z i) ∧
              (∀ i : ι, AtlasInChart (Cf p).O ((Cf p).Q y a b z) i →
                ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
                  metricPair (G (p, y))
                    (fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z' => F_N (p, z')) c w)) u =
                    μ * skyKod (Cf p).phi (Cf p).alpha (Cf p).Q y u a b z i)) ∧
          (∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
            w ∈ V74 r_loc c → w' ∈ V74 r_loc d →
              (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
                (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ) →
              AtlasSame (Cf p).O (Cf p).phi (H p c w) (H p d w'))) ∧
        -- (5) Central sky Q_0(p) coverage and exact zero-time canonHitAt identification at hitBase = 0
        (∀ p ∈ Metric.ball p₀ (2 * δ_1),
          (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
            ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
              w ∈ V74 r_1 c ∧ hitBase c w = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1 ∧
              AtlasSame (Cf p).O (Cf p).phi (H p c w) ((Cf p).Q 0 ab1 ab2 z)) ∧
          (∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
            w ∈ V74 r_1 c → w' ∈ V74 r_1 d → hitBase c w = 0 → hitBase d w' = 0 →
            AtlasSame (Cf p).O (Cf p).phi (H p c w) (H p d w') →
            ∃ s : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
              (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s 0))

end ProjectiveTwistorEinsteinGerms.Cards

end
