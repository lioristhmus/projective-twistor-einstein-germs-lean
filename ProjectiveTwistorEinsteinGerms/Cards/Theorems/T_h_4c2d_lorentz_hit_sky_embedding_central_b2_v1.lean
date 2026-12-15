module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Appendix H.4 / S3 Helper Card S3.1b2a: Local Hit-Chart-to-Sky Embedding `(H, τH)` for Relative Operator Families
(`T_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1` and `D_4_2_hit_atlas`;
zero `T_*`, `C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`)
constructing around any base parameter `p₀ ∈ Ω_cov` the local jointly holomorphic hit-chart-to-sky
embedding `(H, τH)` from the canonical normal-coordinate hit charts of `gN` into the original
operator family `Cf p = opToCalibratedAffine (O p.1 p.2)`:

1. **Nested hit windows & radial hit-path continuation**: produces `δ_e, r_e > 0` and `(H, τH)`
   on `ball p₀ δ_e ×ˢ VBig r_e` (`‖hitBase c w‖ < r_e`, `‖w 3‖ < 3/2`, `‖w 4‖ < 3/2`) such that
   for every `ρ > 0` there is `r_rad > 0` (`r_rad ≤ min r_e ρ`) so every pair `(w, w')` in the
   inner sky-covering window `VSmall r_rad` (`‖w 3‖, ‖w 4‖ < 5/4`) connected by `canonHitAt`
   admits an analytic radial hit path `w_path : ℂ → (Fin 5 → ℂ)` on `closedBall 0 1` staying in
   `VBig (min r_e ρ) d` with `w_path 1 = w'` and `canonHitAt` along `t ↦ ![t * w 0, t * w 1, t * w 2, w 3, w 4]`.
2. **Joint analyticity & `5 × 5` invertible `D_w H`**: at every `(p, c, w)` in `ball p₀ δ_e ×ˢ VBig r_e`,
   `(H p c w).2 ∈ (Cf p).U (H p c w).1`, and for every chart `i` containing `H p c w`, both
   `atlasCoord (Cf q.1).phi (H q.1 c q.2) i` and `τH q.1 c q.2 i` are jointly `AnalyticAt ℂ` at
   `(p, w)`, with `D_w H` a `5 × 5` `ContinuousLinearEquiv`.
3. **Exact `τH` affine-torsor overlap law**: `τH p c w j = (c i j y)⁻¹ * τH p c w i + a i j y`.
4. **Exact biconditional `canonHitAt` compatibility & global injectivity** (using relative
   graph closure at two old central-sky limits): `AtlasSame (Cf p) (H p c w) (H p d w')`
   iff `∃ s τ, canonHitAt (F_N p) (γ_N p) Tm_N (hitBase c w) (canonDir (F_N p) c w) d w' s τ`.
5. **Near-origin sky, `tau`, and `skyKod` identification** matching `(Cf p).Q (φ_exp (p, hitBase c w))`
   and `(Cf p).tau`, and **central sky `Q_0(p)` coverage** inside `hitBase = 0, ‖w 3‖ ≤ 1, ‖w 4‖ ≤ 1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.1b2a: local jointly holomorphic hit-chart-to-sky embedding `(H, τH)` around any
base parameter `p₀ ∈ Ω_cov`, with `5 × 5` invertible `D_w H`, exact `τH` torsor law, biconditional
`canonHitAt` global injectivity via graph closure at central-sky limits, radial hit-path continuation, near-origin
sky/`tau`/`skyKod` identification, and central sky coverage. -/
def T_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1 : Prop :=
  ∀ {k : ℕ} {ι : Type} [Fintype ι]
    (B Ω_cov : Set (H1PassiveParameterV1 k)) (P_open : Set (H1PassivePointV1 k))
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (r_G ρ_N r_N Tm_N : ℝ)
    (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp : H1PassiveParameterV1 k × Point → Point)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point),
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => opToCalibratedAffine (O p.1 p.2)
    let VBig : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
      fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2}
    let VSmall : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
      fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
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
      -- Only the two limiting endpoints on the original central sky are tested.
      -- The approximating sequence still uses the literal old overlaps on Ω_cov.
      (∀ (i j : ι) (y₁ y₂ : P9Pt),
        (∃ (a b : Bool) (z : ℂ × ℂ),
          AtlasSame (Cf p₀).O (Cf p₀).phi (i, y₁) ((Cf p₀).Q 0 a b z)) →
        (∃ (a b : Bool) (z : ℂ × ℂ),
          AtlasSame (Cf p₀).O (Cf p₀).phi (j, y₂) ((Cf p₀).Q 0 a b z)) →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω_cov ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
          Filter.Tendsto ps Filter.atTop (nhds p₀) ∧
          Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p₀.1 p₀.2).OY i j ∧ (O p₀.1 p₀.2).phiY i j y₁ = y₂) →
      ∃ (δ_e r_e : ℝ)
        (H : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
        (τH : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι → ℂ),
        -- (1) Positive radii & domain inclusion
        0 < δ_e ∧ Metric.ball p₀ δ_e ⊆ Ω_cov ∧ 0 < r_e ∧ r_e < r_N / 200 ∧ 20 * r_e < Tm_N ∧
        -- (2) Joint analyticity & 5×5 invertible D_w H on ball p₀ δ_e ×ˢ VBig r_e
        (∀ p ∈ Metric.ball p₀ δ_e, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
          (H p c w).2 ∈ (Cf p).U (H p c w).1 ∧
          ∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
            (∀ᶠ q in 𝓝 (p, w), AtlasInChart (Cf q.1).O (H q.1 c q.2) i) ∧
            AnalyticAt ℂ
              (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
                atlasCoord (Cf q.1).phi (H q.1 c q.2) i) (p, w) ∧
            AnalyticAt ℂ
              (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) => τH q.1 c q.2 i) (p, w) ∧
            ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
              HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H p c w') i)
                (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) ∧
        -- (3) Exact τH affine-torsor overlap law
        (∀ p ∈ Metric.ball p₀ δ_e, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
          ∀ i j : ι, AtlasInChart (Cf p).O (H p c w) i → AtlasInChart (Cf p).O (H p c w) j →
            let y := atlasCoord (Cf p).phi (H p c w) i
            τH p c w j = ((Cf p).c i j y)⁻¹ * τH p c w i + (Cf p).a i j y) ∧
        -- (4) Exact biconditional canonHitAt compatibility & global injectivity on VBig r_e
        (∀ p ∈ Metric.ball p₀ δ_e, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
          w ∈ VBig r_e c → w' ∈ VBig r_e d →
            (AtlasSame (Cf p).O (Cf p).phi (H p c w) (H p d w') ↔
              ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
                (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ)) ∧
        -- (5) Radial hit-path continuation inside VBig (min r_e ρ) for arbitrarily small target radius ρ
        (∀ ρ : ℝ, 0 < ρ →
          ∃ r_rad : ℝ, 0 < r_rad ∧ r_rad ≤ min r_e ρ ∧
            ∀ p ∈ Metric.ball p₀ δ_e, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
              w ∈ VSmall r_rad c → w' ∈ VSmall r_rad d →
              (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
                (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ) →
              ∃ w_path : ℂ → (Fin 5 → ℂ),
                AnalyticOnNhd ℂ w_path (Metric.closedBall (0 : ℂ) 1) ∧
                w_path 1 = w' ∧
                ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
                  w_path t ∈ VBig (min r_e ρ) d ∧
                  ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
                    (hitBase c (![t * w 0, t * w 1, t * w 2, w 3, w 4]))
                    (canonDir (fun x => F_N (p, x)) c (![t * w 0, t * w 1, t * w 2, w 3, w 4]))
                    d (w_path t) s τ) ∧
        -- (6) Exact near-origin sky, tau, and skyKod identification
        (∀ p ∈ Metric.ball p₀ δ_e, ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_e ∧
          ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_loc c →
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
        -- (7) Exact central sky Q_0(p) coverage inside hitBase = 0, ‖w 3‖ ≤ 1, ‖w 4‖ ≤ 1
        (∀ p ∈ Metric.ball p₀ δ_e, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
            w ∈ VSmall r_e c ∧ hitBase c w = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1 ∧
            AtlasSame (Cf p).O (Cf p).phi (H p c w) ((Cf p).Q 0 ab1 ab2 z))

end ProjectiveTwistorEinsteinGerms.Cards

end
