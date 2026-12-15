module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Appendix H.4 / S3 Helper Card S3.1b2b1a: One-Direction Holomorphic Calibrated-Affine Comparison Family Builder
(`T_h_4c2d_lorentz_aff_dir_builder_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1` and `D_4_2_hit_atlas`;
zero `T_*`, `C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`)
constructing the jointly holomorphic one-direction calibrated-affine comparison family
`J_aff : H1PassiveParameterV1 k → CalibratedAffineHom ι ι` (`Cf p → conjCalibratedAffineTuple (Cf p̄)`)
on an open parameter chart `Ω_m ⊆ Ω_cov` from paired hit-chart-to-sky embeddings `(H_A, τH_A)` on `Ω_m`
and `(H_B, τH_B)` on `Ωbar_m := h4ConjParamV1 ⁻¹' Ω_m`:

1. **Exact base map formula**: `(J_aff p).base x = conjBaseMap (φ_exp p̄) (ψ_exp (p, x))`;
2. **Exact pointwise calibrated-affine comparison**: `IsCalibratedAffineComparison (Cf p) (CfBar p) (J_aff p)`
   for every `p ∈ Ω_m` (contact pullback propagated via Identity Theorem on convex `VSmall r_v c`;
   fiber `shift` defined via `τH_B_conj - unit⁻¹ * τH_A` and proven path-independent via radial hit-path
   continuation and clopen disc propagation);
3. **Joint analyticity & open chart membership**: around every `(p, c, w)` with `p ∈ Ω_m`,
   `w ∈ VSmall r_v c`, chart `i` containing `H_A p c w`, and chart `j` containing
   `conjAtlasPt (H_B p̄ c.swap (h4LorentzRayInvV1 w))`, `(J_aff q.1).f`, `unit`, and `shift` stay
   in `Vsrc i` / chart `j` and are jointly `AnalyticAt ℂ` in `(p, y)` at `(p, atlasCoord (Cf p).phi (H_A p c w) i)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.1b2b1a: one-direction jointly holomorphic calibrated-affine comparison family
builder `J_aff(p) : Cf(p) → conjCalibratedAffineTuple (Cf p̄)` from paired hit-chart embeddings
`(H_A, τH_A)` on `Ω_m` and `(H_B, τH_B)` on `h4ConjParamV1 ⁻¹' Ω_m`. -/
def T_h_4c2d_lorentz_aff_dir_builder_v1 : Prop :=
  ∀ {k : ℕ} {ι : Type} [Fintype ι]
    (Ω_cov Ω_m : Set (H1PassiveParameterV1 k))
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (r_G ρ_N r_N Tm_N r_e r_v : ℝ)
    (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
    (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
    (H_A H_B : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
    (τH_A τH_B : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι → ℂ),
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => opToCalibratedAffine (O p.1 p.2)
    let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
    let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
    let VBig : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
      fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2}
    let VSmall : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
      fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
    IsOpen Ω_cov → IsOpen Ω_m → Ω_m ⊆ Ω_cov → Ωbar_m ⊆ Ω_cov →
    (∀ p ∈ Ω_cov, IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2)) →
    (∀ p ∈ Ω_m, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2)) →
    0 < r_G → 0 < ρ_N → 0 < r_N → 3 * r_N ≤ Tm_N → r_N < ρ_N →
    0 < r_e → r_e < r_N / 200 → 20 * r_e < Tm_N → 0 < r_v → r_v ≤ r_e →
    (∀ a b, AnalyticOnNhd ℂ (fun q => gN q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N)) →
    AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) →
    AnalyticOnNhd ℂ ψ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N) →
    (∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N, φ_exp q ∈ Metric.ball (0 : Point) r_G) →
    (∀ p ∈ Ω_cov,
      let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
      CalibratedAffineRecovers (Cf p) (fun x => G (p, x)) ∧
      IsMarkedEinsteinGerm (L p.1 p.2) (fun x => gN (p, x)) ∧
      φ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      ψ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun y => ψ_exp (p, y)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      IsFixedMarkIsometryVia (fun x => φ_exp (p, x)) (fun x => gN (p, x)) (fun x => G (p, x)) ∧
      IsFixedMarkIsometryVia (fun y => ψ_exp (p, y)) (fun x => G (p, x)) (fun x => gN (p, x)) ∧
      (fun x => ψ_exp (p, φ_exp (p, x))) =ᶠ[𝓝 (0 : Point)] id ∧
      (fun y => φ_exp (p, ψ_exp (p, y))) =ᶠ[𝓝 (0 : Point)] id ∧
      IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
        (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N ∧
      ∀ x ∈ Metric.ball (0 : Point) ρ_N,
        gN (pbar, LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN (p, x))) →
    -- Embedding (H_A, τH_A) on Ω_m
    ((∀ p ∈ Ω_m, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
        (H_A p c w).2 ∈ (Cf p).U (H_A p c w).1 ∧
        ∀ i : ι, AtlasInChart (Cf p).O (H_A p c w) i →
          (∀ᶠ q in 𝓝 (p, w), AtlasInChart (Cf q.1).O (H_A q.1 c q.2) i) ∧
          AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
            atlasCoord (Cf q.1).phi (H_A q.1 c q.2) i) (p, w) ∧
          AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) => τH_A q.1 c q.2 i) (p, w) ∧
          ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
            HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H_A p c w') i)
              (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) ∧
      (∀ p ∈ Ω_m, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
        ∀ i j : ι, AtlasInChart (Cf p).O (H_A p c w) i → AtlasInChart (Cf p).O (H_A p c w) j →
          let y := atlasCoord (Cf p).phi (H_A p c w) i
          τH_A p c w j = ((Cf p).c i j y)⁻¹ * τH_A p c w i + (Cf p).a i j y) ∧
      (∀ p ∈ Ω_m, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
        w ∈ VBig r_e c → w' ∈ VBig r_e d →
          (AtlasSame (Cf p).O (Cf p).phi (H_A p c w) (H_A p d w') ↔
            ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
              (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ)) ∧
      (∀ p ∈ Ω_m, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
        w ∈ VSmall r_v c → w' ∈ VSmall r_v d →
        (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
          (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ) →
        ∃ w_path : ℂ → (Fin 5 → ℂ),
          AnalyticOnNhd ℂ w_path (Metric.closedBall (0 : ℂ) 1) ∧
          w_path 1 = w' ∧
          ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
            w_path t ∈ VBig r_e d ∧
            ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
              (hitBase c (![t * w 0, t * w 1, t * w 2, w 3, w 4]))
              (canonDir (fun x => F_N (p, x)) c (![t * w 0, t * w 1, t * w 2, w 3, w 4]))
              d (w_path t) s τ) ∧
      (∀ p ∈ Ω_m, ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_e ∧
        ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_loc c →
          let x := hitBase c w
          let y := φ_exp (p, x)
          ∃ (a b : Bool) (z : ℂ × ℂ),
            AtlasSame (Cf p).O (Cf p).phi (H_A p c w) ((Cf p).Q y a b z) ∧
            (∀ i : ι, AtlasInChart (Cf p).O (H_A p c w) i → τH_A p c w i = (Cf p).tau y a b z i) ∧
            (∀ i : ι, AtlasInChart (Cf p).O ((Cf p).Q y a b z) i →
              ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
                metricPair (G (p, y))
                  (fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z' => F_N (p, z')) c w)) u =
                  μ * skyKod (Cf p).phi (Cf p).alpha (Cf p).Q y u a b z i)) ∧
      (∀ p ∈ Ω_m, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
          w ∈ VSmall r_e c ∧ hitBase c w = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1 ∧
          AtlasSame (Cf p).O (Cf p).phi (H_A p c w) ((Cf p).Q 0 ab1 ab2 z))) →
    -- Embedding (H_B, τH_B) on Ωbar_m
    ((∀ p ∈ Ωbar_m, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
        (H_B p c w).2 ∈ (Cf p).U (H_B p c w).1 ∧
        ∀ i : ι, AtlasInChart (Cf p).O (H_B p c w) i →
          (∀ᶠ q in 𝓝 (p, w), AtlasInChart (Cf q.1).O (H_B q.1 c q.2) i) ∧
          AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
            atlasCoord (Cf q.1).phi (H_B q.1 c q.2) i) (p, w) ∧
          AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) => τH_B q.1 c q.2 i) (p, w) ∧
          ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
            HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H_B p c w') i)
              (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) ∧
      (∀ p ∈ Ωbar_m, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
        ∀ i j : ι, AtlasInChart (Cf p).O (H_B p c w) i → AtlasInChart (Cf p).O (H_B p c w) j →
          let y := atlasCoord (Cf p).phi (H_B p c w) i
          τH_B p c w j = ((Cf p).c i j y)⁻¹ * τH_B p c w i + (Cf p).a i j y) ∧
      (∀ p ∈ Ωbar_m, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
        w ∈ VBig r_e c → w' ∈ VBig r_e d →
          (AtlasSame (Cf p).O (Cf p).phi (H_B p c w) (H_B p d w') ↔
            ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
              (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ)) ∧
      (∀ p ∈ Ωbar_m, ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_e ∧
        ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_loc c →
          let x := hitBase c w
          let y := φ_exp (p, x)
          ∃ (a b : Bool) (z : ℂ × ℂ),
            AtlasSame (Cf p).O (Cf p).phi (H_B p c w) ((Cf p).Q y a b z) ∧
            (∀ i : ι, AtlasInChart (Cf p).O (H_B p c w) i → τH_B p c w i = (Cf p).tau y a b z i) ∧
            (∀ i : ι, AtlasInChart (Cf p).O ((Cf p).Q y a b z) i →
              ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
                metricPair (G (p, y))
                  (fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z' => F_N (p, z')) c w)) u =
                  μ * skyKod (Cf p).phi (Cf p).alpha (Cf p).Q y u a b z i)) ∧
      (∀ p ∈ Ωbar_m, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
          w ∈ VSmall r_e c ∧ hitBase c w = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1 ∧
          AtlasSame (Cf p).O (Cf p).phi (H_B p c w) ((Cf p).Q 0 ab1 ab2 z))) →
    ∃ J_aff : H1PassiveParameterV1 k → CalibratedAffineHom ι ι,
      (∀ p ∈ Ω_m,
        (J_aff p).base =
          (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x))) ∧
        IsCalibratedAffineComparison (Cf p) (CfBar p) (J_aff p)) ∧
      (∀ p ∈ Ω_m, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall r_v c →
        let H_B_c := conjAtlasPt (H_B (h4ConjParamV1 p) c.swap (h4LorentzRayInvV1 w))
        ∀ i j : ι, AtlasInChart (Cf p).O (H_A p c w) i → AtlasInChart (CfBar p).O H_B_c j →
          let y₀ := atlasCoord (Cf p).phi (H_A p c w) i
          (∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p, y₀),
            q.2 ∈ (J_aff q.1).Vsrc i ∧ AtlasInChart (CfBar q.1).O ((J_aff q.1).f (i, q.2)) j) ∧
          AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt =>
            atlasCoord (CfBar q.1).phi ((J_aff q.1).f (i, q.2)) j) (p, y₀) ∧
          AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (J_aff q.1).unit i j q.2) (p, y₀) ∧
          AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (J_aff q.1).shift i j q.2) (p, y₀))

end ProjectiveTwistorEinsteinGerms.Cards

end
