module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Appendix H.4 / S3 Helper Card S3.1b2b1a2: Pointwise Calibrated-Affine Comparison Verification from Hit Embeddings
(`T_h_4c2d_lorentz_aff_pt_compare_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1` and `D_4_2_hit_atlas`;
zero `T_*`, `C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`)
packaging the fixed-parameter verification engine for `S3.1b2b1a` (`T_h_4c2d_lorentz_aff_dir_builder_v1`):

Given fixed-parameter independent operator objects `O_A ∈ 𝔒_Λ`, `O_B ∈ 𝔒_{star Λ}` (with
`C_A := opToCalibratedAffine O_A`, `C_Bbar := conjCalibratedAffineTuple (opToCalibratedAffine O_B)`),
paired hit-chart embeddings `(H_A, τH_A)` and `(H_B_c, τH_B_c)` on `VBig r_e`, a pointwise
near-origin comparison `h_pt : C_A → C_Bbar` matching `(H_A, τH_A)` and `(H_B_c, τH_B_c)` on
`VBig r_near`, and a candidate `J : CalibratedAffineHom ι ι` defined on `VSmall r_v` from
`(H_A, H_B_c, τH_A, τH_B_c)` with local holomorphic inverses and analytic `(f, unit)`:

1. `IsCalibratedAffineComparison C_A C_Bbar J` (including global contact pullback & `unit ≠ 0`
   propagated across convex `VSmall r_v c`, `unit`/`shift` cocycles, and near-origin sky/`tau`
   preservation);
2. Path-independent `shift` formula: for every `c`, `w ∈ VSmall r_v c`, and charts `(i, j)`
   containing `(H_A c w, H_B_c c w)`,
   `J.shift i j y = τH_B_c c w j - (J.unit i j y)⁻¹ * τH_A c w i`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.1b2b1a2: pointwise verification of `IsCalibratedAffineComparison C_A C_Bbar J`
and path-independent `shift` formula from paired hit-chart embeddings and a near-origin match `h_pt`. -/
def T_h_4c2d_lorentz_aff_pt_compare_v1 : Prop :=
  ∀ {ι : Type} (Λ : ℂ) (O_A O_B : IndependentOperatorTuple ι)
    (ρ_N r_N Tm_N r_e r_v r_near : ℝ)
    (gN_A F_A : Point → Matrix Index Index ℂ) (γ_A : Point → Point → ℂ → Point)
    (H_A H_B_c : Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
    (τH_A τH_B_c : Bool × Bool → (Fin 5 → ℂ) → ι → ℂ)
    (J h_pt : CalibratedAffineHom ι ι),
    let C_A : CalibratedAffineTuple ι := opToCalibratedAffine O_A
    let C_B : CalibratedAffineTuple ι := opToCalibratedAffine O_B
    let C_Bbar : CalibratedAffineTuple ι := conjCalibratedAffineTuple C_B
    let VBig : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
      fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2}
    let VSmall : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
      fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
    IsIndependentOperatorObjectV2 Λ O_A →
    IsIndependentOperatorObjectV2 (star Λ) O_B →
    0 < r_e → r_e < r_N / 200 → 0 < r_v → r_v ≤ r_e → 0 < r_near →
    IsHitFlowData gN_A F_A γ_A ρ_N r_N 5 Tm_N →
    -- Pointwise H_A / τH_A embedding data on VBig r_e
    (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
      (H_A c w).2 ∈ C_A.U (H_A c w).1 ∧
      ∀ i : ι, AtlasInChart C_A.O (H_A c w) i →
        (∀ᶠ w' in 𝓝 w, AtlasInChart C_A.O (H_A c w') i) ∧
        AnalyticAt ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i) w ∧
        AnalyticAt ℂ (fun w' => τH_A c w' i) w ∧
        ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
          HasFDerivAt (fun w' => atlasCoord C_A.phi (H_A c w') i)
            (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) →
    (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
      ∀ i j : ι, AtlasInChart C_A.O (H_A c w) i → AtlasInChart C_A.O (H_A c w) j →
        let y := atlasCoord C_A.phi (H_A c w) i
        τH_A c w j = (C_A.c i j y)⁻¹ * τH_A c w i + C_A.a i j y) →
    (∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ), w ∈ VBig r_e c → w' ∈ VBig r_e d →
      (AtlasSame C_A.O C_A.phi (H_A c w) (H_A d w') ↔
        ∃ s τ : ℂ, canonHitAt F_A γ_A Tm_N (hitBase c w) (canonDir F_A c w) d w' s τ)) →
    (∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ), w ∈ VSmall r_v c → w' ∈ VSmall r_v d →
      (∃ s τ : ℂ, canonHitAt F_A γ_A Tm_N (hitBase c w) (canonDir F_A c w) d w' s τ) →
      ∃ w_path : ℂ → (Fin 5 → ℂ),
        AnalyticOnNhd ℂ w_path (Metric.closedBall (0 : ℂ) 1) ∧ w_path 1 = w' ∧
        ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
          w_path t ∈ VBig r_e d ∧
          ∃ s τ : ℂ, canonHitAt F_A γ_A Tm_N
            (hitBase c (![t * w 0, t * w 1, t * w 2, w 3, w 4]))
            (canonDir F_A c (![t * w 0, t * w 1, t * w 2, w 3, w 4])) d (w_path t) s τ) →
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
      w ∈ VSmall r_e c ∧ hitBase c w = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1 ∧
      AtlasSame C_A.O C_A.phi (H_A c w) (C_A.Q 0 ab1 ab2 z)) →
    -- Pointwise H_B_c / τH_B_c embedding data on VBig r_e
    (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
      (H_B_c c w).2 ∈ C_Bbar.U (H_B_c c w).1 ∧
      ∀ j : ι, AtlasInChart C_Bbar.O (H_B_c c w) j →
        (∀ᶠ w' in 𝓝 w, AtlasInChart C_Bbar.O (H_B_c c w') j) ∧
        AnalyticAt ℂ (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j) w ∧
        AnalyticAt ℂ (fun w' => τH_B_c c w' j) w ∧
        ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
          HasFDerivAt (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j)
            (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) →
    (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
      ∀ j₁ j₂ : ι, AtlasInChart C_Bbar.O (H_B_c c w) j₁ → AtlasInChart C_Bbar.O (H_B_c c w) j₂ →
        let y' := atlasCoord C_Bbar.phi (H_B_c c w) j₁
        τH_B_c c w j₂ = (C_Bbar.c j₁ j₂ y')⁻¹ * τH_B_c c w j₁ + C_Bbar.a j₁ j₂ y') →
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
      w ∈ VSmall r_v c ∧ AtlasSame C_Bbar.O C_Bbar.phi (H_B_c c w) (C_Bbar.Q 0 ab1 ab2 z)) →
    (∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ), w ∈ VBig r_e c → w' ∈ VBig r_e d →
      (AtlasSame C_A.O C_A.phi (H_A c w) (H_A d w') ↔
        AtlasSame C_Bbar.O C_Bbar.phi (H_B_c c w) (H_B_c d w'))) →
    -- Candidate J specification & pointwise IFT data
    (∀ i y, y ∈ J.Vsrc i ↔ ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
      w ∈ VSmall r_v c ∧ AtlasInChart C_A.O (H_A c w) i ∧ atlasCoord C_A.phi (H_A c w) i = y) →
    (∀ j y', y' ∈ J.Vtgt j ↔ ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
      w ∈ VSmall r_v c ∧ AtlasInChart C_Bbar.O (H_B_c c w) j ∧ atlasCoord C_Bbar.phi (H_B_c c w) j = y') →
    (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall r_v c → ∀ i y,
      AtlasInChart C_A.O (H_A c w) i → atlasCoord C_A.phi (H_A c w) i = y →
      AtlasSame C_Bbar.O C_Bbar.phi (J.f (i, y)) (H_B_c c w)) →
    (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall r_v c → ∀ j y',
      AtlasInChart C_Bbar.O (H_B_c c w) j → atlasCoord C_Bbar.phi (H_B_c c w) j = y' →
      AtlasSame C_A.O C_A.phi (J.fInv (j, y')) (H_A c w)) →
    (∀ q1 q2 : ι × P9Pt, q1.2 ∈ J.Vsrc q1.1 → q2.2 ∈ J.Vsrc q2.1 →
      AtlasSame C_A.O C_A.phi q1 q2 → AtlasSame C_Bbar.O C_Bbar.phi (J.f q1) (J.f q2)) →
    (∀ q1 q2 : ι × P9Pt, q1.2 ∈ J.Vtgt q1.1 → q2.2 ∈ J.Vtgt q2.1 →
      AtlasSame C_Bbar.O C_Bbar.phi q1 q2 → AtlasSame C_A.O C_A.phi (J.fInv q1) (J.fInv q2)) →
    (∀ i j y, J.unit i j y =
      p81ContactForm (atlasCoord C_Bbar.phi (J.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i, y')) j) y (Pi.single 0 (1 : ℂ)))) →
    (∀ i j y, y ∈ J.Vsrc i → ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
      w ∈ VSmall r_v c ∧ AtlasInChart C_A.O (H_A c w) i ∧ atlasCoord C_A.phi (H_A c w) i = y ∧
      J.shift i j y = τH_B_c c w j - (J.unit i j y)⁻¹ * τH_A c w i) →
    (∀ (c : Bool × Bool) (w₀ : Fin 5 → ℂ), w₀ ∈ VSmall r_v c →
      ∀ i : ι, AtlasInChart C_A.O (H_A c w₀) i →
        let y₀ := atlasCoord C_A.phi (H_A c w₀) i
        ∃ wInv : P9Pt → (Fin 5 → ℂ), AnalyticAt ℂ wInv y₀ ∧ wInv y₀ = w₀ ∧
          ∀ᶠ y' in 𝓝 y₀, wInv y' ∈ VSmall r_v c ∧ AtlasInChart C_A.O (H_A c (wInv y')) i ∧
            atlasCoord C_A.phi (H_A c (wInv y')) i = y' ∧ y' ∈ J.Vsrc i) →
    (∀ (c : Bool × Bool) (w₀ : Fin 5 → ℂ), w₀ ∈ VSmall r_v c →
      ∀ i j : ι, AtlasInChart C_A.O (H_A c w₀) i → AtlasInChart C_Bbar.O (H_B_c c w₀) j →
        let y₀ := atlasCoord C_A.phi (H_A c w₀) i
        (∀ᶠ y' in 𝓝 y₀, y' ∈ J.Vsrc i ∧ AtlasInChart C_Bbar.O (J.f (i, y')) j) ∧
        AnalyticAt ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i, y')) j) y₀ ∧
        AnalyticAt ℂ (J.unit i j) y₀) →
    (∀ (c : Bool × Bool) (w₀ : Fin 5 → ℂ), w₀ ∈ VSmall r_v c →
      ∀ j : ι, AtlasInChart C_Bbar.O (H_B_c c w₀) j →
        let y'₀ := atlasCoord C_Bbar.phi (H_B_c c w₀) j
        (∀ᶠ y' in 𝓝 y'₀, y' ∈ J.Vtgt j) ∧
        ∀ i : ι, AtlasInChart C_A.O (H_A c w₀) i →
          IsAtlasHolAt C_A.O C_A.phi (fun y' => J.fInv (j, y')) y'₀ i) →
    -- Pointwise near-origin comparison h_pt from S3.1b2b1a1
    IsCalibratedAffineComparison C_A C_Bbar h_pt →
    h_pt.base =ᶠ[𝓝 (0 : MPt)] J.base →
    (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_near → ‖w 3‖ < 3 / 2 → ‖w 4‖ < 3 / 2 →
      AtlasMapsTo C_A.O C_A.phi C_Bbar.O C_Bbar.phi h_pt.Vsrc h_pt.f (H_A c w) (H_B_c c w) ∧
      ∀ i : ι, AtlasInChart C_A.O (H_A c w) i →
        let y := atlasCoord C_A.phi (H_A c w) i
        y ∈ h_pt.Vsrc i →
        AtlasSame C_Bbar.O C_Bbar.phi (h_pt.f (i, y)) (H_B_c c w) ∧
        ∀ j : ι, AtlasInChart C_Bbar.O (H_B_c c w) j →
          τH_B_c c w j = (h_pt.unit i j y)⁻¹ * τH_A c w i + h_pt.shift i j y) →
    IsCalibratedAffineComparison C_A C_Bbar J ∧
    ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall r_v c →
      ∀ i j : ι, AtlasInChart C_A.O (H_A c w) i → AtlasInChart C_Bbar.O (H_B_c c w) j →
        let y := atlasCoord C_A.phi (H_A c w) i
        J.shift i j y = τH_B_c c w j - (J.unit i j y)⁻¹ * τH_A c w i

end ProjectiveTwistorEinsteinGerms.Cards

end
