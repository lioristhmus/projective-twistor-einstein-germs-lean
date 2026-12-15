module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

/-!
# Appendix H.4 / S3 Helper Card S3.1b2b1a1: Pointwise Schwarz Hit-Flow Symmetry & Near-Origin Comparison Match
(`T_h_4c2d_lorentz_aff_near_match_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1` and `D_4_2_hit_atlas`;
zero `T_*`, `C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`)
providing the two pointwise engines consumed by `S3.1b2b1a` (`T_h_4c2d_lorentz_aff_dir_builder_v1`):

1. **Paired Schwarz `canonHitAt` equivalence**: for paired normal metrics `gN_B (σ x) = σ_mat (gN_A x)`
   with `IsHitFlowData`, `canonHitAt` for `(F_A, γ_A)` at `(c, w, d, w')` holds iff `canonHitAt` for
   `(F_B, γ_B)` holds at `(c.swap, h4LorentzRayInvV1 w, d.swap, h4LorentzRayInvV1 w')`.
2. **Pointwise near-origin calibrated-affine comparison `h_pt : C_A → conjCalibratedAffineTuple C_B`**:
   given `C_A ∈ ℭ_Λ`, `C_B ∈ ℭ_{star Λ}` with recovered metrics `G_A, G_B`, paired normal metrics
   `gN_A, gN_B`, geodesic charts `(φ_A, ψ_A)`, `(φ_B, ψ_B)`, and hit-chart embeddings `(H_A, τH_A)`
   and `(H_B, τH_B)` obeying near-origin sky/`tau`/`skyKod` identification, produces
   `h_pt : CalibratedAffineHom ι ι` (`IsCalibratedAffineComparison C_A (conjCalibratedAffineTuple C_B) h_pt`,
   `h_pt.base =ᶠ[𝓝 0] conjBaseMap φ_B ∘ ψ_A`) and `r_near > 0` such that on `VBig r_near`:
   - `h_pt.f` maps `H_A c w` to `conjAtlasPt (H_B c.swap (h4LorentzRayInvV1 w))` (in `AtlasSame`);
   - `star (τH_B c.swap (h4LorentzRayInvV1 w) j) = (h_pt.unit i j y)⁻¹ * τH_A c w i + h_pt.shift i j y`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.1b2b1a1: pointwise Schwarz `canonHitAt` equivalence and near-origin agreement
between `(H_A, τH_A)`, `(H_B_conj, τH_B_conj)`, and the pointwise calibrated-affine comparison
`h_pt : C_A → conjCalibratedAffineTuple C_B` over `conjBaseMap φ_B ∘ ψ_A`. -/
def T_h_4c2d_lorentz_aff_near_match_v1 : Prop :=
  -- (1) Paired Schwarz canonHitAt equivalence
  (∀ {ρ_N r_N Tm_N : ℝ}
      {gN_A gN_B F_A F_B : Point → Matrix Index Index ℂ}
      {γ_A γ_B : Point → Point → ℂ → Point},
      0 < ρ_N → 0 < r_N → 3 * r_N ≤ Tm_N → r_N < ρ_N →
      (∀ x ∈ Metric.ball (0 : Point) ρ_N, ∀ a b, AnalyticAt ℂ (fun y => gN_A y a b) x) →
      (∀ x ∈ Metric.ball (0 : Point) ρ_N, (gN_A x).det ≠ 0) →
      (∀ x ∈ Metric.ball (0 : Point) ρ_N, gN_B (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN_A x)) →
      IsHitFlowData gN_A F_A γ_A ρ_N r_N 5 Tm_N →
      IsHitFlowData gN_B F_B γ_B ρ_N r_N 5 Tm_N →
      ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
        ‖hitBase c w‖ < r_N → ‖hitBase d w'‖ < r_N →
        ‖w 3‖ < 3 / 2 → ‖w 4‖ < 3 / 2 → ‖w' 3‖ < 3 / 2 → ‖w' 4‖ < 3 / 2 →
        ((∃ s τ : ℂ, canonHitAt F_A γ_A Tm_N (hitBase c w) (canonDir F_A c w) d w' s τ) ↔
          (∃ s' τ' : ℂ, canonHitAt F_B γ_B Tm_N
            (hitBase c.swap (h4LorentzRayInvV1 w))
            (canonDir F_B c.swap (h4LorentzRayInvV1 w))
            d.swap (h4LorentzRayInvV1 w') s' τ'))) ∧
  -- (2) Pointwise near-origin comparison h_pt matching (H_A, τH_A) and (H_B_conj, τH_B_conj)
  (∀ {ι : Type} (Λ : ℂ) (O_A O_B : IndependentOperatorTuple ι)
      (r_G ρ_N r_N Tm_N r_loc : ℝ)
      (G_A G_B gN_A gN_B F_A F_B : Point → Matrix Index Index ℂ)
      (φ_A ψ_A φ_B ψ_B : Point → Point)
      (γ_A γ_B : Point → Point → ℂ → Point)
      (H_A H_B : Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
      (τH_A τH_B : Bool × Bool → (Fin 5 → ℂ) → ι → ℂ),
      let C_A : CalibratedAffineTuple ι := opToCalibratedAffine O_A
      let C_B : CalibratedAffineTuple ι := opToCalibratedAffine O_B
      let C_Bbar : CalibratedAffineTuple ι := conjCalibratedAffineTuple C_B
      IsIndependentOperatorObjectV2 Λ O_A →
      IsIndependentOperatorObjectV2 (star Λ) O_B →
      0 < r_G → 0 < ρ_N → 0 < r_N → 3 * r_N ≤ Tm_N → r_N < ρ_N →
      0 < r_loc → r_loc < r_N / 200 →
      (∀ x ∈ Metric.ball (0 : Point) ρ_N, ∀ a b, AnalyticAt ℂ (fun y => gN_A y a b) x) →
      (∀ x ∈ Metric.ball (0 : Point) ρ_N, (gN_A x).det ≠ 0) →
      AnalyticOnNhd ℂ φ_A (Metric.ball (0 : Point) ρ_N) →
      AnalyticOnNhd ℂ ψ_A (Metric.ball (0 : Point) ρ_N) →
      AnalyticOnNhd ℂ φ_B (Metric.ball (0 : Point) ρ_N) →
      AnalyticOnNhd ℂ ψ_B (Metric.ball (0 : Point) ρ_N) →
      CalibratedAffineRecovers C_A G_A → CalibratedAffineRecovers C_B G_B →
      IsMarkedEinsteinGerm Λ gN_A → IsMarkedEinsteinGerm (star Λ) gN_B →
      φ_A 0 = 0 → HasFDerivAt φ_A (ContinuousLinearMap.id ℂ Point) 0 →
      ψ_A 0 = 0 → HasFDerivAt ψ_A (ContinuousLinearMap.id ℂ Point) 0 →
      φ_B 0 = 0 → HasFDerivAt φ_B (ContinuousLinearMap.id ℂ Point) 0 →
      ψ_B 0 = 0 → HasFDerivAt ψ_B (ContinuousLinearMap.id ℂ Point) 0 →
      IsFixedMarkIsometryVia φ_A gN_A G_A → IsFixedMarkIsometryVia ψ_A G_A gN_A →
      IsFixedMarkIsometryVia φ_B gN_B G_B → IsFixedMarkIsometryVia ψ_B G_B gN_B →
      (fun x => ψ_A (φ_A x)) =ᶠ[𝓝 (0 : Point)] id →
      (fun y => φ_A (ψ_A y)) =ᶠ[𝓝 (0 : Point)] id →
      (fun x => ψ_B (φ_B x)) =ᶠ[𝓝 (0 : Point)] id →
      (fun y => φ_B (ψ_B y)) =ᶠ[𝓝 (0 : Point)] id →
      IsHitFlowData gN_A F_A γ_A ρ_N r_N 5 Tm_N →
      IsHitFlowData gN_B F_B γ_B ρ_N r_N 5 Tm_N →
      (∀ x ∈ Metric.ball (0 : Point) ρ_N, gN_B (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN_A x)) →
      (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_loc → ‖w 3‖ < 3 / 2 → ‖w 4‖ < 3 / 2 →
        let x := hitBase c w; let y := φ_A x
        ∃ (a b : Bool) (z : ℂ × ℂ),
          AtlasSame C_A.O C_A.phi (H_A c w) (C_A.Q y a b z) ∧
          (∀ i : ι, AtlasInChart C_A.O (H_A c w) i → τH_A c w i = C_A.tau y a b z i) ∧
          (∀ i : ι, AtlasInChart C_A.O (C_A.Q y a b z) i →
            ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
              metricPair (G_A y) (fderiv ℂ φ_A x (canonDir F_A c w)) u =
                μ * skyKod C_A.phi C_A.alpha C_A.Q y u a b z i)) →
      (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_loc → ‖w 3‖ < 3 / 2 → ‖w 4‖ < 3 / 2 →
        let x := hitBase c w; let y := φ_B x
        ∃ (a b : Bool) (z : ℂ × ℂ),
          AtlasSame C_B.O C_B.phi (H_B c w) (C_B.Q y a b z) ∧
          (∀ i : ι, AtlasInChart C_B.O (H_B c w) i → τH_B c w i = C_B.tau y a b z i) ∧
          (∀ i : ι, AtlasInChart C_B.O (C_B.Q y a b z) i →
            ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
              metricPair (G_B y) (fderiv ℂ φ_B x (canonDir F_B c w)) u =
                μ * skyKod C_B.phi C_B.alpha C_B.Q y u a b z i)) →
      ∃ (h_pt : CalibratedAffineHom ι ι) (r_near : ℝ),
        IsCalibratedAffineComparison C_A C_Bbar h_pt ∧
        h_pt.base =ᶠ[𝓝 (0 : MPt)] (fun x => conjBaseMap φ_B (ψ_A x)) ∧
        0 < r_near ∧ r_near ≤ r_loc ∧
        ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
          ‖hitBase c w‖ < r_near → ‖w 3‖ < 3 / 2 → ‖w 4‖ < 3 / 2 →
          let H_B_c := conjAtlasPt (H_B c.swap (h4LorentzRayInvV1 w))
          AtlasMapsTo C_A.O C_A.phi C_Bbar.O C_Bbar.phi h_pt.Vsrc h_pt.f (H_A c w) H_B_c ∧
          ∀ i : ι, AtlasInChart C_A.O (H_A c w) i →
            let y := atlasCoord C_A.phi (H_A c w) i
            y ∈ h_pt.Vsrc i →
            AtlasSame C_Bbar.O C_Bbar.phi (h_pt.f (i, y)) H_B_c ∧
            ∀ j : ι, AtlasInChart C_Bbar.O H_B_c j →
              star (τH_B c.swap (h4LorentzRayInvV1 w) j) =
                (h_pt.unit i j y)⁻¹ * τH_A c w i + h_pt.shift i j y)

end ProjectiveTwistorEinsteinGerms.Cards

end
