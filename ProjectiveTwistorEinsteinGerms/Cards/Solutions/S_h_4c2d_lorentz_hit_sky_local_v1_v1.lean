module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_sky_local_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_sky_polar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_canon_kodaira_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_joint_holo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

/-!
# Proof of Appendix H.4 / S3 Helper Card S3.1b2a1
(`S_h_4c2d_lorentz_hit_sky_local_v1_v1`)

Upgrades the five-point polarized hit-to-sky map `(H, τH)` from `T_h_4c2d_lorentz_hit_sky_polar_v1`
with near-origin canonical `h_p : C_can → Cf p` identification (giving `canonHitAt → AtlasSame`
near `0` and `5 × 5` invertibility of `D_w H` on the compact central sky window `‖w 3‖, ‖w 4‖ ≤ 3/2`)
and propagates `D_w H` invertibility to `ball p₀ (2 * δ_1) ×ˢ {‖hitBase‖ < r_1, ‖w 3‖, ‖w 4‖ ≤ 3/2}`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Basic Atlas and Linear-Equivalence Helpers -/

private lemma s31b2a1_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma s31b2a1_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s31b2a1_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  exact ⟨h1.1, by rw [← h1.2, hpq.2, hqr.2]⟩

private lemma s31b2a1_atlasInChart_of_same {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (hpq : AtlasSame O φ p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ q j = atlasCoord φ p j := by
  have hqp := s31b2a1_atlasSame_symm hA hpq
  have htr := hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 hqp.1 (hqp.2.symm ▸ hj)
  exact ⟨htr.1, by simp only [atlasCoord, ← htr.2, hqp.2]⟩

private lemma s31b2a1_atlasHolAt_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hA : IsHoloAtlas 5 U O φ)
    {f : E → ι × (Fin 5 → ℂ)} {x : E} {k j : ι}
    (hk : IsAtlasHolAt O φ f x k) (hj : AtlasInChart O (f x) j) :
    IsAtlasHolAt O φ f x j := by
  have hmem : atlasCoord φ (f x) k ∈ O k j := by
    have hsym1 := hA.2.2.2.2.1 (f x).1 k hk.1.self_of_nhds
    have hsym2 := hA.2.2.2.2.2.1 (f x).1 k (f x).2 hk.1.self_of_nhds
    exact (hA.2.2.2.2.2.2.1 k (f x).1 j (atlasCoord φ (f x) k) hsym1 (by unfold atlasCoord; rwa [hsym2])).1
  have hev_O : ∀ᶠ y in 𝓝 x, atlasCoord φ (f y) k ∈ O k j :=
    hk.2.continuousAt.preimage_mem_nhds ((hA.2.1 k j).1.mem_nhds hmem)
  have hev_in : ∀ᶠ y in 𝓝 x, AtlasInChart O (f y) j := by
    filter_upwards [hk.1, hev_O] with y hyk hyO
    exact (hA.2.2.2.2.2.2.1 (f y).1 k j (f y).2 hyk hyO).1
  have hev_eq : (fun y => atlasCoord φ (f y) j) =ᶠ[𝓝 x] (fun y => φ k j (atlasCoord φ (f y) k)) := by
    filter_upwards [hk.1, hev_O] with y hyk hyO
    exact (hA.2.2.2.2.2.2.1 (f y).1 k j (f y).2 hyk hyO).2.symm
  exact ⟨hev_in, ((hA.2.2.2.1 k j).differentiableAt ((hA.2.1 k j).1.mem_nhds hmem) |>.comp x hk.2).congr_of_eventuallyEq hev_eq⟩

private lemma s31b2a1_cle_of_local_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → E} {x₀ : E}
    (hf : DifferentiableAt ℂ f x₀) (hg : DifferentiableAt ℂ g (f x₀))
    (hgf : (fun x => g (f x)) =ᶠ[𝓝 x₀] id) (hfg : (fun y => f (g y)) =ᶠ[𝓝 (f x₀)] id) :
    ∃ e : E ≃L[ℂ] E, HasFDerivAt f (e : E →L[ℂ] E) x₀ := by
  let L : E →L[ℂ] E := fderiv ℂ f x₀
  let M : E →L[ℂ] E := fderiv ℂ g (f x₀)
  have hML : M.comp L = ContinuousLinearMap.id ℂ E :=
    ((hg.hasFDerivAt.comp x₀ hf.hasFDerivAt).congr_of_eventuallyEq hgf.symm).unique (hasFDerivAt_id x₀)
  have hLM : L.comp M = ContinuousLinearMap.id ℂ E := by
    have hgf0 : g (f x₀) = x₀ := hgf.self_of_nhds
    have hf' : HasFDerivAt f L (g (f x₀)) := by rw [hgf0]; exact hf.hasFDerivAt
    exact ((hf'.comp (f x₀) hg.hasFDerivAt).congr_of_eventuallyEq hfg.symm).unique (hasFDerivAt_id (f x₀))
  exact ⟨ContinuousLinearEquiv.equivOfInverse L M
    (fun v => by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : E →L[ℂ] E => T v) hML)
    (fun v => by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : E →L[ℂ] E => T v) hLM),
    hf.hasFDerivAt⟩

private lemma s31b2a1_cle_of_det_ne {L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)}
    (hdet : (Matrix.of fun a b : Fin 5 => L (Pi.single b (1 : ℂ)) a).det ≠ 0) :
    ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ), (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) = L := by
  let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun a b => L (Pi.single b (1 : ℂ)) a
  have hLM : ∀ v : Fin 5 → ℂ, L v = M.mulVec v := fun v => by
    have hv : v = ∑ b : Fin 5, v b • Pi.single b (1 : ℂ) := by ext a; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    ext a; simp [M, Matrix.mulVec, dotProduct, map_smul, mul_comm]
  let Linv : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) := (Matrix.toLin' M⁻¹).toContinuousLinearMap
  refine ⟨ContinuousLinearEquiv.equivOfInverse L Linv (fun v => ?_) (fun v => ?_), rfl⟩
  · change M⁻¹.mulVec (L v) = v
    rw [hLM v, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  · rw [hLM (Linv v)]; change M.mulVec (M⁻¹.mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

private lemma s31b2a1_det_ne_of_cle (e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ)) :
    (Matrix.of fun a b : Fin 5 => e (Pi.single b (1 : ℂ)) a).det ≠ 0 := by
  let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun a b => e (Pi.single b (1 : ℂ)) a
  let N : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun a b => e.symm (Pi.single b (1 : ℂ)) a
  have hNM : N * M = 1 := by
    ext a b
    have h1 := congrFun (e.symm_apply_apply (Pi.single b (1 : ℂ))) a
    have h2 : e (Pi.single b (1 : ℂ)) = ∑ c : Fin 5, e (Pi.single b (1 : ℂ)) c • Pi.single c (1 : ℂ) := by
      ext d; simp [Pi.single_apply]
    rw [h2, map_sum] at h1
    simpa [N, M, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, map_smul, mul_comm] using h1
  exact (Matrix.isUnit_det_of_left_inverse hNM).ne_zero

/-! ### 2. Lemma 1: Near-Origin Canonical `h_p` Comparison & `D_w H` Invertibility at Fixed `p` -/

private lemma s31b2a1_near_origin_canon_match
    (hA0a : T_h_4c2d_lorentz_canon_kodaira_v1)
    (hA0b : T_h_4c2d_lorentz_hit_joint_holo_v1)
    (hRayEx : T_4_2_b_ray_object_exists)
    (h57rec : T_5_7_affine_recognition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    {k : ℕ} {ι : Type} [Fintype ι]
    {Ω_cov : Set (H1PassiveParameterV1 k)}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {r_G ρ_N r_N Tm_N r_b : ℝ}
    {G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ_exp : H1PassiveParameterV1 k × Point → Point}
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    {H : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt}
    (hIndOp : ∀ p ∈ Ω_cov, IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2))
    (hρN_pos : 0 < ρ_N) (hrN_lt : r_N < ρ_N) (hr_b_pos : 0 < r_b) (hr_b_lt : r_b < r_N / 200)
    (hG_an : ∀ a b, AnalyticOnNhd ℂ (fun q => G q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) r_G))
    (hgN_an : ∀ a b, AnalyticOnNhd ℂ (fun q => gN q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N))
    (hφ_an : AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N))
    (hφ_maps : ∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N, φ_exp q ∈ Metric.ball (0 : Point) r_G)
    {p : H1PassiveParameterV1 k} (hpΩ : p ∈ Ω_cov)
    (hPt_p : CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x => G (p, x)) ∧
      IsMarkedEinsteinGerm (L p.1 p.2) (fun x => gN (p, x)) ∧
      φ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      IsFixedMarkIsometryVia (fun x => φ_exp (p, x)) (fun x => gN (p, x)) (fun x => G (p, x)) ∧
      IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
        (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N)
    {r_loc0 : ℝ} (hr_loc0_pos : 0 < r_loc0) (hr_loc0_le : r_loc0 ≤ r_b)
    (hH_char : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_loc0 →
      let Cf := opToCalibratedAffine (O p.1 p.2)
      let x := hitBase c w; let y := φ_exp (p, x)
      let kG := fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z' => F_N (p, z')) c w)
      (∃ (a b : Bool) (z : ℂ × ℂ), AtlasSame Cf.O Cf.phi (H p c w) (Cf.Q y a b z)) ∧
      (∀ (a' b' : Bool) (z' : ℂ × ℂ) (j : ι), AtlasInChart Cf.O (Cf.Q y a' b' z') j →
        (∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
          skyKod Cf.phi Cf.alpha Cf.Q y u a' b' z' j = μ * metricPair (G (p, y)) kG u) →
        AtlasSame Cf.O Cf.phi (H p c w) (Cf.Q y a' b' z'))) :
    let Cf := opToCalibratedAffine (O p.1 p.2)
    let V74 : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
      fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 7 / 4 ∧ ‖w 4‖ < 7 / 4}
    ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_loc0 ∧
      (∀ (c d_ch : Bool × Bool) (w w' : Fin 5 → ℂ),
        w ∈ V74 r_loc c → w' ∈ V74 r_loc d_ch →
        (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
          (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d_ch w' s τ) →
        AtlasSame Cf.O Cf.phi (H p c w) (H p d_ch w')) ∧
      (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), hitBase c w = 0 → ‖w 3‖ ≤ 3 / 2 → ‖w 4‖ ≤ 3 / 2 →
        ∀ i : ι, AtlasInChart Cf.O (H p c w) i →
          ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
            HasFDerivAt (fun w' => atlasCoord Cf.phi (H p c w') i)
              (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) := by
  intro Cf V74
  have hCobj : IsCalibratedAffineObject (L p.1 p.2) Cf :=
    (hIndOp p hpΩ).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr_b_lt_ρN : r_b < ρ_N := lt_trans (by linarith) hrN_lt
  obtain ⟨κ, _, S_can, hRayObj, hRayRec, hCan⟩ := hRayEx (L p.1 p.2) (fun x => gN (p, x)) hPt_p.2.1
  obtain ⟨V_can, Tcal_can, C_can, hDual, hCcanObj, hCcanRec, _, _, hMatch57⟩ :=
    h57.1.1 (L p.1 p.2) κ inferInstance S_can hRayObj (fun x => gN (p, x)) hRayRec
  have hMatch_can : match S_can with
      | (U', O', phi', alpha', c', Q', _, _, _, _, _) =>
        (∀ j, C_can.U j ⊆ U' j) ∧
        (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O' (Q' 0 ab1 ab2 z0) j →
          atlasCoord phi' (Q' 0 ab1 ab2 z0) j ∈ C_can.U j) ∧
        C_can.O = (fun i j => O' i j ∩ C_can.U i ∩ (phi' i j) ⁻¹' C_can.U j) ∧
        C_can.phi = phi' ∧ C_can.alpha = alpha' ∧ C_can.c = c' ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O' phi' (C_can.Q x ab1 ab2 z) (Q' x ab1 ab2 z)) := by
    rcases S_can with ⟨U', O', phi', alpha', c', Q', G', H', I', Y', T'⟩
    exact ⟨fun j => (hMatch57.1 j).trans (hDual.1.1 j).2,
      hMatch57.2.1, hMatch57.2.2.1, hMatch57.2.2.2.1, hMatch57.2.2.2.2.1, hMatch57.2.2.2.2.2.1,
      hMatch57.2.2.2.2.2.2.2.1⟩
  obtain ⟨lab, r_c, hr_c_pos, _, hCan_rep, hCan_hit⟩ :=
    hA0a.2 hPt_p.2.2.2.2.2 hPt_p.2.1.2.2.1 hRayObj hCan hCcanObj hCcanRec hMatch_can
  obtain ⟨h_p, hComp, hBase_eq⟩ :=
    (h57rec.2.2.1 (L p.1 p.2) κ ι C_can Cf hCcanObj hCobj
      (fun x => gN (p, x)) (fun x => G (p, x)) hCcanRec hPt_p.1).2.1
      (fun x => φ_exp (p, x)) hPt_p.2.2.2.2.1
  have hiso := hA0a.1 (G := fun z => G (p, z)) (gN := fun z => gN (p, z)) (φ := fun z => φ_exp (p, z)) hρN_pos
    (fun a b z hz => (hG_an a b (p, z) ⟨hpΩ, hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun z' : Point => (p, z')) z) rfl)
    (fun a b z hz => (hgN_an a b (p, z) ⟨hpΩ, hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun z' : Point => (p, z')) z) rfl)
    (fun z hz => (hPt_p.2.2.2.2.2.2.2.2.2.1 z (mem_ball_zero_iff.mp hz)).2.2)
    (fun z hz => (hφ_an (p, z) ⟨hpΩ, hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun z' : Point => (p, z')) z) rfl)
    (fun z hz => hφ_maps (p, z) ⟨hpΩ, hz⟩) hPt_p.2.2.2.2.1
  have hChain := hA0b.2.2.2 hCcanObj.1 hCobj.1 h_p hComp
  obtain ⟨W_can_hol, hWcan_nhds, hWcan_hol⟩ := hCcanObj.1.2.2.1
  have hEv_x : ∀ᶠ x in 𝓝 (0 : Point),
      x ∈ W_can_hol ∧ h_p.base =ᶠ[𝓝 x] (fun x' => φ_exp (p, x')) ∧
      (∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        let a' := (r1 ab1 z.1).1; let b' := (r2 ab2 z.2).1; let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
        AtlasMapsTo C_can.O C_can.phi Cf.O Cf.phi h_p.Vsrc h_p.f
          (C_can.Q x ab1 ab2 z) (Cf.Q (h_p.base x) a' b' z')) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : κ) (j : ι),
        AtlasInChart C_can.O (C_can.Q x a b z) i →
        let y := atlasCoord C_can.phi (C_can.Q x a b z) i
        y ∈ h_p.Vsrc i → AtlasInChart Cf.O (h_p.f (i, y)) j →
        ∀ (a' b' : Bool) (w : ℂ × ℂ),
          AtlasSame Cf.O Cf.phi (h_p.f (i, y)) (Cf.Q (h_p.base x) a' b' w) →
          AtlasInChart Cf.O (Cf.Q (h_p.base x) a' b' w) j →
          ∀ v : MPt,
            skyKod Cf.phi Cf.alpha Cf.Q (h_p.base x) (fderiv ℂ h_p.base x v) a' b' w j =
              h_p.unit i j y * skyKod C_can.phi C_can.alpha C_can.Q x v a b z i) := by
    filter_upwards [hWcan_nhds, hBase_eq.eventually_nhds, hComp.2.2.2.2.2.2.2.2.2.2.2.2, hChain] with
      x hxW hbeq ⟨r1, r2, hr12⟩ hch
    exact ⟨hxW, hbeq, ⟨r1, r2, fun a b z => (hr12 a b z).1⟩, hch⟩
  obtain ⟨r_x, hr_x_pos, hr_x⟩ := Metric.eventually_nhds_iff.mp hEv_x
  let r_loc : ℝ := min (min r_loc0 r_c) r_x
  have hr_loc_pos : 0 < r_loc := lt_min (lt_min hr_loc0_pos hr_c_pos) hr_x_pos
  have hr_loc_le0 : r_loc ≤ r_loc0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_loc_le_rc : r_loc ≤ r_c := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_loc_le_rx : r_loc ≤ r_x := min_le_right _ _
  have hMaps : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ V74 r_loc c →
      AtlasMapsTo C_can.O C_can.phi Cf.O Cf.phi h_p.Vsrc h_p.f (lab.symm c, w) (H p c w) := by
    intro c w hw
    set x := hitBase c w; set y := φ_exp (p, x)
    have hx_0 : ‖x‖ < r_loc0 := lt_of_lt_of_le hw.1 hr_loc_le0
    have hx_rb : ‖x‖ < r_b := lt_of_lt_of_le hx_0 hr_loc0_le
    have hx_rc : ‖x‖ < r_c := lt_of_lt_of_le hw.1 hr_loc_le_rc
    obtain ⟨hxW, hbeq, ⟨r1, r2, hr12⟩, hch⟩ := hr_x (by rw [dist_zero_right]; exact lt_of_lt_of_le hw.1 hr_loc_le_rx)
    have hbx : h_p.base x = y := hbeq.self_of_nhds
    have hfd_eq : fderiv ℂ h_p.base x = fderiv ℂ (fun x' => φ_exp (p, x')) x := hbeq.fderiv_eq
    obtain ⟨_, hsame_can, hsk_can⟩ := hCan_rep c w hx_rc hw.2.1 hw.2.2
    obtain ⟨p0, hp0_same, hp0_V, hp0_f⟩ := hr12 c.1 c.2 (hitDir w)
    set a' := (r1 c.1 (hitDir w).1).1; set b' := (r2 c.2 (hitDir w).2).1
    set z' := ((r1 c.1 (hitDir w).1).2, (r2 c.2 (hitDir w).2).2)
    have hp0_in : AtlasInChart C_can.O (C_can.Q x c.1 c.2 (hitDir w)) p0.1 := hp0_same.1
    have hp0_coord : atlasCoord C_can.phi (C_can.Q x c.1 c.2 (hitDir w)) p0.1 = p0.2 := hp0_same.2
    set j : ι := (h_p.f p0).1
    have hj_in : AtlasInChart Cf.O (h_p.f p0) j :=
      (s31b2a1_atlasSame_trans hCobj.1.1 hp0_f (s31b2a1_atlasSame_symm hCobj.1.1 hp0_f)).1
    have hj_Q : AtlasInChart Cf.O (Cf.Q (h_p.base x) a' b' z') j :=
      (s31b2a1_atlasInChart_of_same hCobj.1.1 hp0_f hj_in).1
    have hch_x := hch c.1 c.2 (hitDir w) p0.1 j hp0_in (by rwa [hp0_coord])
      (by rw [hp0_coord]; exact hj_in) a' b' z' (by rw [hp0_coord]; exact hp0_f) hj_Q
    have hsame_wp0 := s31b2a1_atlasSame_trans hCcanObj.1.1 hsame_can hp0_same
    have hsk_change : ∀ v : MPt,
        skyKod C_can.phi C_can.alpha C_can.Q x v c.1 c.2 (hitDir w) p0.1 =
          C_can.c (lab.symm c) p0.1 w * skyKod C_can.phi C_can.alpha C_can.Q x v c.1 c.2 (hitDir w) (lab.symm c) := by
      intro v
      have hin_c : AtlasInChart C_can.O (C_can.Q x c.1 c.2 (hitDir w)) (lab.symm c) :=
        (s31b2a1_atlasSame_symm hCcanObj.1.1 hsame_can).1
      have hcoord_c : atlasCoord C_can.phi (C_can.Q x c.1 c.2 (hitDir w)) (lab.symm c) = w :=
        (s31b2a1_atlasSame_symm hCcanObj.1.1 hsame_can).2
      obtain ⟨k0, hk0⟩ := hWcan_hol c.1 c.2 (x, hitDir w) ⟨hxW, mem_univ _⟩
      have hhol_c := s31b2a1_atlasHolAt_change hCcanObj.1.1 hk0 hin_c
      have hdiff_c : DifferentiableAt ℂ (fun x' => atlasCoord C_can.phi (C_can.Q x' c.1 c.2 (hitDir w)) (lab.symm c)) x :=
        hhol_c.2.comp (f := fun x' : MPt => (x', hitDir w)) x (differentiableAt_id.prodMk (differentiableAt_const _))
      have hev_eq : (fun x' => atlasCoord C_can.phi (C_can.Q x' c.1 c.2 (hitDir w)) p0.1) =ᶠ[𝓝 x]
          (fun x' => C_can.phi (lab.symm c) p0.1 (atlasCoord C_can.phi (C_can.Q x' c.1 c.2 (hitDir w)) (lab.symm c))) := by
        filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hhol_c.1,
          hdiff_c.continuousAt.preimage_mem_nhds
            ((hCcanObj.1.1.2.1 _ _).1.mem_nhds (by rw [hcoord_c]; exact hsame_wp0.1))] with x' hx1 hx2
        exact (hCcanObj.1.1.2.2.2.2.2.2.1 _ (lab.symm c) p0.1 _ hx1 hx2).2.symm
      have hφ_d : DifferentiableAt ℂ (C_can.phi (lab.symm c) p0.1) w :=
        (hCcanObj.1.1.2.2.2.1 _ _).differentiableAt ((hCcanObj.1.1.2.1 _ _).1.mem_nhds hsame_wp0.1)
      have hcomp := (by rw [hcoord_c]; exact hφ_d.hasFDerivAt : HasFDerivAt (C_can.phi (lab.symm c) p0.1)
        (fderiv ℂ (C_can.phi (lab.symm c) p0.1) w) (atlasCoord C_can.phi (C_can.Q x c.1 c.2 (hitDir w)) (lab.symm c))).comp x
        hdiff_c.hasFDerivAt
      have hfd_p0 : fderiv ℂ (fun x' => atlasCoord C_can.phi (C_can.Q x' c.1 c.2 (hitDir w)) p0.1) x v =
          fderiv ℂ (C_can.phi (lab.symm c) p0.1) w
            (fderiv ℂ (fun x' => atlasCoord C_can.phi (C_can.Q x' c.1 c.2 (hitDir w)) (lab.symm c)) x v) := by
        rw [hev_eq.fderiv_eq, show (fun x' => C_can.phi (lab.symm c) p0.1 (atlasCoord C_can.phi (C_can.Q x' c.1 c.2 (hitDir w)) (lab.symm c))) =
            (C_can.phi (lab.symm c) p0.1) ∘ (fun x' => atlasCoord C_can.phi (C_can.Q x' c.1 c.2 (hitDir w)) (lab.symm c)) from rfl,
          hcomp.fderiv]; rfl
      unfold skyKod; rw [hfd_p0, hp0_coord, ← hsame_wp0.2, hcoord_c]
      exact hCcanObj.1.2.1.2.2.2.2 (lab.symm c) p0.1 w hsame_wp0.1 _
    have hDφ_surj : Function.Surjective (fderiv ℂ (fun x' => φ_exp (p, x')) x) :=
      LinearMap.surjective_of_injective (f := (fderiv ℂ (fun x' => φ_exp (p, x')) x).toLinearMap)
        (fun v1 v2 hv => sub_eq_zero.mp (hiso.2 x (mem_ball_zero_iff.mpr (lt_trans hx_rb hr_b_lt_ρN)) (v1 - v2)
          (by rw [map_sub, sub_eq_zero]; exact hv)))
    have hc_can_ne : C_can.c (lab.symm c) p0.1 w ≠ 0 := by
      have hcoc := hCcanObj.1.2.1.1.2.2 (lab.symm c) p0.1 (lab.symm c) w hsame_wp0.1
        (hCcanObj.1.1.2.2.2.2.1 _ _ hsame_wp0.1)
      rw [hCcanObj.1.2.1.1.2.1 (lab.symm c) w ((hCcanObj.1.1.2.1 _ _).2 hsame_wp0.1)] at hcoc
      exact right_ne_zero_of_mul_eq_one hcoc
    have hprop : ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
        skyKod Cf.phi Cf.alpha Cf.Q y u a' b' z' j =
          μ * metricPair (G (p, y)) (fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z'' => F_N (p, z'')) c w)) u := by
      refine ⟨h_p.unit p0.1 j p0.2 * C_can.c (lab.symm c) p0.1 w,
        mul_ne_zero (hComp.2.2.2.2.2.2.2.2.2.2.1 p0.1 p0.2 j hp0_V hj_in).1 hc_can_ne, fun u => ?_⟩
      obtain ⟨v, hv⟩ := hDφ_surj u
      have h1 := hch_x v
      rw [hbx, hfd_eq, hv, hp0_coord, hsk_change v, hsk_can v] at h1
      rw [h1, ← hiso.1 x (mem_ball_zero_iff.mpr (lt_trans hx_rb hr_b_lt_ρN)) (canonDir (fun z'' => F_N (p, z'')) c w) v,
        hv, mul_assoc]
    have hsame_H := (hH_char c w hx_0).2 a' b' z' j (by change AtlasInChart Cf.O (Cf.Q y a' b' z') j; rwa [← hbx]) hprop
    exact ⟨p0, hsame_wp0, hp0_V, s31b2a1_atlasSame_trans hCobj.1.1
      (by change AtlasSame Cf.O Cf.phi (h_p.f p0) (Cf.Q y a' b' z'); rwa [← hbx])
      (s31b2a1_atlasSame_symm hCobj.1.1 hsame_H)⟩
  refine ⟨r_loc, hr_loc_pos, hr_loc_le0, ?_, ?_⟩
  · intro c d_ch w w' hw hw' hhit
    have hsame_can := hCan_hit c d_ch w w' (lt_of_lt_of_le hw.1 hr_loc_le_rc) hw.2.1 hw.2.2
      (lt_of_lt_of_le hw'.1 hr_loc_le_rc) hw'.2.1 hw'.2.2 hhit
    obtain ⟨p1, hp1_same, hp1_V, hp1_f⟩ := hMaps c w hw
    obtain ⟨p2, hp2_same, hp2_V, hp2_f⟩ := hMaps d_ch w' hw'
    have hp12 := s31b2a1_atlasSame_trans hCcanObj.1.1 (s31b2a1_atlasSame_symm hCcanObj.1.1 hp1_same)
      (s31b2a1_atlasSame_trans hCcanObj.1.1 hsame_can hp2_same)
    exact s31b2a1_atlasSame_trans hCobj.1.1 (s31b2a1_atlasSame_symm hCobj.1.1 hp1_f)
      (s31b2a1_atlasSame_trans hCobj.1.1 (hComp.2.2.2.2.2.1.1 p1 p2 hp1_V hp2_V hp12) hp2_f)
  · intro c w hhb0 hw3 hw4 i hi
    have hwV : w ∈ V74 r_loc c := ⟨by rw [hhb0, norm_zero]; exact hr_loc_pos, by linarith, by linarith⟩
    obtain ⟨p0, hp0_same, hp0_V, hp0_f⟩ := hMaps c w hwV
    set j := p0.1; set u₀ := p0.2
    obtain ⟨a0, b0, z0, hsame_Q0⟩ := (hH_char c w (lt_of_lt_of_le hwV.1 hr_loc_le0)).1
    rw [hhb0, hPt_p.2.2.1] at hsame_Q0
    obtain ⟨q0, hq0_same_Q, hq0_V⟩ := hComp.2.2.2.2.1.2 (Cf.Q 0 a0 b0 z0) ⟨a0, b0, z0, rfl⟩
    have hq0_same := s31b2a1_atlasSame_trans hCobj.1.1 hsame_Q0 hq0_same_Q
    set i' := q0.1; set y'₀ := q0.2
    have hf0_q0 := s31b2a1_atlasSame_trans hCobj.1.1 hp0_f hq0_same
    have hf0_in_i' : AtlasInChart Cf.O (h_p.f (j, u₀)) i' := hf0_q0.1
    have hfi'0 : atlasCoord Cf.phi (h_p.f (j, u₀)) i' = y'₀ := hf0_q0.2
    have hfinv_0 : AtlasSame C_can.O C_can.phi (h_p.fInv (i', y'₀)) (j, u₀) := by
      obtain ⟨q1, hq1_same, hq1_V, hq1_inv⟩ := hComp.2.2.2.2.2.2.2.1 (j, u₀) (i', y'₀)
        ⟨(j, u₀), s31b2a1_atlasSame_refl hCcanObj.1.1 ((hComp.2.2.2.1.1 j).2 hp0_V), hp0_V, hf0_q0⟩
      exact s31b2a1_atlasSame_trans hCcanObj.1.1 (hComp.2.2.2.2.2.2.1.1 (i', y'₀) q1 hq0_V hq1_V hq1_same) hq1_inv
    let F1 := C_can.phi (lab.symm c) j; let G1 := C_can.phi j (lab.symm c)
    let F2 : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun u => atlasCoord Cf.phi (h_p.f (j, u)) i'
    let G2 : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y' => atlasCoord C_can.phi (h_p.fInv (i', y')) j
    let F3 := Cf.phi i' i; let G3 := Cf.phi i i'
    have hF1_d : DifferentiableAt ℂ F1 w :=
      (hCcanObj.1.1.2.2.2.1 _ _).differentiableAt ((hCcanObj.1.1.2.1 _ _).1.mem_nhds hp0_same.1)
    have hG1_d : DifferentiableAt ℂ G1 u₀ :=
      (hCcanObj.1.1.2.2.2.1 _ _).differentiableAt ((hCcanObj.1.1.2.1 _ _).1.mem_nhds
        (s31b2a1_atlasSame_symm hCcanObj.1.1 hp0_same).1)
    obtain ⟨k2, hk2⟩ := hComp.2.2.2.2.2.1.2 (j, u₀) hp0_V
    have hF2_hol := s31b2a1_atlasHolAt_change hCobj.1.1 hk2 hf0_in_i'
    obtain ⟨k2', hk2'⟩ := hComp.2.2.2.2.2.2.1.2 (i', y'₀) hq0_V
    have hG2_hol := s31b2a1_atlasHolAt_change hCcanObj.1.1 hk2' hfinv_0.1
    have hi'i_mem : y'₀ ∈ Cf.O i' i := (s31b2a1_atlasInChart_of_same hCobj.1.1 hq0_same hi).1
    have hF3_d : DifferentiableAt ℂ F3 y'₀ :=
      (hCobj.1.1.2.2.2.1 _ _).differentiableAt ((hCobj.1.1.2.1 _ _).1.mem_nhds hi'i_mem)
    set y₀ := atlasCoord Cf.phi (H p c w) i
    have hF3_0 : F3 y'₀ = y₀ := (s31b2a1_atlasInChart_of_same hCobj.1.1 hq0_same hi).2
    have hii'_mem : y₀ ∈ Cf.O i i' := by rw [← hF3_0]; exact hCobj.1.1.2.2.2.2.1 i' i hi'i_mem
    have hG3_d : DifferentiableAt ℂ G3 y₀ :=
      (hCobj.1.1.2.2.2.1 _ _).differentiableAt ((hCobj.1.1.2.1 _ _).1.mem_nhds hii'_mem)
    let Ftot : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun w' => F3 (F2 (F1 w'))
    let Gtot : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y => G1 (G2 (G3 y))
    have hF1_0 : F1 w = u₀ := hp0_same.2
    have hF2_0 : F2 u₀ = y'₀ := hfi'0
    have hG2_0 : G2 y'₀ = u₀ := hfinv_0.2
    have hFtot_w : Ftot w = y₀ := by dsimp only [Ftot]; rw [hF1_0, hF2_0, hF3_0]
    have hG3_0 : G3 y₀ = y'₀ := by rw [← hF3_0]; exact hCobj.1.1.2.2.2.2.2.1 i' i y'₀ hi'i_mem
    have hFtot_d : DifferentiableAt ℂ Ftot w :=
      ((by rw [hF1_0, hF2_0]; exact hF3_d : DifferentiableAt ℂ F3 (F2 (F1 w))).comp w
        ((by rw [hF1_0]; exact hF2_hol.2 : DifferentiableAt ℂ F2 (F1 w)).comp w hF1_d))
    have hGtot_d : DifferentiableAt ℂ Gtot (Ftot w) := by
      rw [hFtot_w]
      exact (by rw [hG3_0, hG2_0]; exact hG1_d : DifferentiableAt ℂ G1 (G2 (G3 y₀))).comp y₀
        ((by rw [hG3_0]; exact hG2_hol.2 : DifferentiableAt ℂ G2 (G3 y₀)).comp y₀ hG3_d)
    have hV74_open : IsOpen (V74 r_loc c) := by
      have hhb_cont : Continuous (hitBase c) := continuous_pi fun q => by unfold hitBase; split_ifs <;> fun_prop
      exact (isOpen_lt (continuous_norm.comp hhb_cont) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))
    have hF21_cont : ContinuousAt (fun w' => F2 (F1 w')) w :=
      (by rw [hF1_0]; exact hF2_hol.2.continuousAt : ContinuousAt F2 (F1 w)).comp hF1_d.continuousAt
    have hG23_cont : ContinuousAt (fun y => G2 (G3 y)) y₀ :=
      (by rw [hG3_0]; exact hG2_hol.2.continuousAt : ContinuousAt G2 (G3 y₀)).comp hG3_d.continuousAt
    have hEq_H_Ftot : (fun w' => atlasCoord Cf.phi (H p c w') i) =ᶠ[𝓝 w] Ftot := by
      filter_upwards [hV74_open.mem_nhds hwV, (hCcanObj.1.1.2.1 (lab.symm c) j).1.mem_nhds hp0_same.1,
        hF1_d.continuousAt.preimage_mem_nhds ((hComp.2.2.2.1.1 j).1.mem_nhds (by rw [hF1_0]; exact hp0_V)),
        hF1_d.continuousAt.tendsto.eventually (by rw [hF1_0]; exact hF2_hol.1),
        hF21_cont.preimage_mem_nhds
          ((hCobj.1.1.2.1 i' i).1.mem_nhds (show F2 (F1 w) ∈ Cf.O i' i by rw [hF1_0, hF2_0]; exact hi'i_mem))] with w' hw' hO hV hi' hO'
      obtain ⟨p1, hp1_same, hp1_V, hp1_f⟩ := hMaps c w' hw'
      have hsame_f := s31b2a1_atlasSame_trans hCobj.1.1 (s31b2a1_atlasSame_symm hCobj.1.1 hp1_f)
        (hComp.2.2.2.2.2.1.1 p1 (j, F1 w') hp1_V hV
          (s31b2a1_atlasSame_trans hCcanObj.1.1 (s31b2a1_atlasSame_symm hCcanObj.1.1 hp1_same) ⟨hO, rfl⟩))
      have htr := hCobj.1.1.2.2.2.2.2.2.1 (h_p.f (j, F1 w')).1 i' i (h_p.f (j, F1 w')).2 hi' hO'
      exact (s31b2a1_atlasInChart_of_same hCobj.1.1 (s31b2a1_atlasSame_symm hCobj.1.1 hsame_f) htr.1).2.trans htr.2.symm
    have hGF : (fun w' => Gtot (Ftot w')) =ᶠ[𝓝 w] id := by
      filter_upwards [(hCcanObj.1.1.2.1 (lab.symm c) j).1.mem_nhds hp0_same.1,
        hF1_d.continuousAt.preimage_mem_nhds ((hComp.2.2.2.1.1 j).1.mem_nhds (by rw [hF1_0]; exact hp0_V)),
        hF1_d.continuousAt.tendsto.eventually (by rw [hF1_0]; exact hF2_hol.1),
        hF21_cont.preimage_mem_nhds
          (((hComp.2.2.2.2.1.1 i').1.inter (hCobj.1.1.2.1 i' i).1).mem_nhds
            ⟨show F2 (F1 w) ∈ h_p.Vtgt i' by rw [hF1_0, hF2_0]; exact hq0_V,
             show F2 (F1 w) ∈ Cf.O i' i by rw [hF1_0, hF2_0]; exact hi'i_mem⟩)] with w' hO hV hi' ⟨hVt, hOi'i⟩
      have hG3F3 : G3 (F3 (F2 (F1 w'))) = F2 (F1 w') := hCobj.1.1.2.2.2.2.2.1 i' i _ hOi'i
      obtain ⟨q1, hq1_same, hq1_V, hq1_inv⟩ := hComp.2.2.2.2.2.2.2.1 (j, F1 w') (i', F2 (F1 w'))
        ⟨(j, F1 w'), s31b2a1_atlasSame_refl hCcanObj.1.1 ((hComp.2.2.2.1.1 j).2 hV), hV, ⟨hi', rfl⟩⟩
      have hfinv_eq := s31b2a1_atlasSame_trans hCcanObj.1.1
        (hComp.2.2.2.2.2.2.1.1 (i', F2 (F1 w')) q1 hVt hq1_V hq1_same) hq1_inv
      simp only [Gtot, Ftot, hG3F3, id_eq, show G2 (F2 (F1 w')) = F1 w' from hfinv_eq.2]
      exact hCcanObj.1.1.2.2.2.2.2.1 (lab.symm c) j w' hO
    have hFG : (fun y => Ftot (Gtot y)) =ᶠ[𝓝 (Ftot w)] id := by
      rw [hFtot_w]
      filter_upwards [(hCobj.1.1.2.1 i i').1.mem_nhds hii'_mem,
        hG3_d.continuousAt.preimage_mem_nhds ((hComp.2.2.2.2.1.1 i').1.mem_nhds (by rw [hG3_0]; exact hq0_V)),
        hG3_d.continuousAt.tendsto.eventually (by rw [hG3_0]; exact hG2_hol.1),
        hG23_cont.preimage_mem_nhds
          (((hComp.2.2.2.1.1 j).1.inter (hCcanObj.1.1.2.1 j (lab.symm c)).1).mem_nhds
            ⟨show G2 (G3 y₀) ∈ h_p.Vsrc j by rw [hG3_0, hG2_0]; exact hp0_V,
             show G2 (G3 y₀) ∈ C_can.O j (lab.symm c) by rw [hG3_0, hG2_0]; exact (s31b2a1_atlasSame_symm hCcanObj.1.1 hp0_same).1⟩)] with y hOii' hVt hj ⟨hVs, hOjc⟩
      have hF1G1 : F1 (G1 (G2 (G3 y))) = G2 (G3 y) := hCcanObj.1.1.2.2.2.2.2.1 j (lab.symm c) _ hOjc
      have hG3Vt : G3 y ∈ h_p.Vtgt i' := hVt
      obtain ⟨p1, hp1_same, hp1_V, hp1_f⟩ := hComp.2.2.2.2.2.2.2.2.1 (j, G2 (G3 y)) (i', G3 y)
        ⟨(i', G3 y), s31b2a1_atlasSame_refl hCobj.1.1 ((hComp.2.2.2.2.1.1 i').2 hG3Vt), hG3Vt, ⟨hj, rfl⟩⟩
      have hf_eq := s31b2a1_atlasSame_trans hCobj.1.1
        (hComp.2.2.2.2.2.1.1 (j, G2 (G3 y)) p1 hVs hp1_V hp1_same) hp1_f
      simp only [Ftot, Gtot, hF1G1, id_eq, show F2 (G2 (G3 y)) = G3 y from hf_eq.2]
      exact hCobj.1.1.2.2.2.2.2.1 i i' y hOii'
    obtain ⟨e, he⟩ := s31b2a1_cle_of_local_inv hFtot_d hGtot_d hGF hFG
    exact ⟨e, he.congr_of_eventuallyEq hEq_H_Ftot⟩

/-! ### 3. Lemma 2: Compactness Propagation of `5 × 5` Invertible `D_w H` -/

private lemma s31b2a1_det_fderiv_an {k : ℕ}
    {g : H1PassiveParameterV1 k × (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {q₀ : H1PassiveParameterV1 k × (Fin 5 → ℂ)} (hg : AnalyticAt ℂ g q₀) :
    AnalyticAt ℂ (fun q => (Matrix.of fun a b : Fin 5 => fderiv ℂ g q (0, Pi.single b (1 : ℂ)) a).det) q₀ := by
  refine AnalyticMatrixInverse.analyticAt_det
    (fun q => Matrix.of fun a b : Fin 5 => fderiv ℂ g q (0, Pi.single b (1 : ℂ)) a) (fun a b => ?_)
  let L : ((H1PassiveParameterV1 k × (Fin 5 → ℂ)) →L[ℂ] (Fin 5 → ℂ)) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) a).comp
      (ContinuousLinearMap.apply ℂ (Fin 5 → ℂ) ((0 : H1PassiveParameterV1 k), Pi.single b (1 : ℂ)))
  exact (L.analyticAt (fderiv ℂ g q₀)).comp_of_eq hg.fderiv rfl

private lemma s31b2a1_propagate_diff_inv
    {k : ℕ} {ι : Type} [Fintype ι]
    {Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι}
    {H : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt}
    {p₀ : H1PassiveParameterV1 k} {δ_b r_b : ℝ}
    (hδ_b_pos : 0 < δ_b) (hr_b_pos : 0 < r_b)
    (hAtlas : ∀ p ∈ Metric.ball p₀ (2 * δ_b), IsHoloAtlas 5 (Cf p).U (Cf p).O (Cf p).phi)
    (hH_holo : ∀ p ∈ Metric.ball p₀ (2 * δ_b), ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_b →
      (H p c w).2 ∈ (Cf p).U (H p c w).1 ∧
      ∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
        (∀ᶠ q in 𝓝 (p, w), AtlasInChart (Cf q.1).O (H q.1 c q.2) i) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
          atlasCoord (Cf q.1).phi (H q.1 c q.2) i) (p, w))
    (hInv0 : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), hitBase c w = 0 → ‖w 3‖ ≤ 3 / 2 → ‖w 4‖ ≤ 3 / 2 →
      ∀ i : ι, AtlasInChart (Cf p₀).O (H p₀ c w) i →
        ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
          HasFDerivAt (fun w' => atlasCoord (Cf p₀).phi (H p₀ c w') i)
            (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) :
    ∃ (δ_1 r_1 : ℝ), 0 < δ_1 ∧ δ_1 ≤ δ_b ∧ 0 < r_1 ∧ r_1 ≤ r_b ∧
      ∀ p ∈ Metric.ball p₀ (2 * δ_1), ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
        ‖hitBase c w‖ < r_1 → ‖w 3‖ ≤ 3 / 2 → ‖w 4‖ ≤ 3 / 2 →
        ∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
          ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
            HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H p c w') i)
              (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w := by
  have hper : ∀ c : Bool × Bool, ∃ (δ_c r_c : ℝ), 0 < δ_c ∧ δ_c ≤ δ_b ∧ 0 < r_c ∧ r_c ≤ r_b ∧
      ∀ p ∈ Metric.ball p₀ (2 * δ_c), ∀ w : Fin 5 → ℂ,
        ‖hitBase c w‖ < r_c → ‖w 3‖ ≤ 3 / 2 → ‖w 4‖ ≤ 3 / 2 →
        ∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
          ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
            HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H p c w') i)
              (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w := by
    intro c
    let K0 : Set (Fin 5 → ℂ) := Set.pi Set.univ fun j : Fin 5 =>
      if j.val < 3 then ({0} : Set ℂ) else Metric.closedBall (0 : ℂ) (3 / 2)
    have hK0_comp : IsCompact K0 :=
      isCompact_univ_pi fun j => by split_ifs; exact isCompact_singleton; exact isCompact_closedBall _ _
    have hloc : ∀ w₀ ∈ K0, ∃ r_w > 0,
        ∀ p ∈ Metric.ball p₀ (2 * r_w), ∀ w ∈ Metric.ball w₀ r_w,
          p ∈ Metric.ball p₀ (2 * δ_b) ∧ ‖hitBase c w‖ < r_b ∧
          ∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
            ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
              HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H p c w') i)
                (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w := by
      intro w₀ hw₀
      have h0 : w₀ 0 = 0 := by simpa using hw₀ 0 (mem_univ _)
      have h1 : w₀ 1 = 0 := by simpa using hw₀ 1 (mem_univ _)
      have h2 : w₀ 2 = 0 := by simpa using hw₀ 2 (mem_univ _)
      have h3 : ‖w₀ 3‖ ≤ 3 / 2 := by simpa using hw₀ 3 (mem_univ _)
      have h4 : ‖w₀ 4‖ ≤ 3 / 2 := by simpa using hw₀ 4 (mem_univ _)
      have hhb0 : hitBase c w₀ = 0 := by
        ext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
        cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;> simp [hitBase, p1Hat, p1Other, h0, h1, h2]
      have hp0_mem : p₀ ∈ Metric.ball p₀ (2 * δ_b) := Metric.mem_ball_self (by linarith)
      have hH0 := hH_holo p₀ hp0_mem c w₀ (by rw [hhb0, norm_zero]; exact hr_b_pos)
      set i₀ := (H p₀ c w₀).1
      have hi₀ : AtlasInChart (Cf p₀).O (H p₀ c w₀) i₀ :=
        (s31b2a1_atlasSame_refl (hAtlas p₀ hp0_mem) hH0.1).1
      obtain ⟨hi₀_ev, hi₀_an⟩ := hH0.2 i₀ hi₀
      obtain ⟨e0, he0⟩ := hInv0 c w₀ hhb0 h3 h4 i₀ hi₀
      let g : H1PassiveParameterV1 k × (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
        fun q => atlasCoord (Cf q.1).phi (H q.1 c q.2) i₀
      let M : H1PassiveParameterV1 k × (Fin 5 → ℂ) → Matrix (Fin 5) (Fin 5) ℂ :=
        fun q => Matrix.of fun a b => fderiv ℂ g q (0, Pi.single b (1 : ℂ)) a
      have hMdet_an : AnalyticAt ℂ (fun q => (M q).det) (p₀, w₀) := s31b2a1_det_fderiv_an hi₀_an
      have hdet0 : (M (p₀, w₀)).det ≠ 0 := by
        have hcomp := hi₀_an.differentiableAt.hasFDerivAt.comp w₀ (hasFDerivAt_prodMk_right (𝕜 := ℂ) p₀ w₀)
        have hEq : fderiv ℂ (fun w' => g (p₀, w')) w₀ =
            (fderiv ℂ g (p₀, w₀)).comp (ContinuousLinearMap.inr ℂ (H1PassiveParameterV1 k) (Fin 5 → ℂ)) := by
          rw [show (fun w' => g (p₀, w')) = g ∘ (fun w' => (p₀, w')) from rfl, hcomp.fderiv]
        have hM_eq : M (p₀, w₀) = Matrix.of fun a b => e0 (Pi.single b (1 : ℂ)) a := by
          ext a b
          have hv := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L (Pi.single b (1 : ℂ)) a)
            (he0.fderiv.symm.trans hEq)
          simpa [M, g] using hv.symm
        rw [hM_eq]; exact s31b2a1_det_ne_of_cle e0
      have hhb_cont : Continuous (hitBase c) := continuous_pi fun q => by unfold hitBase; split_ifs <;> fun_prop
      have hev_all : ∀ᶠ q : H1PassiveParameterV1 k × (Fin 5 → ℂ) in 𝓝 (p₀, w₀),
          q.1 ∈ Metric.ball p₀ (2 * δ_b) ∧ ‖hitBase c q.2‖ < r_b ∧
          AtlasInChart (Cf q.1).O (H q.1 c q.2) i₀ ∧ (M q).det ≠ 0 ∧ AnalyticAt ℂ g q := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hp0_mem),
          (continuous_norm.comp (hhb_cont.comp continuous_snd)).continuousAt.preimage_mem_nhds
            (isOpen_Iio.mem_nhds (show ‖hitBase c w₀‖ < r_b by rw [hhb0, norm_zero]; exact hr_b_pos)),
          hi₀_ev, hMdet_an.continuousAt.eventually_ne hdet0,
          hi₀_an.eventually_analyticAt] with q h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨δ_w, hδ_w_pos, hδ_w⟩ := Metric.eventually_nhds_iff.mp hev_all
      refine ⟨δ_w / 2, half_pos hδ_w_pos, fun p hp w hw => ?_⟩
      have hqw := hδ_w (y := (p, w)) (by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by linarith [Metric.mem_ball.mp hp], by linarith [Metric.mem_ball.mp hw]⟩)
      refine ⟨hqw.1, hqw.2.1, fun i hi => ?_⟩
      have hfd_i₀ : HasFDerivAt (fun w' => g (p, w'))
          ((fderiv ℂ g (p, w)).comp (ContinuousLinearMap.inr ℂ (H1PassiveParameterV1 k) (Fin 5 → ℂ))) w :=
        show HasFDerivAt (g ∘ fun w' => (p, w')) _ w from
          hqw.2.2.2.2.differentiableAt.hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜 := ℂ) p w)
      obtain ⟨ei₀, hei₀⟩ := s31b2a1_cle_of_det_ne (L := (fderiv ℂ g (p, w)).comp
        (ContinuousLinearMap.inr ℂ (H1PassiveParameterV1 k) (Fin 5 → ℂ))) hqw.2.2.2.1
      have hAp := hAtlas p hqw.1
      have hgi₀_O : g (p, w) ∈ (Cf p).O i₀ i := by
        have hsym1 := hAp.2.2.2.2.1 _ i₀ hqw.2.2.1
        have hsym2 := hAp.2.2.2.2.2.1 _ i₀ _ hqw.2.2.1
        exact (hAp.2.2.2.2.2.2.1 i₀ _ i _ hsym1 (by dsimp only [g, atlasCoord]; rwa [hsym2])).1
      have hφ_d : DifferentiableAt ℂ ((Cf p).phi i₀ i) (g (p, w)) :=
        (hAp.2.2.2.1 i₀ i).differentiableAt ((hAp.2.1 i₀ i).1.mem_nhds hgi₀_O)
      have hφ_inv_d : DifferentiableAt ℂ ((Cf p).phi i i₀) ((Cf p).phi i₀ i (g (p, w))) :=
        (hAp.2.2.2.1 i i₀).differentiableAt ((hAp.2.1 i i₀).1.mem_nhds (hAp.2.2.2.2.1 i₀ i hgi₀_O))
      obtain ⟨eφ, heφ⟩ := s31b2a1_cle_of_local_inv hφ_d hφ_inv_d
        (Filter.eventually_of_mem ((hAp.2.1 i₀ i).1.mem_nhds hgi₀_O) fun z hz => hAp.2.2.2.2.2.1 i₀ i z hz)
        (Filter.eventually_of_mem ((hAp.2.1 i i₀).1.mem_nhds (hAp.2.2.2.2.1 i₀ i hgi₀_O)) fun z hz => hAp.2.2.2.2.2.1 i i₀ z hz)
      have heq_w : (fun w' => atlasCoord (Cf p).phi (H p c w') i) =ᶠ[𝓝 w] (fun w' => (Cf p).phi i₀ i (g (p, w'))) := by
        filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
            ((hH_holo p hqw.1 c w hqw.2.1).2 i₀ hqw.2.2.1).1,
          hfd_i₀.continuousAt.preimage_mem_nhds ((hAp.2.1 i₀ i).1.mem_nhds hgi₀_O)] with w' hw1 hw2
        exact (hAp.2.2.2.2.2.2.1 _ i₀ i _ hw1 hw2).2.symm
      exact ⟨ei₀.trans eφ, show HasFDerivAt _ ((eφ : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)).comp
          (ei₀ : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ))) w from
        (heφ.comp w (by rw [← hei₀] at hfd_i₀; exact hfd_i₀)).congr_of_eventuallyEq heq_w⟩
    classical
    choose rw hrw_pos hrw_ok using hloc
    obtain ⟨Sfin, hS_sub, hS_fin, hS_cov⟩ := hK0_comp.elim_finite_subcover_image
      (c := fun w => if hw : w ∈ K0 then Metric.ball w (rw w hw) else ∅)
      (fun w hw => by simp only [hw, dite_true]; exact Metric.isOpen_ball)
      (fun w hw => mem_biUnion hw (by simp only [hw, dite_true]; exact Metric.mem_ball_self (hrw_pos w hw)))
    let Sfs := hS_fin.toFinset
    let r_m : ℝ := Sfs.fold min (min δ_b r_b) (fun w => if hw : w ∈ K0 then rw w hw else min δ_b r_b)
    have hr_m_pos : 0 < r_m := by
      dsimp only [r_m]; induction Sfs using Finset.induction_on with
      | empty => simpa using lt_min hδ_b_pos hr_b_pos
      | insert a s ha ih =>
        simp only [Finset.fold_insert ha]; split_ifs with haK
        · exact lt_min (hrw_pos a haK) ih
        · exact lt_min (lt_min hδ_b_pos hr_b_pos) ih
    have hr_m_le : r_m ≤ min δ_b r_b := by
      dsimp only [r_m]; induction Sfs using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.fold_insert ha]; exact le_trans (min_le_right _ _) ih
    have hr_m_mem : ∀ w ∈ Sfs, r_m ≤ (if hw : w ∈ K0 then rw w hw else min δ_b r_b) := by
      dsimp only [r_m]; induction Sfs using Finset.induction_on with
      | empty => intro w hw; exact absurd hw (Finset.notMem_empty w)
      | insert a s ha ih =>
        intro w hw; simp only [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hw with rfl | hs
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih w hs)
    have hK0_open : IsOpen (⋃ w ∈ Sfin, if hw : w ∈ K0 then Metric.ball w (rw w hw) else ∅) :=
      isOpen_biUnion fun w hw => by simp only [hS_sub hw, dite_true]; exact Metric.isOpen_ball
    obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ := hK0_comp.exists_thickening_subset_open hK0_open hS_cov
    refine ⟨r_m, min r_m δ_t, hr_m_pos, le_trans hr_m_le (min_le_left _ _),
      lt_min hr_m_pos hδ_t_pos, le_trans (min_le_left _ _) (le_trans hr_m_le (min_le_right _ _)),
      fun p hp w hhb hw3 hw4 i hi => ?_⟩
    have hw_th : w ∈ Metric.thickening δ_t K0 := Metric.mem_thickening_iff.mpr
      ⟨![0, 0, 0, w 3, w 4], fun j _ => by fin_cases j <;> simp [hw3, hw4], by
        rw [dist_eq_norm, pi_norm_lt_iff hδ_t_pos]; intro j; fin_cases j
        · have h0 := lt_of_le_of_lt (norm_le_pi_norm (hitBase c w) (p1Other c.1, p1Hat c.2))
            (lt_of_lt_of_le hhb (min_le_right _ _))
          rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> simpa [hitBase, p1Hat, p1Other] using h0
        · have h1 := lt_of_le_of_lt (norm_le_pi_norm (hitBase c w) (p1Hat c.1, p1Other c.2))
            (lt_of_lt_of_le hhb (min_le_right _ _))
          rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> simpa [hitBase, p1Hat, p1Other] using h1
        · have h2 := lt_of_le_of_lt (norm_le_pi_norm (hitBase c w) (p1Other c.1, p1Other c.2))
            (lt_of_lt_of_le hhb (min_le_right _ _))
          rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> simpa [hitBase, p1Hat, p1Other] using h2
        · simpa using hδ_t_pos
        · simpa using hδ_t_pos⟩
    obtain ⟨w₀, hw₀S, hw_ball⟩ := mem_iUnion₂.mp (hδ_t hw_th)
    have hw₀K : w₀ ∈ K0 := hS_sub hw₀S
    simp only [hw₀K, dite_true] at hw_ball
    have hrm_le_rw : r_m ≤ rw w₀ hw₀K := by simpa [hw₀K] using hr_m_mem w₀ (hS_fin.mem_toFinset.mpr hw₀S)
    exact (hrw_ok w₀ hw₀K p (Metric.ball_subset_ball (by linarith) hp) w hw_ball).2.2 i hi
  obtain ⟨δ00, r00, hδ00, hδ00b, hr00, hr00b, h00⟩ := hper (false, false)
  obtain ⟨δ01, r01, hδ01, _, hr01, _, h01⟩ := hper (false, true)
  obtain ⟨δ10, r10, hδ10, _, hr10, _, h10⟩ := hper (true, false)
  obtain ⟨δ11, r11, hδ11, _, hr11, _, h11⟩ := hper (true, true)
  let δ_1 := min (min δ00 δ01) (min δ10 δ11)
  let r_1 := min (min r00 r01) (min r10 r11)
  refine ⟨δ_1, r_1, lt_min (lt_min hδ00 hδ01) (lt_min hδ10 hδ11),
    le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hδ00b,
    lt_min (lt_min hr00 hr01) (lt_min hr10 hr11),
    le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) hr00b,
    fun p hp ⟨c1, c2⟩ w hhb hw3 hw4 i hi => ?_⟩
  cases c1 <;> cases c2
  · exact h00 p (Metric.ball_subset_ball (by dsimp [δ_1]; linarith [le_trans (min_le_left (min δ00 δ01) (min δ10 δ11)) (min_le_left δ00 δ01)]) hp)
      w (lt_of_lt_of_le hhb (le_trans (min_le_left _ _) (min_le_left _ _))) hw3 hw4 i hi
  · exact h01 p (Metric.ball_subset_ball (by dsimp [δ_1]; linarith [le_trans (min_le_left (min δ00 δ01) (min δ10 δ11)) (min_le_right δ00 δ01)]) hp)
      w (lt_of_lt_of_le hhb (le_trans (min_le_left _ _) (min_le_right _ _))) hw3 hw4 i hi
  · exact h10 p (Metric.ball_subset_ball (by dsimp [δ_1]; linarith [le_trans (min_le_right (min δ00 δ01) (min δ10 δ11)) (min_le_left δ10 δ11)]) hp)
      w (lt_of_lt_of_le hhb (le_trans (min_le_right _ _) (min_le_left _ _))) hw3 hw4 i hi
  · exact h11 p (Metric.ball_subset_ball (by dsimp [δ_1]; linarith [le_trans (min_le_right (min δ00 δ01) (min δ10 δ11)) (min_le_right δ10 δ11)]) hp)
      w (lt_of_lt_of_le hhb (le_trans (min_le_right _ _) (min_le_right _ _))) hw3 hw4 i hi

/-! ### 4. Main Theorem Assembly -/

theorem S_h_4c2d_lorentz_hit_sky_local_v1_v1
    (hPolar : T_h_4c2d_lorentz_hit_sky_polar_v1)
    (hA0a : T_h_4c2d_lorentz_canon_kodaira_v1)
    (hA0b : T_h_4c2d_lorentz_hit_joint_holo_v1)
    (hRayEx : T_4_2_b_ray_object_exists)
    (h57rec : T_5_7_affine_recognition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1) :
    T_h_4c2d_lorentz_hit_sky_local_v1 := by
  intro k ι _ B Ω_cov P_open L O r_G ρ_N r_N Tm_N G gN F_N φ_exp γ_N
    Cf V74 hB_open hΩ_open hΩ_sub_B hRelSky hIndOp hrG_pos hρN_pos hrN_pos hTm_ge hrN_lt
    hΩrG_sub hG_an hG_sym hgN_an hF_an hφ_an hφ_maps _ hPt p₀ hp₀
  obtain ⟨δ_b, r_b, H, τH, hδ_b_pos, hball_sub, hr_b_pos, hr_b_lt, hTm_gt,
    hHolo, hTorsor, hNearPol, hCent⟩ :=
    hPolar B Ω_cov P_open L O r_G ρ_N r_N Tm_N G gN F_N φ_exp γ_N
      hB_open hΩ_open hΩ_sub_B hRelSky hIndOp hrG_pos hρN_pos hrN_pos hTm_ge hrN_lt
      hΩrG_sub hG_an hG_sym hgN_an hF_an hφ_an hφ_maps hPt p₀ hp₀
  have hNearMatch : ∀ p ∈ Metric.ball p₀ (2 * δ_b),
      ∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_b ∧
        (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ V74 r_loc c →
          let x := hitBase c w; let y := φ_exp (p, x)
          ∃ (a b : Bool) (z : ℂ × ℂ),
            AtlasSame (Cf p).O (Cf p).phi (H p c w) ((Cf p).Q y a b z) ∧
            (∀ i : ι, AtlasInChart (Cf p).O (H p c w) i → τH p c w i = (Cf p).tau y a b z i) ∧
            (∀ i : ι, AtlasInChart (Cf p).O ((Cf p).Q y a b z) i →
              ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
                metricPair (G (p, y))
                  (fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z' => F_N (p, z')) c w)) u =
                  μ * skyKod (Cf p).phi (Cf p).alpha (Cf p).Q y u a b z i)) ∧
        (∀ (c d_ch : Bool × Bool) (w w' : Fin 5 → ℂ),
          w ∈ V74 r_loc c → w' ∈ V74 r_loc d_ch →
          (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
            (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d_ch w' s τ) →
          AtlasSame (Cf p).O (Cf p).phi (H p c w) (H p d_ch w')) ∧
        (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), hitBase c w = 0 → ‖w 3‖ ≤ 3 / 2 → ‖w 4‖ ≤ 3 / 2 →
          ∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
            ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
              HasFDerivAt (fun w' => atlasCoord (Cf p).phi (H p c w') i)
                (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w) := by
    intro p hp
    obtain ⟨r_loc0, hr_loc0_pos, hr_loc0_le, hN0⟩ := hNearPol p hp
    obtain ⟨r_loc, hr_loc_pos, hr_loc_le, hHit4b, hInv⟩ :=
      s31b2a1_near_origin_canon_match hA0a hA0b hRayEx h57rec h57 hIndOp hρN_pos hrN_lt
        hr_b_pos hr_b_lt hG_an hgN_an hφ_an hφ_maps (hball_sub hp) (hPt p (hball_sub hp))
        hr_loc0_pos hr_loc0_le (fun c w hhb =>
          ⟨let ⟨a, b, z, h1, _, _⟩ := (hN0 c w hhb).1; ⟨a, b, z, h1⟩, (hN0 c w hhb).2⟩)
    exact ⟨r_loc, hr_loc_pos, le_trans hr_loc_le hr_loc0_le,
      fun c w hw => (hN0 c w (lt_of_lt_of_le hw.1 hr_loc_le)).1, hHit4b, hInv⟩
  obtain ⟨_, _, _, _, _, hInv0⟩ := hNearMatch p₀ (Metric.mem_ball_self (by linarith))
  obtain ⟨δ_1, r_1, hδ_1_pos, hδ_1_le, hr_1_pos, hr_1_le, hInv_all⟩ :=
    s31b2a1_propagate_diff_inv hδ_b_pos hr_b_pos
      (fun p hp => hRelSky.atlas (p, 0) (hΩrG_sub ⟨hball_sub hp, Metric.mem_ball_self hrG_pos⟩))
      (fun p hp c w hhb => ⟨(hHolo p hp c w hhb).1, fun i hi =>
        ⟨((hHolo p hp c w hhb).2 i hi).1, ((hHolo p hp c w hhb).2 i hi).2.1⟩⟩)
      hInv0
  have hsub1 : Metric.ball p₀ (2 * δ_1) ⊆ Metric.ball p₀ (2 * δ_b) :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨δ_1, r_1, H, τH,
    hδ_1_pos, hsub1.trans hball_sub, hr_1_pos, lt_of_le_of_lt hr_1_le hr_b_lt, by linarith,
    fun p hp c w hw => ?_,
    fun p hp c w hw i j hi hj => hTorsor p (hsub1 hp) c w (lt_of_lt_of_le hw.1 hr_1_le) i j hi hj,
    fun p hp => ?_,
    fun p hp => ?_⟩
  · have h2 := hHolo p (hsub1 hp) c w (lt_of_lt_of_le hw.1 hr_1_le)
    refine ⟨h2.1, fun i hi => ⟨(h2.2 i hi).1, (h2.2 i hi).2.1, (h2.2 i hi).2.2,
      fun hw3 hw4 => hInv_all p hp c w hw.1 hw3 hw4 i hi⟩⟩
  · obtain ⟨r_loc, hr_loc_pos, _, h4a, h4b, _⟩ := hNearMatch p (hsub1 hp)
    refine ⟨min r_loc r_1, lt_min hr_loc_pos hr_1_pos, min_le_right _ _,
      fun c w hw => h4a c w ⟨lt_of_lt_of_le hw.1 (min_le_left _ _), hw.2⟩,
      fun c d_ch w w' hw hw' hhit => h4b c d_ch w w'
        ⟨lt_of_lt_of_le hw.1 (min_le_left _ _), hw.2⟩
        ⟨lt_of_lt_of_le hw'.1 (min_le_left _ _), hw'.2⟩ hhit⟩
  · have hC := hCent p (hsub1 hp)
    refine ⟨fun ab1 ab2 z => ?_, fun c d_ch w w' hw hw' hhb hhb' hsame =>
      hC.2 c d_ch w w' ⟨lt_of_lt_of_le hw.1 hr_1_le, hw.2⟩ ⟨lt_of_lt_of_le hw'.1 hr_1_le, hw'.2⟩ hhb hhb' hsame⟩
    obtain ⟨c, w, _, hhb0, hw3, hw4, hsame⟩ := hC.1 ab1 ab2 z
    exact ⟨c, w, ⟨by rw [hhb0, norm_zero]; exact hr_1_pos, by linarith, by linarith⟩, hhb0, hw3, hw4, hsame⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
