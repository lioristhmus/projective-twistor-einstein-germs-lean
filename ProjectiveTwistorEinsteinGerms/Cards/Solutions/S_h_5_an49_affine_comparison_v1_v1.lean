module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_comparison_frame_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_twist
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_transition_theta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_null
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology BigOperators

private theorem atlasSame_refl_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private theorem atlasSame_symm_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]
    exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]
    exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private theorem atlasSame_trans_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2

private theorem atlasCoord_overlap_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ (i, atlasCoord φ p i) p :=
    atlasSame_symm_p81 hA ⟨hi, rfl⟩
  have h2 : AtlasSame O φ p (j, atlasCoord φ p j) := ⟨hj, rfl⟩
  exact atlasSame_trans_p81 hA h1 h2

private theorem atlasInChart_of_atlasSame_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (hpq : AtlasSame O φ p q) (hq : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hq' : AtlasSame O φ q (j, atlasCoord φ q j) := ⟨hq, rfl⟩
  have h := atlasSame_trans_p81 hA hpq hq'
  exact ⟨h.1, h.2⟩

private theorem atlasCoord_mem_chart_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {j : ι} (hj : AtlasInChart O p j) :
    atlasCoord φ p j ∈ U j :=
  (hA.2.1 j p.1).2 (hA.2.2.2.2.1 p.1 j hj)

private theorem mulVec_finset_sum_p81 {ι : Type*} [DecidableEq ι] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℂ) (s : Finset ι) (f : ι → Fin r → ℂ) :
    M.mulVec (∑ k ∈ s, f k) = ∑ k ∈ s, M.mulVec (f k) := by
  induction s using Finset.induction_on with
  | empty => simp [Matrix.mulVec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.mulVec_add, ih, Finset.sum_insert ha]

private theorem dotProduct_transpose_mulVec_p81 {α : Type*} [Fintype α]
    (B : Matrix α α ℂ) (u w : α → ℂ) :
    dotProduct u (B.transpose.mulVec w) = dotProduct (B.mulVec u) w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem bundleForm_conj_p81 {r : ℕ} (B H : Matrix (Fin r) (Fin r) ℂ)
    (u v : Fin r → ℂ) :
    bundleForm (B.transpose * H * B) u v = bundleForm H (B.mulVec u) (B.mulVec v) := by
  simp only [bundleForm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact dotProduct_transpose_mulVec_p81 B u (H.mulVec (B.mulVec v))

private theorem bundleForm_smul_left_p81 {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (a : ℂ) (u v : Fin r → ℂ) :
    bundleForm H (a • u) v = a * bundleForm H u v := by
  simp only [bundleForm, smul_dotProduct, smul_eq_mul]

private theorem bundleForm_smul_right_p81 {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (a : ℂ) (u v : Fin r → ℂ) :
    bundleForm H u (a • v) = a * bundleForm H u v := by
  simp only [bundleForm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private theorem bundleForm_sum_left_p81 {ι : Type*} [DecidableEq ι] {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℂ) (s : Finset ι) (f : ι → Fin r → ℂ) (v : Fin r → ℂ) :
    bundleForm H (∑ k ∈ s, f k) v = ∑ k ∈ s, bundleForm H (f k) v := by
  induction s using Finset.induction_on with
  | empty => simp [bundleForm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [bundleForm, add_dotProduct]

private theorem bundleForm_sum_right_p81 {ι : Type*} [DecidableEq ι] {r : ℕ}
    (H : Matrix (Fin r) (Fin r) ℂ) (u : Fin r → ℂ) (s : Finset ι) (f : ι → Fin r → ℂ) :
    bundleForm H u (∑ k ∈ s, f k) = ∑ k ∈ s, bundleForm H u (f k) := by
  induction s using Finset.induction_on with
  | empty => simp [bundleForm, Matrix.mulVec_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [bundleForm, Matrix.mulVec_add, dotProduct_add]

private theorem p1Normal_norm_le_one_p81 (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  dsimp only [p1Normal]
  split_ifs with h
  · exact h
  · have hlt : 1 < ‖ζ‖ := not_le.mp h
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt hlt)

private theorem p1Spinor_p1Normal_p81 (a : Bool) (ζ : ℂ) (s : SpinIndex) :
    p1Spinor a ζ s =
      (if ‖ζ‖ ≤ 1 then 1 else ζ) * p1Spinor (p1Normal a ζ).1 (p1Normal a ζ).2 s := by
  dsimp only [p1Normal]
  split_ifs with h
  · simp
  · have hζ : ζ ≠ 0 := by
      intro h0
      apply h
      simp [h0]
    cases a <;> fin_cases s <;> simp [p1Spinor, p1Hat, hζ]

private theorem nullDir_eq_skyMult_smul_p81 (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z) := by
  ext p
  simp only [nullDir, skyChart, skyCoord, skyMult, Pi.smul_apply, smul_eq_mul]
  rw [p1Spinor_p1Normal_p81 a z.1 p.1, p1Spinor_p1Normal_p81 b z.2 p.2]
  ring

private theorem trTheta_smul_p81 (c : ℂ) (v : Point) :
    trTheta (c • v) = c • trTheta v := by
  ext l
  fin_cases l <;> simp [trTheta, trVec]

private theorem metricPair_metric_nullDir_self_p81 (c : Bool × Bool) (z : ℂ × ℂ) :
    metricPair FixedTangent.metric (nullDir c z) (nullDir c z) = 0 := by
  simp only [metricPair, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    FixedTangent.metric, FixedTangent.epsilonLower, nullDir, p1Spinor, p1Hat]
  cases c.1 <;> cases c.2 <;> norm_num <;> ring

private theorem metricPair_of_frame_orth_p81 {m F : Matrix Index Index ℂ}
    (hF : F.transpose * m * F = FixedTangent.metric) (u v : Point) :
    metricPair m (F.mulVec u) (F.mulVec v) = metricPair FixedTangent.metric u v := by
  calc metricPair m (F.mulVec u) (F.mulVec v)
      = dotProduct u (F.transpose.mulVec (m.mulVec (F.mulVec v))) :=
          (dotProduct_transpose_mulVec_p81 F u (m.mulVec (F.mulVec v))).symm
    _ = dotProduct u ((F.transpose * m * F).mulVec v) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = metricPair FixedTangent.metric u v := by rw [hF]; rfl

private theorem trFrameMat_mulVec_p81 (F : Matrix Index Index ℂ) (u : Fin 6 → ℂ) :
    (trFrameMat F).mulVec u = trFrame F u := by
  ext l
  fin_cases l <;>
    simp only [Matrix.mulVec, dotProduct, trFrameMat, Matrix.of_apply, Fin.sum_univ_six,
      trFrame, trVec, trMu, trIdx, trUnIdx, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.single_apply] <;>
    norm_num <;> ring

private theorem trFrame_trTheta_p81 (F : Matrix Index Index ℂ) (v : Point) :
    trFrame F (trTheta v) = trTheta (F.mulVec v) := by
  ext l
  fin_cases l <;>
    simp only [trFrame, trTheta, trVec, trMu, trIdx, trUnIdx, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    norm_num

private theorem bundleForm_trFormMatAt_p81 (m : Matrix Index Index ℂ) (u u' : Fin 6 → ℂ) :
    bundleForm (trFormMatAt m) u u' = trFormAt m u u' := by
  simp only [bundleForm, Matrix.mulVec, dotProduct, trFormMatAt, Matrix.of_apply,
    Fin.sum_univ_six, trFormAt, metricPair, trMu, trIdx, Fintype.sum_prod_type,
    Fin.sum_univ_two, Pi.single_apply]
  norm_num
  ring

private theorem trFormAt_trTheta_p81 (m : Matrix Index Index ℂ) (u v : Point) :
    trFormAt m (trTheta u) (trTheta v) = metricPair m u v := by
  have hMu : ∀ w : Point, trMu (trTheta w) = w := by
    intro w
    ext p
    rcases p with ⟨p1, p2⟩
    fin_cases p1 <;> fin_cases p2 <;> simp [trMu, trTheta, trVec, trIdx, trUnIdx]
  dsimp only [trFormAt]
  rw [hMu u, hMu v]
  simp only [trTheta, trVec, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add]

private theorem rayTheta_trConnCLM_trX_p81 (Λ : ℂ) (g : MetricField) (x v : MPt) :
    rayTheta (trConnCLM Λ g) (fun _ => trX) x v = trTheta v := by
  ext l
  have hMu5 : trMu (Pi.single (5 : Fin 6) (1 : ℂ) : Fin 6 → ℂ) = 0 := by
    ext p
    rcases p with ⟨p1, p2⟩
    fin_cases p1 <;> fin_cases p2 <;> simp [trMu, trIdx]
  have hTr5 : ∀ a : Index,
      trConn Λ g x (Pi.single a 1) (Pi.single (5 : Fin 6) 1) = trVec 0 (Pi.single a 1) 0 := by
    intro a
    dsimp only [trConn]
    rw [hMu5]
    have hMP0 : metricPair (g x) (Pi.single a 1) 0 = 0 := by
      simp [metricPair, Matrix.mulVec_zero]
    have hCh0 : christoffelAction g x (Pi.single a 1) 0 = 0 := by
      ext m; simp [christoffelAction]
    have h0 : (Pi.single (5 : Fin 6) (1 : ℂ) : Fin 6 → ℂ) 0 = 0 := by simp
    have h5 : (Pi.single (5 : Fin 6) (1 : ℂ) : Fin 6 → ℂ) 5 = 1 := by simp
    rw [hMP0, hCh0, h0, h5]
    simp
  have hf0 : fderiv ℂ (fun _ : MPt => trX) x v l = 0 := by
    rw [(hasFDerivAt_const trX x).fderiv]
    rfl
  dsimp only [rayTheta]
  rw [hf0]
  simp only [zero_add, Fin.sum_univ_six, trX, trVec, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, mul_one, trConnCLM, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hTr5]
  fin_cases l <;>
    simp [trTheta, trVec, trUnIdx, Pi.single_apply]

private theorem physicalContactDual
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hRFrame : T_4_2_ray_frame_core)
    (hBranch : T_4_2_sky_branch)
    (hKod : T_4_2_sky_kodaira)
    (hTwist : T_4_2_sky_twist)
    (hTransTheta : T_4_2_ray_transition_theta)
    (hTransNull : T_4_2_tractor_transport_null)
    (hFrameMat : T_4_2_tractor_frame_matrix)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point)
    (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T : ℝ) (e : K5Chart ≃ Bool × Bool)
    (hFlow : IsHitFlowData g F γ ρ₀ R K T)
    (hTrans : IsTractorTransportOn Λ g R K T γ P)
    (hHitT : IsHitTransition F γ T R e (hitTransition F γ T R e)) :
    let φ := hitTransition F γ T R e
    let S : RayTuple K5Chart :=
      (fun i => canonChart R (e i), fun i j => hitOverlap F γ T R (e i) (e j), φ,
        hilbertForm g F e, hitContactScale F γ T e φ, skyFamily F γ T R e,
        tractorTransition F γ P T e φ, tractorChartForm, tractorI Λ, tractorY, tractorT e)
    IsRayObjectT Λ S →
    IsContactDualTranslation S (fun i => canonChart R (e i)) (tractorT e) := by
  intro φc Sc hRayObj
  have hRpos : 0 < R := hFlow.1
  have h3RT : 3 * R ≤ T := hFlow.2.1
  let Uc : K5Chart → Set (Fin 5 → ℂ) := fun i => canonChart R (e i)
  let Oc : K5Chart → K5Chart → Set (Fin 5 → ℂ) :=
    fun i j => hitOverlap F γ T R (e i) (e j)
  let αc := hilbertForm g F e
  let cc := hitContactScale F γ T e φc
  let Qc := skyFamily F γ T R e
  let Gc := tractorTransition F γ P T e φc
  let Hc : K5Chart → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ := tractorChartForm
  let Ic : K5Chart → (Fin 5 → ℂ) → (Fin 6 → ℂ) := tractorI Λ
  let Yc : K5Chart → (Fin 5 → ℂ) → (Fin 6 → ℂ) := tractorY
  let Tc : K5Chart → (Fin 5 → ℂ) → (Fin 6 → ℂ) := tractorT e
  have hRayData : IsRayData Λ Uc Oc φc αc cc Qc Gc Hc Ic Yc Tc := hRayObj.1
  have hInc := hRayData.1
  have hFrAll := hRFrame Λ g F γ P ρ₀ R K T R T K5Chart e φc hFlow hTrans
    hRpos le_rfl h3RT le_rfl hHitT
  have hR5pos : 0 < R / 5 := by linarith
  have hBallMem : Metric.ball (0 : MPt) (R / 5) ∈ 𝓝 (0 : MPt) := Metric.ball_mem_nhds 0 hR5pos
  have hCanFrameEv : ∀ᶠ x in 𝓝 (0 : MPt),
      IsRayFrameAt Oc φc Qc Gc Hc Ic Yc Tc (skyFrame F γ P T R e φc) (trConnCLM Λ g)
        (fun _ => trI Λ) (fun _ => trX) (fun y => trFormMatAt (g y)) x := by
    filter_upwards [hBallMem] with x hx
    exact hFrAll x (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => ⟨hInc.1.1 i, Set.Subset.rfl⟩, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    have hBr0 := (hBranch g F γ ρ₀ R K T R T hFlow hRpos le_rfl h3RT le_rfl).1 0
      (skyChart a b z) (skyCoord a b z) (by simpa using hR5pos)
      (by show ‖(p1Normal a z.1).2‖ < 5 / 4; linarith [p1Normal_norm_le_one_p81 a z.1])
      (by show ‖(p1Normal b z.2).2‖ < 5 / 4; linarith [p1Normal_norm_le_one_p81 b z.2])
    have hpU : (Qc 0 a b z).2 ∈ Uc (Qc 0 a b z).1 := by
      simpa only [Qc, Uc, skyFamily, Equiv.apply_symm_apply] using hBr0.1.1
    exact ⟨Qc 0 a b z, atlasSame_refl_p81 hInc.1 hpU, hpU⟩
  · exact ⟨fun _ _ => (1 : ℂ), fun _ => differentiableOn_const 1,
      fun i y _ => ⟨one_ne_zero, by simp⟩⟩
  · intro E' A' ιI' ξ' Hm' hFr'
    have hIndep := hPull.1 Λ K5Chart Uc Oc φc αc cc Qc Gc Hc Ic Yc Tc hRayData
      (skyFrame F γ P T R e φc) E' (trConnCLM Λ g) A' (fun _ => trI Λ) (fun _ => trX)
      ιI' ξ' (fun y => trFormMatAt (g y)) Hm' hCanFrameEv hFr'
    filter_upwards [hBallMem, hIndep] with x hx hEq
    have hx' : ‖x‖ < R / 5 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hxR : ‖x‖ < R := by linarith
    intro a b z i hIn _ v
    rw [(hEq a b z i hIn).2 v]
    simp only [rayTheta_trConnCLM_trX_p81]
    let c₀ := skyChart a b z
    let ζ₀ := skyCoord a b z
    let i₀ : K5Chart := e.symm c₀
    let br := skyBranch F γ T R x c₀ ζ₀
    let w₀ := br.1
    let s₀ := br.2.1
    let τ₀ := br.2.2
    let k₀ := (F x).mulVec (nullDir c₀ ζ₀)
    let y₀ := hitBase c₀ w₀
    let kFull := (F x).mulVec (nullDir (a, b) z)
    have hζ1 : ‖ζ₀.1‖ ≤ 1 := p1Normal_norm_le_one_p81 a z.1
    have hζ2 : ‖ζ₀.2‖ ≤ 1 := p1Normal_norm_le_one_p81 b z.2
    have hBr := (hBranch g F γ ρ₀ R K T R T hFlow hRpos le_rfl h3RT le_rfl).1 x c₀ ζ₀ hx'
      (by linarith) (by linarith)
    have hw₀Chart : w₀ ∈ canonChart R c₀ := hBr.1.1
    have hy₀R : ‖y₀‖ < R := hw₀Chart.1
    have hHit : canonHitAt F γ T x k₀ c₀ w₀ s₀ τ₀ := hBr.1.2.2
    have hτ₀T : ‖τ₀‖ < T := hHit.1
    have hk₀K : ‖k₀‖ < K := hFlow.2.2.2.2.2.2.2.1 c₀ x ζ₀ hxR (by linarith) (by linarith)
    have hFxOrth : (F x).transpose * g x * F x = FixedTangent.metric :=
      (hFlow.2.2.2.2.2.1.2 x (by simpa [Metric.mem_ball, dist_zero_right] using hxR)).2.1
    have hFy₀Orth : (F y₀).transpose * g y₀ * F y₀ = FixedTangent.metric :=
      (hFlow.2.2.2.2.2.1.2 y₀ (by simpa [Metric.mem_ball, dist_zero_right] using hy₀R)).2.1
    have hk₀Null : metricPair (g x) k₀ k₀ = 0 := by
      rw [metricPair_of_frame_orth_p81 hFxOrth]
      exact metricPair_metric_nullDir_self_p81 c₀ ζ₀
    have hNullTr := hTransNull Λ g γ P ρ₀ R K T hFlow.2.2.2.2.1 hFlow.2.2.2.2.2.2.1 hTrans
      hFlow.2.2.2.2.2.2.2.2.1 x k₀ hxR hk₀K hk₀Null τ₀ hτ₀T
    have hSumSky : ∀ u : Fin 6 → ℂ,
        (∑ k : Fin 6, u k • skyFrame F γ P T R e φc x k a b z i) =
          (Gc i₀ i w₀).mulVec ((trFrameMat (F y₀))⁻¹.mulVec ((P x k₀ τ₀).mulVec u)) := by
      intro u
      have hSingle : (∑ k : Fin 6, u k • (Pi.single k (1 : ℂ) : Fin 6 → ℂ)) = u := by
        ext m
        simp [Finset.sum_apply, Pi.single_apply]
      calc (∑ k : Fin 6, u k • skyFrame F γ P T R e φc x k a b z i)
          = (Gc i₀ i w₀).mulVec ((trFrameMat (F y₀))⁻¹.mulVec
              ((P x k₀ τ₀).mulVec (∑ k : Fin 6, u k • Pi.single k 1))) := by
                rw [mulVec_finset_sum_p81, mulVec_finset_sum_p81, mulVec_finset_sum_p81]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [skyFrame, tractorFrameVec, Matrix.mulVec_smul, Gc, c₀, ζ₀, i₀, br, w₀,
                  τ₀, k₀, y₀]
        _ = _ := by rw [hSingle]
    have hDetFy₀ : (trFrameMat (F y₀)).det ≠ 0 :=
      (hFrameMat (g y₀) (F y₀) hFy₀Orth).2
    have hInvFy₀ : (trFrameMat (F y₀))⁻¹ * trFrameMat (F y₀) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDetFy₀)
    have hUnframe : ∀ w : Point,
        (trFrameMat (F y₀))⁻¹.mulVec (trTheta ((F y₀).mulVec w)) = trTheta w := by
      intro w
      calc (trFrameMat (F y₀))⁻¹.mulVec (trTheta ((F y₀).mulVec w))
          = (trFrameMat (F y₀))⁻¹.mulVec ((trFrameMat (F y₀)).mulVec (trTheta w)) := by
              rw [trFrameMat_mulVec_p81, trFrame_trTheta_p81]
        _ = ((trFrameMat (F y₀))⁻¹ * trFrameMat (F y₀)).mulVec (trTheta w) := by
              rw [Matrix.mulVec_mulVec]
        _ = trTheta w := by rw [hInvFy₀, Matrix.one_mulVec]
    have hw₀Ov : w₀ ∈ Oc i₀ i := hIn
    have hTransT : (Gc i₀ i w₀).mulVec (Tc i₀ w₀) =
        (cc i₀ i w₀)⁻¹ • Tc i (φc i₀ i w₀) :=
      hTransTheta Λ g F γ P ρ₀ R K T R T K5Chart e φc hFlow hTrans
        hRpos le_rfl h3RT le_rfl hHitT i₀ i w₀ hw₀Ov
    have hStepK0 :
        (∑ k : Fin 6, trTheta k₀ k • skyFrame F γ P T R e φc x k a b z i) =
          (s₀ * hitSpeed F γ T e φc i₀ i w₀) • Tc i (atlasCoord φc (Qc x a b z) i) := by
      rw [hSumSky (trTheta k₀), hNullTr.2.1, hHit.2.2, trTheta_smul_p81, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      have hUnf : (trFrameMat (F y₀))⁻¹.mulVec (trTheta (canonDir F c₀ w₀)) = Tc i₀ w₀ := by
        dsimp only [canonDir, Tc, tractorT]
        rw [hUnframe (nullDir c₀ (hitDir w₀))]
        simp [i₀]
      rw [hUnf, hTransT]
      have hccInv : (cc i₀ i w₀)⁻¹ = hitSpeed F γ T e φc i₀ i w₀ := inv_inv _
      rw [hccInv, smul_smul]
      rfl
    have hkFullEq : kFull = skyMult z • k₀ := by
      dsimp only [kFull, k₀]
      rw [nullDir_eq_skyMult_smul_p81 a b z, Matrix.mulVec_smul]
    have hTwNZ : skyTwist F γ T R e φc x a b z i ≠ 0 :=
      (hTwist g F γ ρ₀ R K T R T K5Chart e φc hFlow hRpos le_rfl h3RT le_rfl
        hHitT x hx').2 a b z i hIn
    have hTcEq :
        Tc i (atlasCoord φc (Qc x a b z) i) =
          skyTwist F γ T R e φc x a b z i •
            (∑ k : Fin 6, trTheta kFull k • skyFrame F γ P T R e φc x k a b z i) := by
      have hSumFull :
          (∑ k : Fin 6, trTheta kFull k • skyFrame F γ P T R e φc x k a b z i) =
            (skyTwist F γ T R e φc x a b z i)⁻¹ • Tc i (atlasCoord φc (Qc x a b z) i) := by
        have hPullSc :
            (∑ k : Fin 6, trTheta kFull k • skyFrame F γ P T R e φc x k a b z i) =
              skyMult z • (∑ k : Fin 6, trTheta k₀ k • skyFrame F γ P T R e φc x k a b z i) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hkFullEq, trTheta_smul_p81, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [hPullSc, hStepK0, smul_smul]
        congr 1
        dsimp only [skyTwist, skyFamily, br, c₀, ζ₀, i₀, w₀, s₀]
        rw [inv_inv, mul_assoc]
      rw [hSumFull, smul_smul, mul_inv_cancel₀ hTwNZ, one_smul]
    have hGram : ∀ k l : Fin 6,
        bundleForm (Hc i (atlasCoord φc (Qc x a b z) i))
          (skyFrame F γ P T R e φc x k a b z i)
          (skyFrame F γ P T R e φc x l a b z i) = trFormMatAt (g x) k l := by
      intro k l
      exact ((hFrAll x hx').2.2.2 a b z i hIn).2.2.2.2.1 k l |>.symm
    change bundleForm (Hc i (atlasCoord φc (Qc x a b z) i)) (Tc i (atlasCoord φc (Qc x a b z) i))
      (∑ k, trTheta v k • skyFrame F γ P T R e φc x k a b z i) = skyKod φc αc Qc x v a b z i
    rw [hTcEq, bundleForm_smul_left_p81, bundleForm_sum_left_p81]
    have hInner :
        (∑ k : Fin 6,
          bundleForm (Hc i (atlasCoord φc (Qc x a b z) i))
            (trTheta kFull k • skyFrame F γ P T R e φc x k a b z i)
            (∑ l : Fin 6, trTheta v l • skyFrame F γ P T R e φc x l a b z i)) =
          metricPair (g x) kFull v := by
      calc (∑ k : Fin 6,
            bundleForm (Hc i (atlasCoord φc (Qc x a b z) i))
              (trTheta kFull k • skyFrame F γ P T R e φc x k a b z i)
              (∑ l : Fin 6, trTheta v l • skyFrame F γ P T R e φc x l a b z i))
          = ∑ k : Fin 6, trTheta kFull k *
              (∑ l : Fin 6, trFormMatAt (g x) k l * trTheta v l) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [bundleForm_smul_left_p81, bundleForm_sum_right_p81]
                congr 1
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [bundleForm_smul_right_p81, hGram k l, mul_comm]
        _ = bundleForm (trFormMatAt (g x)) (trTheta kFull) (trTheta v) := by
              simp only [bundleForm, Matrix.mulVec, dotProduct]
        _ = trFormAt (g x) (trTheta kFull) (trTheta v) :=
              bundleForm_trFormMatAt_p81 (g x) (trTheta kFull) (trTheta v)
        _ = metricPair (g x) kFull v := trFormAt_trTheta_p81 (g x) kFull v
    rw [hInner]
    exact (hKod g F γ ρ₀ R K T R T K5Chart e φc hFlow hRpos le_rfl h3RT le_rfl hHitT
      x hx' v a b z i hIn).symm

private theorem clockDualOnNormalizedRay (hPull : T_8_1_comparison_frame_pullback_v1)
    (Λ : ℂ) (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S S₀ : RayTuple K5Chart)
    (hS : IsRayObjectT Λ S) (hS₀ : IsRayObjectT Λ S₀)
    (hComplete : S = normalizedTractorCompletion Y S₀ S)
    (hGeometry : IsStoredRayGeometry D Y S)
    (hMoser : IsPrescribedMoser P (generationRayForms S₀) D Y)
    (hNormalized : IsLaunchChartNormalization P D Y S₀ S)
    (hCmp : IsRayComparisonT S S₀ (an49Comparison D Y S₀.2.2.2.2.2.2.1))
    (hMap : ∀ i, ∀ z ∈ D.chart i, storedMoser Y i false z ∈ S₀.1 i)
    (hMu : ∀ i, DifferentiableOn ℂ (fun z : P9Pt => Y (.moserMultiplier i false) z) (D.chart i))
    (hDual₀ : IsContactDualTranslation S₀ S₀.1 S₀.2.2.2.2.2.2.2.2.2.2)
    (V : K5Chart → Set P9Pt) (Tcal : K5Chart → P9Pt → (Fin 6 → ℂ))
    (hDual : IsContactDualTranslation S V Tcal) :
    IsContactDualTranslation S V (h5AN49ClockTranslation Y S) := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Ysec, Tr⟩
  rcases S₀ with ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, Ysec₀, Tr₀⟩
  let M := fun i => storedMoser Y i false
  let m := an20ChartUnit Y
  let ψ := storedEval Y true
  let f := fun p : K5Chart × P9Pt => (p.1, M p.1 p.2)
  let B := fun i j z => G₀ i j (M i z)
  have hU : U = D.chart := hGeometry.1
  have hH (i : K5Chart) (z : P9Pt) : H i z = H₀ i (M i z) :=
    congrFun (congrFun (congrArg (fun S : RayTuple K5Chart => S.2.2.2.2.2.2.2.1) hComplete) i) z
  have hTr (i : K5Chart) (z : P9Pt) : Tr i z = Tr₀ i (M i z) :=
    congrFun (congrFun (congrArg (fun S : RayTuple K5Chart => S.2.2.2.2.2.2.2.2.2.2) hComplete) i) z
  have hAtl₀ : IsHoloAtlas 5 U₀ O₀ φ₀ := hS₀.1.1.1
  have hSelfChart : ∀ i z, z ∈ D.chart i → AtlasInChart O₀ (f (i,z)) i := by
    intro i z hz
    change M i z ∈ O₀ i i
    rw [(hAtl₀.2.2.1 i).1]
    exact hMap i z hz
  have hCoord : ∀ i z, z ∈ D.chart i → atlasCoord φ₀ (f (i,z)) i = M i z := by
    intro i z hz
    exact (hAtl₀.2.2.1 i).2 _ (hMap i z hz)
  have hBId : ∀ i z, z ∈ D.chart i → B i i z = 1 :=
    fun i z hz => hS₀.1.2.1.2.1 i _ (hMap i z hz)
  obtain ⟨_, _, hMos⟩ := hMoser
  have hSignSq (i : K5Chart) : generationHilbertFrameSign i * generationHilbertFrameSign i = 1 := by
    rcases i with ⟨i,j⟩
    cases i <;> cases j <;> norm_num [generationHilbertFrameSign]
  have hSignNe (i : K5Chart) : generationHilbertFrameSign i ≠ 0 :=
    fun h0 => by simpa only [h0, zero_mul, zero_ne_one] using hSignSq i
  have hMultiplier : ∀ i z, z ∈ D.chart i → m i z ≠ 0 := by
    intro i z hz
    have hμ := (hMos i z hz).2.2.2.2.1
    have hNe : Y (.moserMultiplier i false) z ≠ 0 := fun h0 => by
      simp only [h0, zero_mul, zero_ne_one] at hμ
    exact mul_ne_zero (hSignNe i) hNe
  have hAlpha (i : K5Chart) (z : P9Pt) (hz : z ∈ D.chart i) (v : P9Pt) :
      α₀ i (M i z) (fderiv ℂ (M i) z v) = m i z * α i z v := by
    have hF := (hMos i z hz).2.2.2.1 v
    have hT := congrArg (fun s => generationHilbertFrameSign i * s) hF
    have hEqAlpha := hNormalized.1 i z (by simpa only [hU] using hz)
    rw [← mul_assoc, hSignSq, one_mul] at hT
    simpa only [m, an20ChartUnit, an20Unit, ← hEqAlpha, M, generationRayForms, mul_assoc] using hT
  have hLoc : ∀ i (z : P9Pt), z ∈ D.chart i → AtlasInChart O₀ (f (i,z)) i →
      m i z ≠ 0 ∧ ∀ v,
      let K := fun w => atlasCoord φ₀ (f (i,w)) i
      α₀ i (K z) (fderiv ℂ K z v) = m i z * α i z v := by
    intro i z hz _ 
    let K := fun w => atlasCoord φ₀ (f (i,w)) i
    have hEv : K =ᶠ[𝓝 z] M i :=
      eventually_of_mem ((hS.1.1.1.1 i).mem_nhds (by simpa only [hU] using hz))
        (fun w hw => hCoord i w (hU ▸ hw))
    refine ⟨hMultiplier i z hz, ?_⟩
    intro v
    change α₀ i (K z) (fderiv ℂ K z v) = m i z * α i z v
    have hK : K z = M i z := hCoord i z hz
    rw [hEv.fderiv_eq, hK]
    exact hAlpha i z hz v
  let Tclock := fun i z => (m i z)⁻¹ • Tr i z
  change IsContactDualTranslation (U,O,φ,α,c,Q,G,H,I,Ysec,Tr) V Tclock
  refine ⟨hDual.1, ⟨fun i z => (m i z)⁻¹, ?_, ?_⟩, ?_⟩
  · intro i
    have hParent : V i ⊆ D.chart i := fun z hz => hU ▸ (hDual.1.1 i).2 hz
    have hμ := (hMu i).mono hParent
    exact ((differentiableOn_const _).mul hμ).inv (fun z hz => hMultiplier i z (hParent hz))
  · exact fun i z hz => ⟨inv_ne_zero (hMultiplier i z (hU ▸ (hDual.1.1 i).2 hz)), rfl⟩
  intro E A ιI ξ Hm hFr
  obtain ⟨E₀, A₀, ιI₀, ξ₀, Hm₀, hFrBoth, _⟩ := hS₀.2.1
  have hFr₀ : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₀ φ₀ Q₀ G₀ H₀ I₀ Ysec₀ Tr₀ E₀ A₀ ιI₀ ξ₀ Hm₀ x := by
    filter_upwards [hFrBoth] with x hx
    exact hx.1
  have hPairRaw := hDual₀.2.2 E₀ A₀ ιI₀ ξ₀ Hm₀ hFr₀
  have hψCont : ContinuousAt ψ 0 := hCmp.1.continuousAt
  have hψ0 : ψ 0 = 0 := hCmp.2.1
  have hψT : Tendsto ψ (𝓝 (0 : MPt)) (𝓝 (ψ 0)) := hψCont
  rw [hψ0] at hψT
  have hPullPair := hψT.eventually hPairRaw
  have hPhen (i : K5Chart) := hPull.2 Λ K5Chart K5Chart _ _ _ hS hS₀ hCmp E A ιI ξ Hm
    E₀ A₀ ιI₀ ξ₀ Hm₀ hFr hFr₀ i i (m i) (hLoc i)
  have hAll := Filter.eventually_all.mpr hPhen
  filter_upwards [hAll,hPullPair] with x hAt hAt₀
  intro a b z i hIn hy v
  let y := atlasCoord φ (Q x a b z) i
  have hyD : y ∈ D.chart i := hU ▸ (hDual.1.1 i).2 hy
  obtain ⟨a₀, b₀, z₀, hSame, hIn₀, _, hPushΘ, hPushKod⟩ :=
    hAt i a b z hIn hyD (hSelfChart i y hyD)
  have hEqCoord := ((atlasInChart_of_atlasSame_p81 hAtl₀ hSame hIn₀).2.symm).trans (hCoord i y hyD)
  have hInU₀ := atlasCoord_mem_chart_p81 hAtl₀ hIn₀
  have hVal := hAt₀ a₀ b₀ z₀ i hIn₀ hInU₀ (fderiv ℂ ψ x v)
  change bundleForm (H i y) (Tclock i y) (∑ k, rayTheta A ξ x v k • E x k a b z i) =
    skyKod φ α Q x v a b z i
  rw [hEqCoord] at hVal
  have hΘ := hPushΘ v
  change (B i i y).mulVec (∑ k, rayTheta A ξ x v k • E x k a b z i) = _ at hΘ
  rw [hBId i y hyD, Matrix.one_mulVec] at hΘ
  rw [show Tclock i y = (m i y)⁻¹ • Tr i y from rfl, bundleForm_smul_left_p81,
    hH, hTr, hΘ, hVal, hPushKod v, ← mul_assoc, inv_mul_cancel₀ (hMultiplier i y hyD), one_mul]


theorem S_h_5_an49_affine_comparison_v1_v1
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hRFrame : T_4_2_ray_frame_core)
    (hBranch : T_4_2_sky_branch)
    (hKod : T_4_2_sky_kodaira)
    (hTwist : T_4_2_sky_twist)
    (hTransTheta : T_4_2_ray_transition_theta)
    (hTransNull : T_4_2_tractor_transport_null)
    (hFrameMat : T_4_2_tractor_frame_matrix)
    (hDualUni : T_8_1_contact_dual_calibration_v1) :
    T_h_5_an49_affine_comparison_v1 := by
  intro k P a W B p hW hB hp Y S S₀ hComplete hCmpExact hMap V Tcal hCal
  obtain ⟨hBase, hBuffer, hTc, hTb, _, hAnalytic, _, _, hData⟩ := hB
  have h1B : (1 : ℂ) ∈ Metric.closedBall 0 B.Tc := by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_one] using hTc.le
  have h1W : (1 : ℂ) ∈ Metric.closedBall 0 W.Tb :=
    Metric.closedBall_subset_closedBall hTb.le h1B
  obtain ⟨_, hMoser, hNorm, _, hGeom, _, _, _, hObj, hCmp, _⟩ := hData p hp 1 h1B
  obtain ⟨_, _, _, _, _, hAt⟩ := hW
  obtain ⟨_, _, _, hFlow, hTr, hHit, hRayW, _, hRayObj, _⟩ := hAt p (hBase.2.2 hp) 1 h1W
  let Λ := (1 : ℂ) * a.label p
  have hPhys : IsContactDualTranslation S₀ S₀.1 S₀.2.2.2.2.2.2.2.2.2.2 := by
    change IsContactDualTranslation (W.ray p 1) (W.ray p 1).1 (W.ray p 1).2.2.2.2.2.2.2.2.2.2
    rw [hRayW]
    rw [hRayW] at hRayObj
    exact physicalContactDual hPull hRFrame hBranch hKod hTwist hTransTheta hTransNull hFrameMat
      Λ (W.metric p 1) (W.frame p 1) (W.geodesic p 1) (W.parallelTractor p 1)
      W.radius W.chartRadius W.velocityBound W.timeRadius P.physicalChart hFlow hTr hHit hRayObj
  have hMu (i : K5Chart) : DifferentiableOn ℂ (fun z : P9Pt => Y (.moserMultiplier i false) z) (B.D.chart i) := by
    intro z hz
    have hCore := hBuffer.2.2.2.2.2.2.1 i false hz
    have hParent := (hBuffer.2.2.2.2.2.2.2.2.choose_spec.2 (.moserMultiplier i false)).2.2.1 hCore
    have hAn : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.moserMultiplier i false))
        (fun p ε => B.Y p ε (.moserMultiplier i false)) := hAnalytic (.moserMultiplier i false)
    exact (hAn (p,1,z) ⟨hp,h1B,hParent⟩ |>.comp
      (f := fun w : P9Pt => (p,(1 : ℂ),w))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).differentiableAt.differentiableWithinAt
  have hCmp' : IsRayComparisonT S S₀ (an49Comparison B.D Y S₀.2.2.2.2.2.2.1) := by
    rw [← hCmpExact]
    exact hCmp
  have hNew := clockDualOnNormalizedRay hPull Λ P B.D Y S S₀
    hObj (hAt p (hBase.2.2 hp) 1 h1W).2.2.2.2.2.2.2.2.1
    hComplete hGeom hMoser hNorm hCmp' hMap hMu hPhys V Tcal hCal
  refine ⟨hNew, ?_⟩
  have hEqual := (hDualUni.2.1 Λ K5Chart inferInstance S hObj).2 V V Tcal
    (h5AN49ClockTranslation Y S) hCal hNew
  generalize hS : S = S' at hEqual ⊢
  rcases S' with ⟨U, O, φ, α, c, Q, G, H, I, Ysec, Tr⟩
  intro u v z i hz hV
  exact hEqual u v z i hz hV hV

end ProjectiveTwistorEinsteinGerms.Cards
end
