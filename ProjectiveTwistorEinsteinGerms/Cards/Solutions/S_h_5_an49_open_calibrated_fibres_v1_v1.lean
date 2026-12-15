module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_open_calibrated_fibres_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_open_clock_dual_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_physical_tractor_affine_at_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology Matrix BigOperators

-- Compute the physical affine displacement in the prescribed clock.
-- The unit-angle chart is then retained by the full marked-sky restriction.
private theorem sign_sq (i : K5Chart) :
    generationHilbertFrameSign i * generationHilbertFrameSign i = 1 := by
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [generationHilbertFrameSign]

private theorem sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  intro hz
  have h := sign_sq i
  simp [hz] at h

private theorem sign_inv (i : K5Chart) :
    (generationHilbertFrameSign i)⁻¹ = generationHilbertFrameSign i :=
  inv_eq_of_mul_eq_one_right (sign_sq i)

private theorem uo_frame_inv (s : P57State ℂ) :
    (p57Frame s)⁻¹ = !![(↑s.1⁻¹ : ℂ), 0; -s.2, (s.1 : ℂ)] := by
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;> simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem uo_adapt01 (s t : P57State ℂ) (c : ℂˣ) (F : P57Matrix ℂ) :
    ((p57Frame t)⁻¹ * (!![1, 0; 0, (c : ℂ)] * F) * p57Frame s) 0 1 =
      generationAffineDisplacement F s.1 t.1 := by
  rw [uo_frame_inv]
  have key : ((!![(↑t.1⁻¹ : ℂ), 0; -t.2, (t.1 : ℂ)] * (!![1, 0; 0, (c : ℂ)] * F) *
      p57Frame s) 0 1) = (t.1 : ℂ)⁻¹ * F 0 1 * (s.1 : ℂ)⁻¹ := by
    simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  rw [key, generationAffineDisplacement]
  ring

private theorem chartUnit_ne (Y : StoredRayTuple ℂ) (i : K5Chart) (z : P9Pt)
    (hi : Y (.moserMultiplier i false) z * Y (.moserMultiplier i true) z = 1) :
    an20ChartUnit Y i z ≠ 0 := by
  apply mul_ne_zero (sign_ne i)
  intro h
  simp [h] at hi

private theorem tractorClockShift (hAff : T_4_2_physical_tractor_affine_at_hit)
    (hTrData : T_4_2_tractor_const_data)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T : ℝ) (e : K5Chart ≃ Bool × Bool)
    (hFlow : IsHitFlowData g F γ ρ₀ R K T) (hTr : IsTractorTransportOn Λ g R K T γ A)
    (hHit : IsHitTransition F γ T R e (hitTransition F γ T R e))
    (i j : K5Chart) (w : P9Pt) (hw : w ∈ hitOverlap F γ T R (e i) (e j))
    (mi mj a : ℂ) (hmi : mi ≠ 0) (hmj : mj ≠ 0)
    (ha : let φ := hitTransition F γ T R e
      (tractorTransition F γ A T e φ i j w).mulVec trX =
        trX + a • (mj⁻¹ • tractorT e j (φ i j w))) :
    a = -(hitSpeed F γ T e (hitTransition F γ T R e) i j w * mj) *
      hitTime F γ T e (hitTransition F γ T R e) i j w := by
  let φ := hitTransition F γ T R e
  let s := hitSpeed F γ T e φ i j w
  let τ := hitTime F γ T e φ i j w
  let Tj := tractorT e j (φ i j w)
  let m : ℂˣ := Units.mk0 mi hmi
  let n : ℂˣ := Units.mk0 mj hmj
  have h := hAff Λ g F γ A ρ₀ R K T R T e φ hFlow hTr hFlow.1 le_rfl hFlow.2.1 le_rfl
    hHit i j w hw m n 0
  change (tractorTransition F γ A T e φ i j w).mulVec (trX + (0 / mi) • tractorT e i w) =
    trX + (s * mj / mi * (0 - mi * τ)) • ((↑n⁻¹ : ℂ) • Tj) at h
  have he : s * mj / mi * (0 - mi * τ) = -(s * mj) * τ := by field_simp; ring
  rw [zero_div, zero_smul, add_zero, he, Units.val_inv_eq_inv_val] at h
  have hpair : a • (mj⁻¹ • Tj) = (-(s * mj) * τ) • (mj⁻¹ • Tj) :=
    add_left_cancel (ha.symm.trans h)
  have hn : Tj ≠ 0 := (hTrData.2.2.2.2.2 Λ (e j) (hitDir (φ i j w))).2.2.2.2.2.2
  rcases Function.ne_iff.mp hn with ⟨l,hl⟩
  have hval := congrFun hpair l
  simp only [Pi.smul_apply, smul_eq_mul] at hval
  exact mul_right_cancel₀ (mul_ne_zero (inv_ne_zero hmj) hl) hval

private theorem root_eq_hit (hEst : T_4_2_hit_estimates) (hSpeed : T_4_2_hit_speed)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ) (e : K5Chart ≃ Bool × Bool)
    (hFlow : IsHitFlowData g F γ ρ₀ R K T)
    (hHit : IsHitTransition F γ T R e (hitTransition F γ T R e))
    (i j : K5Chart) (w : P9Pt) (hw : w ∈ hitOverlap F γ T R (e i) (e j))
    (u : ℂ) (hu : ‖u‖ < T)
    (hb : γ (hitBase (e i) w) (canonDir F (e i) w) u =
      hitBase (e j) (hitTransition F γ T R e i j w)) :
    u = hitTime F γ T e (hitTransition F γ T R e) i j w := by
  let φ := hitTransition F γ T R e
  let x := hitBase (e i) w
  let k := canonDir F (e i) w
  let s := hitSpeed F γ T e φ i j w
  obtain ⟨_,τ,hτ⟩ := (hSpeed g F γ ρ₀ R K T R T K5Chart e φ hFlow hFlow.1 le_rfl hFlow.2.1 le_rfl
    hHit).1 i j w hw
  have ht : hitTime F γ T e φ i j w = τ := by
    have hex : ∃ t : ℂ, ∃ s' : ℂ, canonHitAt F γ T x k (e j) (φ i j w) s' t := ⟨τ,s,hτ⟩
    obtain ⟨s',hs'⟩ := Classical.epsilon_spec hex
    obtain ⟨hChart, s₀, τ₀, _, hUniq⟩ := hHit i j w hw
    exact (hUniq _ _ _ hChart hs').2.trans (hUniq _ _ _ hChart hτ).2.symm
  have hw' := (hHit i j w hw).1
  have he := hEst g F γ ρ₀ R K T hFlow
  have hk := (he.1 (e i) w hw.1.1 hw.1.2.1 hw.1.2.2).2.2
  have hd := (he.2.2 R T le_rfl le_rfl (e i) (e j) w (φ i j w) s τ hw.1 hw' hτ).2.2.2
  have hval : γ x k u (p1Hat (e j).1, p1Hat (e j).2) =
      γ x k τ (p1Hat (e j).1, p1Hat (e j).2) := congrFun (hb.trans hτ.2.1.symm) _
  rw [ht]
  exact hFlow.2.2.2.2.2.2.2.2.2.2.2.2 _ x k hw.1.1 hk
    (lt_trans (by norm_num) hd) u τ hu hτ.1 hval

private theorem clock_disp (hClock : T_6_2_an20_clock1)
    (e : K5Chart ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (Y : StoredRayTuple ℂ) (ρX ρ : ℝ) (hρX : 0 < ρX) (i j : K5Chart) (z z' : P9Pt)
    (hi : an20ChartUnit Y i z ≠ 0) :
    let Γ := an20PhysRay e F γ Y i z
    let Γ' := an20PhysRay e F γ Y j z'
    let t₀ := an35HypRoot e F γ ρ Y i j z
    t₀ ∈ ball (0 : ℂ) (ρX / 3) → Γ t₀ = Γ' 0 →
    DifferentiableOn ℂ (an20Rate Y Γ) (ball (0 : ℂ) ρX) →
    (∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y Γ t - 1‖ ≤ 1 / 2) →
    DifferentiableOn ℂ (an20Rate Y Γ') (ball (0 : ℂ) ρX) →
    (∀ t ∈ ball (0 : ℂ) ρX, ‖an20Rate Y Γ' t - 1‖ ≤ 1 / 2) →
    let X := an20Ray e F γ Y ρX
    let τ := an49HypHitTime e F γ ρ Y i j z
    let S_i := an17State (an17Jet Y X i z)
    let S_j := an17State (an17Jet Y X j z')
    generationAffineDisplacement (an49Fu e F γ ρX Y i z τ) S_i.1 S_j.1 =
      an20ChartUnit Y i z * t₀ := by
  intro Γ Γ' t₀ hsmall hLand ha hb ha' hb' X τ Si Sj
  let rate := an20Rate Y Γ
  let rate' := an20Rate Y Γ'
  let m := an20ChartUnit Y i z
  let d := Y (.density false)
  let σi := d (X i z 0)
  let σj := d (X j z' 0)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (ρX / 3) := mem_ball_self (by positivity)
  have h0' : (0 : ℂ) ∈ ball (0 : ℂ) ρX := mem_ball_self hρX
  have hC := hClock hρX ha hb
  have hC' := hClock hρX ha' hb'
  have hInv₀ : an20ClockInv1 rate ρX 0 = 0 := by
    have h := (hC.2.2.2.2.2 0 h0).2
    rwa [hC.1] at h
  have hInv₀' : an20ClockInv1 rate' ρX 0 = 0 := by
    have h := (hC'.2.2.2.2.2 0 h0).2
    rwa [hC'.1] at h
  have hτm : τ / m = an20Clock1 rate t₀ := by
    change (m * an20Clock1 rate t₀) / m = an20Clock1 rate t₀
    rw [mul_comm m, mul_div_cancel_right₀ _ (show m ≠ 0 from hi)]
  have hInvτ : an20ClockInv1 rate ρX (τ / m) = t₀ := by
    rw [hτm]
    exact (hC.2.2.2.2.2 t₀ hsmall).2
  have hXi0 : X i z 0 = storedEval Y false (Γ 0) := by
    change storedEval Y false (Γ (an20ClockInv1 rate ρX (0 / m))) = _
    rw [zero_div, hInv₀]
  have hXj0 : X j z' 0 = storedEval Y false (Γ' 0) := by
    change storedEval Y false (Γ' (an20ClockInv1 rate' ρX (0 / an20ChartUnit Y j z'))) = _
    rw [zero_div, hInv₀']
  have hXiτ : X i z τ = X j z' 0 := by
    change storedEval Y false (Γ (an20ClockInv1 rate ρX (τ / m))) = _
    rw [hInvτ, hLand, hXj0]
  have hne (r : ℂ → ℂ) (x : ℂ) (hr : r 0 = x ^ 2) (hbd : ‖r 0 - 1‖ ≤ 1 / 2) :
      x ≠ 0 := by
    intro h
    rw [hr, h, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub, norm_neg, norm_one] at hbd
    norm_num at hbd
  have hσi : σi ≠ 0 := hne rate σi (by change _ = d (X i z 0) ^ 2; rw [hXi0]; rfl) (hb 0 h0')
  have hσj : σj ≠ 0 := hne rate' σj (by change _ = d (X j z' 0) ^ 2; rw [hXj0]; rfl) (hb' 0 h0')
  have hui : (Si.1 : ℂ) = σi := by
    change ((if h : σi = 0 then 1 else Units.mk0 σi h) : ℂˣ).val = _
    simp [hσi]
  have huj : (Sj.1 : ℂ) = σj := by
    change ((if h : σj = 0 then 1 else Units.mk0 σj h) : ℂˣ).val = _
    simp [hσj]
  have hF01 : an49Fu e F γ ρX Y i z τ 0 1 = σj * (m * σi * t₀) := by
    change d (X i z τ) * (0 + (m * σi) * an20ClockInv1 rate ρX (τ / m)) = _
    rw [zero_add, hInvτ, hXiτ]
  unfold generationAffineDisplacement
  rw [hF01, hui, huj]
  field_simp
  ring

private theorem readStoredAffine (Y : StoredRayTuple ℂ)
    (X : K5Chart → P9Pt → ℂ → MPt) (τ : K5Chart → K5Chart → P9Pt → ℂ)
    (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ) (cu : K5Chart → K5Chart → P9Pt → ℂˣ)
    (i j : K5Chart) (z : P9Pt) (t : ℂ) :
    let b := generationAffineDisplacement (Fm i j z (τ i j z))
      (an17State (an17Jet Y X i z)).1
      (an17State (an17Jet Y X j (storedPoint Y i j z))).1
    storedAffine (an17Optics Y X τ Fm cu) i j (z,t) =
      (storedPoint Y i j z, ((cu i j z : ℂ)⁻¹) * (t - b)) := by
  intro b
  have hAd : p57Adapt (storedPoint Y i j) (fun w => an17State (an17Jet Y X j w))
      (fun w => an17State (an17Jet Y X i w)) (an17OpticalMatrix τ Fm cu i j) z 0 1 = b :=
    uo_adapt01 _ _ _ _
  apply Prod.ext
  · funext l
    change an17AffineValue Y X τ Fm cu i j l.castSucc (z,t) = storedPoint Y i j z l
    unfold an17AffineValue
    rw [dite_eq_left (show (l.castSucc : ℕ) < 5 from l.isLt)]
    rfl
  · change an17AffineValue Y X τ Fm cu i j (Fin.last 5) (z,t) = _
    unfold an17AffineValue
    rw [dite_eq_right (by decide : ¬ ((Fin.last 5 : Fin 6) : ℕ) < 5)]
    change (↑(cu i j z)⁻¹ : ℂ) * t + p57Translation _ (cu i j z) = _
    rw [hAd, p57Translation, Units.val_inv_eq_inv_val]
    ring

private theorem fixed_stored_affine
    (hClock : T_6_2_an20_clock1)
    (hEst : T_4_2_hit_estimates) (hSpeed : T_4_2_hit_speed)
    (hAff : T_4_2_physical_tractor_affine_at_hit) (hTrData : T_4_2_tractor_const_data)
    {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (W : CartanGenerationWitness k)
    (B : AnalyticGenerationNormalization k) (p : GenerationParam k) (ε : ℂ)
    (hW : IsCartanGenerationWitness P a W) (hB : IsLaunchAnalyticNormalization P a W B)
    (hp : p ∈ B.nearby) (hεB : ε ∈ closedBall (0 : ℂ) B.Tc) :
    let Y := B.Y p ε
    let S := B.ray p ε
    S = normalizedTractorCompletion Y (W.ray p ε) S →
    ∀ ρX ρ cu, HasAN49ClockReadout P.physicalChart (W.frame p ε) (W.geodesic p ε)
      Y S W.timeRadius ρX ρ cu →
    ∀ C : CalibratedAffineTuple K5Chart,
      (match S with
      | (_, O, φ, _, c, _, G, _, _, Ysec, Tr) =>
        C.O = (fun i j => O i j ∩ C.U i ∩ (φ i j) ⁻¹' C.U j) ∧
        C.phi = φ ∧ C.c = c ∧
        (∀ i j, ∀ z ∈ C.O i j, (G i j z).mulVec (Ysec i z) =
          Ysec j (φ i j z) + C.a i j z •
          ((an20ChartUnit Y j (φ i j z))⁻¹ • Tr j (φ i j z)))) →
      ∀ i j, ∀ z ∈ C.O i j, ∀ t ∈ ball (0 : ℂ) B.D.affineRadius,
        storedAffine Y i j (z,t) = (C.phi i j z, (C.c i j z)⁻¹ * t + C.a i j z) := by
  intro Y S hComplete ρX ρ cu hRead C hC
  obtain ⟨hBase, _, _, hTb, _, _, _, _, hData⟩ := hB
  have hεW : ε ∈ closedBall 0 W.Tb := closedBall_subset_closedBall hTb.le hεB
  have hDataAt := hData p hp ε hεB
  have hMoser := hDataAt.2.1
  have hNorm := hDataAt.2.2.1
  have hGeom := hDataAt.2.2.2.2.1
  have hConj := hDataAt.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, _, _, _, _, hAt⟩ := hW
  obtain ⟨_, _, _, hFlow, hTr, hHit, hRayW, _, _, _⟩ := hAt p (hBase.2.2 hp) ε hεW
  change IsLaunchChartNormalization P B.D Y (W.ray p ε) S at hNorm
  change IsStoredRayGeometry B.D Y S at hGeom
  change IsConjugateNormalizedOverlaps B.D Y (W.ray p ε) S at hConj
  rw [hRayW] at hMoser hNorm hConj hComplete
  generalize hS : S = S' at hNorm hGeom hConj hComplete hRead hC
  rcases S' with ⟨U, O, φ, α, c, Q, G, H, I, Ysec, Tr⟩
  obtain ⟨hCO, hCφ, hCc, hCeq⟩ := hC
  obtain ⟨hρX, hY, hRead⟩ := hRead
  obtain ⟨_, _, hMos⟩ := hMoser
  intro i j z hz t ht
  have hO : z ∈ O i j := ((congrFun (congrFun hCO i) j) ▸ hz).1.1
  let F := W.frame p ε
  let γ := W.geodesic p ε
  let A := W.parallelTractor p ε
  let e := P.physicalChart
  let φ₀ := hitTransition F γ W.timeRadius W.chartRadius e
  let w := storedMoser Y i false z
  let z' := φ i j z
  let w' := φ₀ i j w
  let s := hitSpeed F γ W.timeRadius e φ₀ i j w
  let Tphys := hitTime F γ W.timeRadius e φ₀ i j w
  let mi := an20ChartUnit Y i z
  let mj := an20ChartUnit Y j z'
  obtain ⟨hzD, hw, u, huD, hu⟩ := (hConj i j) ▸ hO
  have hz' : storedMoser Y j false z' = w' := by
    have hz'0 : z' = storedMoser Y j true w' := (hNorm.2.1 i j z hO).2.2.1
    have hu' : storedMoser Y j false u = w' := hu
    rw [← hu', (hMos j u huD).2.2.1] at hz'0
    rw [hz'0]
    exact hu'
  have hz'D : z' ∈ B.D.chart j := by
    have hz'0 : z' = storedMoser Y j true w' := (hNorm.2.1 i j z hO).2.2.1
    rw [← show storedMoser Y j false u = w' from hu, (hMos j u huD).2.2.1] at hz'0
    exact hz'0 ▸ huD
  have hμi := (hMos i z hzD).2.2.2.2.1
  have hμj := (hMos j z' hz'D).2.2.2.2.1
  have hmi : mi ≠ 0 := chartUnit_ne Y i z hμi
  have hmj : mj ≠ 0 := chartUnit_ne Y j z' hμj
  have hs : s ≠ 0 :=
    ((hSpeed (W.metric p ε) F γ W.radius W.chartRadius W.velocityBound W.timeRadius
      W.chartRadius W.timeRadius K5Chart e φ₀ hFlow hFlow.1 le_rfl hFlow.2.1 le_rfl hHit).1 i j w hw).1
  have hc : (c i j z)⁻¹ = s * mj / mi := by
    have hcn := (hNorm.2.1 i j z hO).2.2.2
    change c i j z = (generationHilbertFrameSign j / generationHilbertFrameSign i) *
      s⁻¹ * Y (.moserMultiplier i false) z * Y (.moserMultiplier j true) z' at hcn
    have hJ : Y (.moserMultiplier j true) z' = (Y (.moserMultiplier j false) z')⁻¹ :=
      eq_inv_of_mul_eq_one_right hμj
    have he : c i j z = mi / (s * mj) := by
      rw [hcn, hJ]
      dsimp only [mi,mj,an20ChartUnit,an20Unit]
      simp only [div_eq_mul_inv, mul_inv_rev, sign_inv]
      ring
    rw [he, inv_div]
  obtain ⟨hcu, ht₀, htT, hΓ, hΓ', hd, hb, hd', hb'⟩ := hRead i j z hO
  have hLand := hΓ.trans hΓ'.symm
  have hPhys : an35HypRoot e F γ ρ Y i j z = Tphys := by
    apply root_eq_hit hEst hSpeed (W.metric p ε) F γ W.radius W.chartRadius W.velocityBound W.timeRadius
      e hFlow hHit i j w hw _ htT
    change an20PhysRay e F γ Y i z (an35HypRoot e F γ ρ Y i j z) = hitBase (e j) w'
    rw [← hz']
    exact hΓ
  have hDisp := clock_disp hClock e F γ Y ρX ρ hρX i j z z' hmi
    ht₀ hLand hd hb hd' hb'
  rw [hPhys] at hDisp
  have hG (i j : K5Chart) (z : P9Pt) :
      G i j z = tractorTransition F γ A W.timeRadius e φ₀ i j (storedMoser Y i false z) :=
    congrFun (congrFun (congrFun (congrArg (fun S : RayTuple K5Chart => S.2.2.2.2.2.2.1)
      hComplete) i) j) z
  have hYsec (i : K5Chart) (z : P9Pt) : Ysec i z = trX :=
    congrFun (congrFun (congrArg (fun S : RayTuple K5Chart => S.2.2.2.2.2.2.2.2.2.1)
      hComplete) i) z
  have hTsec (i : K5Chart) (z : P9Pt) : Tr i z = tractorT e i (storedMoser Y i false z) :=
    congrFun (congrFun (congrArg (fun S : RayTuple K5Chart => S.2.2.2.2.2.2.2.2.2.2)
      hComplete) i) z
  have ha := hCeq i j z hz
  change (G i j z).mulVec (Ysec i z) = Ysec j z' + C.a i j z • (mj⁻¹ • Tr j z') at ha
  rw [hG, hYsec, hYsec, hTsec, hz'] at ha
  have ha' : C.a i j z = -(s * mj) * Tphys :=
    tractorClockShift hAff hTrData (ε * a.label p) (W.metric p ε) F γ A W.radius W.chartRadius
      W.velocityBound W.timeRadius e hFlow hTr hHit i j w hw mi mj (C.a i j z) hmi hmj ha
  have hpt : storedPoint Y i j z = z' := by
    exact ((hGeom.2.2.2.2.2.2.2.2.2 i j z hO).1).symm
  have hsA := readStoredAffine Y (an20Ray e F γ Y ρX) (an49HypHitTime e F γ ρ Y)
    (fun i _ z => an49Fu e F γ ρX Y i z) cu i j z t
  change storedAffine (an17Optics Y (an20Ray e F γ Y ρX) (an49HypHitTime e F γ ρ Y)
      (fun i _ z => an49Fu e F γ ρX Y i z) cu) i j (z,t) =
    (storedPoint Y i j z, ((cu i j z : ℂ)⁻¹) *
      (t - generationAffineDisplacement
        (an49Fu e F γ ρX Y i z (an49HypHitTime e F γ ρ Y i j z))
        (an17State (an17Jet Y (an20Ray e F γ Y ρX) i z)).1
        (an17State (an17Jet Y (an20Ray e F γ Y ρX) j (storedPoint Y i j z))).1)) at hsA
  rw [← hY, hpt, hDisp, hcu] at hsA
  rw [hsA, hCφ, hCc, ha']
  congr 1
  rw [hc]
  field_simp
  ring

private theorem clock_chart_maps (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (S₀ S : RayTuple K5Chart)
    (hG : IsStoredRayGeometry D Y S) (hN : IsLaunchChartNormalization P D Y S₀ S)
    (Λ : ℂ) (hObj : IsRayObjectT Λ S₀) :
    ∀ i, ∀ z ∈ D.chart i, storedMoser Y i false z ∈ S₀.1 i := by
  rcases S₀ with ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, Y₀, T₀⟩
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Ysec,Tr⟩
  intro i z hz
  have hU : U = D.chart := hG.1
  have hA : IsHoloAtlas 5 U O φ := hG.2.2.2.2.2.2.2.1
  have hz' : z ∈ O i i := by rwa [(hA.2.2.1 i).1, hU]
  have hw := (hN.2.1 i i z hz').1
  have hA₀ : IsHoloAtlas 5 U₀ O₀ φ₀ := hObj.1.1.1
  rwa [(hA₀.2.2.1 i).1] at hw

theorem S_h_5_an49_open_calibrated_fibres_v1_v1
    (hClockDual : T_h_5_an49_open_clock_dual_v1)
    (hDual : T_8_1_contact_dual_calibration_v1)
    (hClock : T_6_2_an20_clock1)
    (hEst : T_4_2_hit_estimates)
    (hSpeed : T_4_2_hit_speed)
    (hAff : T_4_2_physical_tractor_affine_at_hit)
    (hTrData : T_4_2_tractor_const_data)
    (hRecog : T_4_3_ray_recognition)
    (h57 : T_5_7_d78_projective_jet_and_root_v1) :
    T_h_5_an49_open_calibrated_fibres_v1 := by
  intro k P a W B p ε hW hB hp hεB Y S S₀ Tclock hComplete hCmp ρX ρ cu hRead
  let Λ := ε * a.label p
  have hNear := hB.1
  have hεW : ε ∈ closedBall (0 : ℂ) W.Tb :=
    closedBall_subset_closedBall hB.2.2.2.1.le hεB
  have hAt := hB.2.2.2.2.2.2.2.2 p hp ε hεB
  have hObj : IsRayObjectT Λ S := hAt.2.2.2.2.2.2.2.2.1
  have hObj₀ : IsRayObjectT Λ (W.ray p ε) :=
    (hW.2.2.2.2.2 p (hNear.2.2 hp) ε hεW).2.2.2.2.2.2.2.2.1
  have hMap := clock_chart_maps P B.D Y (W.ray p ε) S hAt.2.2.2.2.1 hAt.2.2.1 Λ hObj₀
  obtain ⟨g,hg,hEin⟩ := (hRecog Λ K5Chart inferInstance S hObj).1.1
  obtain ⟨V,Tcal,hCal,hV⟩ := (hDual.2.1 Λ K5Chart inferInstance S hObj).1
  have hClockCal : IsContactDualTranslation S V Tclock :=
    hClockDual
      P a W B p ε hW hB hp hεB hComplete hCmp hMap V Tcal hCal
  have hLift := h57.2.2.2.1 Λ K5Chart inferInstance S hObj g hg V Tclock hClockCal
  have hStore := fixed_stored_affine hClock hEst hSpeed hAff hTrData
    P a W B p ε hW hB hp hεB hComplete ρX ρ cu hRead
  obtain ⟨_, _, hChart, _, hGeom, _, hCentral, _⟩ := hAt
  generalize hS : S = S' at hLift hV hClockCal hg ⊢
  rcases S' with ⟨U,O,phi,alpha,c,Q,G,H,I,Ysec,Tr⟩
  have hBS : B.ray p ε = (U,O,phi,alpha,c,Q,G,H,I,Ysec,Tr) := hS
  rw [hBS] at hStore hGeom hCentral
  obtain ⟨V',C,hSub,hVC,hCU,hO',hPhi,hAlpha,hCmul,he,hβ,hQ,hQnear,hObjC,hRecC,hMoves,hShift,hTau⟩ :=
    hLift hV
  have hO : C.O = (fun i j => O i j ∩ C.U i ∩ (phi i j) ⁻¹' C.U j) := by rwa [hCU]
  have hTC : ∀ l w, Tclock l w = (an20ChartUnit Y l w)⁻¹ • Tr l w := by
    intro l w
    change (an20ChartUnit Y l w)⁻¹ • S.2.2.2.2.2.2.2.2.2.2 l w = _
    rw [hS]
  have hAffC := hStore C ⟨hO,hPhi,hCmul,by
    intro i j z hz
    simpa only [hTC] using (hMoves i j z hz).2⟩
  have hVsub : ∀ i, C.U i ⊆ V i := fun i => by rw [hCU]; exact hSub i
  have hMark : ∀ b d q i, AtlasInChart O (Q 0 b d q) i →
      atlasCoord phi (Q 0 b d q) i ∈ C.U i := by
    intro b d q i hi
    rw [hCU]
    exact hVC b d q i hi
  have hForm : ∀ i, ∀ z ∈ U i, alpha i z = k5AlphaCLM z := by
    rcases hW : W.ray p ε with ⟨U₀, O₀, phi₀, alpha₀, c₀, Q₀, G₀, H₀, I₀, Y₀, T₀⟩
    rw [hW, hBS] at hChart
    exact hChart.1
  obtain ⟨hU, _, _, _, _, _, _, hAtlas, _, hStored⟩ := hGeom
  have hIn : ∀ i, C.U i ⊆ U i := fun i => (hVsub i).trans (hClockCal.1.1 i).2
  have hOIn (i j) : C.O i j ⊆ O i j := by
    intro z hz
    rw [hO] at hz
    exact hz.1.1
  have hDarb : h4IsDarbouxCalibratedAffine C := by
    intro i z hz v
    rw [hAlpha, hForm i z (hIn i hz)]
    simp [k5AlphaCLM, p81ContactForm, smul_eq_mul]
  refine ⟨V, C, g, hClockCal, hObjC, hRecC, hg, hEin, hDarb, ?_, hOIn, ?_, ?_,
    ⟨hVsub,hMark,hO,hPhi,hAlpha,hCmul,he,hβ,hQ,hQnear,hMoves,hShift,hTau⟩, hAffC⟩
  · simpa only [hU] using hIn
  · intro i j z hz
    rw [hPhi, hCmul]
    have he := hStored i j z (hOIn i j hz)
    exact ⟨he.1, he.2.1⟩
  · intro i q hq₁ hq₂
    let dir : K5Dir := ![q.1, q.2]
    have hr := hB.2.1.2.1
    have hDir : ‖dir‖ < B.D.directionRadius := by
      refine (pi_norm_lt_iff (by linarith)).mpr fun r => ?_
      fin_cases r
      · exact hq₁.trans_lt hr
      · exact hq₂.trans_lt hr
    obtain ⟨hi, he⟩ := hCentral.2.2.2.2.1 i dir hDir
    change AtlasInChart O (Q 0 i.2 i.1 q) i at hi
    change atlasCoord phi (Q 0 i.2 i.1 q) i = ![0, 0, q.1, 0, q.2] at he
    have hSourceU := (hAtlas.2.1 _ i).2 hi
    have hSelf : AtlasInChart O (Q 0 i.2 i.1 q) (Q 0 i.2 i.1 q).1 := by
      change (Q 0 i.2 i.1 q).2 ∈ O (Q 0 i.2 i.1 q).1 (Q 0 i.2 i.1 q).1
      rw [(hAtlas.2.2.1 _).1]
      exact hSourceU
    have hSource := hMark i.2 i.1 q _ hSelf
    change phi (Q 0 i.2 i.1 q).1 (Q 0 i.2 i.1 q).1 (Q 0 i.2 i.1 q).2 ∈ _ at hSource
    rw [(hAtlas.2.2.1 _).2 _ hSourceU] at hSource
    refine ⟨?_, by rw [hQ, hPhi]; exact he⟩
    rw [hQ]
    change (Q 0 i.2 i.1 q).2 ∈ C.O (Q 0 i.2 i.1 q).1 i
    rw [hO]
    exact ⟨⟨hi, hSource⟩, hMark i.2 i.1 q i hi⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
