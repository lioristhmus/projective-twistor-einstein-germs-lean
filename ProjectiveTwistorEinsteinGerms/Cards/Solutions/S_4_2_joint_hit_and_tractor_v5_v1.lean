module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_joint_hit_and_tractor_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
The transversal inversion argument follows the first part of
`S_h_4c2d_lorentz_hit_joint_holo_v1_v1`. We keep the actual velocity box
and recover the selected time as well as the transition. Thus the very
same branch enters the moving tractor transport and its two chart frames.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private theorem rayTrFrame {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (M : X → Matrix Index Index ℂ) {p : X}
    (h : ∀ a b, AnalyticAt ℂ (fun q => M q a b) p) (l m : Fin 6) :
    AnalyticAt ℂ (fun q => trFrameMat (M q) l m) p := by
  simp only [trFrameMat, Matrix.of_apply, trFrame, trVec]
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_const
  · exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (h _ b).fun_mul analyticAt_const

private theorem rayTrMul {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A B : X → Matrix (Fin 6) (Fin 6) ℂ) {p : X}
    (h : ∀ a b, AnalyticAt ℂ (fun q => A q a b) p)
    (k : ∀ a b, AnalyticAt ℂ (fun q => B q a b) p) (l m : Fin 6) :
    AnalyticAt ℂ (fun q => (A q * B q) l m) p := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum Finset.univ fun b _ => (h l b).fun_mul (k b m)

private theorem rayJoint_eta_det_ne : FixedTangent.metric.det ≠ 0 := by
  have hsq : FixedTangent.metric * FixedTangent.metric = 1 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [FixedTangent.metric, FixedTangent.epsilonLower, Matrix.mul_apply,
        Fin.sum_univ_two, Fintype.sum_prod_type]
  exact (Matrix.isUnit_det_of_right_inverse hsq).ne_zero

private theorem rayJoint_hitBase_mk (d : Bool × Bool) (x : Point) (a b : ℂ)
    (hx : x (p1Hat d.1, p1Hat d.2) = 0) :
    hitBase d ![x (p1Other d.1, p1Hat d.2), x (p1Hat d.1, p1Other d.2),
      x (p1Other d.1, p1Other d.2), a, b] = x := by
  ext ⟨r1, r2⟩; rcases d with ⟨d1, d2⟩
  cases d1 <;> cases d2 <;> fin_cases r1 <;> fin_cases r2 <;>
    simp [hitBase, p1Hat, p1Other]
  all_goals simpa [p1Hat] using hx.symm

private theorem rayJoint_inv_mulVec_an {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q₀ : E} {M : E → Matrix Index Index ℂ} {v : E → Point}
    (hM : ∀ a b, AnalyticAt ℂ (fun q => M q a b) q₀) (hdet : (M q₀).det ≠ 0)
    (hv : AnalyticAt ℂ v q₀) :
    AnalyticAt ℂ (fun q => (M q)⁻¹.mulVec (v q)) q₀ := by
  refine AnalyticAt.pi fun a => ?_
  exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component M hM hdet a b).fun_mul
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).analyticAt _).comp hv)


private theorem rayJoint_implicit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {q₀ : E} {τ₀ c₀ : ℂ} (g_sc : E × ℂ → ℂ)
    (hg_sc_an : AnalyticAt ℂ g_sc (q₀, τ₀)) (hz : g_sc (q₀, τ₀) = 0)
    (hc₀_ne : c₀ ≠ 0) (hd : fderiv ℂ g_sc (q₀, τ₀) (0,1) = c₀) :
    ∃ τ : E → ℂ, AnalyticAt ℂ τ q₀ ∧ τ q₀ = τ₀ ∧
      ∀ᶠ q in 𝓝 q₀, g_sc (q,τ q) = 0 := by
  let Φ : E × ℂ → E × ℂ := fun qt => (qt.1, g_sc qt)
  have hΦ_an : AnalyticAt ℂ Φ (q₀, τ₀) := analyticAt_fst.prod hg_sc_an
  set Lg : (E × ℂ) →L[ℂ] ℂ := fderiv ℂ g_sc (q₀, τ₀)
  have hLg_01 : Lg (0,1) = c₀ := hd
  let Lq : E →L[ℂ] ℂ := Lg.comp (ContinuousLinearMap.inl ℂ E ℂ)
  have hLg_eq : ∀ x : E × ℂ, Lg x = Lq x.1 + x.2 * c₀ := fun ⟨dq, dτ⟩ => by
    have hsplit : (dq, dτ) = ContinuousLinearMap.inl ℂ E ℂ dq + dτ • ((0 : E), (1 : ℂ)) := by
      ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, smul_eq_mul, hLg_01]; rfl
  let eΦ : (E × ℂ) ≃L[ℂ] (E × ℂ) :=
    { toFun := fun x => (x.1, Lq x.1 + x.2 * c₀)
      invFun := fun y => (y.1, c₀⁻¹ * (y.2 - Lq y.1))
      map_add' := fun x y => Prod.ext rfl (by simp [map_add]; ring)
      map_smul' := fun r x => Prod.ext rfl (by simp [map_smul, smul_eq_mul]; ring)
      left_inv := fun ⟨dq, dτ⟩ => Prod.ext rfl (by dsimp only; field_simp [hc₀_ne]; ring)
      right_inv := fun ⟨dq, dy⟩ => Prod.ext rfl (by dsimp only; field_simp [hc₀_ne]; ring)
      continuous_toFun := continuous_fst.prodMk ((Lq.continuous.comp continuous_fst).add
        (continuous_snd.mul continuous_const))
      continuous_invFun := continuous_fst.prodMk (continuous_const.mul
        (continuous_snd.sub (Lq.continuous.comp continuous_fst))) }
  have hΦ_der : HasFDerivAt Φ (eΦ : (E × ℂ) →L[ℂ] (E × ℂ)) (q₀, τ₀) := by
    have h1 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ E ℂ).prod Lg) (q₀, τ₀) :=
      hasFDerivAt_fst.prodMk hg_sc_an.differentiableAt.hasFDerivAt
    have hEqL : (eΦ : (E × ℂ) →L[ℂ] (E × ℂ)) = (ContinuousLinearMap.fst ℂ E ℂ).prod Lg :=
      ContinuousLinearMap.ext fun x => Prod.ext rfl (hLg_eq x).symm
    rwa [hEqL]
  have hStrict : HasStrictFDerivAt Φ (eΦ : (E × ℂ) →L[ℂ] (E × ℂ)) (q₀, τ₀) := by
    simpa only [hΦ_der.fderiv] using hΦ_an.hasStrictFDerivAt
  let e := hStrict.toOpenPartialHomeomorph Φ
  have hsrc : (q₀, τ₀) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have he0 : e (q₀, τ₀) = (q₀, 0) := Prod.ext rfl hz
  have hinv_an : AnalyticAt ℂ e.symm (q₀, 0) := by
    rw [← he0]; exact e.analyticAt_symm' hsrc hΦ_an hStrict.hasFDerivAt.fderiv
  let τ_loc : E → ℂ := fun q => (e.symm (q, 0)).2
  have hτ_an : AnalyticAt ℂ τ_loc q₀ :=
    (analyticAt_snd (p := e.symm (q₀, 0))).comp_of_eq
      (hinv_an.comp_of_eq (analyticAt_id.prod analyticAt_const :
        AnalyticAt ℂ (fun q : E => (q, (0 : ℂ))) q₀) rfl) rfl
  have hτ_0 : τ_loc q₀ = τ₀ := by
    have := e.left_inv hsrc; rw [he0] at this; exact congrArg Prod.snd this
  have hτ_zero_ev : ∀ᶠ q in 𝓝 q₀, g_sc (q, τ_loc q) = 0 := by
    have htgt : ∀ᶠ q : E in 𝓝 q₀, (q, (0 : ℂ)) ∈ e.target :=
      (show ContinuousAt (fun q : E => (q, (0 : ℂ))) q₀ from
        continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
        (by rw [← he0]; exact e.open_target.mem_nhds (e.map_source hsrc))
    filter_upwards [htgt] with q hq
    have hrt : Φ (e.symm (q, 0)) = (q, 0) := e.right_inv hq
    have h1 : (e.symm (q, 0)).1 = q := congrArg Prod.fst hrt
    have h2 : g_sc (e.symm (q, 0)) = 0 := congrArg Prod.snd hrt
    have heq : (q, τ_loc q) = e.symm (q, 0) := Prod.ext h1.symm rfl
    rwa [heq]
  exact ⟨τ_loc, hτ_an, hτ_0, hτ_zero_ev⟩

private theorem rayJoint_round (d : Bool × Bool) (w'₀ : Fin 5 → ℂ)
    (s₀ : ℂ) (hs0_ne : s₀ ≠ 0) (x u : Point)
    (hx_0 : x = hitBase d w'₀) (hu_0 : u = s₀ • nullDir d (hitDir w'₀))
    (hu0_hat : u (p1Hat d.1, p1Hat d.2) = s₀) :
    ![x (p1Other d.1, p1Hat d.2), x (p1Hat d.1, p1Other d.2),
      x (p1Other d.1, p1Other d.2),
      u (p1Other d.1, p1Hat d.2) / u (p1Hat d.1, p1Hat d.2),
      u (p1Hat d.1, p1Other d.2) / u (p1Hat d.1, p1Hat d.2)] = w'₀ := by
    have hnd_1 : nullDir d (hitDir w'₀) (p1Other d.1, p1Hat d.2) = w'₀ 3 := by
      have hne : p1Other d.1 ≠ p1Hat d.1 := by cases d.1 <;> decide
      simp [nullDir, hitDir, p1Spinor, hne]
    have hnd_2 : nullDir d (hitDir w'₀) (p1Hat d.1, p1Other d.2) = w'₀ 4 := by
      have hne : p1Other d.2 ≠ p1Hat d.2 := by cases d.2 <;> decide
      simp [nullDir, hitDir, p1Spinor, hne]
    ext j; fin_cases j
    · rw [hx_0]
      rcases d with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> simp [hitBase, p1Hat, p1Other]
    · rw [hx_0]
      rcases d with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> simp [hitBase, p1Hat, p1Other]
    · rw [hx_0]
      rcases d with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> simp [hitBase, p1Hat, p1Other]
    · change u (p1Other d.1, p1Hat d.2) / u (p1Hat d.1, p1Hat d.2) = w'₀ 3
      rw [hu0_hat, hu_0, Pi.smul_apply, smul_eq_mul, hnd_1]; field_simp [hs0_ne]
    · change u (p1Hat d.1, p1Other d.2) / u (p1Hat d.1, p1Hat d.2) = w'₀ 4
      rw [hu0_hat, hu_0, Pi.smul_apply, smul_eq_mul, hnd_2]; field_simp [hs0_ne]

private theorem rayJoint_chosen (hHitUniq : T_4_2_hit_unique)
    {ι : Type} (e : ι ≃ Bool × Bool) (i j : ι)
    {g F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T : ℝ} (hH : IsHitFlowData g F γ ρ R K T)
    {w w' : Fin 5 → ℂ} {s τ : ℂ} (hw : w ∈ canonChart R (e i))
    (hw' : w' ∈ canonChart R (e j))
    (hh : canonHitAt F γ T (hitBase (e i) w) (canonDir F (e i) w) (e j) w' s τ) :
    let φ := hitTransition F γ T R e
    φ i j w = w' ∧ hitTime F γ T e φ i j w = τ := by
  intro φ
  have hEx : ∃ z : Fin 5 → ℂ, z ∈ canonChart R (e j) ∧
      ∃ σ t, canonHitAt F γ T (hitBase (e i) w) (canonDir F (e i) w) (e j) z σ t :=
    ⟨w', hw', s, τ, hh⟩
  obtain ⟨hz, s', t', hz'⟩ := Classical.epsilon_spec hEx
  have heq : φ i j w = w' :=
    (hHitUniq g F γ ρ R K T R T hH le_rfl le_rfl (e i) (e j) w _ w' s' s t' τ
      hw hz hw' hz' hh).1
  refine ⟨heq, ?_⟩
  unfold hitTime
  rw [heq]
  have hτEx : ∃ t σ, canonHitAt F γ T (hitBase (e i) w) (canonDir F (e i) w) (e j) w' σ t :=
    ⟨τ, s, hh⟩
  obtain ⟨σ, hs⟩ := Classical.epsilon_spec hτEx
  exact (hHitUniq g F γ ρ R K T R T hH le_rfl le_rfl (e i) (e j) w w' w' σ s _ τ
    hw hw' hw' hs hh).2.2

set_option maxHeartbeats 400000 in
private theorem rayJoint_raw
    (hHitUniq : T_4_2_hit_unique)
    (hEst : T_4_2_hit_estimates)
    (hNull : T_4_2_null_readout) :
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {Ω : Set X} {ρ R K T : ℝ}
    (g F : X × Point → Matrix Index Index ℂ)
    (γ : X × (Point × Point × ℂ) → Point),
    IsOpen Ω →
    (∀ a b, AnalyticOnNhd ℂ (fun q => F q a b) (Ω ×ˢ ball 0 R)) →
    AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T) →
    (∀ p ∈ Ω, IsHitFlowData (fun x => g (p,x)) (fun x => F (p,x))
      (fun x v t => γ (p,x,v,t)) ρ R K T) →
    ∀ {ι : Type} (e : ι ≃ Bool × Bool) (i j : ι) (p : X), p ∈ Ω →
    ∀ (w : Fin 5 → ℂ),
    let E := fun q x => F (q,x)
    let G := fun q x v t => γ (q,x,v,t)
    let O := fun q => hitOverlap (E q) (G q) T R (e i) (e j)
    let φ := fun q => hitTransition (E q) (G q) T R e
    w ∈ O p →
    (∀ᶠ y : X × (Fin 5 → ℂ) in 𝓝 (p,w), y.2 ∈ O y.1) ∧
    AnalyticAt ℂ (fun y : X × (Fin 5 → ℂ) => φ y.1 i j y.2) (p,w) ∧
    AnalyticAt ℂ (fun y : X × (Fin 5 → ℂ) =>
      hitTime (E y.1) (G y.1) T e (φ y.1) i j y.2) (p,w) ∧
    φ p i j w ∈ canonChart R (e j) ∧
    ‖hitTime (E p) (G p) T e (φ p) i j w‖ < T ∧
    AnalyticAt ℂ (fun y : X × (Fin 5 → ℂ) => canonDir (E y.1) (e i) y.2) (p,w) := by
  intro X _ _ _ Ω_cov ρ_N r_N K Tm_N gN F_N γ_N hΩ_open hF_an hγ_an hHit
    ι e₀ i j p₀ hp₀ w₀ E₀ G₀ O₀ φ₀ hov0
  let c := e₀ i
  let d := e₀ j
  let r_t := r_N
  have hr_t_le : r_t ≤ r_N := le_rfl
  have hHit0 := hHit p₀ hp₀
  obtain ⟨hw0_can, w'₀, hw'0_can, s₀, τ₀, hhit0⟩ := hov0
  have he := hEst _ _ _ _ _ _ _ hHit0
  have hk0_ltK := (he.1 c w₀ hw0_can.1 hw0_can.2.1 hw0_can.2.2).2.2
  have hs0_ne : s₀ ≠ 0 := by
    have hl := (he.2.2 _ _ le_rfl le_rfl c d w₀ w'₀ s₀ τ₀ hw0_can hw'0_can hhit0).2.1
    intro h
    rw [h, norm_zero] at hl
    norm_num at hl
  set c₀ : ℂ := s₀ * canonDir (fun x => F_N (p₀, x)) d w'₀ (p1Hat d.1, p1Hat d.2)
  have hc₀_ne : c₀ ≠ 0 := by
    refine mul_ne_zero hs0_ne fun h0 => ?_
    have h := (he.1 d w'₀ hw'0_can.1 hw'0_can.2.1 hw'0_can.2.2).2.1
    rw [h0, zero_sub, norm_neg, norm_one] at h
    norm_num at h
  let E := X × (Fin 5 → ℂ)
  let q₀ : E := (p₀, w₀)
  have hhb_an : ∀ (e : Bool × Bool) (w : Fin 5 → ℂ), AnalyticAt ℂ (hitBase e) w := by
    intro e w
    refine AnalyticAt.pi fun q => ?_
    unfold hitBase
    split_ifs
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt w
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticAt w
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt w
  have hnd_an : ∀ (e : Bool × Bool) (w : Fin 5 → ℂ) (q : Index),
      AnalyticAt ℂ (fun u : Fin 5 → ℂ => nullDir e (hitDir u) q) w := by
    intro e w q
    have hsp : ∀ (a : Bool) (idx : Fin 5) (s : SpinIndex),
        AnalyticAt ℂ (fun u : Fin 5 → ℂ => p1Spinor a (u idx) s) w := by
      intro a idx s; unfold p1Spinor; split_ifs
      · exact analyticAt_const
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) idx).analyticAt w
    exact (hsp e.1 3 q.1).mul (hsp e.2 4 q.2)
  have hhb_q : AnalyticAt ℂ (fun q : E => hitBase c q.2) q₀ :=
    (hhb_an c w₀).comp (analyticAt_snd (p := q₀))
  have hnd_q : ∀ b : Index, AnalyticAt ℂ (fun q : E => nullDir c (hitDir q.2) b) q₀ := fun b =>
    (hnd_an c w₀ b).comp (analyticAt_snd (p := q₀))
  let cd : E → Point := fun q => canonDir (fun x => F_N (q.1, x)) c q.2
  have hcd_an : AnalyticAt ℂ cd q₀ := by
    refine AnalyticAt.pi fun a => ?_
    simp only [canonDir, Matrix.mulVec, dotProduct]
    refine Finset.analyticAt_fun_sum Finset.univ fun b _ => AnalyticAt.fun_mul ?_ (hnd_q b)
    exact (hF_an a b (p₀, hitBase c w₀)
      ⟨hp₀, mem_ball_zero_iff.mpr (lt_of_lt_of_le hw0_can.1 hr_t_le)⟩).comp_of_eq
      ((analyticAt_fst (p := q₀)).prod hhb_q) rfl
  let toFlow : E × ℂ → X × (Point × Point × ℂ) :=
    fun qt => (qt.1.1, hitBase c qt.1.2, cd qt.1, qt.2)
  have htoFlow_an : AnalyticAt ℂ toFlow (q₀, τ₀) := by
    have h1 : AnalyticAt ℂ (fun qt : E × ℂ => qt.1.1) (q₀, τ₀) :=
      (analyticAt_fst (p := q₀)).comp_of_eq (analyticAt_fst (p := (q₀, τ₀))) rfl
    have h2 : AnalyticAt ℂ (fun qt : E × ℂ => hitBase c qt.1.2) (q₀, τ₀) :=
      hhb_q.comp_of_eq (analyticAt_fst (p := (q₀, τ₀))) rfl
    have h3 : AnalyticAt ℂ (fun qt : E × ℂ => cd qt.1) (q₀, τ₀) :=
      hcd_an.comp_of_eq (analyticAt_fst (p := (q₀, τ₀))) rfl
    exact h1.prod (h2.prod (h3.prod (analyticAt_snd (p := (q₀, τ₀)))))
  have htoFlow_mem : toFlow (q₀, τ₀) ∈ Ω_cov ×ˢ flowDom r_N K Tm_N :=
    ⟨hp₀, lt_of_lt_of_le hw0_can.1 hr_t_le, hk0_ltK, hhit0.1⟩
  let g_sc : E × ℂ → ℂ := fun qt => γ_N (toFlow qt) (p1Hat d.1, p1Hat d.2)
  have hg_sc_an : AnalyticAt ℂ g_sc (q₀, τ₀) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (p1Hat d.1, p1Hat d.2)).analyticAt _).comp
      ((hγ_an _ htoFlow_mem).comp htoFlow_an)
  set Lg : (E × ℂ) →L[ℂ] ℂ := fderiv ℂ g_sc (q₀, τ₀)
  have hLg_01 : Lg (0, 1) = c₀ := by
    have hpath : HasDerivAt (Prod.mk q₀) ((0 : E), (1 : ℂ)) τ₀ :=
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) q₀ τ₀).hasDerivAt
    have hcomp := hg_sc_an.differentiableAt.hasFDerivAt.comp_hasDerivAt τ₀ hpath
    have hderiv_g : deriv (fun t : ℂ => g_sc (q₀, t)) τ₀ = Lg (0, 1) := hcomp.deriv
    have hγ_t : HasDerivAt (fun t : ℂ => γ_N (p₀, hitBase c w₀, cd q₀, t))
        (s₀ • canonDir (fun x => F_N (p₀, x)) d w'₀) τ₀ := by
      have hdiff : DifferentiableAt ℂ (fun t : ℂ => γ_N (p₀, hitBase c w₀, cd q₀, t)) τ₀ :=
        (hγ_an _ htoFlow_mem).differentiableAt.comp τ₀
          ((differentiableAt_const p₀).prodMk
            ((differentiableAt_const (hitBase c w₀)).prodMk
              ((differentiableAt_const (cd q₀)).prodMk differentiableAt_id)))
      rw [← hhit0.2.2]
      exact hdiff.hasDerivAt
    have hproj : HasDerivAt (fun t : ℂ => γ_N (p₀, hitBase c w₀, cd q₀, t) (p1Hat d.1, p1Hat d.2))
        (s₀ * canonDir (fun x => F_N (p₀, x)) d w'₀ (p1Hat d.1, p1Hat d.2)) τ₀ := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] using
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Hat d.1, p1Hat d.2)).hasFDerivAt.comp_hasDerivAt τ₀ hγ_t)
    rw [← hderiv_g]
    exact hproj.deriv
  have hz0 : g_sc (q₀,τ₀) = 0 := by
    change γ_N (p₀, hitBase c w₀, canonDir (fun x => F_N (p₀, x)) c w₀, τ₀) (p1Hat d.1, p1Hat d.2) = 0
    have hhit_eq : γ_N (p₀, hitBase c w₀, canonDir (fun x => F_N (p₀, x)) c w₀, τ₀) = hitBase d w'₀ :=
      hhit0.2.1
    rw [hhit_eq]; simp [hitBase]
  let : CompleteSpace X := FiniteDimensional.complete ℂ X
  obtain ⟨τ_loc,hτ_an,hτ_0,hτ_zero_ev⟩ := rayJoint_implicit g_sc hg_sc_an hz0 hc₀_ne hLg_01
  let x_loc : E → Point := fun q => γ_N (toFlow (q, τ_loc q))
  let v_loc : E → Point := fun q =>
    fderiv ℂ γ_N (toFlow (q, τ_loc q)) (0, 0, 0, (1 : ℂ))
  have htoFlow_τ_an : AnalyticAt ℂ (fun q => toFlow (q, τ_loc q)) q₀ :=
    htoFlow_an.comp_of_eq (analyticAt_id.prod hτ_an) (Prod.ext rfl hτ_0)
  have hx_an : AnalyticAt ℂ x_loc q₀ :=
    (hγ_an _ htoFlow_mem).comp_of_eq htoFlow_τ_an (by simp [hτ_0])
  have hv_an : AnalyticAt ℂ v_loc q₀ := by
    have hfd_an : AnalyticAt ℂ (fun q => fderiv ℂ γ_N (toFlow (q, τ_loc q))) q₀ :=
      ((hγ_an _ htoFlow_mem).fderiv).comp_of_eq htoFlow_τ_an (by simp [hτ_0])
    have hev : AnalyticAt ℂ (fun L : (X × Point × Point × ℂ) →L[ℂ] Point =>
        L (0, 0, 0, (1 : ℂ))) (fderiv ℂ γ_N (toFlow (q₀, τ₀))) :=
      (ContinuousLinearMap.apply ℂ Point ((0 : X), (0 : Point), (0 : Point), (1 : ℂ))).analyticAt _
    exact hev.comp_of_eq hfd_an (by simp [hτ_0])
  have hx_0 : x_loc q₀ = hitBase d w'₀ := by
    simp only [x_loc, toFlow, hτ_0]; exact hhit0.2.1
  have hv_eq_deriv : ∀ᶠ q in 𝓝 q₀,
      v_loc q = deriv (fun t : ℂ => γ_N (q.1, hitBase c q.2, cd q, t)) (τ_loc q) := by
    have hfd_open : IsOpen (Ω_cov ×ˢ flowDom r_N K Tm_N) :=
      hΩ_open.prod ((isOpen_lt continuous_norm continuous_const).prod
        ((isOpen_lt continuous_norm continuous_const).prod (isOpen_lt continuous_norm continuous_const)))
    filter_upwards [htoFlow_τ_an.continuousAt.preimage_mem_nhds
      (hfd_open.mem_nhds (by simpa [hτ_0] using htoFlow_mem))] with q hq
    have hγd := (hγ_an _ hq).differentiableAt.hasFDerivAt
    have hpath : HasDerivAt (fun t : ℂ => (q.1, hitBase c q.2, cd q, t)) (0, 0, 0, (1 : ℂ)) (τ_loc q) :=
      (hasDerivAt_const (τ_loc q) q.1).prodMk
        ((hasDerivAt_const (τ_loc q) (hitBase c q.2)).prodMk
          ((hasDerivAt_const (τ_loc q) (cd q)).prodMk (hasDerivAt_id (τ_loc q))))
    exact (hγd.comp_hasDerivAt (τ_loc q) hpath).deriv.symm
  have hv_0 : v_loc q₀ = s₀ • canonDir (fun x => F_N (p₀, x)) d w'₀ := by
    rw [hv_eq_deriv.self_of_nhds, hτ_0]; exact hhit0.2.2
  have hFdet_x0 : (F_N (p₀, x_loc q₀)).det ≠ 0 := by
    have hF_orth := (hHit0.2.2.2.2.2.1.2 (x_loc q₀)
      (mem_ball_zero_iff.mpr (by rw [hx_0]; exact lt_of_lt_of_le hw'0_can.1 hr_t_le))).2.1
    intro h0
    have hdet := congrArg Matrix.det hF_orth
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
    exact rayJoint_eta_det_ne hdet.symm
  let u_loc : E → Point := fun q => (F_N (q.1, x_loc q))⁻¹.mulVec (v_loc q)
  have hu_an : AnalyticAt ℂ u_loc q₀ := by
    have hFx_an : ∀ a b : Index, AnalyticAt ℂ (fun q => F_N (q.1, x_loc q) a b) q₀ := fun a b =>
      (hF_an a b (p₀, x_loc q₀) ⟨hp₀, mem_ball_zero_iff.mpr
        (by rw [hx_0]; exact lt_of_lt_of_le hw'0_can.1 hr_t_le)⟩).comp_of_eq
        (analyticAt_fst.prod hx_an) rfl
    exact rayJoint_inv_mulVec_an hFx_an hFdet_x0 hv_an
  have hu_0 : u_loc q₀ = s₀ • nullDir d (hitDir w'₀) := by
    simp only [u_loc, hv_0, hx_0, canonDir, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rwa [← hx_0])), Matrix.one_mulVec]
  have hu0_hat : u_loc q₀ (p1Hat d.1, p1Hat d.2) = s₀ := by
    rw [hu_0]; simp [nullDir, p1Spinor]
  let w_loc : E → Fin 5 → ℂ := fun q =>
    ![x_loc q (p1Other d.1, p1Hat d.2), x_loc q (p1Hat d.1, p1Other d.2),
      x_loc q (p1Other d.1, p1Other d.2),
      u_loc q (p1Other d.1, p1Hat d.2) / u_loc q (p1Hat d.1, p1Hat d.2),
      u_loc q (p1Hat d.1, p1Other d.2) / u_loc q (p1Hat d.1, p1Hat d.2)]
  have hw_loc_an : AnalyticAt ℂ w_loc q₀ := by
    refine AnalyticAt.pi fun j => ?_
    have hxp : ∀ r : Index, AnalyticAt ℂ (fun q => x_loc q r) q₀ := fun r =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) r).analyticAt _).comp hx_an
    have hup : ∀ r : Index, AnalyticAt ℂ (fun q => u_loc q r) q₀ := fun r =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) r).analyticAt _).comp hu_an
    have hne : u_loc q₀ (p1Hat d.1, p1Hat d.2) ≠ 0 := by rw [hu0_hat]; exact hs0_ne
    fin_cases j
    · exact hxp _
    · exact hxp _
    · exact hxp _
    · exact (hup _).div (hup _) hne
    · exact (hup _).div (hup _) hne
  have hw_loc_0 : w_loc q₀ = w'₀ :=
    rayJoint_round d w'₀ s₀ hs0_ne _ _ hx_0 hu_0 hu0_hat
  have hcan_open : ∀ e : Bool × Bool, IsOpen (canonChart r_t e) := fun e => by
    have hhb_cont : Continuous (hitBase e) := by
      refine continuous_pi fun q => ?_; unfold hitBase; split_ifs <;> fun_prop
    exact (isOpen_lt (continuous_norm.comp hhb_cont) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))
  have hGood_ev : ∀ᶠ q : E in 𝓝 q₀,
      q.1 ∈ Ω_cov ∧ q.2 ∈ canonChart r_t c ∧ w_loc q ∈ canonChart r_t d ∧
      ‖τ_loc q‖ < Tm_N ∧ u_loc q (p1Hat d.1, p1Hat d.2) ≠ 0 ∧
      g_sc (q, τ_loc q) = 0 ∧
      v_loc q = deriv (fun t : ℂ => γ_N (q.1, hitBase c q.2, cd q, t)) (τ_loc q) ∧
      ‖x_loc q‖ < r_t := by
    have h1 : ∀ᶠ q : E in 𝓝 q₀, q.1 ∈ Ω_cov :=
      continuous_fst.continuousAt.preimage_mem_nhds (hΩ_open.mem_nhds hp₀)
    have h2 : ∀ᶠ q : E in 𝓝 q₀, q.2 ∈ canonChart r_t c :=
      continuous_snd.continuousAt.preimage_mem_nhds ((hcan_open c).mem_nhds hw0_can)
    have h3 : ∀ᶠ q : E in 𝓝 q₀, w_loc q ∈ canonChart r_t d :=
      hw_loc_an.continuousAt.preimage_mem_nhds (by rw [hw_loc_0]; exact (hcan_open d).mem_nhds hw'0_can)
    have h4 : ∀ᶠ q : E in 𝓝 q₀, ‖τ_loc q‖ < Tm_N :=
      (continuous_norm.continuousAt.comp hτ_an.continuousAt).preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by dsimp only [Function.comp_def]; rw [hτ_0]; exact hhit0.1))
    have h5 : ∀ᶠ q : E in 𝓝 q₀, u_loc q (p1Hat d.1, p1Hat d.2) ≠ 0 :=
      (((continuous_apply (p1Hat d.1, p1Hat d.2)).continuousAt.comp hu_an.continuousAt).eventually_ne
        (by dsimp only [Function.comp_def]; rw [hu0_hat]; exact hs0_ne))
    have h6 : ∀ᶠ q : E in 𝓝 q₀, ‖x_loc q‖ < r_t :=
      (continuous_norm.continuousAt.comp hx_an.continuousAt).preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by dsimp only [Function.comp_def]; rw [hx_0]; exact hw'0_can.1))
    filter_upwards [h1, h2, h3, h4, h5, hτ_zero_ev, hv_eq_deriv, h6] with q h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hHit_ev : ∀ᶠ q : E in 𝓝 q₀,
      q.2 ∈ hitOverlap (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_t c d ∧
      hitTransition (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_t
        e₀ i j q.2 = w_loc q ∧
      hitTime (E₀ q.1) (G₀ q.1) Tm_N e₀ (φ₀ q.1) i j q.2 = τ_loc q := by
    filter_upwards [hGood_ev] with q ⟨hqΩ, hqcan, hwl_can, hτ_lt, hu_ne, hgz, hveq, hxl_lt⟩
    have hHitq := hHit q.1 hqΩ
    have hhb_wl : hitBase d (w_loc q) = x_loc q :=
      rayJoint_hitBase_mk d (x_loc q) _ _ hgz
    have hFdet_x : (F_N (q.1, x_loc q)).det ≠ 0 := by
      have hF_orth := (hHitq.2.2.2.2.2.1.2 (x_loc q)
        (mem_ball_zero_iff.mpr (lt_of_lt_of_le hxl_lt hr_t_le))).2.1
      intro h0
      have hdet := congrArg Matrix.det hF_orth
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
      exact rayJoint_eta_det_ne hdet.symm
    have hFu : (F_N (q.1, x_loc q)).mulVec (u_loc q) = v_loc q := by
      simp only [u_loc, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hFdet_x), Matrix.one_mulVec]
    have hu_null : metricPair FixedTangent.metric (u_loc q) (u_loc q) = 0 := by
      have hF_x := (hHitq.2.2.2.2.2.1.2 (x_loc q)
        (mem_ball_zero_iff.mpr (lt_of_lt_of_le hxl_lt hr_t_le))).2.1
      have hF_hb := (hHitq.2.2.2.2.2.1.2 (hitBase c q.2)
        (mem_ball_zero_iff.mpr (lt_of_lt_of_le hqcan.1 hr_t_le))).2.1
      have hcd_ltK : ‖cd q‖ < K := hHitq.2.2.2.2.2.2.2.1 c (hitBase c q.2) (hitDir q.2)
        (lt_of_lt_of_le hqcan.1 hr_t_le) hqcan.2.1 hqcan.2.2
      have hcons := (hHitq.2.2.2.2.2.2.2.2.2.2.2.1 (hitBase c q.2) (cd q) (τ_loc q)
        (lt_of_lt_of_le hqcan.1 hr_t_le) hcd_ltK hτ_lt).2
      have hηnull := hNull.1 c (hitDir q.2)
      have hstep1 : metricPair FixedTangent.metric (u_loc q) (u_loc q) =
          metricPair (gN (q.1, x_loc q)) (v_loc q) (v_loc q) := by
        rw [← hF_x, ← hFu]; unfold metricPair
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      have hstep2 : metricPair (gN (q.1, hitBase c q.2)) (cd q) (cd q) = 0 := by
        rw [← hηnull, ← hF_hb]; unfold cd canonDir metricPair
        conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hstep1, hveq]
      exact hcons.trans hstep2
    have hhit_q : canonHitAt (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N
        (hitBase c q.2) (canonDir (fun x => F_N (q.1, x)) c q.2) d (w_loc q)
        (u_loc q (p1Hat d.1, p1Hat d.2)) (τ_loc q) := by
      refine ⟨hτ_lt, hhb_wl.symm, ?_⟩
      rw [← hveq, ← hFu, canonDir, hhb_wl, ← Matrix.mulVec_smul]
      congr 1; ext r
      exact congrFun (hNull.2 d (u_loc q) hu_null hu_ne) r
    have hov_q : q.2 ∈ hitOverlap (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_t c d :=
      ⟨hqcan, w_loc q, hwl_can, u_loc q (p1Hat d.1, p1Hat d.2), τ_loc q, hhit_q⟩
    refine ⟨hov_q, ?_⟩
    exact rayJoint_chosen hHitUniq e₀ i j hHitq hqcan hwl_can hhit_q
  have hφ : AnalyticAt ℂ (fun q : E => φ₀ q.1 i j q.2) q₀ :=
    hw_loc_an.congr (hHit_ev.mono fun _ hq => hq.2.1.symm)
  have hτ : AnalyticAt ℂ (fun q : E => hitTime (E₀ q.1) (G₀ q.1) Tm_N e₀ (φ₀ q.1) i j q.2) q₀ :=
    hτ_an.congr (hHit_ev.mono fun _ hq => hq.2.2.symm)
  have hwφ : φ₀ p₀ i j w₀ = w'₀ := hHit_ev.self_of_nhds.2.1.trans hw_loc_0
  have hτe : hitTime (E₀ p₀) (G₀ p₀) Tm_N e₀ (φ₀ p₀) i j w₀ = τ₀ :=
    hHit_ev.self_of_nhds.2.2.trans hτ_0
  exact ⟨hHit_ev.mono fun _ hq => hq.1, hφ, hτ, hwφ.symm ▸ hw'0_can,
    by rw [hτe]; exact hhit0.1, hcd_an⟩

private theorem rayTrPackage {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (R L : X → Matrix Index Index ℂ) (B : X → Matrix (Fin 6) (Fin 6) ℂ)
    {q₀ : X}
    (hrA : ∀ a b, AnalyticAt ℂ (fun q => R q a b) q₀)
    (hlA : ∀ a b, AnalyticAt ℂ (fun q => L q a b) q₀)
    (hBa : ∀ a b, AnalyticAt ℂ (fun q => B q a b) q₀)
    (hdet : (trFrameMat (R q₀)).det ≠ 0) :
    ∀ l m, AnalyticAt ℂ (fun q =>
      ((trFrameMat (R q))⁻¹ * B q * trFrameMat (L q)) l m) q₀ := by
  let M := fun q => trFrameMat (R q)
  have hinv := AnalyticMatrixInverse.analyticAt_inverse_component M
    (rayTrFrame R hrA) hdet
  exact rayTrMul (fun q => (M q)⁻¹ * B q) (fun q => trFrameMat (L q))
    (rayTrMul (fun q => (M q)⁻¹) B hinv hBa) (rayTrFrame L hlA)

set_option maxHeartbeats 400000 in
theorem S_4_2_joint_hit_and_tractor_v5_v1
    (hHitUniq : T_4_2_hit_unique)
    (hEst : T_4_2_hit_estimates)
    (hNull : T_4_2_null_readout)
    (hFrame : T_4_2_tractor_frame_matrix) :
    T_4_2_joint_hit_and_tractor_v5 := by
  intro X _ _ _ Ω_cov ρ_N r_N K Tm_N gN F_N γ_N A hΩ_open hF_an hγ_an hA hHit
    ι e₀ i j p₀ hp₀ w₀ E₀ G₀ P₀ O₀ φ₀ hov0
  let c := e₀ i
  let d := e₀ j
  obtain ⟨hop,hφ,hτ,hwφ,htau,hcd_an⟩ :=
    rayJoint_raw hHitUniq hEst hNull gN F_N γ_N hΩ_open hF_an hγ_an hHit e₀ i j p₀ hp₀ w₀ hov0
  have hw0_can : w₀ ∈ canonChart r_N c := hov0.1
  have hHit0 := hHit p₀ hp₀
  have he := hEst _ _ _ _ _ _ _ hHit0
  have hk0_ltK := (he.1 c w₀ hw0_can.1 hw0_can.2.1 hw0_can.2.2).2.2
  let E := X × (Fin 5 → ℂ)
  let q₀ : E := (p₀, w₀)
  have hhb_an : ∀ (e : Bool × Bool) (w : Fin 5 → ℂ), AnalyticAt ℂ (hitBase e) w := by
    intro e w
    refine AnalyticAt.pi fun q => ?_
    unfold hitBase
    split_ifs
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt w
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticAt w
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt w
  have hhb_q : AnalyticAt ℂ (fun q : E => hitBase c q.2) q₀ :=
    (hhb_an c w₀).comp (analyticAt_snd (p := q₀))
  let cd : E → Point := fun q => canonDir (fun x => F_N (q.1, x)) c q.2
  refine ⟨hop, hφ, hτ, ?_⟩
  let R := fun q : E => F_N (q.1, hitBase d (φ₀ q.1 i j q.2))
  let L := fun q : E => F_N (q.1, hitBase c q.2)
  let τ := fun q : E => hitTime (E₀ q.1) (G₀ q.1) Tm_N e₀ (φ₀ q.1) i j q.2
  let B := fun q : E => A (q.1, hitBase c q.2, cd q, τ q)
  have hr : hitBase d (φ₀ p₀ i j w₀) ∈ ball (0 : Point) r_N :=
    mem_ball_zero_iff.mpr hwφ.1
  have hrA (a b : Index) : AnalyticAt ℂ (fun q => R q a b) q₀ :=
    (hF_an a b (p₀,hitBase d (φ₀ p₀ i j w₀)) ⟨hp₀, hr⟩).comp_of_eq
      ((analyticAt_fst (p := q₀)).prod ((hhb_an d _).comp hφ)) rfl
  have hlA (a b : Index) : AnalyticAt ℂ (fun q => L q a b) q₀ :=
    (hF_an a b (p₀, hitBase c w₀) ⟨hp₀, mem_ball_zero_iff.mpr hw0_can.1⟩).comp_of_eq
      ((analyticAt_fst (p := q₀)).prod hhb_q) rfl
  have hdet : (trFrameMat (R q₀)).det ≠ 0 :=
    (hFrame _ (R q₀) (hHit0.2.2.2.2.2.1.2 _ hr).2.1).2
  have hBa (a b : Fin 6) : AnalyticAt ℂ (fun q => B q a b) q₀ := by
    have hmem : (p₀, hitBase c w₀, cd q₀, τ q₀) ∈ Ω_cov ×ˢ flowDom r_N K Tm_N :=
      ⟨hp₀, hw0_can.1, hk0_ltK, htau⟩
    exact (hA a b _ hmem).comp_of_eq
      ((analyticAt_fst (p := q₀)).prod (hhb_q.prod (hcd_an.prod hτ))) rfl
  intro l m
  unfold tractorTransition
  exact rayTrPackage R L B (q₀ := q₀) hrA hlA hBa hdet l m

end ProjectiveTwistorEinsteinGerms.Cards
