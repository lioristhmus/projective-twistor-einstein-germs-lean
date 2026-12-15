module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_independent_sky_central_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b1_darboux_refinement_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_parameter_inverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology Matrix

private theorem product_ball_at {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {x : E} {y : F} {D : Set (E × F)} (hD : D ∈ 𝓝 (x,y)) :
    ∃ r > 0, ball x r ×ˢ ball y r ⊆ D := by
  obtain ⟨r,hr,hrD⟩ := Metric.mem_nhds_iff.mp hD
  exact ⟨r,hr,fun p hp => hrD (by rw [← ball_prod_same]; exact hp)⟩

private theorem h2_p9_inverse (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (funext i; fin_cases i <;> rfl)

private theorem p9_h2_inverse (x : P9Pt) : h2ToP9Pt (p9ToH2Pt x) = x := by
  funext i; fin_cases i <;> rfl

private theorem pair_angles (u : H3ModQ) : (![u 0,u 1] : H3ModQ) = u := by
  funext i; fin_cases i <;> rfl

private theorem phase_contact (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem h2_to_p9_continuous : Continuous h2ToP9Pt := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)

private theorem translate_phase (a x : H2ContactPt) (t : ℂ) :
    h2ContactTransPhase a (f1ContactToPhase (h2ToP9Pt x) t) =
      f1ContactToPhase (h2ToP9Pt (h2ContactTrans a x)) t := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [h2ContactTransPhase, h2ContactTransBase, f1ContactToPhase, h2ToP9Pt, h2ContactTrans]
  · fin_cases i <;> simp [h2ContactTransPhase, f1ContactToPhase, h2ToP9Pt, h2ContactTrans] <;> ring

private def zero_sky (u₀ u : H3ModQ) : H2ContactPt := (0,u-u₀,0)

private theorem zero_sky_analytic (u₀ u : H3ModQ) : AnalyticAt ℂ (zero_sky u₀) u :=
  analyticAt_const.prod ((analyticAt_id.sub analyticAt_const).prod analyticAt_const)

private theorem zero_sky_center (u₀ : H3ModQ) : zero_sky u₀ u₀ = 0 := by simp [zero_sky]

/-- Read the same constructive straightening on the zero section at scale one. -/
private theorem read_zero_section {ι : Type} (C : CalibratedAffineTuple ι)
    {W : Set MPt} {V : Set H3ModQ} {rZ rTheta r : ℝ} (hrZ : 0 < rZ) (hrTheta : 0 < rTheta)
    (S : MPt → H2ContactPt → H2ContactPt) (c : MPt → H2ContactPt → ℂ)
    (b₁ b₂ : Bool) (u₀ : H3ModQ) (i : ι)
    (a₀ : H2ContactPt) (ha₀ : a₀ = (0, ![-u₀ 0,-u₀ 1], ![0,0]))
    (hTube : ∀ q ∈ h3Tube V rZ rTheta, h2ContactTransPhase a₀ q ∈ h2ConicTube 0 r)
    (hSky : ∀ x ∈ W, ∀ q ∈ h3Tube V rZ rTheta ∩ h3Lambda0Set,
      ∃ t' : ℂ, t' ≠ 0 ∧
        f1ContactSymplect (fun y => h2ToP9Pt (S x (h2ContactTrans a₀ (p9ToH2Pt y))))
          (fun y => c x (h2ContactTrans a₀ (p9ToH2Pt y))) q =
        f1ContactToPhase (atlasCoord C.phi (C.Q x b₁ b₂ (h3BaseQ q 0,h3BaseQ q 1)) i) t') :
    (∀ u ∈ V, zero_sky u₀ u ∈ ball 0 r) ∧
    ∀ x ∈ W, ∀ u ∈ V, S x (zero_sky u₀ u) = p9ToH2Pt (atlasCoord C.phi (C.Q x b₁ b₂ (u 0,u 1)) i) := by
  have hZ (u : H3ModQ) : h2ContactTrans a₀ (0,u,0) = zero_sky u₀ u := by
    rw [ha₀]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [h2ContactTrans,zero_sky]
    · funext k; fin_cases k <;> simp [h2ContactTrans,zero_sky,sub_eq_add_neg]
    · funext k; fin_cases k <;> simp [h2ContactTrans,zero_sky]
  let P := fun u : H3ModQ => f1ContactToPhase (h2ToP9Pt (0,u,0)) 1
  have hRead (u : H3ModQ) : p9ToH2Pt (f1PhaseToContact (P u)) = (0,u,0) := by
    dsimp only [P]
    rw [phase_contact _ one_ne_zero,h2_p9_inverse]
  have hP (u : H3ModQ) (hu : u ∈ V) : P u ∈ h3Tube V rZ rTheta ∩ h3Lambda0Set := by
    have hg : h3BaseQ (P u) = u := pair_angles _
    refine ⟨⟨one_ne_zero, hg.symm ▸ hu, ?_, ?_, ?_⟩,⟨rfl, by change (1 : ℂ) * 0 = 0; simp, by change (1 : ℂ) * 0 = 0; simp, one_ne_zero⟩⟩
    · change ‖(0 : ℂ)‖ < rZ; simpa only [norm_zero]
    · simpa [P,f1ContactToPhase,h2ToP9Pt] using hrTheta
    · simpa [P,f1ContactToPhase,h2ToP9Pt] using hrTheta
  refine ⟨?_,?_⟩
  · intro u hu
    have hT := (hTube (P u) (hP u hu).1).2
    dsimp only [P] at hT
    rw [translate_phase, hZ, phase_contact _ one_ne_zero,h2_p9_inverse] at hT
    rwa [mem_ball,dist_eq_norm]
  · intro x hx u hu
    obtain ⟨t,ht,he⟩ := hSky x hx (P u) (hP u hu)
    -- Keep the point readout separate from its nonzero radial coordinate.
    have e : f1ContactToPhase (h2ToP9Pt (S x (zero_sky u₀ u))) ((c x (zero_sky u₀ u))⁻¹ * 1) =
        f1ContactToPhase (atlasCoord C.phi (C.Q x b₁ b₂ (u 0,u 1)) i) t := by
      have hg : h3BaseQ (P u) = u := pair_angles _
      change f1ContactToPhase (h2ToP9Pt
        (S x (h2ContactTrans a₀ (p9ToH2Pt (f1PhaseToContact (P u))))))
        ((c x (h2ContactTrans a₀ (p9ToH2Pt (f1PhaseToContact (P u)))))⁻¹ * (P u).2 0) =
          f1ContactToPhase (atlasCoord C.phi (C.Q x b₁ b₂ (h3BaseQ (P u) 0,h3BaseQ (P u) 1)) i) t at he
      rw [hRead,hZ,hg] at he
      exact he
    have hs : (c x (zero_sky u₀ u))⁻¹ * 1 ≠ 0 := by
      have ht' := congrArg (fun q : F1PhasePt => q.2 0) e
      change (c x (zero_sky u₀ u))⁻¹ * 1 = t at ht'
      rwa [ht']
    have hc' := congrArg f1PhaseToContact e
    rw [phase_contact _ hs,phase_contact _ ht] at hc'
    exact (h2_p9_inverse _).symm.trans (congrArg p9ToH2Pt hc')

/-- Restrict two inverse contact germs to mutually mapped pointed open sets. -/
private theorem center_contact_windows {S I : H2ContactPt → H2ContactPt} {c : H2ContactPt → ℂ}
    {r : ℝ} {P : Set H2ContactPt} (hr : 0 < r) (hP : IsOpen P) (hp : S 0 ∈ P)
    (hS : AnalyticOnNhd ℂ S (ball 0 r)) (hI : AnalyticOnNhd ℂ I (ball (S 0) r))
    (hc : AnalyticOnNhd ℂ c (ball 0 r)) (hc0 : c 0 ≠ 0)
    (hL : ∀ᶠ y in 𝓝 (0 : H2ContactPt), I (S y) = y)
    (hR : ∀ᶠ y in 𝓝 (S 0), S (I y) = y) :
    ∃ A B : Set H2ContactPt,
      IsOpen A ∧ (0 : H2ContactPt) ∈ A ∧ A ⊆ ball 0 r ∧
      IsOpen B ∧ S 0 ∈ B ∧ B ⊆ ball (S 0) r ∧ B ⊆ P ∧
      MapsTo S A B ∧ MapsTo I B A ∧ LeftInvOn I S A ∧ LeftInvOn S I B ∧
      ∀ y ∈ A, c y ≠ 0 := by
  have ha0 : (0 : H2ContactPt) ∈ ball 0 r := mem_ball_self hr
  have hb0 : S 0 ∈ ball (S 0) r := mem_ball_self hr
  have hce := (hc _ ha0).continuousAt.eventually_ne hc0
  obtain ⟨rA,hrA,hA⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds ha0) (Filter.inter_mem hL hce))
  obtain ⟨rB,hrB,hB⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds hb0) (Filter.inter_mem (hP.mem_nhds hp) hR))
  let A₀ := ball (0 : H2ContactPt) rA
  let B₀ := ball (S 0) rB
  have hSA₀ := hS.continuousOn.mono (show A₀ ⊆ ball 0 r from fun _ h => (hA h).1)
  have hIB₀ := hI.continuousOn.mono (show B₀ ⊆ ball (S 0) r from fun _ h => (hB h).1)
  let A := A₀ ∩ S ⁻¹' B₀
  let B := B₀ ∩ I ⁻¹' A₀
  have ha : (0 : H2ContactPt) ∈ A₀ := mem_ball_self hrA
  have hb : S 0 ∈ B₀ := mem_ball_self hrB
  have hLeft : LeftInvOn I S A := fun _ h => (hA h.1).2.1
  have hRight : LeftInvOn S I B := fun _ h => (hB h.1).2.2
  refine ⟨A,B,hSA₀.isOpen_inter_preimage isOpen_ball isOpen_ball,⟨ha,hb⟩,
    fun _ h => (hA h.1).1,
    hIB₀.isOpen_inter_preimage isOpen_ball isOpen_ball,⟨hb,?_⟩,fun _ h => (hB h.1).1,
    fun _ h => (hB h.1).2.1,?_,?_,hLeft,hRight,fun _ h => (hA h.1).2.2⟩
  · change I (S 0) ∈ A₀
    rw [hL.self_of_nhds]; exact ha
  · intro y hy
    exact ⟨hy.2,by change I (S y) ∈ A₀; rw [hLeft hy]; exact hy.1⟩
  · intro y hy
    exact ⟨hy.2,by change S (I y) ∈ B₀; rw [hRight hy]; exact hy.1⟩

private theorem inverse_contact
    {J I : H2ContactPt → H2ContactPt} {c : H2ContactPt → ℂ} {A B : Set H2ContactPt}
    (hB : IsOpen B) (hJ : AnalyticOnNhd ℂ J A) (hI : AnalyticOnNhd ℂ I B)
    (hMap : MapsTo I B A) (hR : LeftInvOn J I B)
    (hContact : ∀ y ∈ A, c y ≠ 0 ∧ ∀ v, h2Alpha (J y) (fderiv ℂ J y v) = c y * h2Alpha y v) :
    ∀ y ∈ B, ∀ v, h2Alpha (I y) (fderiv ℂ I y v) = (c (I y))⁻¹ * h2Alpha y v := by
  intro y hy v
  have hd := (hJ _ (hMap hy)).differentiableAt.hasFDerivAt.comp y (hI y hy).differentiableAt.hasFDerivAt
  have he : (J ∘ I) =ᶠ[𝓝 y] id := Filter.eventually_of_mem (hB.mem_nhds hy) fun _ hz => hR hz
  have hde := hd.unique ((hasFDerivAt_id y).congr_of_eventuallyEq he)
  have hDy := congrArg (fun L : H2ContactPt →L[ℂ] H2ContactPt => L v) hde
  change fderiv ℂ J (I y) (fderiv ℂ I y v) = v at hDy
  have hC := hContact _ (hMap hy)
  have hm := hC.2 (fderiv ℂ I y v)
  rw [hDy,hR hy] at hm
  calc
    h2Alpha (I y) (fderiv ℂ I y v) =
        (c (I y))⁻¹ * (c (I y) * h2Alpha (I y) (fderiv ℂ I y v)) := by
      rw [← mul_assoc,inv_mul_cancel₀ hC.1,one_mul]
    _ = (c (I y))⁻¹ * h2Alpha y v := by rw [← hm]

private theorem zero_sky_tangent (u₀ u v : H3ModQ) :
    h2Alpha (zero_sky u₀ u) (fderiv ℂ (zero_sky u₀) u v) = 0 := by
  let d : H3ModQ →L[ℂ] H2ContactPt :=
    (0 : H3ModQ →L[ℂ] ℂ).prod ((ContinuousLinearMap.id ℂ H3ModQ).prod (0 : H3ModQ →L[ℂ] H3ModQ))
  have hdq : HasFDerivAt (fun w => w-u₀) (ContinuousLinearMap.id ℂ H3ModQ) u := by
    have he : (id : H3ModQ → H3ModQ) - (fun _ => u₀) = (fun w => w-u₀) := rfl
    simpa only [sub_zero,he] using (hasFDerivAt_id u).sub (hasFDerivAt_const u₀ u)
  have hd : HasFDerivAt (zero_sky u₀) d u :=
    (hasFDerivAt_const (0 : ℂ) u).prodMk (hdq.prodMk (hasFDerivAt_const (0 : H3ModQ) u))
  rw [hd.fderiv]
  simp [h2Alpha,zero_sky,d]

/-- Contact graphs over a fixed angle have the normal components read by the derivatives
of their first coordinate. Contactness is used on the same inverse image of the zero section. -/
private theorem graph_expression
    {G : H3ModQ → H2ContactPt} {U : H3ModQ → H3ModQ} {J S : H2ContactPt → H2ContactPt}
    {cS : H2ContactPt → ℂ} {u₀ q : H3ModQ}
    (hG : AnalyticAt ℂ G q) (hU : AnalyticAt ℂ U q)
    (hJ : AnalyticAt ℂ J (G q)) (hS : AnalyticAt ℂ S (zero_sky u₀ (U q)))
    (hEq : (J ∘ G) =ᶠ[𝓝 q] (S ∘ zero_sky u₀ ∘ U))
    (hQ : (fun v => (G v).2.1) =ᶠ[𝓝 q] id)
    {cJ : ℂ} (hcJ : cJ ≠ 0)
    (hCJ : ∀ v, h2Alpha (J (G q)) (fderiv ℂ J (G q) v) = cJ * h2Alpha (G q) v)
    (hCS : ∀ v, h2Alpha (S (zero_sky u₀ (U q))) (fderiv ℂ S (zero_sky u₀ (U q)) v) =
      cS (zero_sky u₀ (U q)) * h2Alpha (zero_sky u₀ (U q)) v) :
    G q = ((G q).1,q,fun k => -(fderiv ℂ (fun v => (G v).1) q (Pi.single k 1))) := by
  have hdG := hG.differentiableAt.hasFDerivAt
  have hdZ := (zero_sky_analytic u₀ (U q)).differentiableAt.hasFDerivAt.comp q hU.differentiableAt.hasFDerivAt
  have hdL := hJ.differentiableAt.hasFDerivAt.comp q hdG
  have hdR := hS.differentiableAt.hasFDerivAt.comp q hdZ
  have he := hdL.unique (hdR.congr_of_eventuallyEq hEq)
  have hpt := hEq.self_of_nhds
  have hTang (v : H3ModQ) : h2Alpha (G q) (fderiv ℂ G q v) = 0 := by
    have hv := congrArg (fun L : H3ModQ →L[ℂ] H2ContactPt => L v) he
    change fderiv ℂ J (G q) (fderiv ℂ G q v) =
      fderiv ℂ S (zero_sky u₀ (U q))
        (fderiv ℂ (zero_sky u₀) (U q) (fderiv ℂ U q v)) at hv
    have hZero := hCS (fderiv ℂ (zero_sky u₀) (U q) (fderiv ℂ U q v))
    rw [zero_sky_tangent, mul_zero] at hZero
    have hStep := hCJ (fderiv ℂ G q v)
    change J (G q) = S (zero_sky u₀ (U q)) at hpt
    rw [hpt, hv, hZero] at hStep
    exact (mul_eq_zero.mp hStep.symm).resolve_left hcJ
  let πq := (ContinuousLinearMap.fst ℂ H3ModQ H3ModQ).comp
    (ContinuousLinearMap.snd ℂ ℂ (H3ModQ × H3ModQ))
  let πz := ContinuousLinearMap.fst ℂ ℂ (H3ModQ × H3ModQ)
  have hdQ := πq.hasFDerivAt.comp q hdG
  have hQ' : ((πq : H2ContactPt → H3ModQ) ∘ G) =ᶠ[𝓝 q] id := hQ
  have hdq := hdQ.unique ((hasFDerivAt_id q).congr_of_eventuallyEq hQ')
  have hdz := (πz.hasFDerivAt.comp q hdG).fderiv
  refine Prod.ext rfl (Prod.ext hQ.self_of_nhds ?_)
  funext k
  let v : H3ModQ := Pi.single k 1
  have hg := hTang v
  have hqv : (fderiv ℂ G q v).2.1 = v :=
    congrArg (fun L : H3ModQ →L[ℂ] H3ModQ => L v) hdq
  have hz : fderiv ℂ (fun w => (G w).1) q v = (fderiv ℂ G q v).1 :=
    congrArg (fun L : H3ModQ →L[ℂ] ℂ => L v) hdz
  unfold h2Alpha at hg
  rw [hqv,← hz] at hg
  fin_cases k <;> dsimp [v] at hg ⊢ <;> simp at hg <;> linear_combination hg

private theorem graph_contraction {W : Set MPt} {V : Set H3ModQ} {x₀ : MPt}
    {f : MPt × H3ModQ → ℂ} (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    (hf : AnalyticOnNhd ℂ f (W ×ˢ V)) (R : ℝ) (hR : 0 < R) :
    ∃ D : Set ℂ, ∃ Ω : Set MPt, IsOpen D ∧ closedBall (0 : ℂ) R ⊆ D ∧
      IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
      (∀ a ∈ D, ∀ μ ∈ Ω, x₀ + a • μ ∈ W) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × MPt × H3ModQ => f (x₀ + p.1 • p.2.1,p.2.2))
        (D ×ˢ Ω ×ˢ V) := by
  obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hW x₀ hx₀
  let D := ball (0 : ℂ) (R+1)
  let Ω := ball (0 : MPt) (r/(R+1))
  have hRp : 0 < R+1 := by positivity
  have hMap : ∀ a ∈ D, ∀ μ ∈ Ω, x₀ + a • μ ∈ W := by
    intro a ha μ hμ
    apply hrW
    have ha' : ‖a‖ < R+1 := by simpa [D,mem_ball,dist_zero_right] using ha
    have hm' : ‖μ‖ < r/(R+1) := by simpa [Ω,mem_ball,dist_zero_right] using hμ
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
    calc
      ‖a‖ * ‖μ‖ ≤ (R+1)*‖μ‖ := mul_le_mul_of_nonneg_right ha'.le (norm_nonneg _)
      _ < (R+1)*(r/(R+1)) := mul_lt_mul_of_pos_left hm' hRp
      _ = r := by field_simp
  refine ⟨D,Ω,isOpen_ball,closedBall_subset_ball (by linarith),isOpen_ball,
    mem_ball_self (div_pos hr hRp),hMap,?_⟩
  intro p hp
  exact AnalyticAt.comp (f := fun w : ℂ × MPt × H3ModQ => (x₀ + w.1 • w.2.1,w.2.2))
    (hf _ ⟨hMap p.1 hp.1 p.2.1 hp.2.1,hp.2.2⟩)
    ((analyticAt_const.add (analyticAt_fst.smul (analyticAt_fst.comp analyticAt_snd))).prod
      (analyticAt_snd.comp analyticAt_snd))

theorem S_h_4c2c_actual_independent_sky_central_graph_v1_v1
    (hDarboux : T_h_4b1_darboux_refinement_v2) (hInv : T_6_3_compact_parameter_inverse) :
    T_h_4c2c_actual_independent_sky_central_graph_v1 := by
  intro ι Lam O hO
  let C := opToCalibratedAffine O
  have hCal : IsCalibratedAffineObject Lam C := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDarb : h4IsDarbouxCalibratedAffine C := hO.2.2.2.1
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  obtain ⟨W_sky,hNsky,hWsky,hSky⟩ := hDarboux.2.1 Lam ι C hCal hDarb
  refine ⟨W_sky,hNsky,hWsky,?_⟩
  intro x₀ hx₀ b₁ b₂ u₀ i hVis
  dsimp only
  let Y := fun (x : MPt) (u : H3ModQ) =>
    p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) i)
  obtain ⟨W_x,V,rZ,rTheta,r,S,I,c_s,hW_x,hxW,hW_sky,hV,_,huV,hrZ,hrTheta,hr,
    hS,hI,hc_s,hc0,hS0,hContact,hL,hR,hTube,hVisible,_,_,_,_,hSection⟩ :=
    hSky x₀ hx₀ b₁ b₂ (u₀ 0,u₀ 1) i hVis
  have hu₀V : u₀ ∈ V := by rwa [pair_angles] at huV
  let J := S x₀
  let JInv := I x₀
  let c := c_s x₀
  let P := h2ToP9Pt ⁻¹' O.UY i
  have hJP : J 0 ∈ P := by
    change h2ToP9Pt (J 0) ∈ O.UY i
    rw [show J 0 = Y x₀ u₀ from hS0]
    change h2ToP9Pt (p9ToH2Pt _) ∈ O.UY i
    rw [p9_h2_inverse]
    exact (hAt.2.1 i _).2 (hAt.2.2.2.2.1 _ i hVis)
  have hJa : AnalyticOnNhd ℂ J (ball 0 r) := fun y hy =>
    (hS (x₀,y) ⟨hxW,hy⟩).comp (f := fun y => (x₀,y)) (analyticAt_const.prod analyticAt_id)
  have hIa : AnalyticOnNhd ℂ JInv (ball (J 0) r) := fun y hy =>
    (hI (x₀,y) ⟨hxW,hy⟩).comp (f := fun y => (x₀,y)) (analyticAt_const.prod analyticAt_id)
  have hca : AnalyticOnNhd ℂ c (ball 0 r) := fun y hy =>
    (hc_s (x₀,y) ⟨hxW,hy⟩).comp (f := fun y => (x₀,y)) (analyticAt_const.prod analyticAt_id)
  have hL0 : ∀ᶠ y in 𝓝 (0 : H2ContactPt), JInv (J y) = y :=
    ((continuous_const.prodMk continuous_id : Continuous (fun y : H2ContactPt => (x₀,y))).continuousAt
      (x := 0)).eventually hL
  have hR0 : ∀ᶠ y in 𝓝 (J 0), J (JInv y) = y :=
    ((continuous_const.prodMk continuous_id : Continuous (fun y : H2ContactPt => (x₀,y))).continuousAt
      (x := J 0)).eventually hR
  obtain ⟨A,B,hA,h0A,hAr,hB,h0B,hBr,hBP,hJB,hIA,hLeft,hRight,hcnz⟩ :=
    center_contact_windows hr ((hAt.1 i).preimage h2_to_p9_continuous) hJP hJa hIa hca hc0 hL0 hR0
  have hJa' := hJa.mono hAr
  have hIa' := hIa.mono hBr
  have hCJ : ∀ y ∈ A, c y ≠ 0 ∧ ∀ v, h2Alpha (J y) (fderiv ℂ J y v) = c y * h2Alpha y v :=
    fun y hy => ⟨hcnz y hy, hContact x₀ hxW y (hAr hy)⟩
  let Z := zero_sky u₀
  let Y₁ : MPt × H3ModQ → H2ContactPt := fun p => S p.1 (Z p.2)
  let Z₁ : MPt × H3ModQ → H2ContactPt := fun p => JInv (Y₁ p)
  let b : MPt × H3ModQ → H3ModQ := fun p => (Z₁ p).2.1
  obtain ⟨hZtube,hRead⟩ := read_zero_section C hrZ hrTheta S c_s b₁ b₂ u₀ i
    (0, ![-u₀ 0,-u₀ 1], ![0,0]) rfl hTube hSection
  have hY₁ : AnalyticOnNhd ℂ Y₁ (W_x ×ˢ V) := by
    intro p hp
    exact AnalyticAt.comp (f := fun p : MPt × H3ModQ => (p.1,Z p.2))
      (hS (p.1,Z p.2) ⟨hp.1,hZtube p.2 hp.2⟩)
      (analyticAt_fst.prod ((zero_sky_analytic u₀ p.2).comp analyticAt_snd))
  let D₀ := ((W_x ×ˢ V) ∩ Y₁ ⁻¹' B) ∩ (fun p : MPt × H3ModQ => Z p.2) ⁻¹' A
  have hD₀ : IsOpen D₀ :=
    (hY₁.continuousOn.isOpen_inter_preimage (hW_x.prod hV) hB).inter
      (hA.preimage (continuous_iff_continuousAt.mpr fun p =>
        ((zero_sky_analytic u₀ p.2).comp analyticAt_snd).continuousAt))
  have hZ0 : Z u₀ = 0 := zero_sky_center u₀
  have hp₀ : (x₀,u₀) ∈ D₀ :=
    ⟨⟨⟨hxW,hu₀V⟩,by change S x₀ (Z u₀) ∈ B; rw [hZ0]; exact h0B⟩,
      by change Z u₀ ∈ A; rw [hZ0]; exact h0A⟩
  have hZ₁ (p : MPt × H3ModQ) (hp : p ∈ D₀) : AnalyticAt ℂ Z₁ p :=
    (hIa' _ hp.1.2).comp (hY₁ p hp.1.1)
  have hba : AnalyticOnNhd ℂ b D₀ := fun p hp => analyticAt_fst.comp (analyticAt_snd.comp (hZ₁ p hp))
  have hCenter (u : H3ModQ) (hu : (x₀,u) ∈ D₀) : Z₁ (x₀,u) = Z u := hLeft hu.2
  have hb0 : b (x₀,u₀) = 0 := by change (Z₁ (x₀,u₀)).2.1 = 0; rw [hCenter u₀ hp₀,hZ0]; rfl
  have hd0 : HasFDerivAt (fun u => b (x₀,u)) (ContinuousLinearMap.id ℂ H3ModQ) u₀ := by
    have hcst : ContinuousAt (fun u : H3ModQ => (x₀,u)) u₀ := continuousAt_const.prodMk continuousAt_id
    have he : (fun u => b (x₀,u)) =ᶠ[𝓝 u₀] (fun u => u-u₀) := by
      filter_upwards [hcst.preimage_mem_nhds (hD₀.mem_nhds hp₀)] with u hu
      change (Z₁ (x₀,u)).2.1 = u-u₀
      rw [hCenter u hu]; rfl
    have hd : HasFDerivAt (fun u => u-u₀) (ContinuousLinearMap.id ℂ H3ModQ) u₀ := by
      have heq : (id : H3ModQ → H3ModQ) - (fun _ => u₀) = (fun w => w-u₀) := rfl
      simpa only [sub_zero,heq] using (hasFDerivAt_id u₀).sub (hasFDerivAt_const u₀ u₀)
    exact hd.congr_of_eventuallyEq he
  obtain ⟨E_old,E_new,U,hEold,hpOld,hEnew,hpNew,_,hU_left,hU_right,hU_ana⟩ :=
    hInv b {(x₀,u₀)} isCompact_singleton
      (fun _ hp _ hq _ => (mem_singleton_iff.mp hp).trans (mem_singleton_iff.mp hq).symm)
      (fun p hp => hba p (by rw [mem_singleton_iff.mp hp]; exact hp₀))
      (by intro p hp; rw [mem_singleton_iff.mp hp]; exact ⟨ContinuousLinearEquiv.refl ℂ H3ModQ,hd0⟩)
  have hEO : (x₀,u₀) ∈ E_old := hpOld (by simp)
  have hEN : (x₀,(0 : H3ModQ)) ∈ E_new :=
    hpNew ⟨(x₀,u₀), by simp, by change (x₀,b (x₀,u₀)) = (x₀,0); rw [hb0]⟩
  have hU0 : U (x₀,0) = u₀ := by simpa only [hb0] using hU_left (x₀,u₀) hEO
  obtain ⟨r₀,hr₀,hP₀⟩ := product_ball_at ((hD₀.inter hEold).mem_nhds ⟨hp₀,hEO⟩)
  let W₀ := ball x₀ r₀
  let V_old := ball u₀ r₀
  have hxW₀ : x₀ ∈ W₀ := mem_ball_self hr₀
  have huV_old : u₀ ∈ V_old := mem_ball_self hr₀
  let E₁ := E_new ∩ (fun p : MPt × H3ModQ => (p.1,U p)) ⁻¹' (W₀ ×ˢ V_old)
  have hU_cont : ContinuousOn (fun p : MPt × H3ModQ => (p.1,U p)) E_new :=
    continuous_fst.continuousOn.prodMk hU_ana.continuousOn
  have hE₁ : IsOpen E₁ := hU_cont.isOpen_inter_preimage hEnew (isOpen_ball.prod isOpen_ball)
  have he₁ : (x₀,(0 : H3ModQ)) ∈ E₁ :=
    ⟨hEN,by change (x₀,U (x₀,0)) ∈ W₀ ×ˢ V_old; rw [hU0]; exact ⟨hxW₀,huV_old⟩⟩
  obtain ⟨r₁,hr₁,hP₁⟩ := product_ball_at (hE₁.mem_nhds he₁)
  let V_new := ball (0 : H3ModQ) r₁
  let W₁ := ball x₀ r₁ ∩ W₀
  have hW₁ : IsOpen W₁ := isOpen_ball.inter isOpen_ball
  have hb_cont : ContinuousOn (fun x => b (x,u₀)) W₁ := by
    exact hba.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => (hP₀ (show (x,u₀) ∈ W₀ ×ˢ V_old from ⟨hx.2,huV_old⟩)).1)
  let W := W₁ ∩ (fun x => b (x,u₀)) ⁻¹' V_new
  have hW : IsOpen W := hb_cont.isOpen_inter_preimage hW₁ isOpen_ball
  have hxW' : x₀ ∈ W := ⟨⟨mem_ball_self hr₁,hxW₀⟩,by change b (x₀,u₀) ∈ V_new; rw [hb0]; exact mem_ball_self hr₁⟩
  have hUdom (x : MPt) (hx : x ∈ W) (q : H3ModQ) (hq : q ∈ V_new) :
      (x,q) ∈ E_new ∧ (x,U (x,q)) ∈ W₀ ×ˢ V_old :=
    hP₁ (show (x,q) ∈ ball x₀ r₁ ×ˢ ball (0 : H3ModQ) r₁ from ⟨hx.1.1,hq⟩)
  have hUW : W ×ˢ V_new ⊆ E_new := fun p hp => (hUdom p.1 hp.1 p.2 hp.2).1
  have hOrig : W ×ˢ V_old ⊆ D₀ ∩ E_old := fun p hp =>
    hP₀ (show p ∈ W₀ ×ˢ V_old from ⟨hp.1.1.2,hp.2⟩)
  have hRead₀ (p : MPt × H3ModQ) (hp : p ∈ D₀) : Y₁ p = Y p.1 p.2 :=
    hRead p.1 hp.1.1.1 p.2 hp.1.1.2
  let G : MPt × H3ModQ → H2ContactPt := fun p => Z₁ (p.1,U p)
  let f : MPt × H3ModQ → ℂ := fun p => (G p).1
  have hGa : AnalyticOnNhd ℂ G (W ×ˢ V_new) := by
    intro p hp
    have hd := hUdom p.1 hp.1 p.2 hp.2
    exact AnalyticAt.comp (f := fun p : MPt × H3ModQ => (p.1,U p))
      (hZ₁ _ (hP₀ hd.2).1) (analyticAt_fst.prod (hU_ana p hd.1))
  have hfa : AnalyticOnNhd ℂ f (W ×ˢ V_new) := fun p hp => analyticAt_fst.comp (hGa p hp)
  have hGq (x : MPt) (hx : x ∈ W) (q : H3ModQ) (hq : q ∈ V_new) : (G (x,q)).2.1 = q :=
    hU_right (x,q) (hUdom x hx q hq).1
  have hGdom (x : MPt) (hx : x ∈ W) (q : H3ModQ) (hq : q ∈ V_new) : G (x,q) ∈ A :=
    hIA (hP₀ (hUdom x hx q hq).2).1.1.2
  have hGraph (x : MPt) (hx : x ∈ W) (q : H3ModQ) (hq : q ∈ V_new) :
      G (x,q) = (f (x,q),q,fun k => -(fderiv ℂ (fun w => f (x,w)) q (Pi.single k 1))) := by
    have hd := hUdom x hx q hq
    have hd₀ := (hP₀ hd.2).1
    have hLocalG : AnalyticAt ℂ (fun v => G (x,v)) q :=
      (hGa (x,q) ⟨hx,hq⟩).comp (f := fun v => (x,v)) (analyticAt_const.prod analyticAt_id)
    have hLocalU : AnalyticAt ℂ (fun v => U (x,v)) q :=
      (hU_ana (x,q) hd.1).comp (f := fun v => (x,v)) (analyticAt_const.prod analyticAt_id)
    have hEq : ((J ∘ fun v => G (x,v))) =ᶠ[𝓝 q] (S x ∘ Z ∘ fun v => U (x,v)) := by
      filter_upwards [isOpen_ball.mem_nhds hq] with v hv
      exact hRight (hP₀ (hUdom x hx v hv).2).1.1.2
    have hEqQ : (fun v => (G (x,v)).2.1) =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) (fun v hv => hGq x hx v hv)
    have hSx : AnalyticAt ℂ (S x) (Z (U (x,q))) :=
      (hS (x,Z (U (x,q))) ⟨hd₀.1.1.1,hZtube _ hd₀.1.1.2⟩).comp
        (f := fun v => (x,v)) (analyticAt_const.prod analyticAt_id)
    exact graph_expression hLocalG hLocalU (hJa' _ (hGdom x hx q hq)) hSx hEq hEqQ
      (hCJ _ (hGdom x hx q hq)).1 (hCJ _ (hGdom x hx q hq)).2
      (hContact x hd₀.1.1.1 _ (hZtube _ hd₀.1.1.2))
  have hWsky' : W ⊆ W_sky := fun x hx =>
    hW_sky ((hOrig (show (x,u₀) ∈ W ×ˢ V_old from ⟨hx,huV_old⟩)).1.1.1.1)
  have hJ0 : J 0 = Y x₀ u₀ := hS0
  have hJInv0 : JInv (Y x₀ u₀) = 0 := by rw [← hJ0,hLeft h0A]
  have hVisibleW : ∀ x ∈ W, ∀ u ∈ V_old, AtlasInChart O.OY (O.Q x b₁ b₂ (u 0,u 1)) i ∧
      Y x u ∈ B := by
    intro x hx u hu
    have hd := (hOrig (show (x,u) ∈ W ×ˢ V_old from ⟨hx,hu⟩)).1
    exact ⟨hVisible x hd.1.1.1 u hd.1.1.2,(hRead₀ (x,u) hd) ▸ hd.1.2⟩
  have hQof (x : MPt) (hx : x ∈ W) (u : H3ModQ) (hu : u ∈ V_old) :
      (JInv (Y x u)).2.1 = b (x,u) := by
    rw [← hRead₀ (x,u) (hOrig (show (x,u) ∈ W ×ˢ V_old from ⟨hx,hu⟩)).1]
  have hQofAna : AnalyticOnNhd ℂ (fun p : MPt × H3ModQ => (JInv (Y p.1 p.2)).2.1) (W ×ˢ V_old) := by
    intro p hp
    have hA' := hba p (hOrig hp).1
    exact hA'.congr (Filter.eventually_of_mem ((hW.prod isOpen_ball).mem_nhds hp)
      (fun q hq => (hQof q.1 hq.1 q.2 hq.2).symm))
  refine ⟨W,V_old,V_new,A,B,J,JInv,c,U,f,hW,hxW',hWsky',
    isOpen_ball,huV_old,isOpen_ball,mem_ball_self hr₁,
    hA,h0A,hB, (show Y x₀ u₀ ∈ B from by rw [← hJ0]; exact h0B),hBP,hJ0,hJInv0,hJa',hIa',hca.mono hAr,hJB,hIA,hLeft,hRight,
    hCJ,inverse_contact hB hJa' hIa' hIA hRight hCJ,hVisibleW,hQofAna,hU_ana.mono hUW,hfa,?_,?_,?_,?_,?_⟩
  · intro x hx
    change (JInv (Y x u₀)).2.1 ∈ V_new
    rw [hQof x hx u₀ huV_old]
    exact hx.2
  · intro x hx q hq
    have hd := hUdom x hx q hq
    have hp := (hP₀ hd.2).1
    have he := hRead₀ (x,U (x,q)) hp
    have hG := hGraph x hx q hq
    have hReadG : JInv (Y x (U (x,q))) = G (x,q) := by rw [← he]
    have hmemG : (f (x,q),q,fun k => -(fderiv ℂ (fun w => f (x,w)) q (Pi.single k 1))) ∈ A := by
      rw [← hG]; exact hGdom x hx q hq
    refine ⟨hd.2.2, ?_, hmemG, hReadG.trans hG,?_⟩
    · change (JInv (Y x (U (x,q)))).2.1 = q
      rw [hReadG]; exact hGq x hx q hq
    · rw [← hG, ← hReadG]
      exact hRight (he ▸ hp.1.2)
  · intro x hx u hu hq
    change (JInv (Y x u)).2.1 ∈ V_new at hq
    rw [hQof x hx u hu] at hq
    have hLeftU := hU_left (x,u) (hOrig (show (x,u) ∈ W ×ˢ V_old from ⟨hx,hu⟩)).2
    change U (x,b (x,u)) = u at hLeftU
    change U (x,(JInv (Y x u)).2.1) = u ∧ _
    rw [hQof x hx u hu]
    refine ⟨hLeftU,?_⟩
    have hG := hGraph x hx (b (x,u)) hq
    have hReadG : G (x,b (x,u)) = JInv (Y x u) := by
      change JInv (Y₁ (x,U (x,b (x,u)))) = JInv (Y x u)
      rw [hLeftU,hRead₀ (x,u) (hOrig (show (x,u) ∈ W ×ˢ V_old from ⟨hx,hu⟩)).1]
    exact hReadG.symm.trans hG
  · intro q hq
    have hC : G (x₀,q) = Z (U (x₀,q)) := hCenter _ (hP₀ (hUdom x₀ hxW' q hq).2).1
    have hf0 : f (x₀,q) = 0 := congrArg Prod.fst hC
    have hUq : U (x₀,q) - u₀ = q := (congrArg (fun y : H2ContactPt => y.2.1) hC).symm.trans
      (hGq x₀ hxW' q hq)
    exact ⟨hf0,sub_eq_iff_eq_add.mp hUq⟩
  · intro R hR'
    obtain ⟨D,Ω,hD,hCD,hΩ,hΩ0,hMap,hF⟩ := graph_contraction hW hxW' hfa R hR'
    exact ⟨D,Ω,hD,hCD,hΩ,hΩ0,hMap,hF,fun _ _ _ _ => by rw [smul_zero,add_zero]⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
