module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_shared_root_on_actual_angles_and_mark_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holo_root_near_one

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section RootCoords
open Set Filter
open scoped Topology
private def T_h_3_given_three_sky_graph_root_coordinates_v1 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι),
    IsIndependentOperatorObjectV2 Lam O →
    ∃ W₀ : Set MPt, W₀ ∈ 𝓝 (0 : MPt) ∧ IsOpen W₀ ∧
      ∀ (x₀ : MPt), x₀ ∈ W₀ → ∀ (b₁ b₂ : Bool) (u₀ : H3ModQ) (I : Fin 3 → ι),
        ∀ (G : ∀ a, H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ (I a)),
        (∀ a, (b₁ ≠ (O.modPatch (I a)).1 → u₀ 0 ≠ 0) ∧
          (b₂ ≠ (O.modPatch (I a)).2 → u₀ 1 ≠ 0)) →
        ∃ (W : Set MPt) (V : Set H3ModQ),
          let angle := fun (a : Fin 3) (p : MPt × H3ModQ) => ((G a).point p.1 p.2).2.1
          let coord := fun (a : Fin 3) (p : MPt × H3ModQ) =>
            p1p1Coord (b₁,b₂) (O.modPatch (I a)) (p.2 0,p.2 1)
          let root := fun (a b : Fin 3) (p : MPt × H3ModQ) =>
            O.rootTrans (I a) (I b) p.1 b₁ b₂ (p.2 0,p.2 1)
          IsOpen W ∧ x₀ ∈ W ∧ W ⊆ W₀ ∧ IsOpen V ∧ u₀ ∈ V ∧
          (∀ a, angle a (x₀,u₀) = 0 ∧ AnalyticOnNhd ℂ (angle a) (W ×ˢ V)) ∧
          (∀ p ∈ W ×ˢ V, ∀ a,
            p.1 ∈ (G a).W ∧ p.2 ∈ (G a).VOld ∧ angle a p ∈ (G a).VNew ∧
            (G a).U (p.1,angle a p) = p.2 ∧
            AtlasInChart O.OY (O.Q p.1 b₁ b₂ (p.2 0,p.2 1)) (I a)) ∧
          (∀ p ∈ W ×ˢ V, ∀ a b,
            ((G b).point p.1 ((G a).U (p.1,angle a p))).2.1 = angle b p ∧
            root a b p ≠ 0 ∧
            root a b p ^ 2 = O.rootSquareId (I a) (I b) p.1 b₁ b₂ (p.2 0,p.2 1) ∧
            root a b p = O.rootTrans (I a) (I b) p.1 (O.modPatch (I a)).1
              (O.modPatch (I a)).2 (coord a p) ∧
            root a b p ^ 2 = O.rootSquareId (I a) (I b) p.1 (O.modPatch (I a)).1
              (O.modPatch (I a)).2 (coord a p)) ∧
          (∀ a b, AnalyticOnNhd ℂ (root a b) (W ×ˢ V)) ∧
          (∀ p ∈ W ×ˢ V, ∀ a b c,
            root a b p * root b c p = root a c p) ∧
          (∀ (A : Fin 3 → MPt × H3ModQ → ℂ) (p : MPt × H3ModQ), p ∈ W ×ˢ V →
            (∀ a, A a (p.1,angle a p) ≠ 0) →
            let r := fun (a b : Fin 3) =>
              root a b p * A b (p.1,angle b p) / A a (p.1,angle a p)
            (∀ a b, r a b ≠ 0) ∧ r 0 1 * r 1 2 = r 0 2) ∧
          ∀ (R : ℝ), 0 < R →
            ∃ Ω : Set MPt, IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
              ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ μ ∈ Ω, x₀ + t • μ ∈ W
open Set Filter
open scoped Topology

private lemma chart_angle_center {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {b₁ b₂ : Bool} {u : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u i) : (G.point x u).2.1 = 0 := by
  unfold H4CentralLabelledSkyGraphV1.point
  rw [← G.at_center, G.left_inv G.contact_center_new]
  rfl

private lemma isOpen_guard (s t : Bool) (k : Fin 2) :
    IsOpen ({u : H3ModQ | s ≠ t → u k ≠ 0}) := by
  by_cases h : s = t
  · simp [h]
  · have hc : Continuous (fun u : H3ModQ => u k) := continuous_apply k
    have he : {u : H3ModQ | s ≠ t → u k ≠ 0} = (fun u => u k) ⁻¹' ({0} : Set ℂ)ᶜ := by
      ext u
      change (s ≠ t → u k ≠ 0) ↔ u k ≠ 0
      exact ⟨fun hu => hu h,fun hu _ => hu⟩
    rw [he]
    exact (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.preimage hc

private lemma rc_affine_time_window {W : Set MPt} {x : MPt}
    (hW : IsOpen W) (hx : x ∈ W) (R : ℝ) (hR : 0 < R) :
    ∃ Ω : Set MPt, IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
      ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ μ ∈ Ω, x + t • μ ∈ W := by
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hW x hx
  have hδ : 0 < ε / R := div_pos hε hR
  refine ⟨Metric.ball 0 (ε / R),Metric.isOpen_ball,Metric.mem_ball_self hδ,?_⟩
  intro t ht μ hμ
  apply hεW
  have ht' : ‖t‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using ht
  have hμ' : ‖μ‖ < ε / R := by simpa only [Metric.mem_ball, dist_zero_right] using hμ
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))
    (by simpa only [mul_comm R ‖μ‖] using (lt_div_iff₀ hR).mp hμ')

private theorem given_three_sky_graph_root_coordinates_v1
    : T_h_3_given_three_sky_graph_root_coordinates_v1 := by
  classical
  intro ι Lam O hO
  have hMod : OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Wm,hWm,hWmo,_,_,hR,_,hCoc,hPatch,_⟩ := hMod
  let W₀ := Wm
  refine ⟨W₀,hWm,hWmo,?_⟩
  intro x₀ hx₀ b₁ b₂ u₀ I G hGuard
  let angle := fun (a : Fin 3) (p : MPt × H3ModQ) => ((G a).point p.1 p.2).2.1
  let Guard := fun a : Fin 3 => {u : H3ModQ | b₁ ≠ (O.modPatch (I a)).1 → u 0 ≠ 0} ∩
    {u : H3ModQ | b₂ ≠ (O.modPatch (I a)).2 → u 1 ≠ 0}
  let D := fun a : Fin 3 => (((G a).W ×ˢ (G a).VOld) ∩ (angle a) ⁻¹' (G a).VNew) ∩
    ((Set.univ : Set MPt) ×ˢ Guard a)
  have hAngle (a : Fin 3) : AnalyticOnNhd ℂ (angle a) ((G a).W ×ˢ (G a).VOld) :=
    (G a).angle_analytic
  have hDo (a : Fin 3) : IsOpen (D a) :=
    ((hAngle a).continuousOn.isOpen_inter_preimage ((G a).open_W.prod (G a).open_old)
      (G a).open_new).inter
      (isOpen_univ.prod ((isOpen_guard _ _ _).inter (isOpen_guard _ _ _)))
  have hD₀ (a : Fin 3) : (x₀,u₀) ∈ D a := by
    refine ⟨⟨⟨(G a).center_W,(G a).center_old⟩,?_⟩,⟨mem_univ _,hGuard a⟩⟩
    change angle a (x₀,u₀) ∈ (G a).VNew
    rw [show angle a (x₀,u₀) = 0 from chart_angle_center (G a)]
    exact (G a).center_new
  let D₀ := (W₀ ×ˢ (univ : Set H3ModQ)) ∩ ⋂ a, D a
  have hD₀o : IsOpen D₀ :=
    (hWmo.prod isOpen_univ).inter (isOpen_iInter_of_finite hDo)
  have hD₀m : (x₀,u₀) ∈ D₀ := ⟨⟨hx₀,mem_univ _⟩,mem_iInter.mpr hD₀⟩
  obtain ⟨δ,hδ,hδD⟩ := Metric.isOpen_iff.mp hD₀o (x₀,u₀) hD₀m
  let W := Metric.ball x₀ δ
  let V := Metric.ball u₀ δ
  have hWV : W ×ˢ V ⊆ D₀ := fun p hp => hδD (by rwa [← ball_prod_same])
  have hWu : ∀ p ∈ W ×ˢ V, ∀ a, p ∈ D a := fun p hp a => mem_iInter.mp (hWV hp).2 a
  have hW₀ : W ⊆ W₀ := fun x hx => (hWV (show (x,u₀) ∈ W ×ˢ V from
    ⟨hx,Metric.mem_ball_self hδ⟩)).1.1
  have hGraph (p : MPt × H3ModQ) (hp : p ∈ W ×ˢ V) (a : Fin 3) :
      (G a).U (p.1,angle a p) = p.2 :=
    ((G a).graph_inv p.1 (hWu p hp a).1.1.1 p.2 (hWu p hp a).1.1.2
      (hWu p hp a).1.2).1
  have hVisible (p : MPt × H3ModQ) (hp : p ∈ W ×ˢ V) (a : Fin 3) :
      AtlasInChart O.OY (O.Q p.1 b₁ b₂ (p.2 0,p.2 1)) (I a) :=
    ((G a).visible p.1 (hWu p hp a).1.1.1 p.2 (hWu p hp a).1.1.2).1
  refine ⟨W,V,Metric.isOpen_ball,Metric.mem_ball_self hδ,hW₀,Metric.isOpen_ball,
    Metric.mem_ball_self hδ,?_,?_,?_,?_,?_,?_,rc_affine_time_window Metric.isOpen_ball (Metric.mem_ball_self hδ)⟩
  · exact fun a => ⟨chart_angle_center (G a),(hAngle a).mono fun p hp => (hWu p hp a).1.1⟩
  · exact fun p hp a =>
      ⟨(hWu p hp a).1.1.1,(hWu p hp a).1.1.2,(hWu p hp a).1.2,
        hGraph p hp a,hVisible p hp a⟩
  · intro p hp a b
    have hMem : p.1 ∈ Wm := hW₀ hp.1
    have hRoots := hR (I a) (I b) b₁ b₂ p.1 hMem (p.2 0,p.2 1)
      (hVisible p hp a) (hVisible p hp b)
    have hpOld := hPatch (I a) (I b) p.1 (b₁,b₂) (O.modPatch (I a)) (p.2 0,p.2 1) hMem
      (hWu p hp a).2.2.1 (hWu p hp a).2.2.2 (hVisible p hp a) (hVisible p hp b)
    exact ⟨by rw [hGraph p hp a],hRoots.2.1,hRoots.2.2.1,hpOld.1,hRoots.2.2.1.trans hpOld.2⟩
  · intro a b p hp
    have hPt := (hR (I a) (I b) b₁ b₂ p.1 (hW₀ hp.1) (p.2 0,p.2 1)
      (hVisible p hp a) (hVisible p hp b)).1
    have hU (k : Fin 2) : AnalyticAt ℂ (fun z : MPt × H3ModQ => z.2 k) p :=
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ MPt H3ModQ)).analyticAt p
    exact AnalyticAt.comp
      (f := fun z : MPt × H3ModQ => (z.1,z.2 0,z.2 1))
      (g := fun z : MPt × (ℂ × ℂ) => O.rootTrans (I a) (I b) z.1 b₁ b₂ z.2)
      hPt (((ContinuousLinearMap.fst ℂ MPt H3ModQ).analyticAt p).prod ((hU 0).prod (hU 1)))
  · exact fun p hp a b c => (hCoc (I a) (I b) (I c) b₁ b₂ p.1 (hW₀ hp.1)
      (p.2 0,p.2 1) (hVisible p hp a) (hVisible p hp b) (hVisible p hp c)).1
  · intro A p hp hA
    let r := fun (a b : Fin 3) => O.rootTrans (I a) (I b) p.1 b₁ b₂ (p.2 0,p.2 1)
    have hNe (a b : Fin 3) : r a b ≠ 0 :=
      (hR (I a) (I b) b₁ b₂ p.1 (hW₀ hp.1) (p.2 0,p.2 1)
        (hVisible p hp a) (hVisible p hp b)).2.1
    have hRoot : r 0 1 * r 1 2 = r 0 2 :=
      (hCoc (I 0) (I 1) (I 2) b₁ b₂ p.1 (hW₀ hp.1) (p.2 0,p.2 1)
        (hVisible p hp 0) (hVisible p hp 1) (hVisible p hp 2)).1
    dsimp only
    refine ⟨fun a b => div_ne_zero (mul_ne_zero (hNe a b) (hA b)) (hA a),?_⟩
    change (r 0 1 * A 1 (p.1,angle 1 p) / A 0 (p.1,angle 0 p)) *
        (r 1 2 * A 2 (p.1,angle 2 p) / A 1 (p.1,angle 1 p)) =
      r 0 2 * A 2 (p.1,angle 2 p) / A 0 (p.1,angle 0 p)
    have hA₀ : A 0 (p.1,angle 0 p) ≠ 0 := hA 0
    have hA₁ : A 1 (p.1,angle 1 p) ≠ 0 := hA 1
    rw [div_mul_div_comm, ← hRoot]
    exact (div_eq_div_iff (mul_ne_zero hA₀ hA₁) hA₀).2 (by ring)
end RootCoords

section RootFrames
open Set Filter
open scoped Topology
private def T_h_3_actual_shared_chart_root_frames_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (Rcal : H1GradedRootCalibrationV1 O) (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι)
    (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a)),
    let o := fun a (p : MPt × H3ModQ) =>
      let w := (G a).U p
      p1p1Coord β (O.modPatch (I a)) (w 0,w 1)
    let J := fun a (p : MPt × H3ModQ) =>
      (g2JacQ (fun q => h1ProjectiveAngleV1 (o a (p.1,q),1)) p.2).det
    x ∈ Rcal.base →
    (∀ a, (β.1 ≠ (O.modPatch (I a)).1 → u 0 ≠ 0) ∧
      (β.2 ≠ (O.modPatch (I a)).2 → u 1 ≠ 0)) →
    (∀ a, (p1p1Coord β (O.modPatch (I a)) (u 0,u 1), (1 : ℂ)) ∈ O.modDom x (I a)) →
    ∃ (W : Set MPt) (V : Set H3ModQ) (F : Fin 3 → MPt × H3ModQ → ℂ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ Rcal.base ∧
      IsOpen V ∧ (0 : H3ModQ) ∈ V ∧
      ∀ a, W ⊆ (G a).W ∧ V ⊆ (G a).VNew ∧
        AnalyticOnNhd ℂ (o a) (W ×ˢ V) ∧
        AnalyticOnNhd ℂ (J a) (W ×ˢ V) ∧
        AnalyticOnNhd ℂ (F a) (W ×ˢ V) ∧
        ∀ p ∈ W ×ˢ V, F a p ≠ 0 ∧ J a p ≠ 0 ∧
          F a p ^ 2 * Rcal.squareCoord p.1 (I a) (o a p) * J a p = 1
open Set Filter Metric ProjectiveTwistorEinsteinGerms.DirectionalDerivatives
open scoped Topology Matrix

private theorem local_square_factor
    (hRoot : T_7_1_holo_root_near_one)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {g : E → ℂ} {p : E}
    (hS : IsOpen S) (hp : p ∈ S) (hA : AnalyticOnNhd ℂ g S) (hn : g p ≠ 0) :
    ∃ (D : Set E) (c : E → ℂ), IsOpen D ∧ p ∈ D ∧ D ⊆ S ∧
      AnalyticOnNhd ℂ c D ∧ ∀ q ∈ D, c q ≠ 0 ∧ g q ≠ 0 ∧ c q ^ 2 * g q = 1 := by
  obtain ⟨r,root,hr,_,_,hRa,hRs⟩ := hRoot 2 (by norm_num) 1 zero_lt_one
  let g' := fun q => g q / g p
  have hGa : AnalyticOnNhd ℂ g' S := fun q hq => (hA q hq).div analyticAt_const hn
  let D := S ∩ g' ⁻¹' ball 1 r
  have hD : IsOpen D := hGa.continuousOn.isOpen_inter_preimage hS isOpen_ball
  have hpD : p ∈ D := ⟨hp,by change g p / g p ∈ ball (1 : ℂ) r; rw [div_self hn]; exact mem_ball_self hr⟩
  let z := Complex.exp (Complex.log (g p) / 2)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hzz : z ^ 2 = g p := by
    dsimp only [z]
    rw [pow_two,← Complex.exp_add,show Complex.log (g p) / 2 + Complex.log (g p) / 2 =
      Complex.log (g p) by ring,Complex.exp_log hn]
  let T := D ∩ g ⁻¹' {z : ℂ | z ≠ 0}
  have hTo : IsOpen T := (hA.continuousOn.mono (show D ⊆ S from inter_subset_left)).isOpen_inter_preimage hD isOpen_ne
  have hpT : p ∈ T := ⟨hpD,hn⟩
  let c := fun q => (z * root (g' q))⁻¹
  have hRt (q : E) (hq : q ∈ T) : root (g' q) ≠ 0 := by
    have hR := (hRs (g' q) hq.1.2).1
    intro hz₀
    have hz' : g' q ≠ 0 := div_ne_zero hq.2 hn
    apply hz'
    rw [← hR,hz₀,zero_pow (by decide)]
  refine ⟨T,c,hTo,hpT,(inter_subset_left.trans inter_subset_left),?_,?_⟩
  · intro q hq
    exact (analyticAt_const.mul ((hRa _ hq.1.2).comp (hGa _ hq.1.1))).inv
      (mul_ne_zero hz (hRt q hq))
  · intro q hq
    refine ⟨inv_ne_zero (mul_ne_zero hz (hRt q hq)),hq.2,?_⟩
    have hE : (z * root (g' q)) ^ 2 = g q := by
      rw [mul_pow,hzz,(hRs (g' q) hq.1.2).1]
      dsimp only [g']
      field_simp [hn]
    rw [show c q ^ 2 = ((z * root (g' q)) ^ 2)⁻¹ from inv_pow _ _,hE,inv_mul_cancel₀ hq.2]

private theorem analytic_jacobian {F : MPt × H3ModQ → H3ModQ} {S : Set (MPt × H3ModQ)}
    (hS : IsOpen S) (hF : AnalyticOnNhd ℂ F S) :
    AnalyticOnNhd ℂ (fun p => (g2JacQ (fun q => F (p.1,q)) p.2).det) S := by
  let J := fun p : MPt × H3ModQ => g2JacQ (fun q => F (p.1,q)) p.2
  have hJ (c d : Fin 2) : AnalyticOnNhd ℂ (fun p => J p c d) S := by
    intro p hp
    let Fc := fun z => F z c
    have hdiff (z : MPt × H3ModQ) (hz : z ∈ S) : AnalyticAt ℂ Fc z :=
      let pc : H3ModQ →L[ℂ] ℂ := ContinuousLinearMap.proj c
      AnalyticAt.comp (f := F) (g := pc) (pc.analyticAt _) (hF z hz)
    have he : (fun z : MPt × H3ModQ => fderiv ℂ Fc z (0,Pi.single d 1)) =ᶠ[𝓝 p]
        fun z => J z c d := Filter.eventually_of_mem (hS.mem_nhds hp) fun z hz => by
      have hIns : HasFDerivAt (fun q : H3ModQ => (z.1,q))
          (ContinuousLinearMap.inr ℂ MPt H3ModQ) z.2 :=
        (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
      have h := (hdiff z hz).differentiableAt.hasFDerivAt.comp z.2 hIns
      change _ = fderiv ℂ (fun q : H3ModQ => Fc (z.1,q)) z.2 (Pi.single d 1)
      exact (congrArg (fun D : H3ModQ →L[ℂ] ℂ => D (Pi.single d 1)) h.fderiv).symm
    exact (analyticAt_directional (hdiff p hp) (0,Pi.single d 1)).congr he
  intro p hp
  change AnalyticAt ℂ (fun z => (J z).det) p
  simp only [Matrix.det_fin_two]
  exact ((hJ 0 0 p hp).fun_mul (hJ 1 1 p hp)).fun_sub ((hJ 0 1 p hp).fun_mul (hJ 1 0 p hp))

private theorem chart_change_det_at_zero
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (h₁ : β.1 ≠ (O.modPatch i).1 → u 0 ≠ 0)
    (h₂ : β.2 ≠ (O.modPatch i).2 → u 1 ≠ 0) :
    (g2JacQ (fun q =>
      let w := G.U (x,q)
      h1ProjectiveAngleV1 (p1p1Coord β (O.modPatch i) (w 0,w 1),1)) 0).det ≠ 0 := by
  let σ := O.modPatch i
  let F := fun q : H3ModQ => let w := G.U (x,q); h1ProjectiveAngleV1 (p1p1Coord β σ (w 0,w 1),1)
  let g := fun q : H3ModQ => (![p1FactorCoord β.1 σ.1 (q 0 + u 0),
    p1FactorCoord β.2 σ.2 (q 1 + u 1)] : H3ModQ)
  have hFg : F =ᶠ[𝓝 (0 : H3ModQ)] g :=
    Filter.eventually_of_mem (G.open_new.mem_nhds G.center_new) fun q hq => by
      dsimp only [F,g]
      rw [(G.flat q hq).2]
      rfl
  let d₁ := if β.1 = σ.1 then (1 : ℂ) else -((u 0)^2)⁻¹
  let d₂ := if β.2 = σ.2 then (1 : ℂ) else -((u 1)^2)⁻¹
  let P₁ : H3ModQ →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let P₂ : H3ModQ →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  have hD₁ : HasFDerivAt (fun q => g q 0) (d₁ • P₁) 0 := by
    change HasFDerivAt (fun q : H3ModQ => p1FactorCoord β.1 σ.1 (P₁ q + u 0)) (d₁ • P₁) 0
    by_cases h : β.1 = σ.1
    · simpa only [p1FactorCoord,d₁,h,ite_true,one_smul] using P₁.hasFDerivAt.add_const (u 0)
    · simp only [p1FactorCoord,d₁,h,ite_false]
      have hOuter : HasDerivAt (fun z : ℂ => z⁻¹) (-((u 0)^2)⁻¹) (P₁ 0 + u 0) := by
        simpa only [map_zero,zero_add] using (hasDerivAt_inv (h₁ h))
      exact hOuter.comp_hasFDerivAt 0 (P₁.hasFDerivAt.add_const (u 0))
  have hD₂ : HasFDerivAt (fun q => g q 1) (d₂ • P₂) 0 := by
    change HasFDerivAt (fun q : H3ModQ => p1FactorCoord β.2 σ.2 (P₂ q + u 1)) (d₂ • P₂) 0
    by_cases h : β.2 = σ.2
    · simpa only [p1FactorCoord,d₂,h,ite_true,one_smul] using P₂.hasFDerivAt.add_const (u 1)
    · simp only [p1FactorCoord,d₂,h,ite_false]
      have hOuter : HasDerivAt (fun z : ℂ => z⁻¹) (-((u 1)^2)⁻¹) (P₂ 0 + u 1) := by
        simpa only [map_zero,zero_add] using (hasDerivAt_inv (h₂ h))
      exact hOuter.comp_hasFDerivAt 0 (P₂.hasFDerivAt.add_const (u 1))
  have hn₁ : d₁ ≠ 0 := by
    by_cases h : β.1 = σ.1
    · simp [d₁,h]
    · simp [d₁,h,h₁ h]
  have hn₂ : d₂ ≠ 0 := by
    by_cases h : β.2 = σ.2
    · simp [d₂,h]
    · simp [d₂,h,h₂ h]
  change (g2JacQ F 0).det ≠ 0
  have hE₁ : (fun q => F q 0) =ᶠ[𝓝 (0 : H3ModQ)] (fun q => g q 0) :=
    hFg.mono fun _ h => congrArg (fun w : H3ModQ => w 0) h
  have hE₂ : (fun q => F q 1) =ᶠ[𝓝 (0 : H3ModQ)] (fun q => g q 1) :=
    hFg.mono fun _ h => congrArg (fun w : H3ModQ => w 1) h
  simp only [Matrix.det_fin_two,g2JacQ,hE₁.fderiv_eq (𝕜 := ℂ),hE₂.fderiv_eq (𝕜 := ℂ),hD₁.fderiv,hD₂.fderiv]
  simpa [P₁,P₂] using mul_ne_zero hn₁ hn₂

private theorem original_angle_analytic {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    {p : MPt × H3ModQ} (hp : p ∈ G.W ×ˢ G.VNew)
    (h₁ : β.1 ≠ (O.modPatch i).1 → G.U p 0 ≠ 0)
    (h₂ : β.2 ≠ (O.modPatch i).2 → G.U p 1 ≠ 0) :
    AnalyticAt ℂ (fun p : MPt × H3ModQ =>
      p1p1Coord β (O.modPatch i) (G.U p 0,G.U p 1)) p := by
  have h (j : Fin 2) : AnalyticAt ℂ (fun p => G.U p j) p :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticAt _).comp (G.U_analytic p hp)
  apply AnalyticAt.prod
  · change AnalyticAt ℂ (fun p => if β.1 = (O.modPatch i).1 then G.U p 0 else (G.U p 0)⁻¹) p
    by_cases he : β.1 = (O.modPatch i).1
    · simpa [he] using h 0
    · simp only [he,ite_false]
      have hinv : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (G.U p 0) :=
        (analyticAt_id (𝕜 := ℂ) (z := G.U p 0)).inv (h₁ he)
      exact AnalyticAt.comp (f := fun z : MPt × H3ModQ => G.U z 0) (g := Inv.inv) hinv (h 0)
  · change AnalyticAt ℂ (fun p => if β.2 = (O.modPatch i).2 then G.U p 1 else (G.U p 1)⁻¹) p
    by_cases he : β.2 = (O.modPatch i).2
    · simpa [he] using h 1
    · simp only [he,ite_false]
      have hinv : AnalyticAt ℂ (fun z : ℂ => z⁻¹) (G.U p 1) :=
        (analyticAt_id (𝕜 := ℂ) (z := G.U p 1)).inv (h₂ he)
      exact AnalyticAt.comp (f := fun z : MPt × H3ModQ => G.U z 1) (g := Inv.inv) hinv (h 1)

private theorem actual_shared_chart_root_frames_v1
    (hRoot : T_7_1_holo_root_near_one) : T_h_3_actual_shared_chart_root_frames_v1 := by
  classical
  intro ι O x Rcal β u I G o J hx hGuard hMod
  let p₀ : MPt × H3ModQ := (x,0)
  have hOne (a : Fin 3) :
      ∃ (D : Set (MPt × H3ModQ)) (F : MPt × H3ModQ → ℂ),
        IsOpen D ∧ p₀ ∈ D ∧ D ⊆ (G a).W ×ˢ (G a).VNew ∧
        AnalyticOnNhd ℂ (o a) D ∧ AnalyticOnNhd ℂ (J a) D ∧ AnalyticOnNhd ℂ F D ∧
        ∀ p ∈ D, F p ≠ 0 ∧ J a p ≠ 0 ∧ F p ^ 2 * Rcal.squareCoord p.1 (I a) (o a p) * J a p = 1 := by
    let K := G a
    let σ := O.modPatch (I a)
    let H := K.W ×ˢ K.VNew
    have hH : IsOpen H := K.open_W.prod K.open_new
    have hpH : p₀ ∈ H := ⟨K.center_W,K.center_new⟩
    have hU (k : Fin 2) : ContinuousOn (fun p => K.U p k) H :=
      (continuous_apply k).comp_continuousOn K.U_analytic.continuousOn
    let S₁ : Set (MPt × H3ModQ) := if β.1 = σ.1 then H else H ∩ (fun p => K.U p 0) ⁻¹' {z | z ≠ 0}
    let S₂ : Set (MPt × H3ModQ) := if β.2 = σ.2 then H else H ∩ (fun p => K.U p 1) ⁻¹' {z | z ≠ 0}
    have h₁ : IsOpen S₁ ∧ p₀ ∈ S₁ ∧ S₁ ⊆ H ∧ ∀ p ∈ S₁, β.1 ≠ σ.1 → K.U p 0 ≠ 0 := by
      by_cases he : β.1 = σ.1
      · simp [S₁,he,hH,hpH]
      · simp only [S₁,he,ite_false]
        refine ⟨(hU 0).isOpen_inter_preimage hH isOpen_ne,⟨hpH,?_⟩,inter_subset_left,fun _ hp _ => hp.2⟩
        have h0 := (K.flat 0 K.center_new).2
        change K.U (x,0) 0 ≠ 0
        simpa [h0] using (hGuard a).1 he
    have h₂ : IsOpen S₂ ∧ p₀ ∈ S₂ ∧ S₂ ⊆ H ∧ ∀ p ∈ S₂, β.2 ≠ σ.2 → K.U p 1 ≠ 0 := by
      by_cases he : β.2 = σ.2
      · simp [S₂,he,hH,hpH]
      · simp only [S₂,he,ite_false]
        refine ⟨(hU 1).isOpen_inter_preimage hH isOpen_ne,⟨hpH,?_⟩,inter_subset_left,fun _ hp _ => hp.2⟩
        have h0 := (K.flat 0 K.center_new).2
        change K.U (x,0) 1 ≠ 0
        simpa [h0] using (hGuard a).2 he
    let S := S₁ ∩ S₂
    have hS : IsOpen S := h₁.1.inter h₂.1
    have hpS : p₀ ∈ S := ⟨h₁.2.1,h₂.2.1⟩
    have ho : AnalyticOnNhd ℂ (o a) S := fun p hp =>
      original_angle_analytic K (h₁.2.2.1 hp.1) (h₁.2.2.2 p hp.1) (h₂.2.2.2 p hp.2)
    let F₀ := fun p : MPt × H3ModQ => h1ProjectiveAngleV1 (o a p,1)
    have hF₀ : AnalyticOnNhd ℂ F₀ S := by
      intro p hp
      apply AnalyticAt.pi
      intro j
      fin_cases j
      · exact analyticAt_fst.comp (ho p hp)
      · exact analyticAt_snd.comp (ho p hp)
    have hJA : AnalyticOnNhd ℂ (J a) S := by
      change AnalyticOnNhd ℂ (fun p : MPt × H3ModQ => (g2JacQ (fun q => F₀ (p.1,q)) p.2).det) S
      exact analytic_jacobian (F := F₀) hS hF₀
    have hJ₀ : J a p₀ ≠ 0 := chart_change_det_at_zero K (hGuard a).1 (hGuard a).2
    have h0 : K.U (x,0) = u := by simpa only [zero_add] using (K.flat 0 K.center_new).2
    have ho₀ : o a p₀ = p1p1Coord β σ (u 0,u 1) :=
      congrArg (fun w : H3ModQ => p1p1Coord β σ (w 0,w 1)) h0
    obtain ⟨hN,hAA⟩ := Rcal.squareCoord_local x hx (I a) _ (hMod a)
    let s := fun p : MPt × H3ModQ => Rcal.squareCoord p.1 (I a) (o a p)
    have hsa : AnalyticAt ℂ s p₀ := by
      have hAA' : AnalyticAt ℂ (fun p : MPt × (ℂ × ℂ) => Rcal.squareCoord p.1 (I a) p.2)
          (x,o a p₀) := ho₀.symm ▸ hAA
      have hP₀ : AnalyticAt ℂ (fun p : MPt × H3ModQ => (p.1,o a p)) p₀ :=
        analyticAt_fst.prod (ho p₀ hpS)
      exact AnalyticAt.comp (f := fun p : MPt × H3ModQ => (p.1,o a p))
        (g := fun p : MPt × (ℂ × ℂ) => Rcal.squareCoord p.1 (I a) p.2) hAA' hP₀
    obtain ⟨N,hNs,hNopen,hNp⟩ := _root_.mem_nhds_iff.mp hsa.eventually_analyticAt
    let Q := fun p => s p * J a p
    have hQa : AnalyticOnNhd ℂ Q (S ∩ N) := fun p hp => (hNs hp.2).mul (hJA p hp.1)
    obtain ⟨D,F,hD,hDp,hDS,hFa,hF⟩ := local_square_factor hRoot
      (hS.inter hNopen) ⟨hpS,hNp⟩ hQa
      (mul_ne_zero (by simpa only [s,ho₀] using hN) hJ₀)
    have hDS' : D ⊆ S := hDS.trans inter_subset_left
    refine ⟨D,F,hD,hDp,hDS'.trans (inter_subset_left.trans h₁.2.2.1),ho.mono hDS',hJA.mono hDS',hFa,?_⟩
    intro p hp
    obtain ⟨hf,hQ,he⟩ := hF p hp
    refine ⟨hf,fun hz => hQ (by simp [Q,hz]),?_⟩
    simpa only [Q,s,mul_assoc] using he
  choose D F hDo hDp hDH hAo hAJ hAF hEq using hOne
  let N := (Rcal.base ×ˢ (univ : Set H3ModQ)) ∩ ⋂ a, D a
  have hN : IsOpen N := (Rcal.base_open.prod isOpen_univ).inter (isOpen_iInter_of_finite hDo)
  have hN₀ : p₀ ∈ N := ⟨⟨hx,mem_univ _⟩,mem_iInter.mpr hDp⟩
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hN p₀ hN₀
  have hNB : ball x r ×ˢ ball (0 : H3ModQ) r ⊆ N := by
    intro p hp
    exact hBall (by rw [mem_ball,Prod.dist_eq,max_lt_iff]; exact ⟨hp.1,hp.2⟩)
  have hND (a : Fin 3) : ball x r ×ˢ ball (0 : H3ModQ) r ⊆ D a :=
    fun _ hp => mem_iInter.mp (hNB hp).2 a
  refine ⟨ball x r,ball 0 r,F,isOpen_ball,mem_ball_self hr,?_,isOpen_ball,mem_ball_self hr,?_⟩
  · intro y hy
    exact (hNB (show (y,(0 : H3ModQ)) ∈ _ from ⟨hy,mem_ball_self hr⟩)).1.1
  · intro a
    exact ⟨fun y hy => (hDH a (hND a (show (y,(0 : H3ModQ)) ∈ _ from ⟨hy,mem_ball_self hr⟩))).1,
      fun q hq => (hDH a (hND a (show (x,q) ∈ _ from ⟨mem_ball_self hr,hq⟩))).2,
      (hAo a).mono (hND a),(hAJ a).mono (hND a),(hAF a).mono (hND a),fun p hp => hEq a p (hND a hp)⟩
end RootFrames

section RootFactors
open Set Filter
open scoped Topology
private def T_h_3_actual_shared_calibrated_root_factors_v1 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι),
    IsIndependentOperatorObjectV2 Lam O →
    ∃ W₀ : Set MPt, W₀ ∈ 𝓝 (0 : MPt) ∧ IsOpen W₀ ∧
      ∀ x ∈ W₀, ∀ (Rcal : H1GradedRootCalibrationV1 O) (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι)
        (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a)),
        h4HasLocalSkyModuleDataV1 O x → x ∈ Rcal.base →
        (∀ a, (β.1 ≠ (O.modPatch (I a)).1 → u 0 ≠ 0) ∧
          (β.2 ≠ (O.modPatch (I a)).2 → u 1 ≠ 0)) →
        (∀ a, (p1p1Coord β (O.modPatch (I a)) (u 0,u 1), (1 : ℂ)) ∈ O.modDom x (I a)) →
        ∃ (Z : Set MPt) (V Vnew : Set H3ModQ) (F : Fin 3 → MPt × H3ModQ → ℂ),
          let angle := fun a (p : MPt × H3ModQ) => ((G a).point p.1 p.2).2.1
          let oldCoord := fun a (p : MPt × H3ModQ) =>
            p1p1Coord β (O.modPatch (I a)) (p.2 0,p.2 1)
          let o := fun a (p : MPt × H3ModQ) => oldCoord a (p.1,(G a).U p)
          let J := fun a (p : MPt × H3ModQ) =>
            (g2JacQ (fun q => h1ProjectiveAngleV1 (o a (p.1,q),1)) p.2).det
          let root := fun a b (p : MPt × H3ModQ) =>
            O.rootTrans (I a) (I b) p.1 β.1 β.2 (p.2 0,p.2 1)
          let c := fun a b (p : MPt × H3ModQ) =>
            root a b p * F b (p.1,angle b p) / F a (p.1,angle a p)
          IsOpen Z ∧ x ∈ Z ∧ Z ⊆ Rcal.base ∧ IsOpen V ∧ u ∈ V ∧ IsOpen Vnew ∧ 0 ∈ Vnew ∧
          (∀ a, angle a (x,u) = 0 ∧ AnalyticOnNhd ℂ (angle a) (Z ×ˢ V) ∧
            AnalyticOnNhd ℂ (o a) (Z ×ˢ Vnew) ∧
            AnalyticOnNhd ℂ (J a) (Z ×ˢ Vnew) ∧
            AnalyticOnNhd ℂ (F a) (Z ×ˢ Vnew) ∧
            (∀ q ∈ Z ×ˢ Vnew, F a q ≠ 0 ∧
              F a q ^ 2 * Rcal.squareCoord q.1 (I a) (o a q) * J a q = 1) ∧
            ∀ p ∈ Z ×ˢ V, angle a p ∈ Vnew ∧ (G a).U (p.1,angle a p) = p.2 ∧
              F a (p.1,angle a p) ≠ 0 ∧
              F a (p.1,angle a p) ^ 2 * Rcal.squareCoord p.1 (I a) (oldCoord a p) *
                J a (p.1,angle a p) = 1) ∧
          (∀ a b, AnalyticOnNhd ℂ (c a b) (Z ×ˢ V)) ∧
          (∀ p ∈ Z ×ˢ V,
            (∀ a b, (∀ t : ℂ, t ≠ 0 →
              (oldCoord a p,t) ∈ opModDomOv O p.1 (I a) (I b)) ∧
              c a b p ≠ 0 ∧ root a b p ^ 2 =
              O.rootSquareId (I a) (I b) p.1 (O.modPatch (I a)).1 (O.modPatch (I a)).2 (oldCoord a p)) ∧
            c 0 1 p * c 1 2 p = c 0 2 p) ∧
          ∀ (U : Fin 3 → Set H3ModQ), (∀ a, IsOpen (U a) ∧ 0 ∈ U a) →
            ∀ R : ℝ, 0 < R →
            ∃ Ω : Set MPt, IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
              ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ μ ∈ Ω,
                x + t • μ ∈ Z ∧ ∀ a, angle a (x + t • μ,u) ∈ U a
open Set Filter Metric FixedTangent PlaneWaves CoordinateFields
open scoped Topology

private lemma rf_affine_time_window {W : Set MPt} {x : MPt}
    (hW : IsOpen W) (hx : x ∈ W) (R : ℝ) (hR : 0 < R) :
    ∃ Ω : Set MPt, IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
      ∀ t ∈ closedBall (0 : ℂ) R, ∀ μ ∈ Ω, x + t • μ ∈ W := by
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hW x hx
  have hδ : 0 < ε / R := div_pos hε hR
  refine ⟨ball 0 (ε / R),isOpen_ball,mem_ball_self hδ,?_⟩
  intro t ht μ hμ
  apply hεW
  have ht' : ‖t‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using ht
  have hμ' : ‖μ‖ < ε / R := by simpa only [Metric.mem_ball, dist_zero_right] using hμ
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht' (norm_nonneg _))
    (by simpa only [mul_comm R ‖μ‖] using (lt_div_iff₀ hR).mp hμ')


private theorem guard_open (s t : Bool) (k : Fin 2) :
    IsOpen ({q : H3ModQ | s ≠ t → q k ≠ 0}) := by
  by_cases h : s = t
  · simp [h]
  · have he : {q : H3ModQ | s ≠ t → q k ≠ 0} = (fun q : H3ModQ => q k) ⁻¹' ({0} : Set ℂ)ᶜ := by
      ext q
      change (s ≠ t → q k ≠ 0) ↔ q k ≠ 0
      exact ⟨fun hq => hq h,fun hq _ => hq⟩
    rw [he]
    exact (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.preimage (continuous_apply k)

private theorem changed_factor_nonzero (b s t : Bool) (u : ℂ)
    (hbs : b ≠ s → u ≠ 0) (hbt : b ≠ t → u ≠ 0)
    (hst : s ≠ t) : p1FactorCoord b s u ≠ 0 := by
  by_cases h : b = s
  · simpa only [p1FactorCoord,h,ite_true] using hbt (h.symm ▸ hst)
  · simpa only [p1FactorCoord,h,ite_false] using inv_ne_zero (hbs h)

private theorem rf_angle_coherent (β σ τ : P1P1Chart) (z : ℂ × ℂ) :
    p1p1Coord σ τ (p1p1Coord β σ z) = p1p1Coord β τ z := by
  have h (b s t : Bool) (c : ℂ) : p1FactorCoord s t (p1FactorCoord b s c) = p1FactorCoord b t c := by
    cases b <;> cases s <;> cases t <;> simp [p1FactorCoord]
  exact Prod.ext (h β.1 σ.1 τ.1 z.1) (h β.2 σ.2 τ.2 z.2)

private theorem same_chart_parameters (β σ : P1P1Chart) (z : ℂ × ℂ)
    (h₁ : β.1 ≠ σ.1 → z.1 ≠ 0) (h₂ : β.2 ≠ σ.2 → z.2 ≠ 0) :
    P1P1Same β.1 β.2 z σ.1 σ.2 (p1p1Coord β σ z) := by
  refine ⟨?_,?_⟩
  · by_cases h : β.1 = σ.1
    · exact Or.inl ⟨h, by simp [p1p1Coord,p1FactorCoord,h]⟩
    · exact Or.inr ⟨h,h₁ h,by simp [p1p1Coord,p1FactorCoord,h]⟩
  · by_cases h : β.2 = σ.2
    · exact Or.inl ⟨h, by simp [p1p1Coord,p1FactorCoord,h]⟩
    · exact Or.inr ⟨h,h₂ h,by simp [p1p1Coord,p1FactorCoord,h]⟩

private theorem physical_overlap {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {z : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hLocal : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q z ∧
      (∀ (a b : Bool) (u : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        (∀ i, AtlasInChart O.OY (O.Q z a b u) i →
          f1ContactToPhase (atlasCoord O.phiY (O.Q z a b u) i) t ∈ O.UOp i) ∧
        (∀ i j, AtlasInChart O.OY (O.Q z a b u) i →
          AtlasInChart O.OY (O.Q z a b u) j →
          f1ContactToPhase (atlasCoord O.phiY (O.Q z a b u) i) t ∈ O.OOp i j) ∧
        (∀ i j k, AtlasInChart O.OY (O.Q z a b u) i →
          AtlasInChart O.OY (O.Q z a b u) j → AtlasInChart O.OY (O.Q z a b u) k →
          f1ContactToPhase (atlasCoord O.phiY (O.Q z a b u) i) t ∈ O.O3Op i j k) ∧
        (∀ i j k l, AtlasInChart O.OY (O.Q z a b u) i →
          AtlasInChart O.OY (O.Q z a b u) j → AtlasInChart O.OY (O.Q z a b u) k →
          AtlasInChart O.OY (O.Q z a b u) l →
          f1ContactToPhase (atlasCoord O.phiY (O.Q z a b u) i) t ∈ O.O4Op i j k l)) ∧
      OpIsLocallyStandardModuleAtV2 O z)
    (β : P1P1Chart) (u : ℂ × ℂ) (i j : ι) (t : ℂ) (ht : t ≠ 0)
    (hi : AtlasInChart O.OY (O.Q z β.1 β.2 u) i)
    (hj : AtlasInChart O.OY (O.Q z β.1 β.2 u) j)
    (hgi : (β.1 ≠ (O.modPatch i).1 → u.1 ≠ 0) ∧ (β.2 ≠ (O.modPatch i).2 → u.2 ≠ 0))
    (hgj : (β.1 ≠ (O.modPatch j).1 → u.1 ≠ 0) ∧ (β.2 ≠ (O.modPatch j).2 → u.2 ≠ 0)) :
    (p1p1Coord β (O.modPatch i) u,t) ∈ opModDomOv O z i j := by
  obtain ⟨hSky,hCov,hStd⟩ := hLocal
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  let p := O.Q z β.1 β.2 u
  have hOn (σ : P1P1Chart) (h₁ : β.1 ≠ σ.1 → u.1 ≠ 0) (h₂ : β.2 ≠ σ.2 → u.2 ≠ 0)
      (k : ι) (hk : AtlasInChart O.OY p k) :
      AtlasInChart O.OY (O.Q z σ.1 σ.2 (p1p1Coord β σ u)) k := by
    let pσ := O.Q z σ.1 σ.2 (p1p1Coord β σ u)
    have he : AtlasSame O.OY O.phiY p pσ :=
      hSky.1 β.1 β.2 u σ.1 σ.2 _ (same_chart_parameters β σ u h₁ h₂)
    have hb : pσ.2 ∈ O.OY pσ.1 p.1 := by rw [← he.2]; exact hAt.2.2.2.2.1 _ _ he.1
    have hb' : O.phiY pσ.1 p.1 pσ.2 = p.2 := by rw [← he.2]; exact hAt.2.2.2.2.2.1 _ _ _ he.1
    exact (hAt.2.2.2.2.2.2.1 pσ.1 p.1 k pσ.2 hb (by rw [hb']; exact hk)).1
  let σ := O.modPatch i
  let τ := O.modPatch j
  let ui := p1p1Coord β σ u
  let uj := p1p1Coord β τ u
  have hσi := hOn σ hgi.1 hgi.2 i hi
  have hσj := hOn σ hgi.1 hgi.2 j hj
  have hτj := hOn τ hgj.1 hgj.2 j hj
  refine ⟨(hStd.2.1 i ui t).mpr ⟨ht,hσi⟩,?_,?_,hσi,hσj,
    (hCov σ.1 σ.2 ui t ht).2.1 i j hσi hσj,?_⟩
  · exact changed_factor_nonzero β.1 σ.1 τ.1 u.1 hgi.1 hgj.1
  · exact changed_factor_nonzero β.2 σ.2 τ.2 u.2 hgi.2 hgj.2
  · change (p1p1Coord σ τ ui,t) ∈ O.modDom z j
    have he : p1p1Coord σ τ ui = uj := rf_angle_coherent β σ τ u
    rw [he]
    exact (hStd.2.1 j uj t).mpr ⟨ht,hτj⟩

private theorem actual_shared_calibrated_root_factors_v1
    (hRoot : T_h_3_given_three_sky_graph_root_coordinates_v1)
    (hFrame : T_h_3_actual_shared_chart_root_frames_v1) :
    T_h_3_actual_shared_calibrated_root_factors_v1 := by
  intro ι Lam O hO
  obtain ⟨W₀,hW₀,hW₀o,hAt⟩ := hRoot O hO
  refine ⟨W₀,hW₀,hW₀o,?_⟩
  intro x hx Rcal β u I G hLocal hRcal hGuard hDom
  obtain ⟨W,V,hWo,hWx,_,hVo,hVu,hAng,hG,hOroot,haRoot,hProd,hRatio,_⟩ :=
    hAt x hx β.1 β.2 u I G hGuard
  obtain ⟨Wcal,Vcal,F,hWcalo,hWcalx,hWcalC,hVcalo,hVcal0,hF⟩ :=
    hFrame Rcal β u I G hRcal hGuard hDom
  let angle := fun a (p : MPt × H3ModQ) => ((G a).point p.1 p.2).2.1
  let Ωg := (W ×ˢ V) ∩ ⋂ a : Fin 3, angle a ⁻¹' Vcal
  have hΩg : IsOpen Ωg := by
    rw [show Ωg = ⋂ a : Fin 3, (W ×ˢ V) ∩ angle a ⁻¹' Vcal by ext z; simp [Ωg,forall_and]]
    exact isOpen_iInter_of_finite fun a =>
      ((hAng a).2.continuousOn).isOpen_inter_preimage (hWo.prod hVo) hVcalo
  let Good := ⋂ a : Fin 3,
    {q : H3ModQ | β.1 ≠ (O.modPatch (I a)).1 → q 0 ≠ 0} ∩
    {q : H3ModQ | β.2 ≠ (O.modPatch (I a)).2 → q 1 ≠ 0}
  have hGood : IsOpen Good := isOpen_iInter_of_finite fun a =>
    (guard_open _ _ _).inter (guard_open _ _ _)
  obtain ⟨Wsky,hWsky,hWskyo,_,hSkyAt⟩ := hLocal
  let Ω := Ωg ∩ ((Wcal ∩ Wsky) ×ˢ Good)
  have hΩ := hΩg.inter ((hWcalo.inter hWskyo).prod hGood)
  have hp : (x,u) ∈ Ω := by
    refine ⟨⟨⟨hWx,hVu⟩,mem_iInter.mpr ?_⟩,⟨⟨hWcalx,mem_of_mem_nhds hWsky⟩,mem_iInter.mpr hGuard⟩⟩
    intro a
    change angle a (x,u) ∈ Vcal
    rw [show angle a (x,u) = 0 from (hAng a).1]
    exact hVcal0
  obtain ⟨ε,hε,hεΩ⟩ := Metric.isOpen_iff.mp hΩ (x,u) hp
  let Z := ball x ε
  let V' := ball u ε
  have hZV : Z ×ˢ V' ⊆ Ω := fun p hp => hεΩ (by rwa [← ball_prod_same])
  have hZV' : Z ×ˢ V' ⊆ W ×ˢ V := fun p hp => (hZV hp).1.1
  have hZcal : Z ⊆ Wcal := fun p hp =>
    (hZV (show (p,u) ∈ Z ×ˢ V' from ⟨hp,mem_ball_self hε⟩)).2.1.1
  have hAngle (a : Fin 3) (p : MPt × H3ModQ) (hp : p ∈ Z ×ˢ V') : angle a p ∈ Vcal :=
    mem_iInter.mp (hZV hp).1.2 a
  have hFt (a : Fin 3) : AnalyticOnNhd ℂ (fun p => F a (p.1,angle a p)) (Z ×ˢ V') := by
    intro p hp
    exact AnalyticAt.comp (f := fun z : MPt × H3ModQ => (z.1,angle a z))
      ((hF a).2.2.2.2.1 (p.1,angle a p) ⟨hZcal hp.1,hAngle a p hp⟩)
      (((ContinuousLinearMap.fst ℂ MPt H3ModQ).analyticAt p).prod ((hAng a).2 p (hZV' hp)))
  have hNe (a : Fin 3) (p : MPt × H3ModQ) (hp : p ∈ Z ×ˢ V') : F a (p.1,angle a p) ≠ 0 :=
    ((hF a).2.2.2.2.2 (p.1,angle a p) ⟨hZcal hp.1,hAngle a p hp⟩).1
  refine ⟨Z,V',Vcal,F,isOpen_ball,mem_ball_self hε,hZcal.trans hWcalC,isOpen_ball,
    mem_ball_self hε,hVcalo,hVcal0,?_,?_,?_,?_⟩
  · intro a
    have hSub : Z ×ˢ Vcal ⊆ Wcal ×ˢ Vcal := prod_mono hZcal Subset.rfl
    refine ⟨(hAng a).1,(hAng a).2.mono hZV',(hF a).2.2.1.mono hSub,
      (hF a).2.2.2.1.mono hSub,(hF a).2.2.2.2.1.mono hSub,
      fun q hq => ⟨((hF a).2.2.2.2.2 q (hSub hq)).1, ((hF a).2.2.2.2.2 q (hSub hq)).2.2⟩,?_⟩
    intro p hp
    have hBack := (hG p (hZV' hp) a).2.2.2.1
    refine ⟨hAngle a p hp,hBack,hNe a p hp,?_⟩
    have hSq := ((hF a).2.2.2.2.2 (p.1,angle a p) ⟨hZcal hp.1,hAngle a p hp⟩).2.2
    let w := angle a p
    have hU : (G a).U (p.1,w) = p.2 := hBack
    have hSq' :
        F a (p.1,w) ^ 2 * Rcal.squareCoord p.1 (I a)
          (p1p1Coord β (O.modPatch (I a)) ((G a).U (p.1,w) 0,(G a).U (p.1,w) 1)) *
          (g2JacQ (fun q => h1ProjectiveAngleV1
            (p1p1Coord β (O.modPatch (I a)) ((G a).U (p.1,q) 0,(G a).U (p.1,q) 1),1)) w).det =
          1 := hSq
    rw [hU] at hSq'
    exact hSq'
  · intro a b p hp
    exact (((haRoot a b p (hZV' hp)).mul (hFt b p hp)).div (hFt a p hp) (hNe a p hp))
  · intro p hp
    obtain ⟨hn,hr⟩ := hRatio F p (hZV' hp) (fun a => hNe a p hp)
    have hVis (a : Fin 3) := (hG p (hZV' hp) a).2.2.2.2
    have hGu (a : Fin 3) := mem_iInter.mp (hZV hp).2.2 a
    exact ⟨fun a b => ⟨fun t ht => physical_overlap hO (hSkyAt p.1 (hZV hp).2.1.2)
      β (p.2 0,p.2 1) (I a) (I b) t ht (hVis a) (hVis b) (hGu a) (hGu b),
      hn a b,(hOroot p (hZV' hp) a b).2.2.2.2⟩,hr⟩
  · intro U hU R hR
    let Za := Z ∩ ⋂ a : Fin 3, (fun z => angle a (z,u)) ⁻¹' U a
    have hAngleCont (a : Fin 3) : ContinuousOn (fun z => angle a (z,u)) Z :=
      ((hAng a).2.continuousOn).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun z hz => hZV' (show (z,u) ∈ Z ×ˢ V' from ⟨hz,mem_ball_self hε⟩))
    have hZa : IsOpen Za := by
      rw [show Za = ⋂ a : Fin 3, Z ∩ (fun z => angle a (z,u)) ⁻¹' U a by ext z; simp [Za,forall_and]]
      exact isOpen_iInter_of_finite fun a => (hAngleCont a).isOpen_inter_preimage isOpen_ball (hU a).1
    have hZax : x ∈ Za := by
      refine ⟨mem_ball_self hε,mem_iInter.mpr ?_⟩
      intro a
      change angle a (x,u) ∈ U a
      rw [show angle a (x,u) = 0 from (hAng a).1]
      exact (hU a).2
    obtain ⟨Ω,hΩo,hΩ0,hInside⟩ := rf_affine_time_window hZa hZax R hR
    exact ⟨Ω,hΩo,hΩ0,fun t ht μ hμ => ⟨(hInside t ht μ hμ).1,
      fun a => mem_iInter.mp (hInside t ht μ hμ).2 a⟩⟩
end RootFactors

section AngularChain
open Filter Set
open scoped Topology Matrix
private def T_h_3_root_frames_angular_chain_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} (Rcal : H1GradedRootCalibrationV1 O)
    (i j : ι) (oᵢ oⱼ : G1Q → ℂ × ℂ) (χ : G1Q → G1Q) (q : G1Q) (Aᵢ Aⱼ r : ℂ),
    let σ := O.modPatch i
    let τ := O.modPatch j
    let Jᵢ := (g2JacQ (fun q => h1ProjectiveAngleV1 (oᵢ q,1)) q).det
    let Jⱼ := (g2JacQ (fun q => h1ProjectiveAngleV1 (oⱼ q,1)) (χ q)).det
    let detχ := (g2JacQ χ q).det
    x ∈ Rcal.base → (oᵢ q,(1 : ℂ)) ∈ opModDomOv O x i j →
    DifferentiableAt ℂ oᵢ q → DifferentiableAt ℂ χ q → DifferentiableAt ℂ oⱼ (χ q) →
    oⱼ ∘ χ =ᶠ[𝓝 q] p1p1Coord σ τ ∘ oᵢ →
    r ^ 2 = O.rootSquareId i j x σ.1 σ.2 (oᵢ q) →
    Aᵢ ^ 2 * Rcal.squareCoord x i (oᵢ q) * Jᵢ = 1 →
    Aⱼ ^ 2 * Rcal.squareCoord x j (oⱼ (χ q)) * Jⱼ = 1 →
    Jⱼ * detχ = h1RootRelJacV1 σ τ (oᵢ q) * Jᵢ ∧
    (r * Aⱼ / Aᵢ) ^ 2 = detχ
open Filter Set
open scoped Topology Matrix

private theorem jac_matrix {F : G1Q → G1Q} {q : G1Q} (hF : DifferentiableAt ℂ F q) :
    g2JacQ F q = LinearMap.toMatrix' (fderiv ℂ F q).toLinearMap := by
  ext i j
  let pr : G1Q →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h := (pr.hasFDerivAt (x := F q)).comp q hF.hasFDerivAt
  change fderiv ℂ (pr ∘ F) q (Pi.single j 1) = (LinearMap.toMatrix' (fderiv ℂ F q).toLinearMap) i j
  rw [h.fderiv]
  rfl

private theorem jac_comp {F G : G1Q → G1Q} {q : G1Q}
    (hF : DifferentiableAt ℂ F (G q)) (hG : DifferentiableAt ℂ G q) :
    g2JacQ (F ∘ G) q = g2JacQ F (G q) * g2JacQ G q := by
  rw [jac_matrix (hF.comp q hG),jac_matrix hF,jac_matrix hG,
    (hF.hasFDerivAt.comp q hG.hasFDerivAt).fderiv]
  exact LinearMap.toMatrix'_comp _ _

private def pack : (ℂ × ℂ) →L[ℂ] G1Q :=
  ContinuousLinearMap.pi fun n => if n = 0 then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

private def unpack : G1Q →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

private theorem pack_apply (p : ℂ × ℂ) : pack p = ![p.1,p.2] := by
  funext i
  fin_cases i <;> simp [pack]

private theorem unpack_pack (p : ℂ × ℂ) : unpack (pack p) = p := by
  rw [pack_apply]
  rfl

private theorem patch_jacobian {σ τ : P1P1Chart} {p : ℂ × ℂ}
    (h₁ : σ.1 ≠ τ.1 → p.1 ≠ 0) (h₂ : σ.2 ≠ τ.2 → p.2 ≠ 0) :
    let re := pack ∘ p1p1Coord σ τ ∘ unpack
    DifferentiableAt ℂ re (pack p) ∧ (g2JacQ re (pack p)).det = h1RootRelJacV1 σ τ p := by
  let a := if σ.1 = τ.1 then (1 : ℂ) else -(p.1 ^ 2)⁻¹
  let b := if σ.2 = τ.2 then (1 : ℂ) else -(p.2 ^ 2)⁻¹
  let ua : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
  let ub : (ℂ × ℂ) →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ
  have hA : HasFDerivAt (fun z : ℂ × ℂ => p1FactorCoord σ.1 τ.1 z.1) (a • ua) p := by
    by_cases h : σ.1 = τ.1
    · simp only [a,p1FactorCoord,h,ite_true,one_smul]
      change HasFDerivAt ua ua p
      exact ua.hasFDerivAt
    · simp only [a,p1FactorCoord,h,ite_false]
      exact (hasDerivAt_inv (h₁ h)).comp_hasFDerivAt p ua.hasFDerivAt
  have hB : HasFDerivAt (fun z : ℂ × ℂ => p1FactorCoord σ.2 τ.2 z.2) (b • ub) p := by
    by_cases h : σ.2 = τ.2
    · simp only [b,p1FactorCoord,h,ite_true,one_smul]
      change HasFDerivAt ub ub p
      exact ub.hasFDerivAt
    · simp only [b,p1FactorCoord,h,ite_false]
      exact (hasDerivAt_inv (h₂ h)).comp_hasFDerivAt p ub.hasFDerivAt
  have hD : HasFDerivAt (p1p1Coord σ τ) ((a • ua).prod (b • ub)) p := hA.prodMk hB
  have hU : HasFDerivAt unpack unpack (pack p) := unpack.hasFDerivAt
  have hDz : HasFDerivAt (p1p1Coord σ τ) ((a • ua).prod (b • ub)) (unpack (pack p)) :=
    (unpack_pack p).symm ▸ hD
  have hR := pack.hasFDerivAt.comp (pack p) (hDz.comp (pack p) hU)
  have hF := hR.differentiableAt
  refine ⟨hF,?_⟩
  rw [jac_matrix hF,hR.fderiv]
  have he : h1RootRelJacV1 σ τ p = a*b := by
    unfold h1RootRelJacV1
    rw [hD.fderiv]
    simp [ua,ub]
  rw [he]
  let L := (pack.comp (((a • ua).prod (b • ub)).comp unpack)).toLinearMap
  change (LinearMap.toMatrix' L).det = a * b
  have hM : LinearMap.toMatrix' L = !![a,0;0,b] := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change pack (((a • ua).prod (b • ub)) (unpack (Pi.single j 1))) i = _
    rw [pack_apply]
    fin_cases i <;> fin_cases j <;> simp [ua,ub,unpack]
  rw [hM,Matrix.det_fin_two]
  simp

private theorem root_frames_angular_chain_v1 : T_h_3_root_frames_angular_chain_v1 := by
  intro ι O x Rcal i j oᵢ oⱼ χ q Aᵢ Aⱼ r σ τ Jᵢ Jⱼ detχ hx hov hAi hχ hAj hEq hr hsi hsj
  let F := pack ∘ oᵢ
  let G := pack ∘ oⱼ
  let H := pack ∘ p1p1Coord σ τ ∘ unpack
  have hF : DifferentiableAt ℂ F q := pack.differentiableAt.comp q hAi
  have hG : DifferentiableAt ℂ G (χ q) := pack.differentiableAt.comp (χ q) hAj
  obtain ⟨hH,hHJ⟩ := patch_jacobian (σ := σ) (τ := τ) (p := oᵢ q) hov.2.1 hov.2.2.1
  have hFG : G ∘ χ =ᶠ[𝓝 q] H ∘ F := hEq.mono fun w hw => by
    change pack (oⱼ (χ w)) = pack (p1p1Coord σ τ (unpack (pack (oᵢ w))))
    rw [unpack_pack]
    exact congrArg pack hw
  have hJE : g2JacQ (G ∘ χ) q = g2JacQ (H ∘ F) q := by
    ext a b
    have he : (fun w => (G ∘ χ) w a) =ᶠ[𝓝 q] (fun w => (H ∘ F) w a) :=
      hFG.mono fun _ h => congrFun h a
    change fderiv ℂ (fun w => (G ∘ χ) w a) q (Pi.single b 1) =
      fderiv ℂ (fun w => (H ∘ F) w a) q (Pi.single b 1)
    rw [he.fderiv_eq]
  rw [jac_comp hG hχ,jac_comp hH hF] at hJE
  have hJ₁ : Jᵢ = (g2JacQ F q).det := by
    rfl
  have hJ₂ : Jⱼ = (g2JacQ G (χ q)).det := by
    rfl
  have hJ : Jⱼ * detχ = h1RootRelJacV1 σ τ (oᵢ q) * Jᵢ := by
    have he := congrArg Matrix.det hJE
    have hHJ' : (g2JacQ H (F q)).det = h1RootRelJacV1 σ τ (oᵢ q) := hHJ
    rwa [Matrix.det_mul,Matrix.det_mul,← hJ₂,← hJ₁,hHJ'] at he
  refine ⟨hJ,?_⟩
  have hcoord : oⱼ (χ q) = p1p1Coord σ τ (oᵢ q) := hEq.eq_of_nhds
  have hs := Rcal.square x hx i j (oᵢ q) 1 hov
  rw [← hr,← hcoord] at hs
  have hA : Aᵢ ≠ 0 := by
    intro hz
    simp [hz] at hsi
  have hCleared : r ^ 2 * Aⱼ ^ 2 = detχ * Aᵢ ^ 2 := by
    calc
      r ^ 2 * Aⱼ ^ 2 = r ^ 2 * Aⱼ ^ 2 * (Aᵢ ^ 2 * Rcal.squareCoord x i (oᵢ q) * Jᵢ) := by rw [hsi,mul_one]
      _ = Aᵢ ^ 2 * Aⱼ ^ 2 * (r ^ 2 * Rcal.squareCoord x i (oᵢ q)) * Jᵢ := by ring
      _ = (Aⱼ ^ 2 * Rcal.squareCoord x j (oⱼ (χ q))) *
          (h1RootRelJacV1 σ τ (oᵢ q) * Jᵢ) * Aᵢ ^ 2 := by rw [hs]; ring
      _ = detχ * Aᵢ ^ 2 := by rw [← hJ]; calc
        _ = (Aⱼ ^ 2 * Rcal.squareCoord x j (oⱼ (χ q)) * Jⱼ) * (detχ * Aᵢ ^ 2) := by ring
        _ = _ := by rw [hsj,one_mul]
  rw [div_pow,mul_pow,hCleared,mul_div_cancel_right₀ _ (pow_ne_zero 2 hA)]
end AngularChain

section AngleSquare
open Set Filter
open scoped Topology
private def T_h_3_given_physical_angle_root_square_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (Rcal : H1GradedRootCalibrationV1 O) (z : MPt) (q : H3ModQ) (V : Set H3ModQ) (Ai Aj r : ℂ),
    let σ := O.modPatch i
    let _τ := O.modPatch j
    let old := fun a (w : H3ModQ) => p1p1Coord β (O.modPatch a) (w 0,w 1)
    let angle := fun w => (K.point z w).2.1
    let χ := fun q => angle (G.U (z,q))
    let oi := fun q => old i (G.U (z,q))
    let oj := fun q => old j (K.U (z,q))
    let Ji := (g2JacQ (fun w => h1ProjectiveAngleV1 (oi w,1)) q).det
    let Jj := (g2JacQ (fun w => h1ProjectiveAngleV1 (oj w,1)) (χ q)).det
    z ∈ G.W → z ∈ K.W → q ∈ G.VNew → IsOpen V → V ⊆ K.VOld → G.U (z,q) ∈ V →
    (∀ w ∈ V, angle w ∈ K.VNew) →
    DifferentiableAt ℂ oi q → DifferentiableAt ℂ oj (χ q) →
    z ∈ Rcal.base → (oi q,(1 : ℂ)) ∈ opModDomOv O z i j →
    r ^ 2 = O.rootSquareId i j z σ.1 σ.2 (oi q) →
    Ai ^ 2 * Rcal.squareCoord z i (oi q) * Ji = 1 →
    Aj ^ 2 * Rcal.squareCoord z j (oj (χ q)) * Jj = 1 →
    (r * Aj / Ai) ^ 2 = (g2JacQ χ q).det
open Set Filter
open scoped Topology

private theorem sq_angle_coherent (β σ τ : P1P1Chart) (z : ℂ × ℂ) :
    p1p1Coord σ τ (p1p1Coord β σ z) = p1p1Coord β τ z := by
  have h (b s t : Bool) (c : ℂ) : p1FactorCoord s t (p1FactorCoord b s c) = p1FactorCoord b t c := by
    cases b <;> cases s <;> cases t <;> simp [p1FactorCoord]
  exact Prod.ext (h β.1 σ.1 τ.1 z.1) (h β.2 σ.2 τ.2 z.2)

private theorem given_physical_angle_root_square_v1
    (hChain : T_h_3_root_frames_angular_chain_v1) :
    T_h_3_given_physical_angle_root_square_v1 := by
  intro ι O x β u i j G K Rcal z q V Ai Aj r σ τ old angle χ oi oj Ji Jj
    hG hK hGq hVo hVold hVq hVnew hOi hOj hz hOv hr hAi hAj
  have hAffine (w : H3ModQ) : AnalyticAt ℂ (fun v : H3ModQ => (z,v)) w :=
    analyticAt_const.prod analyticAt_id
  have hU : AnalyticAt ℂ (fun w => G.U (z,w)) q := by
    exact (G.U_analytic (z,q) ⟨hG,hGq⟩).comp (hAffine q)
  have hAngle : AnalyticAt ℂ angle (G.U (z,q)) := by
    exact (K.angle_analytic (z,G.U (z,q)) ⟨hK,hVold hVq⟩).comp (hAffine (G.U (z,q)))
  have hχ : DifferentiableAt ℂ χ q := (AnalyticAt.comp (f := fun w : H3ModQ => G.U (z,w)) hAngle hU).differentiableAt
  have hNear : ∀ᶠ w in 𝓝 q, G.U (z,w) ∈ V :=
    hU.continuousAt.eventually (hVo.mem_nhds hVq)
  have hEq : oj ∘ χ =ᶠ[𝓝 q] p1p1Coord σ τ ∘ oi := hNear.mono fun w hw => by
    have hBack := (K.graph_inv z hK (G.U (z,w)) (hVold hw) (hVnew _ hw)).1
    change old j (K.U (z,χ w)) = p1p1Coord σ τ (old i (G.U (z,w)))
    change K.U (z,χ w) = G.U (z,w) at hBack
    rw [hBack]
    exact (sq_angle_coherent β σ τ _).symm
  exact (hChain Rcal i j oi oj χ q Ai Aj r hz hOv hOi hχ hOj hEq hr hAi hAj).2
end AngleSquare

section SharedRootMain
open Set Filter
open scoped Topology

theorem S_h_3_shared_root_on_actual_angles_and_mark_v2_v1
    (hHolRoot : T_7_1_holo_root_near_one) :
    T_h_3_shared_root_on_actual_angles_and_mark_v2 := by
  have hRoot : T_h_3_actual_shared_calibrated_root_factors_v1 :=
    actual_shared_calibrated_root_factors_v1
      given_three_sky_graph_root_coordinates_v1
      (actual_shared_chart_root_frames_v1 hHolRoot)
  have hSquare : T_h_3_given_physical_angle_root_square_v1 :=
    given_physical_angle_root_square_v1 root_frames_angular_chain_v1
  intro ι Lam O hO
  obtain ⟨W₀,hW₀,hWo,hRoot⟩ := hRoot O hO
  refine ⟨W₀,hW₀,hWo,?_⟩
  intro x hx Rcal β u I G hSky hBase hGuard hDom
  obtain ⟨Z,V,Vnew,F,hZ,hxZ,hZR,hV,huV,hVnew,h0Vnew,hChart,hAnal,hC,hShrink⟩ :=
    hRoot x hx Rcal β u I G hSky hBase hGuard hDom
  refine ⟨Z,V,Vnew,F,hZ,hxZ,hZR,hV,huV,hVnew,h0Vnew,
    fun a => ⟨(hChart a).2.2.2.2.1, fun p hp => ((hChart a).2.2.2.2.2.2 p hp).1, (hChart a).2.2.2.2.2.1⟩,
    fun p hp => (hC p hp).2,?_,?_,?_,hShrink⟩
  · intro a b P hP hLabel p hp
    exact ((hAnal a b) _ (hLabel hp)).comp (f := fun y : MPt × H3ModQ => (y.1,(G a).U y))
      (analyticAt_fst.prod ((G a).U_analytic p (hP hp)))
  · intro a b z q hp hzA hzB hq hOld hNew
    let w := (G a).U (z,q)
    let p := (z,w)
    let angleA := ((G a).point z w).2.1
    let angleB := ((G b).point z w).2.1
    let old := fun k (v : H3ModQ) => p1p1Coord β (O.modPatch (I k)) (v 0,v 1)
    let oi := fun v => old a ((G a).U (z,v))
    let oj := fun v => old b ((G b).U (z,v))
    have hAngleA : angleA = q := ((G a).graph z hzA q hq).2.1
    have hAffine (v : H3ModQ) : AnalyticAt ℂ (fun y : H3ModQ => (z,y)) v :=
      analyticAt_const.prod analyticAt_id
    have hOi : DifferentiableAt ℂ oi q :=
      ((((hChart a).2.2.1) (z,q)
        ⟨hp.1, hAngleA ▸ (((hChart a).2.2.2.2.2.2) p hp).1⟩).comp (f := fun y : H3ModQ => (z,y))
        (hAffine q)).differentiableAt
    have hOj : DifferentiableAt ℂ oj angleB :=
      ((((hChart b).2.2.1) (z,angleB)
        ⟨hp.1, (((hChart b).2.2.2.2.2.2) p hp).1⟩).comp (f := fun y : H3ModQ => (z,y))
        (hAffine angleB)).differentiableAt
    let B := (G b).VOld ∩ (fun y => ((G b).point z y).2.1) ⁻¹' (G b).VNew
    have hCont : ContinuousOn (fun y => ((G b).point z y).2.1) (G b).VOld := by
      intro y hy
      exact (((G b).angle_analytic (z,y) ⟨hzB,hy⟩).comp (f := fun v : H3ModQ => (z,v)) (hAffine y)).continuousAt.continuousWithinAt
    have hB : IsOpen B := hCont.isOpen_inter_preimage (G b).open_old (G b).open_new
    have hRootData := (hC p hp).1 a b
    have hCalA := (((hChart a).2.2.2.2.2.2) p hp).2.2.2
    have hCalB := (((hChart b).2.2.2.2.2.2) p hp).2.2.2
    have hBack := (((hChart b).2.2.2.2.2.2) p hp).2.1
    change (G b).U (z,angleB) = w at hBack
    have hRootEq := hRootData.2.2
    have hOv := hRootData.1 1 one_ne_zero
    have hJA : F a (z,q) ^ 2 * Rcal.squareCoord z (I a) (oi q) *
        (g2JacQ (fun v => h1ProjectiveAngleV1 (oi v,1)) q).det = 1 := by
      change F a (z,angleA) ^ 2 * Rcal.squareCoord z (I a) (old a w) *
        (g2JacQ (fun v => h1ProjectiveAngleV1 (oi v,1)) angleA).det = 1 at hCalA
      rw [hAngleA] at hCalA
      exact hCalA
    have hJB : F b (z,angleB) ^ 2 * Rcal.squareCoord z (I b) (oj angleB) *
        (g2JacQ (fun v => h1ProjectiveAngleV1 (oj v,1)) angleB).det = 1 := by
      change F b (z,angleB) ^ 2 * Rcal.squareCoord z (I b) (old b w) *
        (g2JacQ (fun v => h1ProjectiveAngleV1 (oj v,1)) angleB).det = 1 at hCalB
      rw [show oj angleB = old b w by unfold oj; rw [hBack]]
      exact hCalB
    refine ⟨hRootData.2.1,?_⟩
    have hS := hSquare (G a) (G b) Rcal z q B (F a (z,q)) (F b (z,angleB))
      (O.rootTrans (I a) (I b) z β.1 β.2 (w 0,w 1)) hzA hzB hq hB inter_subset_left
      ⟨hOld,hNew⟩ (fun _ hv => hv.2) hOi hOj (hZR hp.1) hOv hRootEq hJA hJB
    change (O.rootTrans (I a) (I b) z β.1 β.2 (w 0,w 1) * F b (z,angleB) /
      F a (z,angleA)) ^ 2 = _
    rw [hAngleA]
    exact hS
  · intro z hz
    have hLabel (a : Fin 3) : (G a).U (z,((G a).point z u).2.1) = u :=
      (((hChart a).2.2.2.2.2.2) (z,u) hz).2.1
    refine ⟨hLabel,?_,?_⟩
    · intro a b
      dsimp only
      rw [hLabel a]
      exact ((hC (z,u) hz).1 a b).2.1
    · dsimp only
      rw [hLabel 0, hLabel 1]
      exact (hC (z,u) hz).2

end SharedRootMain

end ProjectiveTwistorEinsteinGerms.Cards
