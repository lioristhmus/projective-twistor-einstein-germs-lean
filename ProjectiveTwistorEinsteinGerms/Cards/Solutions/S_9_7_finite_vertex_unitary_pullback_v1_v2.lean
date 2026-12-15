module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_unitary_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_phase_homogeneous_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_hamiltonian_velocity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_liouville_velocity_homogeneous_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_jet_clock_scaling_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_inverse_poisson_equation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_fundamental_principal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_skew_clock_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Filter Set
open scoped Topology BigOperators

private theorem phaseProjectionAnalytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun x : F1PhasePt => x.1 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp (i : Fin 3) : AnalyticAt ℂ (fun x : F1PhasePt => x.2 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  apply analyticAt_pi_iff.mpr
  intro a
  fin_cases a
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem phaseProjectionScale (q : F1PhasePt) (a : ℂ) (ha : a ≠ 0) :
    f1PhaseToContact (q.1, a • q.2) = f1PhaseToContact q := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha]

private theorem contactLiftConic (Z : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) (a : ℂ) (ha : a ≠ 0) :
    f1ContactSymplect Z c (q.1, a • q.2) =
      ((f1ContactSymplect Z c q).1, a • (f1ContactSymplect Z c q).2) := by
  unfold f1ContactSymplect
  rw [phaseProjectionScale q a ha]
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul] <;> ring

private def vertexPhaseOver (V : Set P9Pt) : Set F1PhasePt :=
  {q | q.2 0 ≠ 0 ∧ f1PhaseToContact q ∈ V}

private theorem vertexPhaseOver_open {V : Set P9Pt} (hV : IsOpen V) : IsOpen (vertexPhaseOver V) := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have hp0 : ContinuousAt (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous.continuousAt
  exact (hp0.eventually_ne hq.1).and
    ((phaseProjectionAnalytic q hq.1).continuousAt.eventually (hV.mem_nhds hq.2))

private theorem vertexPhaseOver_conic (V : Set P9Pt) : f1IsConic (vertexPhaseOver V) := by
  intro q hq c hc
  exact ⟨mul_ne_zero hc hq.1, (phaseProjectionScale q c hc).symm ▸ hq.2⟩


private def vertexSection (z : P9Pt) : F1PhasePt := f1ContactToPhase z 1

private def vertexScale (b : ℂ) (q : F1PhasePt) : F1PhasePt := (q.1,b • q.2)

private theorem vertexSectionProjected (z : P9Pt) : f1PhaseToContact (vertexSection z) = z := by
  funext i
  fin_cases i <;> simp [vertexSection, f1PhaseToContact, f1ContactToPhase]

private theorem vertexSectionAnalytic (z : P9Pt) : AnalyticAt ℂ vertexSection z := by
  let pr (j : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj j
  change AnalyticAt ℂ (fun w : P9Pt =>
    ((![w 0, w 1, w 4] : F1Coord), (![1, 1 * w 2, 1 * w 3] : F1Coord))) z
  refine AnalyticAt.prod ?_ ?_
  · refine AnalyticAt.pi (f := fun j (w : P9Pt) => (![w 0, w 1, w 4] : F1Coord) j) fun j => ?_
    fin_cases j
    · exact (pr 0).analyticAt z
    · exact (pr 1).analyticAt z
    · exact (pr 4).analyticAt z
  · refine AnalyticAt.pi (f := fun j (w : P9Pt) => (![1, 1 * w 2, 1 * w 3] : F1Coord) j) fun j => ?_
    fin_cases j
    · exact analyticAt_const
    · exact analyticAt_const.fun_mul ((pr 2).analyticAt z)
    · exact analyticAt_const.fun_mul ((pr 3).analyticAt z)

private theorem vertexScaleFromSection (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    vertexScale (q.2 0) (vertexSection (f1PhaseToContact q)) = q := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [vertexScale, vertexSection, f1ContactToPhase, f1PhaseToContact]
  · funext i
    fin_cases i <;> simp [vertexScale, vertexSection, f1ContactToPhase, f1PhaseToContact,
      smul_eq_mul, mul_div_cancel₀ _ hq]

private theorem vertexSectionGood (z : P9Pt) : vertexSection z ∈ f1ConicSector := by
  change (1 : ℂ) ≠ 0
  exact one_ne_zero

private theorem vertexScaleSectionChart {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    vertexScale (q.2 0)⁻¹ q = vertexSection (f1PhaseToContact q) := by
  have he := congrArg (vertexScale (q.2 0)⁻¹) (vertexScaleFromSection q hq)
  simpa [vertexScale, smul_smul, inv_mul_cancel₀ hq] using he.symm

private theorem vertexGoodNear {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ∀ᶠ w in 𝓝 q, w ∈ f1ConicSector := by
  let p₀ : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  exact p₀.continuous.continuousAt.eventually_ne hq

private theorem vertexMapAnalyticOnCone (L : ℂ × F1PhasePt → F1PhasePt)
    (hHom : ∀ a b q, b ≠ 0 → L (a,vertexScale b q) = vertexScale b (L (a,q)))
    (a : ℂ) (q : F1PhasePt) (hq : q ∈ f1ConicSector)
    (hA : AnalyticAt ℂ L (a,vertexSection (f1PhaseToContact q))) :
    AnalyticAt ℂ L (a,q) := by
  let s := fun x : ℂ × F1PhasePt => (x.1,vertexSection (f1PhaseToContact x.2))
  have hSA : AnalyticAt ℂ s (a,q) := by
    refine analyticAt_fst.prod ?_
    have hSnd : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => x.2) (a,q) := analyticAt_snd
    have hBase : AnalyticAt ℂ (vertexSection ∘ f1PhaseToContact) q :=
      (vertexSectionAnalytic (f1PhaseToContact q)).comp (phaseProjectionAnalytic q hq)
    exact hBase.comp hSnd
  have hLS : AnalyticAt ℂ (L ∘ s) (a,q) := hA.comp_of_eq hSA rfl
  let p₀ : (ℂ × F1PhasePt) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (0 : Fin 3)).comp
      ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
  have h := (analyticAt_fst.comp hLS).prod ((p₀.analyticAt _).smul (analyticAt_snd.comp hLS))
  refine h.congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (vertexGoodNear hq)] with x hgood
  change vertexScale (x.2.2 0) (L (x.1,vertexSection (f1PhaseToContact x.2))) = L x
  rw [← hHom _ _ _ hgood, vertexScaleFromSection _ hgood]

private theorem vertexScalarAnalyticOnCone (L : ℂ × F1PhasePt → ℂ)
    (hHom : ∀ a b q, b ≠ 0 → L (a,vertexScale b q) = b * L (a,q))
    (a : ℂ) (q : F1PhasePt) (hq : q ∈ f1ConicSector)
    (hA : AnalyticAt ℂ L (a,vertexSection (f1PhaseToContact q))) :
    AnalyticAt ℂ L (a,q) := by
  let s := fun x : ℂ × F1PhasePt => (x.1,vertexSection (f1PhaseToContact x.2))
  have hSA : AnalyticAt ℂ s (a,q) := by
    refine analyticAt_fst.prod ?_
    have hSnd : AnalyticAt ℂ (fun x : ℂ × F1PhasePt => x.2) (a,q) := analyticAt_snd
    have hBase : AnalyticAt ℂ (vertexSection ∘ f1PhaseToContact) q :=
      (vertexSectionAnalytic (f1PhaseToContact q)).comp (phaseProjectionAnalytic q hq)
    exact hBase.comp hSnd
  have hLS : AnalyticAt ℂ (L ∘ s) (a,q) := hA.comp_of_eq hSA rfl
  let p₀ : (ℂ × F1PhasePt) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (0 : Fin 3)).comp
      ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
  refine ((p₀.analyticAt _).fun_mul hLS).congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (vertexGoodNear hq)] with x hgood
  change x.2.2 0 * L (x.1,vertexSection (f1PhaseToContact x.2)) = L x
  rw [← hHom _ _ _ hgood, vertexScaleFromSection _ hgood]


set_option maxHeartbeats 1200000 in
theorem S_9_7_finite_vertex_unitary_pullback_v1_v2
    (hInverse : T_9_7_contact_phase_homogeneous_inverse_v1)
    (hVelocity : T_9_7_finite_hamiltonian_velocity_v1)
    (hHom : T_9_7_liouville_velocity_homogeneous_v1)
    (hClock : T_9_7_jet_clock_scaling_v1)
    (hPoisson : T_9_7_finite_vertex_inverse_poisson_equation_v1)
    (hFund : T_9_7_finite_vertex_fundamental_principal_v1)
    (hUnit : T_9_7_finite_skew_clock_unit_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_finite_vertex_unitary_pullback_v1 := by
  intro N U Z c Φ hU hData hFi z hz
  obtain ⟨hZ,hc,hZ₀,_⟩ := hData z hz
  have hUz : ∀ᶠ y in 𝓝 z, y ∈ U := hU.mem_nhds hz
  have hC₀ : ∀ᶠ y in 𝓝 z, c 0 y = 1 :=
    hUz.mono fun y hy => (hData y hy).2.2.2
  obtain ⟨I,_,_,hInv⟩ := hInverse Z c z hZ hc hZ₀ hC₀
  refine ⟨I,?_⟩
  intro Ψ F H b V q hq hqz
  obtain ⟨_,_,_,hLq,hRq,_,_,_⟩ := hInv q hq hqz
  refine ⟨hLq,hRq,?_⟩
  intro W hW hWcone hWgood hqw
  let G := fun x : ℂ × F1PhasePt => Ψ x.1 x.2
  let q₀ := vertexSection z
  have hgood₀ : q₀ ∈ f1ConicSector := vertexSectionGood z
  have hs₀ : f1PhaseToContact q₀ = z := vertexSectionProjected z
  have hW₀ : q₀ ∈ W := by
    have h := hWcone q hqw (q.2 0)⁻¹ (inv_ne_zero hq)
    change vertexScale (q.2 0)⁻¹ q ∈ W at h
    rw [vertexScaleSectionChart (q := q) hq, hqz] at h
    exact h
  obtain ⟨hF₀A,hG₀A,hF₀g,hL,hR,_,_,_⟩ := hInv q₀ hgood₀ hs₀
  have hF₀ : F (0,q₀) = q₀ := hF₀g.self_of_nhds
  have hG₀ : G (0,q₀) = q₀ := by
    have h := hL.self_of_nhds
    change G (0,F (0,q₀)) = q₀ at h
    rwa [hF₀] at h
  have hFS (a b : ℂ) (w : F1PhasePt) (hb : b ≠ 0) :
      F (a,vertexScale b w) = vertexScale b (F (a,w)) :=
    contactLiftConic (Z a) (c a) w b hb
  have hGS (a b : ℂ) (w : F1PhasePt) (hb : b ≠ 0) :
      G (a,vertexScale b w) = vertexScale b (G (a,w)) :=
    contactLiftConic (fun v => I (a,v)) (fun v => (c a (I (a,v)))⁻¹) w b hb
  have hHS (a b : ℂ) (w : F1PhasePt) (hb : b ≠ 0) :
      H (a,vertexScale b w) = b * H (a,w) := by
    change (∑ r, (F (a,G (a,vertexScale b w))).2 r *
      (fderiv ℂ F (a,G (a,vertexScale b w)) (1,0)).1 r) = b * H (a,w)
    rw [hGS a b w hb]
    exact hHom F hFS a b (G (a,w)) hb
  let θ := fun (x v : F1PhasePt) => ∑ r : Fin 3, x.2 r * v.1 r
  let Y := fun x : ℂ × F1PhasePt => fderiv ℂ F x (1,0)
  let C := fun x : ℂ × F1PhasePt => (x.1,G x)
  have hY : AnalyticAt ℂ Y (0,q₀) :=
    ((ContinuousLinearMap.apply ℂ F1PhasePt ((1 : ℂ),(0 : F1PhasePt))).analyticAt _).comp hF₀A.fderiv
  have hC : AnalyticAt ℂ C (0,q₀) := analyticAt_fst.prod hG₀A
  have hC₀ : C (0,q₀) = (0,q₀) := Prod.ext rfl hG₀
  let py (r : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
  let pp (r : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  have hHA : AnalyticAt ℂ H (0,q₀) := by
    change AnalyticAt ℂ (fun x => θ (F (C x)) (Y (C x))) (0,q₀)
    exact Finset.analyticAt_fun_sum Finset.univ fun r _ =>
      (((pp r).analyticAt _).comp (hF₀A.comp_of_eq hC hC₀)).fun_mul
        (((py r).analyticAt _).comp (hY.comp_of_eq hC hC₀))
  let emb := fun x : ℂ × P9Pt => (x.1,vertexSection x.2)
  have hEmb : ContinuousAt emb (0,z) := by
    have hs : ContinuousAt (fun x : ℂ × P9Pt => x.2) (0,z) := continuous_snd.continuousAt
    have hv : ContinuousAt vertexSection z := (vertexSectionAnalytic z).continuousAt
    have hVComp : ContinuousAt (vertexSection ∘ fun x : ℂ × P9Pt => x.2) (0,z) :=
      hv.comp hs
    exact continuous_fst.continuousAt.prodMk hVComp
  have hGW : ∀ᶠ x in 𝓝 ((0 : ℂ),q₀), G x ∈ W :=
    hG₀A.continuousAt.eventually (show W ∈ 𝓝 (G (0,q₀)) by rw [hG₀]; exact hW.mem_nhds hW₀)
  have hBox : ∀ᶠ x in 𝓝 ((0 : ℂ),z),
      x.2 ∈ U ∧ G (emb x) ∈ W ∧
      AnalyticAt ℂ F (emb x) ∧ AnalyticAt ℂ G (emb x) ∧ AnalyticAt ℂ H (emb x) ∧
      G (x.1,F (emb x)) = vertexSection x.2 ∧ F (x.1,G (emb x)) = vertexSection x.2 := by
    exact (continuous_snd.continuousAt.eventually hUz).and
      ((hEmb.eventually hGW).and ((hEmb.eventually hF₀A.eventually_analyticAt).and
        ((hEmb.eventually hG₀A.eventually_analyticAt).and ((hEmb.eventually hHA.eventually_analyticAt).and
          ((hEmb.eventually hL).and (hEmb.eventually hR))))))
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff_ball.mp hBox
  let D := ball z r
  let O := W ∩ (vertexPhaseOver D)
  have ho : IsOpen O := hW.inter (vertexPhaseOver_open isOpen_ball)
  have hCone : f1IsConic O := by
    intro x hx a ha
    exact ⟨hWcone x hx.1 a ha,vertexPhaseOver_conic D x hx.2 a ha⟩
  have hDo (a : ℂ) (u : P9Pt) (ha : a ∈ ball (0 : ℂ) r) (hu : u ∈ D) :
      (a,u) ∈ ball ((0 : ℂ),z) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨ha,hu⟩
  have hOU {w : F1PhasePt} (hw : w ∈ O) : f1PhaseToContact w ∈ U :=
    (hBall _ (hDo 0 _ (mem_ball_self hr) hw.2.2)).1
  have hMap (a : ℂ) (ha : a ∈ ball (0 : ℂ) r) : MapsTo (Ψ a) O W := by
    intro w hw
    change G (a,w) ∈ W
    have he := (congrArg (fun v => G (a,v)) (vertexScaleFromSection w hw.2.1)).symm.trans
      (hGS a (w.2 0) (vertexSection (f1PhaseToContact w)) hw.2.1)
    rw [he]
    exact hWcone _ (hBall _ (hDo a _ ha hw.2.2)).2.1 _ hw.2.1
  have hFA : AnalyticOnNhd ℂ F (ball (0 : ℂ) r ×ˢ O) := fun x hx =>
    vertexMapAnalyticOnCone F hFS x.1 x.2 hx.2.2.1
      (hBall _ (hDo x.1 _ hx.1 hx.2.2.2)).2.2.1
  have hGA : AnalyticOnNhd ℂ G (ball (0 : ℂ) r ×ˢ O) := fun x hx =>
    vertexMapAnalyticOnCone G hGS x.1 x.2 hx.2.2.1
      (hBall _ (hDo x.1 _ hx.1 hx.2.2.2)).2.2.2.1
  have hHA' : AnalyticOnNhd ℂ H (ball (0 : ℂ) r ×ˢ O) := fun x hx =>
    vertexScalarAnalyticOnCone H hHS x.1 x.2 hx.2.2.1
      (hBall _ (hDo x.1 _ hx.1 hx.2.2.2)).2.2.2.2.1
  have hFG (a : ℂ) (ha : a ∈ ball (0 : ℂ) r) (w : F1PhasePt) (hw : w ∈ O) :
      G (a,F (a,w)) = w ∧ F (a,G (a,w)) = w := by
    have hSec := (hBall _ (hDo a _ ha hw.2.2)).2.2.2.2.2
    let v := vertexSection (f1PhaseToContact w)
    let b := w.2 0
    have hStep : vertexScale b v = w := vertexScaleFromSection w hw.2.1
    constructor
    · calc
        G (a,F (a,w)) = G (a,F (a,vertexScale b v)) :=
          congrArg (fun u => G (a,F (a,u))) hStep.symm
        _ = vertexScale b (G (a,F (a,v))) := by rw [hFS _ _ _ hw.2.1,hGS _ _ _ hw.2.1]
        _ = w := (congrArg (vertexScale b) hSec.1).trans hStep
    · calc
        F (a,G (a,w)) = F (a,G (a,vertexScale b v)) :=
          congrArg (fun u => F (a,G (a,u))) hStep.symm
        _ = vertexScale b (F (a,G (a,v))) := by rw [hGS _ _ _ hw.2.1,hFS _ _ _ hw.2.1]
        _ = w := (congrArg (vertexScale b) hSec.2).trans hStep
  have hF0 (w : F1PhasePt) (hw : w ∈ O) : F (0,w) = w := by
    obtain ⟨_,_,hId,hc0⟩ := hData (f1PhaseToContact w) (hOU hw)
    change f1ContactToPhase (Z 0 (f1PhaseToContact w)) ((c 0 (f1PhaseToContact w))⁻¹ * w.2 0) = w
    have hZ0 : Z 0 (f1PhaseToContact w) = f1PhaseToContact w := hId.self_of_nhds
    rw [hZ0,hc0,inv_one,one_mul]
    apply Prod.ext
    · funext j
      fin_cases j <;> rfl
    · funext j
      fin_cases j
      · rfl
      · simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hw.2.1]
      · simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hw.2.1]
  have hG0 (w : F1PhasePt) (hw : w ∈ O) : G (0,w) = w := by
    have h := (hFG 0 (mem_ball_self hr) w hw).1
    rwa [hF0 w hw] at h
  have hHo (a : ℂ) (_ : a ∈ ball (0 : ℂ) r) : f1IsHomog 1 O (fun w => H (a,w)) := by
    intro w _ d hd
    change H (a,vertexScale d w) = d ^ (1 : ℤ) * H (a,w)
    rw [hHS a d w hd,zpow_one]
  have hOK : O ⊆ f1ConicSector := fun w hw => hWgood hw.1
  obtain ⟨hVA,hVU,hVL⟩ := hUnit N O r (fun x => -H x) hr ho hCone hOK
    (fun x hx => (hHA' x hx).neg)
    (fun a _ w _ d hd => by change -H (a,vertexScale d w) = _; rw [hHS a d w hd,zpow_one,mul_neg])
  refine ⟨r,hr,O,ho,hCone,⟨hqw,hq,by rw [hqz]; exact mem_ball_self hr⟩,inter_subset_left,hMap,
    hFA,hGA,hFG,fun w hw => ⟨hF0 w hw,hG0 w hw⟩,hHA',hHo,hVA,hVU,hVL,?_⟩
  intro P hP
  let obs := f1Principal 0 P
  let obsFlow := fun x : ℂ × F1PhasePt => obs (G x)
  have hObs : AnalyticOnNhd ℂ obs W := by
    have hEq : obs = f1Piece (f1ToDrop 0 P) 0 := by
      funext w
      change P 0 w.1 w.2 = P (0 - ((0 : ℕ) : ℤ)) w.1 w.2
      rw [Nat.cast_zero,sub_zero]
    rw [hEq]
    exact (hP.2.2.2.1 0).1
  have hObsFlow : AnalyticOnNhd ℂ obsFlow (ball (0 : ℂ) r ×ˢ O) := by
    intro x hx
    have hObsAt : AnalyticAt ℂ obs (G x) := hObs (G x) (hMap x.1 hx.1 hx.2)
    change AnalyticAt ℂ (obs ∘ G) x
    exact hObsAt.comp (hGA x hx)
  have hP' : f1ZIsAnalytic 0 O P :=
    ⟨fun d hd w hw => hP.1 d hd w hw.1,ho,hCone,
      fun k => ⟨(hP.2.2.2.1 k).1.mono inter_subset_left,
        fun w hw a ha => (hP.2.2.2.1 k).2 w hw.1 a ha⟩,
      fun K hK hKO => hP.2.2.2.2 K hK (hKO.trans inter_subset_left)⟩
  have hIH (w : F1PhasePt) (hw : w ∈ O) := hFA (0,w) ⟨mem_ball_self hr,hw⟩
  have hIG (w : F1PhasePt) (hw : w ∈ O) := hGA (0,w) ⟨mem_ball_self hr,hw⟩
  have hHH (w : F1PhasePt) (hw : w ∈ O) := hHA' (0,w) ⟨mem_ball_self hr,hw⟩
  have hProdNear (w : F1PhasePt) (hw : w ∈ O) :
      ∀ᶠ x in 𝓝 ((0 : ℂ),w), x ∈ ball (0 : ℂ) r ×ˢ O :=
    (isOpen_ball.prod ho).mem_nhds ⟨mem_ball_self hr,hw⟩
  have hJointLeft (w : F1PhasePt) (hw : w ∈ O) :
      ∀ᶠ x in 𝓝 ((0 : ℂ),w), G (x.1,F x) = x.2 :=
    (hProdNear w hw).mono fun x hx => (hFG x.1 hx.1 x.2 hx.2).1
  have hJointRight (w : F1PhasePt) (hw : w ∈ O) :
      ∀ᶠ x in 𝓝 ((0 : ℂ),w), F (x.1,G x) = x.2 :=
    (hProdNear w hw).mono fun x hx => (hFG x.1 hx.1 x.2 hx.2).2
  let X := fun x : ℂ × F1PhasePt =>
    let d := fderiv ℂ H x
    ((fun i : Fin 3 => d (0,0,Pi.single i 1)),(fun i : Fin 3 => -d (0,Pi.single i 1,0)))
  have hWeighted (w : F1PhasePt) (hw : w ∈ O) (i : Fin 3) :
      jetTrunc N (fun ε => ε * (Y (ε,w)).1 i) =
        jetTrunc N (fun ε => ε * (X (ε,F (ε,w))).1 i) ∧
      jetTrunc N (fun ε => ε * (Y (ε,w)).2 i) =
        jetTrunc N (fun ε => ε * (X (ε,F (ε,w))).2 i) := by
    cases N with
    | zero =>
      have hZero (a d : ℂ → ℂ) :
          jetTrunc 0 (fun ε => ε * a ε) = jetTrunc 0 (fun ε => ε * d ε) := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hEq,_,_⟩ := hCal.1
        refine (hEq 0 _ _).2 fun j hj => ?_
        have h : j = 0 := Nat.eq_zero_of_le_zero hj
        subst j
        simp [ampTaylorCoeff]
      exact ⟨hZero _ _,hZero _ _⟩
    | succ n =>
      have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε,w)) 0 := analyticAt_id.prod analyticAt_const
      have hNearOut : ∀ᶠ ε in 𝓝 (0 : ℂ), F (ε,w) ∈ O := by
        have hAlong : AnalyticAt ℂ (fun ε => F (ε,w)) 0 :=
          (hIH w hw).comp (f := fun ε : ℂ => (ε,w)) hLine
        exact hAlong.continuousAt.eventually (show O ∈ 𝓝 (F (0,w)) from by
          rw [hF0 w hw]; exact ho.mem_nhds hw)
      have hLeft : ∀ᶠ ε in 𝓝 (0 : ℂ),
          (fun y => G (ε,F (ε,y))) =ᶠ[𝓝 w] id := by
        filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ε hε
        filter_upwards [ho.mem_nhds hw] with y hy
        exact (hFG ε hε y hy).1
      have hRight : ∀ᶠ ε in 𝓝 (0 : ℂ),
          (fun y => F (ε,G (ε,y))) =ᶠ[𝓝 (F (ε,w))] id := by
        filter_upwards [ball_mem_nhds (0 : ℂ) hr,hNearOut] with ε hε hOut
        filter_upwards [ho.mem_nhds hOut] with y hy
        exact (hFG ε hε y hy).2
      have hSpatialForm : ∀ᶠ y in 𝓝 w, ∀ v : F1PhasePt,
          jetTrunc (n + 1) (fun ε => θ (F (ε,y)) (fderiv ℂ F (ε,y) (0,v))) =
            algebraMap ℂ (JetAlgebra (n+1)) (θ y v) := by
        filter_upwards [ho.mem_nhds hw] with y hy
        obtain ⟨hF,law⟩ := hFi y hy.2.1 (hOU hy)
        intro v
        have hLineY : AnalyticAt ℂ (fun ε : ℂ => (ε,y)) 0 := analyticAt_id.prod analyticAt_const
        refine (hCal.1.2.1 (n + 1) ?_).trans (law v)
        filter_upwards [hLineY.continuousAt.eventually hF.eventually_analyticAt] with ε he
        have hS : HasFDerivAt (fun z : F1PhasePt => (ε,z)) (ContinuousLinearMap.inr ℂ ℂ F1PhasePt) y :=
          (hasFDerivAt_const ε y).prodMk (hasFDerivAt_id y)
        have hD : fderiv ℂ (Φ ε) y v = fderiv ℂ F (ε,y) (0,v) :=
          congrArg (fun L : F1PhasePt →L[ℂ] F1PhasePt => L v)
            (he.differentiableAt.hasFDerivAt.comp y hS).fderiv
        exact congrArg (θ (F (ε,y))) hD.symm
      obtain ⟨_,hVX⟩ := hVelocity n F G w (hIH w hw)
        (by rw [hF0 w hw]; exact hIG w hw) hLeft hRight hSpatialForm
      have hV : AnalyticAt ℂ (fun ε => Y (ε,w)) 0 :=
        (((ContinuousLinearMap.apply ℂ F1PhasePt ((1 : ℂ),(0 : F1PhasePt))).analyticAt _).comp
          (hIH w hw).fderiv).comp_of_eq hLine rfl
      have hMov : AnalyticAt ℂ (fun ε : ℂ => (ε,F (ε,w))) 0 :=
        analyticAt_id.prod ((hIH w hw).comp_of_eq hLine rfl)
      have hMov₀ : ((0 : ℂ),F (0,w)) = (0,w) := Prod.ext rfl (hF0 w hw)
      have hDer (v : ℂ × F1PhasePt) :
          AnalyticAt ℂ (fun ε => fderiv ℂ H (ε,F (ε,w)) v) 0 :=
        (((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (hHH w hw).fderiv).comp_of_eq hMov hMov₀
      have hVY : AnalyticAt ℂ (fun ε => (Y (ε,w)).1 i) 0 :=
        ((py i).analyticAt _).comp hV
      have hVP : AnalyticAt ℂ (fun ε => (Y (ε,w)).2 i) 0 :=
        ((pp i).analyticAt _).comp hV
      have hXY : AnalyticAt ℂ (fun ε => (X (ε,F (ε,w))).1 i) 0 :=
        hDer (0,0,Pi.single i 1)
      have hXP : AnalyticAt ℂ (fun ε => (X (ε,F (ε,w))).2 i) 0 :=
        (hDer (0,Pi.single i 1,0)).neg
      exact ⟨by simpa only [one_mul] using hClock n _ _ hVY hXY (hVX i).1 1,
        by simpa only [one_mul] using hClock n _ _ hVP hXP (hVX i).2 1⟩
  have hONear (w : F1PhasePt) (hw : w ∈ O) : ∀ᶠ y in 𝓝 w, y ∈ O := ho.mem_nhds hw
  have hODE (w : F1PhasePt) (hw : w ∈ O) := hPoisson N F G H obs w
    (hF0 w hw) (hG0 w hw) (hIH w hw) (hIG w hw) (hHH w hw) (hObs w hw.1)
    (hJointLeft w hw) (hJointRight w hw)
    ((hONear w hw).mono fun y hy i => hWeighted y hy i)
  exact hFund N O r (fun x => -H x) obsFlow P hr ho hCone
    (fun x hx => (hHA' x hx).neg) hObsFlow
    (fun a _ x hx d hd => by
      change -H (a,vertexScale d x) = _; rw [hHS a d x hd,zpow_one,mul_neg])
    hP' (fun w hw => congrArg obs (hG0 w hw)) (fun w hw => (hODE w hw).2.2)

end ProjectiveTwistorEinsteinGerms.Cards

end
