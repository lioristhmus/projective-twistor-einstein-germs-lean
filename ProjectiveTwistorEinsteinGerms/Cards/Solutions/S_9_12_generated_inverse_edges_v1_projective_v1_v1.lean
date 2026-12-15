module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_inverse_edges_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_analytic_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_local_transport_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_sheaf_inverses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

-- Read both stored coordinates at a point of the actual ray atlas.
private theorem pull912_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem pull912_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact])
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem genLocal_read {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {ℓ ℓMax K Cc : ℝ} (hB : IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc)
    (i j : K5Chart) (μ : H1PassiveParameterV1 k) (y : P9Pt)
    (hp : μ.1 ∈ B.nearby) (ht : μ.2 ∈ closedBall (0 : ℂ) B.Tc)
    (hy : y ∈ (B.ray μ.1 μ.2).2.1 i j) :
    let F := fun (i j : K5Chart) (ν : H1PassiveParameterV1 k) => storedPoint (B.Y ν.1 ν.2) i j
    let c := fun (ν : H1PassiveParameterV1 k) => B.Y ν.1 ν.2 (.multiplier i j false)
    AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × P9Pt => F i j x.1 x.2) (μ,y) ∧
      AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × P9Pt => c x.1 x.2) (μ,y) ∧
      c μ y ≠ 0 ∧ F i j μ y ∈ (B.ray μ.1 μ.2).2.1 j i ∧
      F j i μ (F i j μ y) = y ∧
      ∀ v : P9Pt, p81ContactForm (F i j μ y) (fderiv ℂ (F i j μ) y v) =
        c μ y * p81ContactForm y v := by
  intro F c
  obtain ⟨hLaunch, _, _, _, _, _, _, _, hCoc⟩ := hB
  obtain ⟨_, hBuffer, _, _, _, hStored, _, _, hNormalize⟩ := hLaunch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCore⟩ := hBuffer
  obtain ⟨_, _, hChart, _, hGeom, _, _, _, hRay, _⟩ := hNormalize μ.1 hp μ.2 ht
  have hBack := (hCoc.2.2.2.2.1 μ.1 hp μ.2 ht).2.1 i j y hy
  have hAt := hGeom.2.2.2.2.2.2.2.1
  have hRead := hGeom.2.2.2.2.2.2.2.2.2
  have hSwap : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × P9Pt =>
      (x.1.1, x.1.2, x.2)) (μ,y) :=
    (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  refine ⟨?_, ?_, left_ne_zero_of_mul_eq_one (hRead i j y hy).2.2.1,
    hBack.1, hBack.2.1, ?_⟩
  · refine AnalyticAt.pi fun d => ?_
    have h := hStored (.contact i j d)
    change componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.contact i j d))
      (fun p ε => B.Y p ε (.contact i j d)) at h
    exact (h (μ.1, μ.2, y) ⟨hp,ht,(hCore (.contact i j d)).2.2.1
      ((hGeom.2.1 i j d hy).1)⟩).comp_of_eq hSwap rfl
  · have h := hStored (.multiplier i j false)
    change componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.multiplier i j false))
      (fun p ε => B.Y p ε (.multiplier i j false)) at h
    exact (h (μ.1, μ.2, y) ⟨hp,ht,(hCore (.multiplier i j false)).2.2.1
      (hGeom.2.2.2.1 i j false hy)⟩).comp_of_eq hSwap rfl
  · intro v
    let S := B.ray μ.1 μ.2
    have hC := hRay.1.1.2.1.2.2.2.2 i j y hy v
    have hMap := hAt.2.2.2.2.1 i j hy
    have he : S.2.2.1 i j =ᶠ[𝓝 y] F i j μ :=
      eventually_of_mem ((hAt.2.1 i j).1.mem_nhds hy) (fun z hz => (hRead i j z hz).1)
    rw [hChart.1 i y ((hAt.2.1 i j).2 hy), hChart.1 j _ ((hAt.2.1 j i).2 hMap),
      (hRead i j y hy).1, (hRead i j y hy).2.1, he.fderiv_eq] at hC
    exact hC

private theorem gs_lift_analytic (u : P9Pt × ℂ) :
    AnalyticAt ℂ (fun z : P9Pt × ℂ => f1ContactToPhase z.1 z.2) u := by
  have hy (i : Fin 5) : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.1 i) u :=
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt u.1).comp analyticAt_fst
  have ht : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.2) u := analyticAt_snd
  unfold f1ContactToPhase
  refine (AnalyticAt.pi fun i => ?_).prod (AnalyticAt.pi fun i => ?_)
  · fin_cases i
    · exact hy 0
    · exact hy 1
    · exact hy 4
  · fin_cases i
    · exact ht
    · exact ht.mul (hy 2)
    · exact ht.mul (hy 3)

private theorem gs_project_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.1).comp analyticAt_fst
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.2).comp analyticAt_snd
  unfold f1PhaseToContact
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem gs_analytic_phase {k : ℕ}
    (Φ : H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c : H1PassiveParameterV1 k → P9Pt → ℂ)
    (u : H1PassiveParameterV1 k × F1PhasePt) (hu : u.2.2 0 ≠ 0)
    (hΦ : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × P9Pt => Φ v.1 v.2)
      (u.1, f1PhaseToContact u.2))
    (hc : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × P9Pt => c v.1 v.2)
      (u.1, f1PhaseToContact u.2))
    (hne : (f1ContactSymplect (Φ u.1) (c u.1) u.2).2 0 ≠ 0) :
    AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt =>
      f1ContactSymplect (Φ v.1) (c v.1) v.2) u := by
  have hn : c u.1 (f1PhaseToContact u.2) ≠ 0 := by
    intro h
    change (c u.1 (f1PhaseToContact u.2))⁻¹ * u.2.2 0 ≠ 0 at hne
    simp [h] at hne
  let P := fun v : H1PassiveParameterV1 k × F1PhasePt => (v.1, f1PhaseToContact v.2)
  have hP : AnalyticAt ℂ P u :=
    analyticAt_fst.prod ((gs_project_analytic u.2 hu).comp analyticAt_snd)
  have hMomentum : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt => v.2.2 0) u :=
    (((ContinuousLinearMap.proj 0 : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) F1PhasePt)).analyticAt u
  have hY : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt => Φ v.1 (f1PhaseToContact v.2)) u := hΦ.comp_of_eq hP rfl
  have hM : AnalyticAt ℂ (fun v : H1PassiveParameterV1 k × F1PhasePt => c v.1 (f1PhaseToContact v.2)) u := hc.comp_of_eq hP rfl
  exact (gs_lift_analytic _).comp (hY.prod ((hM.inv hn).mul hMomentum))

private theorem rayPhase {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    {ℓ ℓMax K Cc : ℝ} (hB : IsUniformAnalyticNormalization P a W B ℓ ℓMax K Cc)
    (hL : T_9_7_contact_lift_liouville_v1)
    (i j : K5Chart) (ν : H1PassiveParameterV1 k) (q : F1PhasePt)
    (hp : ν.1 ∈ B.nearby) (ht : ν.2 ∈ closedBall (0 : ℂ) B.Tc)
    (hq : q ∈ f1ConicSector) (hy : f1PhaseToContact q ∈ (B.ray ν.1 ν.2).2.1 i j) :
    let E := H1PassiveParameterV1 k
    let F := fun (i j : K5Chart) (ν : E) => storedPoint (B.Y ν.1 ν.2) i j
    let c := fun (i j : K5Chart) (ν : E) => B.Y ν.1 ν.2 (.multiplier i j false)
    let f := fun i j ν => f1ContactSymplect (F i j ν) (c i j ν)
    AnalyticAt ℂ (fun x : E × F1PhasePt => f i j x.1 x.2) (ν,q) ∧
    f j i ν (f i j ν q) = q ∧
    ∀ v : F1PhasePt,
      ∑ a : Fin 3, (f i j ν q).2 a * (fderiv ℂ (f i j ν) q v).1 a =
        ∑ a : Fin 3, q.2 a * v.1 a := by
  intro E F c f
  let y := f1PhaseToContact q
  obtain ⟨ha,hc,hn,hrev,hb,hd⟩ := genLocal_read hB i j ν y hp ht hy
  have hn' : (c i j ν y)⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hn) hq
  have hψ := gs_analytic_phase (F i j) (c i j) (ν,q) hq ha hc hn'
  refine ⟨hψ,?_,?_⟩
  · obtain ⟨_,_,_,_,hGeom,_,_,_,hRay,_⟩ := hB.1.2.2.2.2.2.2.2.2 ν.1 hp ν.2 ht
    let S := B.ray ν.1 ν.2
    have hAt := hGeom.2.2.2.2.2.2.2.1
    have hRead := hGeom.2.2.2.2.2.2.2.2.2
    have hBundle : IsHoloLineBundle S.1 S.2.1 S.2.2.1 S.2.2.2.2.1 :=
      hRay.1.1.2.1.1
    have hcc : c j i ν (F i j ν y) * c i j ν y = 1 := by
      have he := hBundle.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
      rw [hBundle.2.1 i y ((hAt.2.1 i j).2 hy), (hRead i j y hy).1,
        (hRead j i _ hrev).2.1, (hRead i j y hy).2.1] at he
      exact he
    change f1ContactSymplect (F j i ν) (c j i ν)
      (f1ContactToPhase (F i j ν y) ((c i j ν y)⁻¹ * q.2 0)) = q
    unfold f1ContactSymplect
    rw [pull912_phaseToContact_contactToPhase _ hn']
    change f1ContactToPhase (F j i ν (F i j ν y))
      ((c j i ν (F i j ν y))⁻¹ * ((c i j ν y)⁻¹ * q.2 0)) = q
    have he : F j i ν (F i j ν y) = y := hb
    rw [he, ← mul_assoc, ← mul_inv, hcc, inv_one, one_mul]
    exact pull912_contactToPhase_phaseToContact hq
  · have hdF : AnalyticAt ℂ (F i j ν) y :=
      ha.comp_of_eq (analyticAt_const.prod analyticAt_id :
        AnalyticAt ℂ (fun z : P9Pt => (ν,z)) y) rfl
    have hdf : AnalyticAt ℂ (f i j ν) q :=
      hψ.comp_of_eq (analyticAt_const.prod analyticAt_id :
        AnalyticAt ℂ (fun z : F1PhasePt => (ν,z)) q) rfl
    exact hL _ _ q hq hdF.differentiableAt hdf.differentiableAt hn hd

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
private lemma rc912_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma rc912_restrict {Ω B : Set E} {S U X Y : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 B S U Φ A)
    (hΩ : IsOpen Ω) (hb : Ω ⊆ B) (hx : IsOpen X) (hxc : f1IsConic X) (hxs : X ⊆ S)
    (hy : IsOpen Y) (hyc : f1IsConic Y) (hyu : Y ⊆ U) (hm : ∀ p ∈ Ω, MapsTo (Φ p) Y X) :
    h912ForwardEdgeV1 Ω X Y Φ A :=
  ⟨hΩ,hx,hxc,hy,hyc,h.cont.mono (Set.prod_mono hb hyu),
    fun p hp q hq => h.homog p (hb hp) q (hyu hq),hm,
    fun p hp V W hV hVc hvx hW hWc hwy =>
      h.sheaf p (hb hp) V W hV hVc (hvx.trans hxs) hW hWc (hwy.trans hyu),
    fun Δ V W hΔ hd hV hVc hvx hW hWc hwy =>
      h.transport Δ V W hΔ (hd.trans hb) hV hVc (hvx.trans hxs) hW hWc (hwy.trans hyu)⟩
end

-- The parent inverse law is for full symbols. Apply locality separately
-- in each orientation, using both smaller cones with their own images.
theorem S_9_12_generated_inverse_edges_v1_projective_v1_v1
    (gen : T_9_12_generated_analytic_incidence_v1_projective_v1)
    (transport : T_9_12_generated_local_transport_v1_projective_v1)
    (hL : T_9_7_contact_lift_liouville_v1)
    (inv : T_9_7_stored_sheaf_inverses_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1) : T_9_12_generated_inverse_edges_v1_projective_v1 := by
  intro P src k a ha u v pick B D Ω E M U f op
  obtain ⟨hΩ,_,hΩB,hOne,_,hSub,_,_,hDes,hActual,_⟩ := gen src a ha u v
  obtain ⟨_,_,_,hEdge,_⟩ := transport src a ha u v
  obtain ⟨_,_,_,_,_,_,hBound,_,_,_,_,_,hEq,_⟩ := tracedRootedSourceOverlapSpec src a ha u v
  obtain ⟨_,_,_,_,_,_,_,hTc,hNorm,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  have hRe : v.Re < B.Tc := by
    have he : B.Tc = u.Tc := hTc
    rw [he]
    exact (lt_mul_of_one_lt_left (lt_trans zero_lt_one v.e_lt) v.s_lt).trans v.prod_lt
  have hM : IsOpen M := hΩ.prod isOpen_ball
  have inc (i j : K5Chart) : D.O_par i j ⊆ U i := by
    obtain ⟨_,_,hBig,_,_,_,_,_,_,_,hMid,_,_,hTgt,_,_,hPar,_⟩ := hBound.2.2.2.2.2.2.1 i j
    exact hPar.trans (hTgt.trans (hMid.trans hBig))
  have small (i j : K5Chart) : IsOpen (D.O i j) ∧ f1IsConic (D.O i j) ∧ D.O i j ⊆ U i :=
    hBound.2.2.2.2.1.2.1 i j
  have fw (i j : K5Chart) :
      h912ForwardEdgeV1 M (U j) (D.O_par i j) (f i j) (op i j) :=
    (hEdge i j).2.2.2.1 (fun ν : E => (ν.2,ν.1)) M hM
      (fun _ _ => analyticAt_snd.prod analyticAt_fst) (fun _ h => ⟨h.2,h.1⟩)
  have read (i j : K5Chart) (ν : E) (hν : ν ∈ M) (x : F1PhasePt) (hx : x ∈ D.O_par i j) :
      AnalyticAt ℂ (fun z : E × F1PhasePt => f i j z.1 z.2) (ν,x) ∧ f j i ν (f i j ν x) = x ∧
      ∀ w : F1PhasePt, ∑ d : Fin 3, (f i j ν x).2 d * (fderiv ℂ (f i j ν) x w).1 d =
        ∑ d : Fin 3, x.2 d * w.1 d := by
    have hA := (hActual i j 1 hOne (ν.2,ν.1) ⟨hν.2,hν.1⟩ x hx).1
    rw [one_mul] at hA
    exact rayPhase hNorm hL i j ν x (hΩB hν.1)
      (ball_subset_closedBall (ball_subset_ball hRe.le hν.2)) (inc i j hx).1 hA
  have cancel (i j : K5Chart) (ν : E) (hν : ν ∈ M) (V : Set F1PhasePt)
      (hV : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ D.O i j)
      (hm : MapsTo (f i j ν) V (D.O_par j i)) :
      ∀ X Y, IsOpen X → f1IsConic X → X ⊆ U i →
        IsOpen Y → f1IsConic Y → Y ⊆ V → Y ⊆ X →
        ∀ m Q, f1ZIsAnalytic m X Q → f1ZEqOn Y (op i j ν (op j i ν Q)) Q := by
    have e := fw j i
    have vsub := hs.trans (hSub i j).2
    have hh := hEq j i (ν.2,ν.1) ⟨hν.2,hν.1⟩ (U i) (D.O_par j i)
      e.srcOpen e.srcConic Subset.rfl e.tgtOpen e.tgtConic Subset.rfl (e.maps ν hν)
    have hg := hEq i j (ν.2,ν.1) ⟨hν.2,hν.1⟩ (D.O_par j i) V
      e.tgtOpen e.tgtConic (inc j i) hV hc vsub hm
    refine inv (U i) (D.O_par j i) V (op j i ν) (op i j ν) (f j i ν) (f i j ν)
      _ _ e.srcOpen e.srcConic (fun _ h => h.1) e.tgtOpen e.tgtConic hV hc
      (hs.trans (small i j).2.2) (rc912_cont e hν) (e.homog ν hν) (e.maps ν hν)
      hm (fun x hx => (read i j ν hν x (vsub hx)).2.1) (e.sheaf ν hν)
      (fun X Y hX hXc hXS hY hYc hYS =>
        (fw i j).sheaf ν hν X Y hX hXc (hXS.trans (inc j i)) hY hYc (hYS.trans vsub))
      hh hg ?_
    intro m Q hQ d x hx
    exact hDes.2.2.2.2.2.2.2.2.1 i j m 1 (ν.2,ν.1) Q hOne ⟨hν.2,hν.1⟩ hQ d x (hs hx)
  intro i j
  have e := fw i j
  have e' := fw j i
  obtain ⟨ho,hc,_⟩ := small i j
  obtain ⟨ho',hc',_⟩ := small j i
  have hs := (hSub i j).2
  have hs' := (hSub j i).2
  refine ⟨ho,hc,hs,inc i j,e,fun x h => (read i j x.1 h.1 x.2 h.2).1,
    fun ν hν => ⟨fun x hx => (read i j ν hν x hx).2.2,
      fun x hx => (read i j ν hν x hx).2.1⟩,?_⟩
  intro μ hμ x hx hx'
  have back : f j i μ (f i j μ x) ∈ D.O_par i j := by
    rw [(read i j μ hμ x (hs hx)).2.1]
    exact hs hx
  obtain ⟨Γ,V,oΓ,mΓ,sΓ,oV,cV,mV,sV,hV⟩ := rect M (D.O j i) (D.O_par i j)
    (f j i) hM ho' hc' e.tgtOpen e.tgtConic (e'.cont.mono (Set.prod_mono Subset.rfl hs'))
    (fun ν hν z hz => e'.homog ν hν z (hs' hz)) μ hμ _ hx' back
  obtain ⟨Δ,W,oΔ,mΔ,sΔ,oW,cW,mW,sW,hW⟩ := rect Γ (D.O i j) V
    (f i j) oΓ ho hc oV cV (e.cont.mono (Set.prod_mono sΓ hs))
    (fun ν hν z hz => e.homog ν (sΓ hν) z (hs hz)) μ mΓ x hx mV
  have sub := sΔ.trans sΓ
  have sv := sV.trans hs'
  refine ⟨Δ,V,W,oΔ,mΔ,sub,sV,sW,mV,mW,
    rc912_restrict e oΔ sub e.srcOpen e.srcConic Subset.rfl e.tgtOpen e.tgtConic
      Subset.rfl (fun ν hν => e.maps ν (sub hν)),
    rc912_restrict e' oΔ sub e.tgtOpen e.tgtConic (inc i j) oV cV sv
      (fun ν hν => hV ν (sΔ hν)), sv.trans (inc j i),oW,cW,sW.trans hs,hW,
    fun ν hν z hz => (read i j ν (sub hν) z hz).2.1,?_,?_⟩
  · intro ν hν X Y Z hX cX sX _ _ _ hZ cZ sZ sz _ _
    exact cancel j i ν (sub hν) V oV cV sV (hV ν (sΔ hν)) X Z hX cX sX hZ cZ sZ sz
  · intro ν hν Y Z I hY cY sY _ _ _ hI cI sI si _ _
    exact cancel i j ν (sub hν) W oW cW sW (fun _ hz => sv (hW ν hν hz))
      Y I hY cY (sY.trans (inc i j)) hI cI sI si

end ProjectiveTwistorEinsteinGerms.Cards
end
