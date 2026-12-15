module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_angular_straightening_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_joint_planar_sky_straightening_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical


open Metric


set_option maxHeartbeats 1450000

private lemma h1jps_f1Z_mono {m : ℤ} {U1 U2 : Set F1PhasePt} {P : F1ZSym}
    (h1o : IsOpen U1) (h1c : f1IsConic U1) (hSub : U1 ⊆ U2) (hP : f1ZIsAnalytic m U2 P) :
    f1ZIsAnalytic m U1 P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), h1o, h1c,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hSub)⟩
private lemma h1jps_tube_open {V : Set H3ModQ} {rZ rTh : ℝ} (hV : IsOpen V) : IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_Iio.preimage (((continuous_apply (0 : Fin 3)).comp continuous_fst).norm)
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 1 / x.2 0‖) pt from
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have h5 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := isOpen_iff_mem_nhds.mpr fun pt ⟨hp0, hlt⟩ =>
    Filter.inter_mem (h1.mem_nhds hp0) ((show ContinuousAt (fun x : F1PhasePt => ‖x.2 2 / x.2 0‖) pt from
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hp0).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
  have hEq : h3Tube V rZ rTh = ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩ ({pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh} ∩ {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 2 / pt.2 0‖ < rTh})) := by
    ext pt; exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b⟩, ⟨c, ⟨a, d⟩, ⟨a, e⟩⟩⟩, fun ⟨⟨a, b⟩, ⟨c, ⟨_, d⟩, ⟨_, e⟩⟩⟩ => ⟨a, b, c, d, e⟩⟩
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma h1jps_tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) :=
  fun _ ⟨hp0, hq, hz, h1, h2⟩ c hc => ⟨mul_ne_zero hc hp0, hq, hz,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h1,
    by simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using h2⟩
private def gc_q : (ℂ × ℂ) →L[ℂ] K5Dir :=
  ContinuousLinearMap.pi fun j : Fin 2 => match j with
  | 0 => ContinuousLinearMap.fst ℂ ℂ ℂ
  | 1 => ContinuousLinearMap.snd ℂ ℂ ℂ

private lemma awFirst {A : Type} [NormedAddCommGroup A]
    (E : Set A) (p : A) (X : Set (ℂ × ℂ)) (q : ℂ × ℂ) (Y : A → ℂ × ℂ → P9Pt)
    (V : Set H3ModQ) (hv : IsOpen V) (hq : gc_q q ∈ V)
    (he : IsOpen E) (hp : p ∈ E) (hX : IsCompact X)
    (hY : ContinuousOn (fun t => Y t.1 t.2) (E ×ˢ X))
    (hc : ∀ z ∈ X, Y p z = ![0,0,z.1,0,z.2]) :
    ∃ W : Set A, IsOpen W ∧ p ∈ W ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ t ∈ W, ∀ z ∈ X, Y t z ∈ ball (![0,0,q.1,0,q.2] : P9Pt) ρ → gc_q z ∈ V := by
  let c := (![0,0,q.1,0,q.2] : P9Pt)
  let K := X ∩ (gc_q ⁻¹' V)ᶜ
  have hK : IsCompact K := hX.inter_right (hv.preimage gc_q.continuous).isClosed_compl
  let Z := fun a : (A × P9Pt) × (ℂ × ℂ) => (a.1.1,a.2)
  let B := Z ⁻¹' (E ×ˢ X)
  let F := fun a : (A × P9Pt) × (ℂ × ℂ) => Y a.1.1 a.2 - a.1.2
  have hf : ContinuousOn F B :=
    (hY.comp (show Continuous Z by unfold Z; fun_prop).continuousOn (show MapsTo Z B (E ×ˢ X) from fun _ h => h)).sub
      (continuous_snd.comp continuous_fst).continuousOn
  obtain ⟨P,hPo,hP⟩ := continuousOn_iff'.mp hf {0}ᶜ isClosed_singleton.isOpen_compl
  have hin : ({(p,c)} : Set (A × P9Pt)) ×ˢ K ⊆ P := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change t = (p,c) at ht
    subst t
    have hne : Y p z ≠ c := by
      rw [hc _ hz.1]
      intro h
      have heq : z = q := Prod.ext (congrFun h 2) (congrFun h 4)
      exact hz.2 (show gc_q z ∈ V from heq.symm ▸ hq)
    have hm : ((p,c),z) ∈ F ⁻¹' {0}ᶜ ∩ B := ⟨sub_ne_zero.mpr hne,hp,hz.1⟩
    rw [hP] at hm
    exact hm.1
  obtain ⟨R,T,hRo,_,hR,hT,hRT⟩ := generalized_tube_lemma isCompact_singleton hK hPo hin
  obtain ⟨W,hw,D,hd,hwd⟩ := mem_nhds_prod_iff.mp (hRo.mem_nhds (hR (mem_singleton _)))
  obtain ⟨ρ,hr,hd'⟩ := Metric.mem_nhds_iff.mp hd
  refine ⟨E ∩ interior W,he.inter isOpen_interior,⟨hp,mem_interior_iff_mem_nhds.mpr hw⟩,ρ,hr,?_⟩
  intro t ht z hz hy
  by_contra h
  have hm : ((t,Y t z),z) ∈ P ∩ B :=
    ⟨hRT ⟨hwd ⟨interior_subset ht.2,hd' hy⟩,hT ⟨hz,h⟩⟩,ht.1,hz⟩
  rw [← hP] at hm
  exact hm.1 (show F ((t,Y t z),z) = 0 from sub_self _)

private lemma awNorm (y : P9Pt) (w : ℂ) :
    f1ContactToPhase y w = ((f1ContactToPhase y 1).1,w • (f1ContactToPhase y 1).2) := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> simp [f1ContactToPhase]

private lemma awPhase (z : F1PhasePt) (hz : z ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact z) (z.2 0) = z := by
  have hz' : z.2 0 ≠ 0 := hz
  apply Prod.ext
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> simp [f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hz']

theorem S_h_1_angular_straightening_windows_v1_v1
    (planar : T_h_1_joint_planar_sky_straightening_v1) :
    T_h_1_angular_straightening_windows_v1 := by
  intro A _ _ _ _ E r Y p q J c he hp hq hy hc hleg
  let pair := fun w : H3ModQ => (w 0,w 1)
  let B := pair ⁻¹' ball (0 : ℂ × ℂ) r
  let Z := fun z : A × H3ModQ => Y z.1 (pair z.2)
  let q₀ := gc_q q
  have pc : Continuous pair := (continuous_apply _).prodMk (continuous_apply _)
  have hB : IsOpen B := isOpen_ball.preimage pc
  have hq₀ : q₀ ∈ B := hq
  have hZ : AnalyticOnNhd ℂ Z (E ×ˢ B) := by
    intro z hz
    have h₁ : AnalyticAt ℂ (fun z : A × H3ModQ => (z.1,pair z.2)) z :=
      analyticAt_fst.prod ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).analyticAt _).comp
        analyticAt_snd).prod (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).analyticAt _).comp
        analyticAt_snd))
    exact (hy ((fun z : A × H3ModQ => (z.1,pair z.2)) z) ⟨hz.1,ball_subset_closedBall hz.2⟩).comp
      (f := fun z : A × H3ModQ => (z.1,pair z.2)) h₁
  have h₀ : ∀ᶠ u in 𝓝 q₀, Z (p,u) = ![0,0,u 0,0,u 1] := by
    filter_upwards [hB.mem_nhds hq₀] with u hu using hc _ (ball_subset_closedBall hu)
  obtain ⟨Λ,rv,rz,rθ,Us,Ur,φ,ψ,st,stI,hΛ,hpΛ,hΛE,hrv,hrb,hrz,hrt,_,_,_,hur,hco,_,hsec,
    hy0,ha,hb,hs,_⟩ := planar A p q₀ E B Z univ he hp hB hq₀ hZ h₀
      (fun t ht z hz => hleg t ht z (ball_subset_closedBall hz)) isOpen_univ
      (fun _ _ _ _ => mem_univ _) (mem_univ _)
  let V := ball q₀ rv
  let T := h3Tube V rz rθ
  have hto : IsOpen T := h1jps_tube_open isOpen_ball
  have htc : f1IsConic T := h1jps_tube_conic _ _ _
  have hv : q₀ ∈ V := mem_ball_self hrv
  let y := c q
  have heq : Z (p,q₀) = y := hc _ (ball_subset_closedBall hq)
  rw [heq] at hy0
  let pt : F1PhasePt := (![0,q₀ 0,q₀ 1],![1,0,0])
  have he0 : h3BaseQ pt = q₀ := by funext i; fin_cases i <;> rfl
  have hpt : pt ∈ T := by
    refine ⟨one_ne_zero,by rw [he0]; exact hv,?_,?_,?_⟩
    · simpa [pt] using hrz
    · simpa [pt] using hrt
    · simpa [pt] using hrt
  have hfl : pt ∈ h3Lambda0Set := ⟨rfl,rfl,rfl,one_ne_zero⟩
  obtain ⟨_,hleft,_,_,hhom,_,hm,_⟩ := hs p hpΛ
  obtain ⟨w,hw,hφ⟩ := hm pt ⟨hpt,hfl⟩
  rw [he0,heq] at hφ
  have hψ : ψ p (f1ContactToPhase y 1) ∈ T := by
    have he' := hleft pt hpt
    rw [hφ,awNorm _ w,hhom _ hy0 w hw] at he'
    rw [← he'] at hpt
    have hi := htc _ hpt w⁻¹ (inv_ne_zero hw)
    simpa [inv_smul_smul₀ hw] using hi
  have hu : Continuous (fun z : P9Pt => f1ContactToPhase z 1) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    · apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
  let k := fun a : A × P9Pt => (a.1,f1ContactToPhase a.2 1)
  have heK : Continuous k := continuous_fst.prodMk (hu.comp continuous_snd)
  let H := (Λ ×ˢ Ur) ∩ (fun t : A × F1PhasePt => ψ t.1 t.2) ⁻¹' T
  have hH : IsOpen H := hb.continuousOn.isOpen_inter_preimage (hΛ.prod hur) hto
  obtain ⟨P,hp',U,hu',hPU⟩ := mem_nhds_prod_iff.mp
    ((hH.preimage heK).mem_nhds (show (p,y) ∈ k ⁻¹' H from ⟨⟨hpΛ,hy0⟩,hψ⟩))
  obtain ⟨ρ,hρ,hU⟩ := Metric.mem_nhds_iff.mp hu'
  obtain ⟨W,hwo,hpw,σ,hσ,hs'⟩ := awFirst E p J q Y V isOpen_ball hv he hp
    (isCompact_closedBall _ _) hy.continuousOn hc
  refine ⟨Λ ∩ interior P ∩ W,(hΛ.inter isOpen_interior).inter hwo,
    ⟨⟨hpΛ,mem_interior_iff_mem_nhds.mpr hp'⟩,hpw⟩,fun _ h => hΛE h.1.1,
    min ρ σ,lt_min hρ hσ,?_⟩
  intro D hD
  refine ⟨V,rz,rθ,φ,ψ,st,stI,isOpen_ball,(convex_ball _ _).isPreconnected,hrz,hrt,?_⟩
  intro t ht
  obtain ⟨hF,hL,hR,hf,hi,hform,hsky,hst,hstI,hLR,hRL⟩ := hs t ht.1.1
  have hb' (z) (hz : z ∈ f1ConicSector) (hd : f1PhaseToContact z ∈ D) :
      z ∈ Ur ∧ ψ t z ∈ T := by
    let u := f1ContactToPhase (f1PhaseToContact z) 1
    have hu : (t,f1PhaseToContact z) ∈ k ⁻¹' H :=
      hPU ⟨interior_subset ht.1.2,hU (ball_subset_ball (min_le_left _ _) (hD hd))⟩
    have hu' : u ∈ Ur := hu.1.2
    have h₁ : ψ t u ∈ T := hu.2
    have hz' : z = (u.1,z.2 0 • u.2) := (awPhase z hz).symm.trans (awNorm _ _)
    have hz₀ : z.2 0 ≠ 0 := hz
    have hx := hco _ hu' _ hz₀
    have hy' := htc _ h₁ _ hz₀
    exact ⟨hz'.symm ▸ hx,by rw [hz',hi _ hu' _ hz₀]; exact hy'⟩
  let D' := {z ∈ f1ConicSector | f1PhaseToContact z ∈ D}
  have hsub : D' ⊆ Ur ∩ ψ t ⁻¹' T := fun z hz => hb' z hz.1 hz.2
  refine ⟨?_,?_,?_,fun _ h => (hsub h).2,fun z hz => ⟨hsec (hF hz),hL _ hz⟩,
    fun _ h => hR _ (hsub h).1,hf,fun _ h => hi _ (hsub h).1,hform,hsky,?_,?_,?_,?_⟩
  · intro z hz hz'
    have hh := hs' _ ht.2 z hz (ball_subset_ball (min_le_right _ _) (hD hz'))
    have he' : (![z.1,z.2] : H3ModQ) = gc_q z := by funext j; fin_cases j <;> rfl
    rwa [he']
  · exact fun z hz => (ha (t,z) ⟨ht.1.1,hz⟩).comp (f := fun z => (t,z))
      (analyticAt_const.prod analyticAt_id)
  · exact fun z hz => (hb (t,z) ⟨ht.1.1,(hsub hz).1⟩).comp (f := fun z => (t,z))
      (analyticAt_const.prod analyticAt_id)
  · intro U' V' ho hc' _ 
    exact hst U' V' ho hc' (subset_univ _)
  · intro U' V' ho hc' h ho' hc'' hv'
    exact hstI U' V' ho hc' h ho' hc'' (hv'.trans hsub)
  · intro X _ R _ _ hx _ _ _ ho hc' hr _ _ m P' ha'
    exact hLR R ho hc' (hr.trans (hx.trans hsub)) m P' (h1jps_f1Z_mono ho hc' hr ha')
  · intro X _ I _ _ hx _ _ _ ho hc' hi' _ _ m P' ha'
    exact hRL I ho hc' (hi'.trans hx) m P' (h1jps_f1Z_mono ho hc' hi' ha')

end ProjectiveTwistorEinsteinGerms.Cards
end
