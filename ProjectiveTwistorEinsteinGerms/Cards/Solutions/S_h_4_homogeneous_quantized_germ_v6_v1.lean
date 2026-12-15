module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_homogeneous_quantized_germ_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_universal_darboux_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology Matrix BigOperators

-- Product neighbourhoods as in H.3. Use the scale-one inclusion and
-- the contact projection only on the nonvanishing sector.
private lemma h3ng_ball {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Set F} {μ : F} {y : P9Pt}
    {Φ Ψ : F → P9Pt → P9Pt} {c : F → P9Pt → ℂ}
    (hΩ : IsOpen Ω) (hμ : μ ∈ Ω)
    (h : (∀ᶠ t : F × P9Pt in 𝓝 (μ,y),
            AnalyticAt ℂ (fun z : F × P9Pt => Φ z.1 z.2) t ∧
            AnalyticAt ℂ (fun z : F × P9Pt => c z.1 z.2) t ∧
            c t.1 t.2 ≠ 0 ∧ Ψ t.1 (Φ t.1 t.2) = t.2 ∧
            ∀ v, p81ContactForm (Φ t.1 t.2) (fderiv ℂ (Φ t.1) t.2 v) =
              c t.1 t.2 * p81ContactForm t.2 v) ∧
          (∀ᶠ t : F × P9Pt in 𝓝 (μ,Φ μ y),
            AnalyticAt ℂ (fun z : F × P9Pt => Ψ z.1 z.2) t ∧ Φ t.1 (Ψ t.1 t.2) = t.2)) :
        ∃ (B : Set F) (r : ℝ),
          IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          c μ y ≠ 0 ∧
          (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
            p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2) := by
  obtain ⟨A,hA,U,hU,ha⟩ := mem_nhds_prod_iff.mp h.1
  obtain ⟨C,hC,V,hV,hc⟩ := mem_nhds_prod_iff.mp h.2
  obtain ⟨B,hB,hBo,hμB⟩ := _root_.mem_nhds_iff.mp (inter_mem (hΩ.mem_nhds hμ) (inter_mem hA hC))
  obtain ⟨r,hr,hur⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s,hs,hvs⟩ := Metric.mem_nhds_iff.mp hV
  have hu := (Metric.ball_subset_ball (min_le_left r s)).trans hur
  have hv := (Metric.ball_subset_ball (min_le_right r s)).trans hvs
  exact ⟨B,min r s,hBo,hμB,fun _ hb => (hB hb).1,lt_min hr hs,
    fun t ht => (@ha t ⟨(hB ht.1).2.1,hu ht.2⟩).1,
    fun t ht => (@hc t ⟨(hB ht.1).2.2,hv ht.2⟩).1,
    fun t ht => (@ha t ⟨(hB ht.1).2.1,hu ht.2⟩).2.1,
    h.1.self_of_nhds.2.2.1,
    fun ν hν w hw => (@ha (ν,w) ⟨(hB hν).2.1,hu hw⟩).2.2.2.2,
    h.1.mono fun _ ht => ht.2.2.2.1, h.2.mono fun _ ht => ht.2⟩

private theorem h4Rpa_lift_analytic (u : P9Pt × ℂ) :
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

private theorem h4Rpa_project_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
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

private lemma s32c1_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s32c1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s32c1_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
      show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y), show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
    Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]

private lemma s32c1_h2ConicTube_eq_lift (y₀ : P9Pt) (r : ℝ) :
    h2ConicTube (p9ToH2Pt y₀) r = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y₀ r} := by
  ext q; simp only [h2ConicTube, Set.mem_sep_iff, Metric.mem_ball, s32c1_p9ToH2_dist]

private lemma s32c1_c2p_one (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    (q.1, (q.2 0)⁻¹ • q.2) = f1ContactToPhase (f1PhaseToContact q) 1 :=
  Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, inv_mul_cancel₀ hq, div_eq_inv_mul])

private lemma h4s_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  have h0 : q.2 0 ≠ 0 := hq
  apply Prod.ext
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact]
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ h0]

private lemma restrictJoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {P : E → F1ZSym}
    (hΩ' : IsOpen Ω') (hSubΩ : Ω' ⊆ Ω) (hU'o : IsOpen U') (hU'c : f1IsConic U') (hSubU : U' ⊆ U)
    (hP : f4FamilyIsAnalytic m Ω U P) : f4FamilyIsAnalytic m Ω' U' P :=
  ⟨⟨hΩ', hU'o, hU'c, fun p hp d hd q hq => hP.1.2.2.2.1 p (hSubΩ hp) d hd q (hSubU hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hSubΩ hSubU),
      fun p hp q hq c hc => (hP.1.2.2.2.2 r).2 p (hSubΩ hp) q (hSubU hq) c hc⟩⟩,
   fun S K hSc hSsub hKc hKsub => hP.2 S K hSc (hSsub.trans hSubΩ) hKc (hKsub.trans hSubU)⟩

private lemma s34c_SL_congr {Ds Dt : Set F1PhasePt} {φ : F1ZSym → F1ZSym}
    {Φ Φ' : F1PhasePt → F1PhasePt} (h : f1IsSheafLocalOpMap Ds Dt φ Φ)
    (hEq : ∀ q ∈ Dt, Φ q = Φ' q) : f1IsSheafLocalOpMap Ds Dt φ Φ' := by
  intro Vs Vt hVso hVsc hVs hVto hVtc hVt hMap
  have hMap' : Set.MapsTo Φ Vt Vs := fun q hq => by rw [hEq q (hVt hq)]; exact hMap hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h Vs Vt hVso hVsc hVs hVto hVtc hVt hMap'
  refine ⟨h1, h2, h3, h4, fun m P hP => ⟨(h5 m P hP).1, fun q hq => ?_⟩, h6, h7⟩
  have hq' := (h5 m P hP).2 q hq
  show f1Principal m (φ P) q = f1Principal m P (Φ' q)
  rw [hq']
  show f1Principal m P (Φ q) = f1Principal m P (Φ' q)
  rw [hEq q (hVt hq)]

private def emb (y : P9Pt) : F1PhasePt := f1ContactToPhase y 1
private def proj (f : F1PhasePt → F1PhasePt) (y : P9Pt) : P9Pt :=
  f1PhaseToContact (f (emb y))
private def mult (f : F1PhasePt → F1PhasePt) (y : P9Pt) : ℂ :=
  ((f (emb y)).2 0)⁻¹

private lemma memOne {A : Set F1PhasePt} (ca : f1IsConic A) (sa : A ⊆ f1ConicSector)
    {q : F1PhasePt} (hq : q ∈ A) : emb (f1PhaseToContact q) ∈ A := by
  rw [emb, ← s32c1_c2p_one q (sa hq)]
  exact ca q hq _ (inv_ne_zero (sa hq))

private lemma proj_emb (y : P9Pt) : f1PhaseToContact (emb y) = y :=
  s32c1_phaseToContact_contactToPhase y one_ne_zero

private lemma readPhase {q : F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (hq : q ∈ f1ConicSector) (hs : ∀ t : ℂ, t ≠ 0 → f (q.1,t • q.2) = ((f q).1,t • (f q).2)) :
    proj f (f1PhaseToContact q) = f1PhaseToContact (f q) := by
  rw [proj, emb, ← s32c1_c2p_one q hq, hs _ (inv_ne_zero hq),
    s32c1_phaseToContact_smul _ (inv_ne_zero hq)]

private lemma repPhase {q : F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (hq : q ∈ f1ConicSector) (hf : f q ∈ f1ConicSector)
    (hs : ∀ t : ℂ, t ≠ 0 → f (q.1,t • q.2) = ((f q).1,t • (f q).2)) :
    f q = f1ContactSymplect (proj f) (mult f) q := by
  rw [f1ContactSymplect, readPhase hq hs, mult, emb, ← s32c1_c2p_one q hq,
    hs _ (inv_ne_zero hq), inv_inv]
  have e : ((q.2 0)⁻¹ • (f q).2) 0 * q.2 0 = (f q).2 0 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_right_comm, inv_mul_cancel₀ hq, one_mul]
  exact (h4s_contactToPhase_phaseToContact hf).symm.trans (by rw [e])

-- The contact germ from the sheaf is identified by evaluation at scale
-- one. Only its forward map and multiplier are used.
private lemma contactForm (darb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1)
    {A B : Set F1PhasePt} (oa : IsOpen A) (ca : f1IsConic A) (sa : A ⊆ f1ConicSector)
    (ob : IsOpen B) (cb : f1IsConic B) (sb : B ⊆ f1ConicSector)
    {f : F1PhasePt → F1PhasePt} {k : F1ZSym → F1ZSym}
    (map : MapsTo f A B)
    (hs : ∀ q ∈ A, ∀ t : ℂ, t ≠ 0 → f (q.1,t • q.2) = ((f q).1,t • (f q).2))
    (loc : f1IsSheafLocalOpMap B A k f)
    (y : P9Pt) (hy : emb y ∈ A) (v : P9Pt) :
    p81ContactForm (proj f y) (fderiv ℂ (proj f) y v) = mult f y * p81ContactForm y v := by
  obtain ⟨r,F,_,c,hr,_,_,_,_,form,_,_,sub,_,eq⟩ :=
    (darb.1 ob cb sb oa ca sa map hs loc).2 (emb y) hy
  rw [proj_emb] at form eq sub
  have e (w) (hw : w ∈ ball y r) : proj f w = F w ∧ mult f w = c w := by
    have hmem : emb w ∈ h2ConicTube (p9ToH2Pt y) r := by
      rw [s32c1_h2ConicTube_eq_lift]
      exact ⟨show (1 : ℂ) ≠ 0 from one_ne_zero, by rwa [proj_emb]⟩
    have h := eq (emb w) hmem
    rw [f1ContactSymplect, proj_emb, show (emb w).2 0 = 1 from rfl, mul_one] at h
    have hn : (c w)⁻¹ ≠ 0 := by
      have hm := sb (map (sub hmem))
      rw [h] at hm
      exact hm
    rw [proj, mult, h, s32c1_phaseToContact_contactToPhase _ hn]
    exact ⟨rfl,inv_inv _⟩
  have he : proj f =ᶠ[𝓝 y] F := eventually_of_mem (ball_mem_nhds y hr) fun w hw => (e w hw).1
  rw [he.fderiv_eq, he.eq_of_nhds, (e y (mem_ball_self hr)).2]
  exact form y (mem_ball_self hr) v

private lemma emb_an (y : P9Pt) : AnalyticAt ℂ emb y :=
  (h4Rpa_lift_analytic (y,1)).comp (f := fun z => (z,(1 : ℂ))) (analyticAt_id.prod analyticAt_const)

private lemma readJoint {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f : D → F1PhasePt → F1PhasePt} {p : D} {y : P9Pt}
    (h : AnalyticAt ℂ (fun t : D × F1PhasePt => f t.1 t.2) (p,emb y))
    (hn : f p (emb y) ∈ f1ConicSector) :
    AnalyticAt ℂ (fun t : D × P9Pt => proj (f t.1) t.2) (p,y) ∧
    AnalyticAt ℂ (fun t : D × P9Pt => mult (f t.1) t.2) (p,y) := by
  have a : AnalyticAt ℂ (fun t : D × P9Pt => f t.1 (emb t.2)) (p,y) :=
    h.comp (x := (p,y)) (f := fun t : D × P9Pt => (t.1,emb t.2)) (analyticAt_fst.prod ((emb_an y).comp (x := (p,y)) (f := Prod.snd) analyticAt_snd))
  have b : AnalyticAt ℂ (fun t : D × P9Pt => (f t.1 (emb t.2)).2 0) (p,y) :=
    ((ContinuousLinearMap.proj 0 : F1Coord →L[ℂ] ℂ).analyticAt _).comp (analyticAt_snd.comp a)
  exact ⟨(h4Rpa_project_analytic _ hn).comp (x := (p,y)) (f := fun t : D × P9Pt => f t.1 (emb t.2)) a, b.inv hn⟩

private lemma jointPhase (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {Ω : Set D} {A : Set F1PhasePt} (Q : D → Set F1PhasePt)
    (g : D → F1PhasePt → F1PhasePt) (k : D → F1ZSym → F1ZSym)
    (o : IsOpen Ω) (oa : IsOpen A) (ca : f1IsConic A)
    (h : ∀ p ∈ Ω, IsOpen (Q p) ∧ f1IsConic (Q p) ∧
      MapsTo (g p) A (Q p) ∧ f1IsSheafLocalOpMap (Q p) A (k p) (g p))
    (tests : ∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω A (fun p => k p (f1ZCoordY l)) ∧
      f4FamilyIsAnalytic 1 Ω A (fun p => k p (f1ZCoordP l))) :
    AnalyticOnNhd ℂ (fun t : D × F1PhasePt => g t.1 t.2) (Ω ×ˢ A) := by
  have coords (p) (hp : p ∈ Ω) := lin.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (h p hp).1 (h p hp).2.1
  have loc (p) (hp : p ∈ Ω) := (h p hp).2.2.2 _ _ (h p hp).1 (h p hp).2.1 Subset.rfl
    oa ca Subset.rfl (h p hp).2.2.1
  intro t ht
  refine (AnalyticAt.pi fun l => ?_).prod (AnalyticAt.pi fun l => ?_)
  · refine (((tests l).1.1.2.2.2.2 0).1 t ht).congr ?_
    filter_upwards [(o.prod oa).mem_nhds ht] with x hx
    have e := ((loc x.1 hx.1).2.2.2.2.1 0 _ ((coords x.1 hx.1).2.1 l)).2 x.2 hx.2
    simpa [f1Principal,f1ZCoordY,f1OfDrop,f1DropQ0] using e
  · refine (((tests l).2.1.2.2.2.2 0).1 t ht).congr ?_
    filter_upwards [(o.prod oa).mem_nhds ht] with x hx
    have e := ((loc x.1 hx.1).2.2.2.2.1 1 _ ((coords x.1 hx.1).2.2 l)).2 x.2 hx.2
    simpa [f1Principal,f1ZCoordP,f1OfDrop,f1DropQ0] using e

/-- Shrink only the source of the phase arrow. The other phase need
only return on a neighbourhood of each image under consideration. -/
theorem S_h_4_homogeneous_quantized_germ_v6_v1
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    (darb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (liouv : T_9_7_contact_lift_liouville_v1) : T_h_4_homogeneous_quantized_germ_v6 := by
  intro D _ _ Ω A B Q g k o oa ca sa ob cb sb h scale tests
  have ag := jointPhase lin Q g k o oa ca (fun p hp =>
    ⟨(h p hp).1,(h p hp).2.1,(h p hp).2.2.2⟩) tests
  refine ⟨ag,?_⟩
  intro s as' scale' left right p hp q hq hImage
  obtain ⟨Δ,U,od,pd,sd,ou,cu,qu,su,map⟩ :=
    rect Ω A B g o oa ca ob cb ag.continuousOn scale p hp q hq hImage
  have sec := su.trans sa
  have loc (t) (ht : t ∈ Δ) : f1IsSheafLocalOpMap B U (k t) (g t) :=
    fun X Y a b c d e f m => (h t (sd ht)).2.2.2.2 X Y a b (c.trans (h t (sd ht)).2.2.1)
      d e (f.trans su) m
  let Φ := fun t => proj (g t)
  let Ψ := fun t => proj (s t)
  let c := fun t => mult (g t)
  let f := fun t => f1ContactSymplect (Φ t) (c t)
  have rep (t) (ht : t ∈ Δ) (z) (hz : z ∈ U) : g t z = f t z :=
    repPhase (sec hz) (sb (map t ht hz)) (scale t (sd ht) z (su hz))
  have data (t) (ht : t ∈ Δ) (y) (hy : emb y ∈ U) :
      AnalyticAt ℂ (fun x : D × P9Pt => Φ x.1 x.2) (t,y) ∧
      AnalyticAt ℂ (fun x : D × P9Pt => c x.1 x.2) (t,y) ∧
      c t y ≠ 0 ∧ Ψ t (Φ t y) = y ∧
      ∀ v, p81ContactForm (Φ t y) (fderiv ℂ (Φ t) y v) = c t y * p81ContactForm y v := by
    have hb := map t ht hy
    have a := readJoint (f := g) (p := t) (y := y)
      (ag (t,emb y) ⟨sd ht,su hy⟩) (sb hb)
    refine ⟨a.1,a.2,inv_ne_zero (sb hb),?_,
      contactForm darb ou cu sec ob cb sb (map t ht)
        (fun x hx => scale t (sd ht) x (su hx)) (loc t ht) y hy⟩
    exact (readPhase (sb hb) (scale' t (sd ht) _ hb)).trans
      (by rw [left t (sd ht) (su hy),proj_emb])
  constructor
  · refine ⟨Δ,B,U,Φ,Ψ,c,od,pd,ob,cb,sb,ou,cu,sec,qu,(rep p pd q qu).symm,
      fun t ht z hz => by change f t z ∈ B; rw [← rep t ht z hz]; exact map t ht hz,
      fun t ht => s34c_SL_congr (loc t ht) (rep t ht),
      fun l => restrictJoint od sd ou cu su (tests l).1,?_⟩
    intro t ht z hz y
    have hy : emb y ∈ U := memOne cu sec hz
    have hb : emb (Φ t y) ∈ B := memOne cb sb (map t ht hy)
    have hs : s t (emb (Φ t y)) ∈ U := by
      have u := map t ht hy
      change s t (emb (f1PhaseToContact (g t (emb y)))) ∈ U
      rw [emb, ← s32c1_c2p_one _ (sb u),scale' t (sd ht) _ u _ (inv_ne_zero (sb u)),
        left t (sd ht) (su hy)]
      exact cu _ hy _ (inv_ne_zero (sb u))
    apply h3ng_ball (Φ := Φ) (Ψ := Ψ) (c := c) (y := y) od ht
    have cont (w : P9Pt) : ContinuousAt (fun x : D × P9Pt => (x.1,emb x.2)) (t,w) :=
      continuousAt_fst.prodMk ((emb_an w).continuousAt.comp (x := (t,w)) (f := Prod.snd) continuousAt_snd)
    constructor
    · filter_upwards [(cont y) ((od.prod ou).mem_nhds (show (t,emb y) ∈ Δ ×ˢ U from ⟨ht,hy⟩))]
        with x hx
      exact data x.1 hx.1 x.2 hx.2
    · have cs := (as' (t,emb (Φ t y)) ⟨sd ht,hb⟩).continuousAt.comp
        (f := fun x : D × P9Pt => (x.1,emb x.2)) (cont (Φ t y))
      filter_upwards [(cont (Φ t y)) ((o.prod ob).mem_nhds
        (show (t,emb (Φ t y)) ∈ Ω ×ˢ B from ⟨sd ht,hb⟩)), cs (ou.mem_nhds hs)] with x hx ux
      refine ⟨(readJoint (f := s) (p := x.1) (y := x.2) (as' _ hx) (sec ux)).1,?_⟩
      exact (readPhase (sec ux) (scale x.1 hx.1 _ (su ux))).trans
        ((congrArg f1PhaseToContact (right x.1 hx.1 hx.2)).trans (proj_emb x.2))
  · have e : g p =ᶠ[𝓝 q] f p := eventually_of_mem (ou.mem_nhds qu) (rep p pd)
    have d := data p pd _ (memOne cu sec qu)
    have a := (ag (p,q) ⟨hp,hq⟩).comp (f := fun z : F1PhasePt => (p,z)) (x := q)
      (analyticAt_const.prod analyticAt_id)
    rw [e.fderiv_eq, e.eq_of_nhds]
    exact liouv (Φ p) (c p) q (sa hq)
      (d.1.comp (f := fun y : P9Pt => (p,y)) (x := f1PhaseToContact q)
        (analyticAt_const.prod analyticAt_id)).differentiableAt
      (a.congr e).differentiableAt d.2.2.1 d.2.2.2.2

end ProjectiveTwistorEinsteinGerms.Cards
end
