module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_sky_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_inverse_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_standard_legs_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

/- The ordered coordinates and product norms of the Darboux edge. -/
private lemma mpar_p9ToH2_cle :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt, (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) :=
  ⟨LinearEquiv.toContinuousLinearEquiv
    { toFun := p9ToH2Pt, invFun := h2ToP9Pt,
      left_inv := fun y => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _, _⟩ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)),
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)),
      map_smul' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)) },
   fun _ => rfl, fun _ => rfl⟩

private lemma mpar_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]; simp only [max_assoc]; congr 1; ac_rfl

private lemma mpar_dist_eq_h2Norm (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  obtain ⟨L, hL, _⟩ := mpar_p9ToH2_cle
  rw [dist_eq_norm, ← mpar_norm_p9ToH2, ← hL, map_sub, hL, hL]

private lemma mpar_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma mpar_lift {z z₀ : P9Pt} {d : ℂ} {r : ℝ} (hz : z ∈ ball z₀ r) (hd : d ≠ 0) :
    f1ContactToPhase z d ∈ h2ConicTube (p9ToH2Pt z₀) r := by
  refine ⟨hd, ?_⟩
  rw [mpar_phaseToContact_contactToPhase _ hd, ← mpar_dist_eq_h2Norm]
  exact hz

private lemma mpar_phase (f : P9Pt → P9Pt) (c : P9Pt → ℂ) (z : P9Pt) {d : ℂ} (hd : d ≠ 0) :
    f1ContactSymplect f c (f1ContactToPhase z d) = f1ContactToPhase (f z) ((c z)⁻¹ * d) := by
  unfold f1ContactSymplect
  rw [mpar_phaseToContact_contactToPhase _ hd]
  rfl

private lemma mpar_reverse_contact {f g : P9Pt → P9Pt} {w : P9Pt} {a : ℂ}
    (hf : AnalyticAt ℂ f (g w)) (hg : AnalyticAt ℂ g w)
    (hi : f ∘ g =ᶠ[𝓝 w] id) (ha : a ≠ 0)
    (hc : ∀ v, p81ContactForm (f (g w)) (fderiv ℂ f (g w) v) =
      a * p81ContactForm (g w) v) (v : P9Pt) :
    p81ContactForm (g w) (fderiv ℂ g w v) = a⁻¹ * p81ContactForm w v := by
  have h := hi.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp w hf.differentiableAt hg.differentiableAt, fderiv_id] at h
  have hv : fderiv ℂ f (g w) (fderiv ℂ g w v) = v :=
    congrArg (fun L : P9Pt →L[ℂ] P9Pt => L v) h
  have he := hc (fderiv ℂ g w v)
  rw [show f (g w) = w from hi.eq_of_nhds, hv] at he
  rw [he, inv_mul_cancel_left₀ ha]

/-- Pull the original Moser map back by the fixed linear parameter chart.
Compose it with the original hit and clock, then recover the multiplier
from the fibrewise germs. Restrict the resulting operator inverse at the
moving graph points, without making analytic choices of labels. -/
theorem S_9_12_mixed_parent_v1_v1
    (germ : T_9_12_mixed_sky_germ_v1)
    (edge : T_9_12_mixed_inverse_edge_v1)
    (legs : T_9_12_generated_standard_legs_v1) :
    T_9_12_mixed_parent_v1 := by
  intro m k ι P a W B ℓ ℓMax K Cc O Ω R T G A φ γ center δ r H τH
    hP hW hB hH e s₀ p D S Y E ψ agrees ready hready I z₀ hz₀ σ j hj M X q U f τ c
  let Param := H1PassiveParameterV1 k
  let t₀ : Param × P9Pt := (s₀,z₀)
  let read := fun (s : Param) (hs : ready s) (C : CalibratedAffineTuple K5Chart)
      (h : CalibratedAffineHom K5Chart ι) (hc : agrees s C h) =>
    germ hP hW hB hH (p s) hs.1 s hs.2.1 C h hc.1 hc.2.1 hc.2.2.1
      hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1
      hc.2.2.2.1 hc.2.2.2.2 I
  have hs₀ := hready.self_of_nhds
  have hm₀ : M s₀ z₀ = generationFlatToPhysical z₀ := by
    obtain ⟨C,h,hc⟩ := hs₀.2.2.2.2.2.2.2
    exact (read s₀ hs₀ C h hc z₀ hz₀).2.1
  have hM : AnalyticAt ℂ (fun t : Param × P9Pt => M t.1 t.2) t₀ := by
    have h1 : (1 : ℂ) ∈ ball (0 : ℂ) B.Tc := by
      simpa only [mem_ball,dist_zero_right,norm_one] using hB.1.2.2.1
    obtain ⟨_,hBuf,_,_,_,hAn,_⟩ := hB.1
    obtain ⟨_,hDir,_,_,⟨d,hd,hTube⟩,hMosCore,_,_,_,_,hCore⟩ := hBuf
    have hz : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0 := hz₀.1
    have hz' : z₀ ∈ B.D.chart I := hTube I
      ⟨by simpa [hz.1] using hd,by simpa [hz.2.1] using hd,by simpa [hz.2.2] using hd,
        hz₀.2.1.trans_lt hDir,hz₀.2.2.trans_lt hDir⟩
    let η := fun t : Param × P9Pt => (p t.1,(1 : ℂ),t.2)
    have hη : AnalyticAt ℂ η t₀ :=
      ((e.symm.toContinuousLinearMap.analyticAt s₀).comp analyticAt_fst).prod
        (analyticAt_const.prod analyticAt_snd)
    refine analyticAt_pi_iff.mpr fun i => ?_
    have ha : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.moser I false i))
        (fun p ε => B.Y p ε (.moser I false i)) := hAn (.moser I false i)
    exact (ha (η t₀) ⟨hs₀.1,ball_subset_closedBall h1,
      (hCore _).2.2.1 (hMosCore I i hz')⟩).comp hη
  have hBig : ‖hitBase σ (M s₀ z₀)‖ < r ∧ ‖M s₀ z₀ 3‖ < 3/2 ∧ ‖M s₀ z₀ 4‖ < 3/2 := by
    rw [hm₀]
    have hz : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0 := hz₀.1
    have hb : hitBase σ (generationFlatToPhysical z₀) = 0 := by
      ext i
      simp [hitBase,generationFlatToPhysical,hz.1,hz.2.1,hz.2.2]
    rw [hb,norm_zero]
    refine ⟨hH.2.2.1,?_,?_⟩
    · simpa [generationFlatToPhysical] using hz₀.2.1.trans_lt (show (1:ℝ) < 3/2 by norm_num)
    · simpa [generationFlatToPhysical] using hz₀.2.2.trans_lt (show (1:ℝ) < 3/2 by norm_num)
  have hhit := (hH.2.2.2.2.2.1 s₀ hs₀.2.1 σ (M s₀ z₀) hBig).2 j (by rwa [hm₀])
  let α := fun t : Param × P9Pt => (t.1,M t.1 t.2)
  have hα : AnalyticAt ℂ α t₀ := analyticAt_fst.prod hM
  have hf : AnalyticAt ℂ (fun t : Param × P9Pt => f t.1 t.2) t₀ :=
    hhit.2.1.comp_of_eq hα rfl
  have hτ : AnalyticAt ℂ (fun t : Param × P9Pt => τ t.1 t.2) t₀ :=
    hhit.2.2.1.comp_of_eq hα rfl
  have hdom : ∀ᶠ t : Param × P9Pt in 𝓝 t₀, ready t.1 ∧
      AtlasInChart (D t.1).O (U t.1 t.2) j ∧
      AnalyticAt ℂ (fun t : Param × P9Pt => τ t.1 t.2) t :=
    ((continuous_fst.continuousAt (x := t₀)).eventually hready).and
      ((hα.continuousAt.eventually hhit.1).and hτ.eventually_analyticAt)
  obtain ⟨ε,hε,box⟩ := Metric.eventually_nhds_iff.mp hdom
  have onBox (s : Param) (hs : s ∈ ball s₀ ε) (z : P9Pt) (hz : z ∈ ball z₀ ε) :=
    box (y := (s,z)) (by rw [Prod.dist_eq]; exact max_lt hs hz)
  have anchored (s : Param) (hs : s ∈ ball s₀ ε) :
      Function.Injective (fderiv ℂ (f s) z₀) ∧
      ∀ᶠ z in 𝓝 z₀, ∃ u : ℂ, u ≠ 0 ∧ ∀ v : P9Pt,
        p81ContactForm (f s z) (fderiv ℂ (f s) z v) = u * p81ContactForm z v := by
    have hb := onBox s hs z₀ (mem_ball_self hε)
    obtain ⟨C,h,hc⟩ := hb.1.2.2.2.2.2.2.2
    have hread := read s hb.1 C h hc z₀ hz₀
    obtain ⟨_,l,_,hl,_⟩ := hread.2.2.2.1
    have Hlj := hread.2.2.2.2 l j ⟨hl.1,hl.2.1,hb.2.1⟩
    refine ⟨Hlj.1,?_⟩
    filter_upwards [Hlj.2] with z hvalid
    exact ⟨_,hvalid.2.2.2.2.2.2.2.2.2⟩
  have hcon : ∀ᶠ s in 𝓝 s₀, ∀ᶠ z in 𝓝 z₀, ∃ u : ℂ, u ≠ 0 ∧ ∀ v : P9Pt,
      p81ContactForm (f s z) (fderiv ℂ (f s) z v) = u * p81ContactForm z v :=
    eventually_of_mem (ball_mem_nhds _ hε) fun s hs => (anchored s hs).2
  obtain ⟨ρ,g,hdata⟩ := edge s₀ z₀ ε f hε hf (anchored s₀ (mem_ball_self hε)).1 hcon
  obtain ⟨hρ,hρε,af,ag,ac,hc,hL,hR,hop⟩ := hdata
  let N := ball s₀ ρ
  let Z := ball z₀ ρ
  let Z' := ball (f s₀ z₀) ρ
  have data (s : Param) (hs : s ∈ N) (z : P9Pt) (hz : z ∈ Z) :=
    onBox s (ball_subset_ball hρε hs) z (ball_subset_ball hρε hz)
  have ok (s : Param) (hs : s ∈ N) : ready s :=
    (data s hs z₀ (mem_ball_self hρ)).1
  have contact (s : Param) (hs : s ∈ N) (z : P9Pt) (hz : z ∈ Z) :
      ∀ v : P9Pt, p81ContactForm (f s z) (fderiv ℂ (f s) z v) = c s z * p81ContactForm z v :=
    ((hc s hs z hz).2 (c s z)).mpr rfl
  refine ⟨ρ,g,hρ,ok,af,ag,ac,?_,?_,?_,?_,?_⟩
  · exact fun t ht => (data t.1 ht.1 t.2 ht.2).2.2
  · exact fun s hs z hz => ⟨(data s hs z hz).2.1,hL s hs z hz,
      (hc s hs z hz).1,contact s hs z hz⟩
  · intro s hs w hw
    refine ⟨hR s hs w hw,?_⟩
    intro hgw
    have ha : AnalyticAt ℂ (f s) (g s w) :=
      (af (s,g s w) ⟨hs,hgw⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hb : AnalyticAt ℂ (g s) w :=
      (ag (s,w) ⟨hs,hw⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hi : f s ∘ g s =ᶠ[𝓝 w] id :=
      eventually_of_mem (isOpen_ball.mem_nhds hw) fun w' hw' => hR s hs w' hw'
    exact mpar_reverse_contact ha hb hi (hc s hs _ hgw).1 (contact s hs _ hgw)
  · intro s hs z₁ hz₁ hsky
    have good := ok s hs
    obtain ⟨C₀,h₀,hc₀⟩ := good.2.2.2.2.2.2.2
    have ht := read s good C₀ h₀ hc₀ z₁ hsky
    refine ⟨ht.1,ht.2.1,ht.2.2.1,?_⟩
    intro C h ha Q y valid
    have hread := read s good C h ha z₁ hsky
    constructor
    · obtain ⟨i,l,j',hl,hinc⟩ := hread.2.2.2.1
      exact ⟨i,l,j',⟨hl.1,hl.2.1⟩,hl.2.2,hinc⟩
    intro l hl
    have hr := hread.2.2.2.2 l j ⟨hl.1,hl.2,(data s hs z₁ hz₁).2.1⟩
    refine ⟨hr.1,?_⟩
    filter_upwards [hr.2,isOpen_ball.mem_nhds hz₁] with z hv hz
    have hm := hv.2.2.2.2.2.2.2
    have hn := (hc s hs z hz).2 (h.unit l j (y l z) * Y s (.multiplier I l false) z)
    have hg : g s (atlasCoord (D s).phi (h.f (l,y l z)) j) = z :=
      (congrArg (g s) hm.1).trans (hL s hs z hz)
    exact ⟨⟨hv.1.1,hv.1.2.1⟩,hv.1.2.2,hv.2.1,hv.2.2.1,hv.2.2.2.1,
      hv.2.2.2.2.1,hv.2.2.2.2.2.1,hv.2.2.2.2.2.2.1,hm.1,hg,hm.2.1,
      (hn.mp hm.2.2.2).symm,(hc s hs z hz).1⟩
  obtain ⟨Δ,a₀,b₀,L,Tgt,V,W',kQ,kInv,hop⟩ := hop
  let F := fun s => f1ContactSymplect (f s) (c s)
  let J := fun s => f1ContactSymplect (g s) (fun w => (c s (g s w))⁻¹)
  have hsub : Δ ⊆ N := hop.2.2.1
  have bound := hop.2.2.2.2.2.2.2
  have hedge : h912InverseEdgeV1 Δ L Tgt V W' F J kQ kInv := bound.2.2.2.2.1
  have hright : ∀ s ∈ Δ, ∀ u ∈ V, F s (J s u) = u := bound.2.2.2.2.2.1
  refine ⟨Δ,a₀,b₀,L,Tgt,V,W',kQ,kInv,hop.1,hop.2.1,hsub,hop.2.2.2.1,
    hop.2.2.2.2.1,hop.2.2.2.2.2.1,hop.2.2.2.2.2.2.1,
    bound.1,bound.2.1,bound.2.2.1,bound.2.2.2.1,hedge,hright,
    bound.2.2.2.2.2.2.1,bound.2.2.2.2.2.2.2.1,bound.2.2.2.2.2.2.2.2.1,?_,?_⟩
  · intro s hs z hz
    have hz' : z ∈ Z := ball_subset_ball hop.2.2.2.2.1 hz
    have hn : c s z ≠ 0 := (hc s (hsub hs) z hz').1
    have lift (d : ℂ) (hd : d ≠ 0) : f1ContactToPhase z d ∈ W' :=
      bound.2.2.2.1 (mpar_lift hz hd)
    have image (d : ℂ) (hd : d ≠ 0) :
        F s (f1ContactToPhase z (c s z * d)) = f1ContactToPhase (f s z) d := by
      exact (mpar_phase (f s) (c s) z (mul_ne_zero hn hd)).trans
        (congrArg (f1ContactToPhase (f s z)) (inv_mul_cancel_left₀ hn d))
    have inside (d : ℂ) (hd : d ≠ 0) : f1ContactToPhase (f s z) d ∈ V := by
      rw [← image d hd]
      exact hedge.innerMaps s hs (lift _ (mul_ne_zero hn hd))
    constructor
    · have hw := (bound.1 (hedge.revSub (inside 1 one_ne_zero))).2
      rw [mpar_phaseToContact_contactToPhase _ one_ne_zero, ← mpar_dist_eq_h2Norm] at hw
      exact hw
    intro d hd x y
    have he : F s x = y := mpar_phase (f s) (c s) z hd
    have hleft := hedge.left s hs x (hedge.innerSub (lift d hd))
    have hback := hedge.left s hs _ (hedge.innerSub (lift _ (mul_ne_zero hn hd)))
    rw [image d hd] at hback
    exact ⟨lift d hd,he,inside _ (mul_ne_zero (inv_ne_zero hn) hd),
      (congrArg (J s) he.symm).trans hleft,inside d hd,hback,lift _ (mul_ne_zero hn hd)⟩
  · intro s hs u hu
    have hF := hedge.innerMaps s hs hu
    have hJ := hedge.left s hs u (hedge.innerSub hu)
    exact ⟨hF,hJ,legs.1 hedge hright s hs (F s u) hF (by rwa [hJ])⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
