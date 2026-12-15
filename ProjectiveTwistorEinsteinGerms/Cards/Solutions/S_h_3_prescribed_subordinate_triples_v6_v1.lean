module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_subordinate_triples_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_subordinate_atlas_v6
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 9200000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

/- Use the normalization at height one from the joint single-edge construction.
Here both the angular test and several phase tests must hold on one product. -/
private lemma h3tr_isOpen_h3Tube {V : Set H3ModQ} (hOV : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hc0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply 0).comp continuous_snd
  have hcQ : Continuous (fun pt : F1PhasePt => h3BaseQ pt) :=
    continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
  have hcZ : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) := ((continuous_apply 0).comp continuous_fst).norm
  have hS1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hc0
  have hS2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hOV.preimage hcQ
  have hS3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_lt hcZ continuous_const
  have hBase : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) :=
    (hS1.inter hS2).inter hS3
  have hDiv : ∀ k : Fin 3, ContinuousOn (fun pt : F1PhasePt => ‖pt.2 k / pt.2 0‖) {pt | pt.2 0 ≠ 0} := fun k =>
    (((continuous_apply k).comp continuous_snd).continuousOn.div hc0.continuousOn fun _ h => h).norm
  have h4 := (hDiv 1).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have h5 := (hDiv 2).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have heq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Set.Iio rTh) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Set.Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [heq]; exact (hBase.inter h4).inter h5

private lemma h3tr_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun pt hpt c hc => by
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma h3tr_tube_mono {V W : Set H3ModQ} {z θ Z Θ : ℝ}
    (hV : V ⊆ W) (hz : z ≤ Z) (hθ : θ ≤ Θ) : h3Tube V z θ ⊆ h3Tube W Z Θ :=
  fun _ hp => ⟨hp.1, hV hp.2.1, hp.2.2.1.trans_le hz, hp.2.2.2.1.trans_le hθ,
    hp.2.2.2.2.trans_le hθ⟩

private lemma h3tr_axis_mem {V : Set H3ModQ} {q : H3ModQ} {z θ : ℝ} {t : ℂ}
    (hq : q ∈ V) (hz : 0 < z) (hθ : 0 < θ) (ht : t ≠ 0) :
    ((![0,q 0,q 1], ![t,0,0]) : F1PhasePt) ∈ h3Tube V z θ :=
  ⟨ht, by simpa [h3BaseQ, show (![q 0,q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, by simpa using hz, by simpa using hθ, by simpa using hθ⟩

private lemma h3tr_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ} {μ0 : E} {q0 : H3ModQ}
    (Q : E → H3ModQ → Prop) (P : E → F1PhasePt → Prop)
    (hOΩ : IsOpen Ω) (hOV : IsOpen V) (hμ0 : μ0 ∈ Ω) (hq0 : q0 ∈ V)
    (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hQ : ∀ᶠ x : E × H3ModQ in 𝓝 (μ0,q0), Q x.1 x.2)
    (hP : ∀ᶠ x : E × F1PhasePt in 𝓝 (μ0, (![0,q0 0,q0 1], ![1,0,0])), P x.1 x.2)
    (hc : ∀ μ ∈ Ω, ∀ x ∈ h3Tube V rZ rTh, P μ x → ∀ c : ℂ, c ≠ 0 → P μ (x.1,c • x.2)) :
    ∃ (Ω' : Set E) (ρ : ℝ), IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω ∧ 0 < ρ ∧ ρ ≤ rZ ∧ ρ ≤ rTh ∧
      ball q0 ρ ⊆ V ∧ ∀ μ ∈ Ω',
        (∀ q ∈ ball q0 ρ, Q μ q) ∧ (∀ x ∈ h3Tube (ball q0 ρ) ρ ρ, P μ x) := by
  set pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
  obtain ⟨δ, hδ_p, hδ_sub⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨ρV, hρV_p, hρV_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((hOΩ.prod hOV).mem_nhds (show (μ0,q0) ∈ Ω ×ˢ V from ⟨hμ0,hq0⟩)) hQ)
  let ρ : ℝ := min (min δ ρV) (min rZ rTh)
  have hρ_p : 0 < ρ := lt_min (lt_min hδ_p hρV_p) (lt_min hrZ hrTh)
  have hρ_δ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_V : ρ ≤ ρV := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_Z : ρ ≤ rZ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_Th : ρ ≤ rTh := (min_le_right _ _).trans (min_le_right _ _)
  have hmem (μ) (hμ : μ ∈ ball μ0 ρ) (q) (hq : q ∈ ball q0 ρ) :
      (μ,q) ∈ Ω ×ˢ V ∧ Q μ q := by
    apply hρV_sub
    rw [mem_ball, Prod.dist_eq]
    exact (max_lt (mem_ball.mp hμ) (mem_ball.mp hq)).trans_le hρ_V
  have hv : ball q0 ρ ⊆ V := fun q hq => (hmem μ0 (mem_ball_self hρ_p) q hq).1.2
  have hb : ball μ0 ρ ⊆ Ω := fun μ hμ => (hmem μ hμ q0 (mem_ball_self hρ_p)).1.1
  refine ⟨ball μ0 ρ, ρ, isOpen_ball, mem_ball_self hρ_p, hb, hρ_p, hρ_Z, hρ_Th, hv,
    fun μ hμ => ⟨fun q hq => (hmem μ hμ q hq).2, fun pt hpt => ?_⟩⟩
  set pt' : F1PhasePt := (pt.1, (pt.2 0)⁻¹ • pt.2)
  have hpt'_dist : dist pt' pt0 < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
      intro i; fin_cases i
      · simpa [pt', pt0] using hpt.2.2.1.trans_le hρ_δ
      · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (0 : Fin 2)
        simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
      · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (1 : Fin 2)
        simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
      intro i; fin_cases i
      · simp [pt', pt0, inv_mul_cancel₀ hpt.1, hδ_p]
      · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.1.trans_le hρ_δ
      · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.2.trans_le hρ_δ
  have hFpt' : P μ pt' := by
    refine hδ_sub (show (μ, pt') ∈ ball (μ0,pt0) δ from ?_)
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_ball.mp hμ).trans_le hρ_δ) hpt'_dist
  have hpt'_mem : pt' ∈ h3Tube V rZ rTh :=
    h3tr_isConic_h3Tube V rZ rTh pt
      (h3tr_tube_mono hv hρ_Z hρ_Th hpt) (pt.2 0)⁻¹ (inv_ne_zero hpt.1)
  have hpt_eq : pt = (pt'.1, pt.2 0 • pt'.2) :=
    Prod.ext rfl (by simp [pt', smul_smul, mul_inv_cancel₀ hpt.1])
  rw [hpt_eq]
  exact hc μ (hb hμ) pt' hpt'_mem hFpt' (pt.2 0) hpt.1

private lemma h3tr_angle (a b c : Bool) (x : ℂ) :
    p1FactorCoord b c (p1FactorCoord a b x) = p1FactorCoord a c x := by
  cases a <;> cases b <;> cases c <;> simp [p1FactorCoord]

private lemma h3tr_image {p : OpenPartialHomeomorph F1PhasePt F1PhasePt}
    {U D M : Set F1PhasePt} (o : IsOpen U) (c : f1IsConic U) (sub : U ⊆ D)
    (h : D ⊆ p.source ∧ MapsTo p D M ∧
      ∀ x ∈ D, ∀ t : ℂ, t ≠ 0 → p (x.1, t • x.2) = ((p x).1, t • (p x).2)) :
    IsOpen (p '' U) ∧ f1IsConic (p '' U) ∧ p '' U ⊆ M ∧ p '' U ⊆ p.target ∧
    MapsTo p U (p '' U) ∧ MapsTo p.symm (p '' U) U := by
  refine ⟨p.isOpen_image_of_subset_source o (sub.trans h.1), ?_, ?_, ?_,
    fun x hx => ⟨x,hx,rfl⟩, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ t ht
    exact ⟨_,c x hx t ht,h.2.2 x (sub hx) t ht⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact h.2.1 (sub hx)
  · rintro _ ⟨x,hx,rfl⟩
    exact p.map_source (h.1 (sub hx))
  rintro _ ⟨x,hx,rfl⟩
  rwa [p.left_inv (h.1 (sub hx))]

/-- Choose the k window, then j, then i, then return along the direct
inverse and go forward once more. Every shrinking uses the same centre.
The old windows are the actual images of the three outer tubes. -/
theorem S_h_3_prescribed_subordinate_triples_v6_v1 (joint : T_h_3_prescribed_subordinate_atlas_v6) :
    T_h_3_prescribed_subordinate_triples_v6 := by
  classical
  intro D ι _ _ _ s Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang Old
  obtain ⟨old,central,W,ow,zw,wp,refineW⟩ :=
    joint s Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal
      P R op hp subP loc sq an units coc ang
  refine ⟨old,central,W,ow,zw,wp,?_⟩
  intro B cb hb X₀ γ₀ lab₀ dom₀ odom hit₀
  obtain ⟨n,slot,σ,K,r,hr,hK,cover,compact,all,parents,fields,δ,pos,S₁,Z,V,g,
    local₀,full,hg,rule,change,M,index,angle,core,η,hη,hC,hh,cp,out⟩ := refineW B cb hb lab₀ dom₀ odom hit₀
  let ref := lab₀ ∘ slot
  refine ⟨n,slot,σ,K,r,hr,hK,cover,compact,all,parents,fields,δ,pos,S₁,Z,V,g,
    local₀,full,hg,rule,change,M,index,angle,core,η,hη,hC,hh,cp,?_⟩
  intro I up lower back i k E Vs Vt zs ts zt tt Φ ΦInv χInv scale ref' send rev move value
    Tile Good hits base h
  obtain ⟨J',fj,l,L',t,keep,atlas,ht,hL,good,hit,law,compat⟩ :=
    out I up lower back i k E Vs Vt zs ts zt tt Φ ΦInv χInv scale hits base h
  refine ⟨J',fj,l,L',t,keep,atlas,ht,hL,good,hit,law,?_,@compat⟩
  intro e e₁ e₂ a b c' ha' hb' hc' α₁ α₂ α₃ z z₁ z₂ j τik τij τjk μ₀ m m₁ m₂
    q₀ q0 q1 qj qk ax q2
  change i (l e₁) = i (l e) at α₁
  change i (l e₂) = k (l e₁) at α₂
  change k (l e₂) = k (l e) at α₃
  have eq : move j (k (l e)) μ₀ qj = qk := by
    let patch := fun d => (O μ₀.1).modPatch (ref' d)
    let x := patch (i (l e))
    let y := patch j
    let u := patch (k (l e))
    change (![p1FactorCoord y.1 u.1 (p1FactorCoord x.1 y.1 (q₀ 0)),
      p1FactorCoord y.2 u.2 (p1FactorCoord x.2 y.2 (q₀ 1))] : H3ModQ) = _
    rw [h3tr_angle, h3tr_angle]
    rfl
  refine ⟨eq,?_⟩
  intro Di Dj Dk oi ci xi oj cj xj ok ck xk
  obtain ⟨oz,_,bz,ot,_,_,st,os,_,_,ss,pt,lt,pt',lt',ps,ls,ps',ls',
    _,_,_,inner,_,_,_,nz,_⟩ := good e a ha'
  obtain ⟨oz₁,_,bz₁,ot₁,_,_,st₁,_,_,_,_,pt₁,lt₁,pt₁',lt₁',_,_,_,_,
    _,_,_,inner₁,_⟩ := good e₁ b hb'
  obtain ⟨oz₂,_,bz₂,ot₂,_,_,st₂,_,_,_,_,pt₂,lt₂,pt₂',lt₂',_,_,_,_,
    _,_,_,inner₂,_⟩ := good e₂ c' hc'
  obtain ⟨_,_,_,_,_,_,_,_,_,af,ab,ag,ar,_,_,_,_,base₀,phase₀,_⟩ := h (l e)
  obtain ⟨_,os₁,_,_,_,pz₁,pw₁,_,_,af₁,_,ag₁,_,_,_,_,_,base₁,phase₁,_⟩ := h (l e₁)
  obtain ⟨_,os₂,_,_,_,pz₂,pw₂,_,_,af₂,_,ag₂,_,_,_,_,_,base₂,phase₂,_⟩ := h (l e₂)
  rw [α₁] at ag₁ base₁ phase₁
  rw [α₂,α₃] at ag₂ base₂ phase₂
  let N₀ := z.1 ∩ z₁.1 ∩ z₂.1
  have nopen : IsOpen N₀ := (oz.inter oz₁).inter oz₂
  have nmem : μ₀ ∈ N₀ := ⟨⟨m,m₁⟩,m₂⟩
  have w := st (inner q0)
  have w₁ := st₁ (inner₁ q1)
  have w₂ := st₂ (inner₂ q2)
  have k0 : qk ∈ z.2.2.1 := (nz μ₀ m).2.2.2.2.1 q0
  have j1 : qj ∈ Vs (l e₁) := (base₁ μ₀ (bz₁ m₁) _ w₁).1
  have k2 : qk ∈ Vs (l e₂) := eq ▸ (base₂ μ₀ (bz₂ m₂) _ w₂).1
  have a₀ := h3tr_axis_mem w (pt.trans_le lt) (pt'.trans_le lt') one_ne_zero
  have a₁ := h3tr_axis_mem w₁ (pt₁.trans_le lt₁) (pt₁'.trans_le lt₁') one_ne_zero
  have a₂ := h3tr_axis_mem w₂ (pt₂.trans_le lt₂) (pt₂'.trans_le lt₂') one_ne_zero
  have a₃ := h3tr_axis_mem (ss k0) (ps.trans_le ls) (ps'.trans_le ls') one_ne_zero
  have f₀ := (af (μ₀,ax q₀) ⟨bz m,a₀⟩).continuousAt
  have f₁ := (af₁ (μ₀,ax q₀) ⟨bz₁ m₁,a₁⟩).continuousAt
  have f₂ := (af₂ (μ₀,ax qj) ⟨bz₂ m₂,a₂⟩).continuousAt
  have f₃ := (ab (μ₀,ax qk) ⟨bz m,a₃⟩).continuousAt
  have g₀ := (ag (μ₀,q₀) ⟨bz m,w⟩).continuousAt
  have g₁ := (ag₁ (μ₀,q₀) ⟨bz₁ m₁,w₁⟩).continuousAt
  have g₂ := (ag₂ (μ₀,qj) ⟨bz₂ m₂,w₂⟩).continuousAt
  have g₃ := (ar (μ₀,qk) ⟨bz m,ss k0⟩).continuousAt
  have fk {r : ℝ} (hr : 0 < r) :
      Φ (l e) μ₀ (ax q₀) ∈ h3Tube (ball qk r) r r := by
    unfold ax
    rw [(phase₀ μ₀ (bz m)).2.2.2.2 q₀ w 1 one_ne_zero, mul_one]
    exact h3tr_axis_mem (mem_ball_self hr) hr hr (base₀ μ₀ (bz m) _ w).2.2
  obtain ⟨Nk,rk,_,mk,_,pk,kl,kl',vk,kk⟩ :=
    h3tr_step (fun _ _ => True) (fun _ x => x ∈ Dk)
      nopen (os.inter os₂) nmem (show qk ∈ z.2.2.1 ∩ Vs (l e₂) from ⟨k0,k2⟩)
      (lt_min ps pz₂) (lt_min ps' pw₂) (Eventually.of_forall fun _ => trivial)
      (continuous_snd.continuousAt.eventually (ok.eventually_mem xk))
      (fun _ _ x _ hx => ck x hx)
  let Vk := ball qk rk
  let Uk := h3Tube Vk rk rk
  have ouk := h3tr_isOpen_h3Tube (V := Vk) isOpen_ball rk rk
  have cuk := h3tr_isConic_h3Tube Vk rk rk
  have fjk : Φ (l e₂) μ₀ (ax qj) ∈ Uk := by
    unfold ax
    rw [(phase₂ μ₀ (bz₂ m₂)).2.2.2.2 qj w₂ 1 one_ne_zero, mul_one,
      show move (k (l e₁)) (k (l e)) μ₀ qj = qk from eq]
    exact h3tr_axis_mem (mem_ball_self pk) pk pk (base₂ μ₀ (bz₂ m₂) _ w₂).2.2
  obtain ⟨Nj,rj,onj,mj,_,pj,jl,jl',vj,jj⟩ :=
    h3tr_step (fun μ q => move j (k (l e)) μ q ∈ Vk)
      (fun μ x => x ∈ Dj ∧ Φ (l e₂) μ x ∈ Uk)
      nopen (ot₂.inter os₁) nmem (show qj ∈ z₂.2.1 ∩ Vs (l e₁) from ⟨inner₂ q2,j1⟩)
      (lt_min pt₂ pz₁) (lt_min pt₂' pw₁)
      (g₂.eventually (isOpen_ball.eventually_mem (show move j (k (l e)) μ₀ qj ∈ Vk by
        rw [eq]; exact mem_ball_self pk)))
      ((continuous_snd.continuousAt.eventually (oj.eventually_mem xj)).and
        (f₂.eventually (ouk.eventually_mem fjk))) (by
        intro μ hμ x hx hi u hu
        have hx' := h3tr_tube_mono (inter_subset_left.trans st₂)
          ((min_le_left _ _).trans lt₂) ((min_le_left _ _).trans lt₂') hx
        refine ⟨cj x hi.1 u hu,?_⟩
        rw [(phase₂ μ (bz₂ hμ.2)).2.2.1 x hx' u hu]
        exact cuk _ hi.2 u hu)
  let Vj := ball qj rj
  let Uj := h3Tube Vj rj rj
  have ouj := h3tr_isOpen_h3Tube (V := Vj) isOpen_ball rj rj
  have cuj := h3tr_isConic_h3Tube Vj rj rj
  have fij : Φ (l e₁) μ₀ (ax q₀) ∈ Uj := by
    unfold ax
    rw [(phase₁ μ₀ (bz₁ m₁)).2.2.2.2 q₀ w₁ 1 one_ne_zero, mul_one]
    exact h3tr_axis_mem (mem_ball_self pj) pj pj (base₁ μ₀ (bz₁ m₁) _ w₁).2.2
  obtain ⟨Ni,ri,oni,mi,_,pi,il,il',vi,ii⟩ :=
    h3tr_step (fun μ q => move (i (l e)) j μ q ∈ Vj ∧ move (i (l e)) (k (l e)) μ q ∈ Vk)
      (fun μ x => x ∈ Di ∧ Φ (l e₁) μ x ∈ Uj ∧ Φ (l e) μ x ∈ Uk)
      nopen (ot.inter ot₁) nmem (show q₀ ∈ z.2.1 ∩ z₁.2.1 from ⟨inner q0,inner₁ q1⟩)
      (lt_min pt pt₁) (lt_min pt' pt₁')
      ((g₁.eventually (isOpen_ball.eventually_mem (mem_ball_self pj))).and
        (g₀.eventually (isOpen_ball.eventually_mem (mem_ball_self pk))))
      ((continuous_snd.continuousAt.eventually (oi.eventually_mem xi)).and
        ((f₁.eventually (ouj.eventually_mem fij)).and (f₀.eventually (ouk.eventually_mem (fk pk)))))
      (by
        intro μ hμ x hx hi u hu
        have hx₀ := h3tr_tube_mono (inter_subset_left.trans st)
          ((min_le_left _ _).trans lt) ((min_le_left _ _).trans lt') hx
        have hx₁ := h3tr_tube_mono (inter_subset_right.trans st₁)
          ((min_le_right _ _).trans lt₁) ((min_le_right _ _).trans lt₁') hx
        refine ⟨ci x hi.1 u hu,?_,?_⟩
        · rw [(phase₁ μ (bz₁ hμ.1.2)).2.2.1 x hx₁ u hu]
          exact cuj _ hi.2.1 u hu
        rw [(phase₀ μ (bz hμ.1.1)).2.2.1 x hx₀ u hu]
        exact cuk _ hi.2.2 u hu)
  let Vi := ball q₀ ri
  let Ui := h3Tube Vi ri ri
  have oui := h3tr_isOpen_h3Tube (V := Vi) isOpen_ball ri ri
  have cui := h3tr_isConic_h3Tube Vi ri ri
  have fki : ΦInv (l e) μ₀ (ax qk) ∈ Ui := by
    let u := scale (l e) μ₀ q₀
    have un : u ≠ 0 := (base₀ μ₀ (bz m) _ w).2.2
    have hax : Φ (l e) μ₀ (![0,q₀ 0,q₀ 1], ![u⁻¹,0,0]) = ax qk := by
      rw [(phase₀ μ₀ (bz m)).2.2.2.2 q₀ w u⁻¹ (inv_ne_zero un),
        show scale (l e) μ₀ q₀ * u⁻¹ = 1 from mul_inv_cancel₀ un]
      rfl
    rw [← hax,(phase₀ μ₀ (bz m)).2.1 _
      (h3tr_axis_mem w (pt.trans_le lt) (pt'.trans_le lt') (inv_ne_zero un))]
    exact h3tr_axis_mem (mem_ball_self pi) pi pi (inv_ne_zero un)
  have inv0 : χInv (l e) μ₀ qk ∈ Vi := by
    rw [show χInv (l e) μ₀ qk = q₀ from (base₀ μ₀ (bz m) _ w).2.1]
    exact mem_ball_self pi
  obtain ⟨Nb,rk₀,onb,mb,_,pk₀,lk₀,_,vb,bb⟩ :=
    h3tr_step (fun μ q => χInv (l e) μ q ∈ Vi) (fun μ x => ΦInv (l e) μ x ∈ Ui)
      nopen isOpen_ball nmem (show qk ∈ Vk from mem_ball_self pk) pk pk
      (g₃.eventually (isOpen_ball.eventually_mem inv0)) (f₃.eventually (oui.eventually_mem fki))
      (by
        intro μ hμ x hx hi u hu
        have hxs := h3tr_tube_mono (vk.trans inter_subset_left)
          (le_min_iff.mp kl).1 (le_min_iff.mp kl').1 hx
        have htgt := (nz μ hμ.1.1).2.2.1 hxs
        have him := (nz μ hμ.1.1).2.2.2.1 x hxs
        have htgt' := h3tr_tube_mono st lt lt' htgt
        have phase := phase₀ μ (bz hμ.1.1)
        have hom := phase.2.2.1 _ htgt' u hu
        rw [him] at hom
        have left := phase.2.1 _ (h3tr_isConic_h3Tube _ _ _ _ htgt' u hu)
        rw [hom] at left
        rw [left]
        exact cui _ hi u hu)
  let Vk₀ := ball qk rk₀
  let Uk₀ := h3Tube Vk₀ rk₀ rk₀
  have oub := h3tr_isOpen_h3Tube (V := Vk₀) isOpen_ball rk₀ rk₀
  have cub := h3tr_isConic_h3Tube Vk₀ rk₀ rk₀
  obtain ⟨Na,ri₀,ona,ma,na,pi₀,li₀,_,va,aa⟩ :=
    h3tr_step (fun μ q => move (i (l e)) (k (l e)) μ q ∈ Vk₀)
      (fun μ x => Φ (l e) μ x ∈ Uk₀)
      nopen isOpen_ball nmem (show q₀ ∈ Vi from mem_ball_self pi) pi pi
      (g₀.eventually (isOpen_ball.eventually_mem (mem_ball_self pk₀)))
      (f₀.eventually (oub.eventually_mem (fk pk₀))) (by
        intro μ hμ x hx hi u hu
        have hx₀ := h3tr_tube_mono ((vi.trans inter_subset_left).trans st)
          ((le_min_iff.mp il).1.trans lt) ((le_min_iff.mp il').1.trans lt') hx
        rw [(phase₀ μ (bz hμ.1.1)).2.2.1 x hx₀ u hu]
        exact cub _ hi u hu)
  let Vi₀ := ball q₀ ri₀
  have di : Ui ⊆ Di := fun x hx => ((ii μ₀ mi).2 x hx).1
  have dj : Uj ⊆ Dj := fun x hx => ((jj μ₀ mj).2 x hx).1
  have dk : Uk ⊆ Dk := fun x hx => (kk μ₀ mk).2 x hx
  have vi0 := vi.trans inter_subset_left
  have vi1 := vi.trans inter_subset_right
  have vj2 := vj.trans inter_subset_left
  have vj1 := vj.trans inter_subset_right
  have vk0 := vk.trans inter_subset_left
  have vk2 := vk.trans inter_subset_right
  obtain ⟨iz,iz₁⟩ := le_min_iff.mp il
  obtain ⟨it,it₁⟩ := le_min_iff.mp il'
  obtain ⟨jz₂,jz₁⟩ := le_min_iff.mp jl
  obtain ⟨jt₂,jt₁⟩ := le_min_iff.mp jl'
  obtain ⟨kz,kz₂⟩ := le_min_iff.mp kl
  obtain ⟨kt,kt₂⟩ := le_min_iff.mp kl'
  refine ⟨Na ∩ Nb ∩ Ni ∩ Nj,ri₀,ri,rj,rk₀,rk,((ona.inter onb).inter oni).inter onj,
    ⟨⟨⟨ma,mb⟩,mi⟩,mj⟩,fun _ hμ => na hμ.1.1.1,pi₀,li₀,pi,pj,pk₀,lk₀,pk,
    vi0,vi1,vj2,vj1,vk0,vk0.trans ss,vk2,iz,it,iz₁,it₁,jz₂,jt₂,jz₁,jt₁,kz,kt,
    kz.trans ls,kt.trans ls',kz₂,kt₂,di,dj,dk,?_⟩
  intro μ hμ Y ia jb kc C
  obtain ⟨angI,phI⟩ := ii μ hμ.1.2
  obtain ⟨angJ,phJ⟩ := jj μ hμ.2
  obtain ⟨angA,phA⟩ := aa μ hμ.1.1.1
  obtain ⟨angB,phB⟩ := bb μ hμ.1.1.2
  have mu := na hμ.1.1.1
  have fij' : MapsTo (Φ (l e₁) μ) Ui Uj := fun x hx => (phI x hx).2.1
  have fjk' : MapsTo (Φ (l e₂) μ) Uj Uk := fun x hx => (phJ x hx).2
  have fik' : MapsTo (Φ (l e) μ) Ui Uk := fun x hx => (phI x hx).2.2
  refine ⟨fun x hx => (angI x hx).1,fun x hx => angJ x hx,fun x hx => (angI x hx).2,
    fun x hx => angB x hx,fun x hx => angA x hx,fij',fjk',fik',fun x hx => phB x hx,
    fun x hx => phA x hx,?_⟩
  intro pa pb pc chart R' ca cb' cc ab' bc' ac' la rb lb rc cancel
  obtain ⟨oa,coa,sa,sta,mpa,_⟩ := h3tr_image (p := pa) oui cui di ca
  obtain ⟨ob,cob,sb,stb,mpb,mrb⟩ := h3tr_image (p := pb) ouj cuj dj cb'
  obtain ⟨oc,coc',sc,stc,mpc,mrc⟩ := h3tr_image (p := pc) ouk cuk dk cc
  have hab : MapsTo (R' ia jb) (pa '' Ui) (pb '' Uj) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [ab' x (di hx) (dj (fij' hx))]
    exact mpb (fij' hx)
  have hbc : MapsTo (R' jb kc) (pb '' Uj) (pc '' Uk) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [bc' x (dj hx) (dk (fjk' hx))]
    exact mpc (fjk' hx)
  have hac : MapsTo (R' ia kc) (pa '' Ui) (pc '' Uk) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [ac' x (di hx) (dk (fik' hx))]
    exact mpc (fik' hx)
  have l₁ := la _ _ oa coa sta oui cui di mpa
  have l₂ := rb _ _ ouj cuj dj ob cob stb mrb
  have l₃ := lb _ _ ob cob stb ouj cuj dj mpb
  have l₄ := rc _ _ ouk cuk dk oc coc' stc mrc
  have can := cancel _ _ ob cob stb ouj cuj dj mpb mrb
  have result (q) (hq : q ∈ Vi₀) :=
    law e e₁ e₂ a b c' ha' hb' hc' α₁ α₂ α₃ μ mu.1.1 mu.1.2 mu.2
      Vi₀ Vi Vk₀ Vk Vj ri₀ ri₀ ri ri rk₀ rk₀ rk rk rj rj q
      (pa '' Ui) (pb '' Uj) (pc '' Uk) pa pb.symm pb pc.symm
      vi0 (vb.trans vk0) (vk0.trans ss) hq iz it (lk₀.trans kz) (lk₀.trans kt)
      (kz.trans ls) (kt.trans ls') (fun x hx => (angI x hx).2) (fun x hx => angB x hx)
      (fun x hx => angA x hx) (fun x hx => phA x hx) pi₀ pi₀ (li₀.trans iz) (li₀.trans it)
      isOpen_ball va isOpen_ball isOpen_ball (convex_ball qk rk₀).isPreconnected
      ⟨qk,mem_ball_self pk₀⟩ vb isOpen_ball pi pi pk₀ pk₀ lk₀ lk₀ fik' (fun x hx => phB x hx)
      vi1 iz₁ it₁ vj1 jz₁ jt₁ vj2 jz₂ jt₂ vk2 kz₂ kt₂ isOpen_ball pj pj
      (fun x hx => (angI x hx).1) (fun x hx => angJ x hx) fij' fjk'
      oa coa sa ob cob sb oc coc' sc hab hbc hac mpa l₁ l₂ l₃ l₄ can
  have center := result q₀ (mem_ball_self pi₀)
  exact ⟨center.1,fun q hq => (result q hq).2.1,center.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
