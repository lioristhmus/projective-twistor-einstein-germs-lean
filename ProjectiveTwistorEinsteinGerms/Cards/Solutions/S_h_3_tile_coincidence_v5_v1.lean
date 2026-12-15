module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_tile_coincidence_v5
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
Here both the angular test and the phase test must hold on one product. -/
private lemma coinc_isOpen_h3Tube {V : Set H3ModQ} (hOV : IsOpen V) (rZ rTh : ℝ) :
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

private lemma coinc_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun pt hpt c hc => by
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma coinc_tube_mono {V W : Set H3ModQ} {z θ Z Θ : ℝ}
    (hV : V ⊆ W) (hz : z ≤ Z) (hθ : θ ≤ Θ) : h3Tube V z θ ⊆ h3Tube W Z Θ :=
  fun _ hp => ⟨hp.1, hV hp.2.1, hp.2.2.1.trans_le hz, hp.2.2.2.1.trans_le hθ,
    hp.2.2.2.2.trans_le hθ⟩

private lemma coinc_axis_mem {V : Set H3ModQ} {q : H3ModQ} {z θ : ℝ} {t : ℂ}
    (hq : q ∈ V) (hz : 0 < z) (hθ : 0 < θ) (ht : t ≠ 0) :
    ((![0,q 0,q 1], ![t,0,0]) : F1PhasePt) ∈ h3Tube V z θ :=
  ⟨ht, by simpa [h3BaseQ, show (![q 0,q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, by simpa using hz, by simpa using hθ, by simpa using hθ⟩

private lemma coinc_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
    coinc_isConic_h3Tube V rZ rTh pt
      (coinc_tube_mono hv hρ_Z hρ_Th hpt) (pt.2 0)⁻¹ (inv_ne_zero hpt.1)
  have hpt_eq : pt = (pt'.1, pt.2 0 • pt'.2) :=
    Prod.ext rfl (by simp [pt', smul_smul, mul_inv_cancel₀ hpt.1])
  rw [hpt_eq]
  exact hc μ (hb hμ) pt' hpt'_mem hFpt' (pt.2 0) hpt.1

private lemma pairRead (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext i
  fin_cases i <;> rfl

/-- Shrink forward, back into that window, then forward into the smaller
source. Use the second tile's semilinearity in the first tile's uniqueness
clause. Equality at height one comes from the common root frame. -/
theorem S_h_3_tile_coincidence_v5_v1 : T_h_3_tile_coincidence_v5 := by
  intro D ι β _ _ O back N' ref U g Germ lift lower I i k E Vs Vt zs ts zt tt
    send rev move Φ ΦInv χInv scale value Tile Good h J l L keep atlas left right good
    e f a ha b hb α β' z w' μ₀ mm q₀ qq qk X Y ox mx oy my
  change i (l e) = i (l f) at α
  change k (l e) = k (l f) at β'
  have ef : Φ (l f) = Φ (l e) := by
    unfold Φ
    rw [← α,← β']
  let ax := fun q : H3ModQ => ((![0,q 0,q 1], ![1,0,0]) : F1PhasePt)
  obtain ⟨m,m₁⟩ := mm
  obtain ⟨q0,q1⟩ := qq
  obtain ⟨oz,_,bz,_,_,_,st,os,_,_,ss,pt,lt,pt',lt',ps,ls,ps',ls',
    oi,_,_,inner,_,_,_,nz,_,_,_,_,law⟩ := good e a ha
  obtain ⟨oz₁,_,_,_,_,_,_,os₁,_,_,ss₁,pt₁,_,pt₁',_,_,_,_,_,
    oi₁,_,_,inner₁,_,_,_,nz₁,_⟩ := good f b hb
  obtain ⟨_,_,_,_,_,_,_,_,_,af,ab,ag,ar,_,_,_,_,base₀,phase₀,_⟩ := h (l e)
  obtain ⟨_,_,_,_,_,pz₁,pw₁,_⟩ := h (l f)
  let N₀ := z.1 ∩ w'.1
  have nopen : IsOpen N₀ := oz.inter oz₁
  have nmem : μ₀ ∈ N₀ := ⟨m,m₁⟩
  have w := st (inner q0)
  have k0 : qk ∈ z.2.2.1 := (nz μ₀ m).2.2.2.2.1 q0
  have k1 : qk ∈ w'.2.2.1 := by
    have hit := (nz₁ μ₀ m₁).2.2.2.2.1 q1
    rw [← α,← β'] at hit
    exact hit
  have a₀ := coinc_axis_mem w (pt.trans_le lt) (pt'.trans_le lt') one_ne_zero
  have a₃ := coinc_axis_mem (ss k0) (ps.trans_le ls) (ps'.trans_le ls') one_ne_zero
  have f₀ := (af (μ₀,ax q₀) ⟨bz m,a₀⟩).continuousAt
  have f₃ := (ab (μ₀,ax qk) ⟨bz m,a₃⟩).continuousAt
  have g₀ := (ag (μ₀,q₀) ⟨bz m,w⟩).continuousAt
  have g₃ := (ar (μ₀,qk) ⟨bz m,ss k0⟩).continuousAt
  have fk {r : ℝ} (hr : 0 < r) :
      Φ (l e) μ₀ (ax q₀) ∈ h3Tube (ball qk r) r r := by
    unfold ax
    rw [(phase₀ μ₀ (bz m)).2.2.2.2 q₀ w 1 one_ne_zero, mul_one]
    exact coinc_axis_mem (mem_ball_self hr) hr hr (base₀ μ₀ (bz m) _ w).2.2
  obtain ⟨_,rk,_,_,_,pk,kl,kl',vk,_⟩ :=
    coinc_step (fun _ _ => True) (fun _ _ => True)
      nopen (oy.inter (os.inter os₁)) nmem
      (show qk ∈ Y ∩ (z.2.2.1 ∩ w'.2.2.1) from ⟨my,k0,k1⟩)
      (lt_min ps pz₁) (lt_min ps' pw₁) (Eventually.of_forall fun _ => trivial)
      (Eventually.of_forall fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
  let Vk := ball qk rk
  let Uk := h3Tube Vk rk rk
  have ouk := coinc_isOpen_h3Tube (V := Vk) isOpen_ball rk rk
  have cuk := coinc_isConic_h3Tube Vk rk rk
  obtain ⟨Ni,ri,oni,mi,_,pi,il,il',vi,ii⟩ :=
    coinc_step (fun μ q => move (i (l e)) (k (l e)) μ q ∈ Vk)
      (fun μ x => Φ (l e) μ x ∈ Uk)
      nopen (ox.inter (oi.inter oi₁)) nmem
      (show q₀ ∈ X ∩ (z.2.2.2.1 ∩ w'.2.2.2.1) from ⟨mx,q0,q1⟩)
      (lt_min pt pt₁) (lt_min pt' pt₁')
      (g₀.eventually (isOpen_ball.eventually_mem (mem_ball_self pk)))
      (f₀.eventually (ouk.eventually_mem (fk pk))) (by
        intro μ hμ x hx hi u hu
        have hx₀ := coinc_tube_mono ((inter_subset_right.trans inter_subset_left).trans (inner.trans st))
          ((min_le_left _ _).trans lt) ((min_le_left _ _).trans lt') hx
        rw [(phase₀ μ (bz hμ.1)).2.2.1 x hx₀ u hu]
        exact cuk _ hi u hu)
  have vi0 : ball q₀ ri ⊆ z.2.1 := fun _ hq => inner (vi hq).2.1
  have vi1 : ball q₀ ri ⊆ w'.2.1 := fun _ hq => inner₁ (vi hq).2.2
  have vk0 : ball qk rk ⊆ z.2.2.1 := fun _ hq => (vk hq).2.1
  have vk1 : ball qk rk ⊆ w'.2.2.1 := fun _ hq => (vk hq).2.2
  let Vi := ball q₀ ri
  let Ui := h3Tube Vi ri ri
  have oui := coinc_isOpen_h3Tube (V := Vi) isOpen_ball ri ri
  have cui := coinc_isConic_h3Tube Vi ri ri
  have fki : ΦInv (l e) μ₀ (ax qk) ∈ Ui := by
    let u := scale (l e) μ₀ q₀
    have un : u ≠ 0 := (base₀ μ₀ (bz m) _ w).2.2
    have hax : Φ (l e) μ₀ (![0,q₀ 0,q₀ 1], ![u⁻¹,0,0]) = ax qk := by
      rw [(phase₀ μ₀ (bz m)).2.2.2.2 q₀ w u⁻¹ (inv_ne_zero un),
        show scale (l e) μ₀ q₀ * u⁻¹ = 1 from mul_inv_cancel₀ un]
      rfl
    rw [← hax,(phase₀ μ₀ (bz m)).2.1 _
      (coinc_axis_mem w (pt.trans_le lt) (pt'.trans_le lt') (inv_ne_zero un))]
    exact coinc_axis_mem (mem_ball_self pi) pi pi (inv_ne_zero un)
  have inv0 : χInv (l e) μ₀ qk ∈ Vi := by
    rw [show χInv (l e) μ₀ qk = q₀ from (base₀ μ₀ (bz m) _ w).2.1]
    exact mem_ball_self pi
  obtain ⟨Nb,rk₀,onb,mb,_,pk₀,lk₀,_,vb,bb⟩ :=
    coinc_step (fun μ q => χInv (l e) μ q ∈ Vi) (fun μ x => ΦInv (l e) μ x ∈ Ui)
      nopen isOpen_ball nmem (show qk ∈ Vk from mem_ball_self pk) pk pk
      (g₃.eventually (isOpen_ball.eventually_mem inv0)) (f₃.eventually (oui.eventually_mem fki))
      (by
        intro μ hμ x hx hi u hu
        have hxs := coinc_tube_mono vk0
          (le_min_iff.mp kl).1 (le_min_iff.mp kl').1 hx
        have htgt := (nz μ hμ.1).2.2.1 hxs
        have him := (nz μ hμ.1).2.2.2.1 x hxs
        have htgt' := coinc_tube_mono st lt lt' htgt
        have phase := phase₀ μ (bz hμ.1)
        have hom := phase.2.2.1 _ htgt' u hu
        rw [him] at hom
        have left := phase.2.1 _ (coinc_isConic_h3Tube _ _ _ _ htgt' u hu)
        rw [hom] at left
        rw [left]
        exact cui _ hi u hu)
  let Vk₀ := ball qk rk₀
  let Uk₀ := h3Tube Vk₀ rk₀ rk₀
  have oub := coinc_isOpen_h3Tube (V := Vk₀) isOpen_ball rk₀ rk₀
  have cub := coinc_isConic_h3Tube Vk₀ rk₀ rk₀
  obtain ⟨Na,ri₀,ona,ma,na,pi₀,li₀,_,va,aa⟩ :=
    coinc_step (fun μ q => move (i (l e)) (k (l e)) μ q ∈ Vk₀)
      (fun μ x => Φ (l e) μ x ∈ Uk₀)
      nopen isOpen_ball nmem (show q₀ ∈ Vi from mem_ball_self pi) pi pi
      (g₀.eventually (isOpen_ball.eventually_mem (mem_ball_self pk₀)))
      (f₀.eventually (oub.eventually_mem (fk pk₀))) (by
        intro μ hμ x hx hi u hu
        have hx₀ := coinc_tube_mono (vi0.trans st)
          ((le_min_iff.mp il).1.trans lt) ((le_min_iff.mp il').1.trans lt') hx
        rw [(phase₀ μ (bz hμ.1)).2.2.1 x hx₀ u hu]
        exact cub _ hi u hu)
  let Vi₀ := ball q₀ ri₀
  obtain ⟨iz,iz₁⟩ := le_min_iff.mp il
  obtain ⟨it,it₁⟩ := le_min_iff.mp il'
  obtain ⟨kz,kz₁⟩ := le_min_iff.mp kl
  obtain ⟨kt,kt₁⟩ := le_min_iff.mp kl'
  refine ⟨Na ∩ Nb ∩ Ni,Vi₀,Vk,(ona.inter onb).inter oni,⟨⟨ma,mb⟩,mi⟩,
    fun _ hμ => na hμ.1.1,isOpen_ball,mem_ball_self pi₀,
    fun _ hq => (vi (va hq)).1,fun _ hq => (vi (va hq)).2,
    isOpen_ball,mem_ball_self pk,fun _ hu => (vk hu).1,fun _ hu => (vk hu).2,?_⟩
  intro μ hμ
  have pm := na hμ.1.1
  obtain ⟨angI,phI⟩ := ii μ hμ.2
  obtain ⟨angA,phA⟩ := aa μ hμ.1.1
  obtain ⟨angB,phB⟩ := bb μ hμ.1.2
  refine ⟨fun q hq => angI q (va hq),?_⟩
  have uq := (law μ pm.1 Vi₀ Vi Vk₀ Vk ri₀ ri₀ ri ri rk₀ rk₀ rk rk q₀
    vi0 (vb.trans vk0) (vk0.trans ss) (mem_ball_self pi₀)
    iz it (lk₀.trans kz) (lk₀.trans kt) (kz.trans ls) (kt.trans ls')
    (fun q hq => angI q hq) (fun q hq => angB q hq) (fun q hq => angA q hq)
    (fun x hx => phA x hx) pi₀ pi₀ (li₀.trans iz) (li₀.trans it)
    isOpen_ball va isOpen_ball isOpen_ball (convex_ball _ _).isPreconnected
    ⟨qk,mem_ball_self pk₀⟩ vb isOpen_ball pi pi pk₀ pk₀ lk₀ lk₀
    (fun x hx => phI x hx) (fun x hx => phB x hx)).1
  obtain ⟨_,_,_,_,_,_,mark,_,_,semi,_⟩ := nz₁ μ pm.2
  have eval₁ := mark ((q₀ 0,q₀ 1),1)
    ⟨by rw [pairRead]; exact inner₁ q1,one_ne_zero⟩
  rw [← α,← β',pairRead] at eval₁
  rw [← α,← β',ef] at semi
  have s := semi Vk Vi rk rk ri ri isOpen_ball (vk1.trans ss₁) isOpen_ball vi1
    pk kz₁ pk kt₁ pi iz₁ pi it₁ (fun q hq => angI q hq) (fun x hx => phI x hx)
  have coincide := uq _ s eval₁
  exact fun d v hv k p hp => (coincide d v hv k p hp).symm

end ProjectiveTwistorEinsteinGerms.Cards
end
