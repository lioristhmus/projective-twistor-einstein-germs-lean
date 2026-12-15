module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_ordinary_atlas_jets_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_joint_ordinary_atlas_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

set_option maxHeartbeats 5000000
set_option maxRecDepth 6400

private abbrev AX := Fin 3 → ℂ
private abbrev Tot (k : ℕ) := GenerationParam k × AX

private lemma jetL (jets : T_h_5_finite_analytic_jets_v1)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {n : ℕ} {x : E} {f g : E → F} (ha : AnalyticAt ℂ f x)
    (he : f =ᶠ[𝓝 x] g) : h5JetEq n x f g :=
  (jets E F ℂ).2.1 n x f g ha he

private lemma jetR (jets : T_h_5_finite_analytic_jets_v1)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {n : ℕ} {x : E} {f g : E → F} (ha : AnalyticAt ℂ g x)
    (he : f =ᶠ[𝓝 x] g) : h5JetEq n x f g :=
  jetL jets (ha.congr he.symm) he

private lemma pulledOverlap {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    {W : GenerationParam k → OrdinaryTuple ι} (hw : IsOrdinaryRepresentativeFamilyV4 Ω W)
    {t : Tot k} {h : Tot k → AX} {i j : ι} (hp : t.1 ∈ Ω)
    (ha : AnalyticAt ℂ h t) (ho : h t ∈ (W t.1).O i j) :
    AnalyticAt ℂ (fun u : Tot k => (W u.1).φ i j (h u)) t ∧
    AnalyticAt ℂ (fun u : Tot k => (W u.1).lam i j (h u)) t ∧
    AnalyticAt ℂ (fun u : Tot k => (W u.1).β i j (h u)) t := by
  obtain ⟨_,φ,μ,β⟩ := hw.2.2.1 i j
  let f := fun u : Tot k => (u.1,h u)
  have af : AnalyticAt ℂ f t := analyticAt_fst.prod ha
  exact ⟨(φ (f t) ⟨hp,ho⟩).comp (f := f) af,
    (μ (f t) ⟨hp,ho⟩).comp (f := f) af,(β (f t) ⟨hp,ho⟩).comp (f := f) af⟩

/-- Keep each chart, inverse, lift and cochain. Apply locality of joint
Fréchet jets on the open domains of the inverse, and to the two overlap
germs. Use the analytic registration at scale one for the form entries. -/
theorem S_7_4_joint_ordinary_atlas_jets_v5_v1
    (hT : T_7_4_joint_ordinary_atlas_v5)
    (jets : T_h_5_finite_analytic_jets_v1) : T_7_4_joint_ordinary_atlas_jets_v5 := by
  classical
  intro P k ι Ω W₀ hw K hK he hs
  obtain ⟨a,r,s,g₀,ψ₀,ha,hb,hk,hcl,hcp,hr,hs₀,hl,hg,hψ,hp,hm,hrec,hobj,hinc,
    e,hb₀,hb₁,hsc,hcart,hout⟩ := hT P W₀ hw K hK he hs
  refine ⟨a,r,s,g₀,ψ₀,ha,hb,hk,hcl,hcp,hr,hs₀,hl,hg,hψ,hp,hm,hrec,hobj,hinc,
    e,hb₀,hb₁,hsc,hcart,?_⟩
  intro Wc hc Tc ht hT' W K' Λ g E ψ
  obtain ⟨hgen,hψg,hneg,Z,hZ,hκ,⟨J,O,hJ,hKJ,hJa,hO,hcov,hβ,hM,rX,χ,hx,hX,hbX,
    ⟨R₀,r₁,ε,H,Γ,hε,hn,hH,hG,hsplit,hFam⟩,hreg⟩,hforms⟩ := hout Wc hc Tc ht hT'
  refine ⟨hgen,hψg,hneg,Z,hZ,hκ,⟨J,O,hJ,hKJ,hJa,hO,hcov,hβ,hM,rX,χ,hx,hX,hbX,
    ⟨R₀,r₁,ε,H,Γ,hε,hn,hH,hG,hsplit,?_⟩,hreg⟩,hforms⟩
  intro p hp₀ Wp Zp U ψp
  obtain ⟨B,l,ax,ab,init,r₀,F₀,b,V,hr₀,hV,hcv,hF,hb',R,hR,heR,hC,hψ',
    δ,v,hδ,hδU,hv,hvF,hD,hDc,Λ₁,hHit,hInv,hOver,hEq,hAtlas⟩ := hFam p hp₀
  refine ⟨B,l,ax,ab,init,?_⟩
  intro L K₀ C
  refine ⟨r₀,F₀,b,V,hr₀,hV,hcv,hF,hb',R,hR,heR,hC,hψ',?_⟩
  intro hit Y Yc
  refine ⟨δ,v,hδ,hδU,hv,hvF,?_⟩
  intro D d
  refine ⟨hD,hDc,?_⟩
  intro N
  refine ⟨Λ₁,hHit,?_,hOver,hEq,?_,?_,hAtlas⟩
  · intro c i z hz hi φ f y ρ
    obtain ⟨hcen,hN,I,S,T,op,hS,oq,hQ,mp,mq,left,right,af,ar,ad,ai,as',ad',vals⟩ :=
      hInv c i z hz hi
    refine ⟨hcen,hN,I,S,T,?_⟩
    intro f'
    refine ⟨op,hS,oq,hQ,mp,mq,left,right,af,ar,ad,ai,as',ad',?_,vals⟩
    intro n σ d'
    have nonzero (u) (hu : u ∈ S) : ρ u ≠ 0 := (vals u hu).2.2.2.1
    have hKp : (p,(1:ℂ)) ∈ K' := ⟨hp₀,mem_closedBall_zero_iff.mpr (by rwa [norm_one])⟩
    obtain ⟨A,X,_,_,hKA,_,_,_,hXc,_,_,_,_,_,hcoef⟩ := hforms
    let ins := fun t : Tot k => ((t.1,(1:ℂ)),t.2)
    have ains : AnalyticAt ℂ ins (p,y) :=
      (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
    have hAX : ins (p,y) ∈ A ×ˢ X c :=
      ⟨hKA hKp,hXc c z (mem_closedBall_zero_iff.mpr (hz.trans (by norm_num)))⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro u hu
      have ev := op.eventually_mem hu
      refine ⟨jetR jets analyticAt_id ?_,jetR jets analyticAt_const ?_,
        jetL jets ((ar u hu).pow 6) ?_,jetL jets ((ad' _ (mp hu)).comp (f := f)
          (analyticAt_fst.prod (af _ hu))) ?_⟩
      · exact ev.mono fun _ ht' => left ht'
      · filter_upwards [ev] with t ht'
        change (ρ (f' (f t)))⁻¹ * ρ t = 1
        rw [show f' (f t) = t from left ht',inv_mul_cancel₀ (nonzero t ht')]
      · exact ev.mono fun t ht' => (vals t ht').2.2.2.2.1
      · filter_upwards [ev] with t ht'
        change (ρ (f' (f t)))⁻¹ ^ 6 * d c i (f' (f t)) = (ρ t)⁻¹ ^ 6 * d c i t
        rw [show f' (f t) = t from left ht']
    · intro u hu
      have ev := oq.eventually_mem hu
      refine ⟨jetR jets analyticAt_id ?_,jetR jets analyticAt_const ?_,
        jetR jets ((ad _ (mq hu)).comp (f := f') (analyticAt_fst.prod (ai _ hu))) ?_⟩
      · exact ev.mono fun _ ht' => right ht'
      · exact ev.mono fun t ht' => mul_inv_cancel₀ (nonzero (f' t) (mq ht'))
      · filter_upwards [ev] with t ht'
        change ρ (f' t) ^ 6 * ((ρ (f' t))⁻¹ ^ 6 * d c i (f' t)) = d c i (f' t)
        rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ (nonzero (f' t) (mq ht')),one_pow,one_mul]
    · have ct : Tendsto (fun q => (q,(1:ℂ))) (𝓝 p) (𝓝 (p,1)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      have cu : Tendsto (fun q => (q,z)) (𝓝 p) (𝓝 (p,z)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      apply jetL jets
      · refine (analyticAt_const (v := (1 : ℂ))).congr ?_
        filter_upwards [ct.eventually (hκ _ hKp)] with q hq
        exact (hq c z hz).symm
      · filter_upwards [cu.eventually hcen] with q hq
        exact (hq hz).2
    · refine jetR jets (((ar _ hS).pow 4).mul (((hcoef c).2.2 _ hAX).comp (f := ins) ains)) ?_
      exact (op.eventually_mem hS).mono fun t ht' => (vals t ht').2.2.2.2.2.1
    · intro j
      refine jetR jets (((ar _ hS).pow 2).mul (((hcoef c).2.1 j _ hAX).comp (f := ins) ains)) ?_
      exact (op.eventually_mem hS).mono fun t ht' => (vals t ht').2.2.2.2.2.2 (Pi.single j 1)
  · intro c i j z hz hi hj n t h μ β ρ σ
    have ev := hOver c i j z hz hi hj
    obtain ⟨_,_,_,_,_,_,hS,_,_,_,_,_,_,_,ar,_⟩ := hInv c i z hz hi
    have ah : AnalyticAt ℂ h t := (hD c i).2.1 _ hi
    have aρ : AnalyticAt ℂ ρ t := ar _ hS
    obtain ⟨aφ,aμ,aβ⟩ := pulledOverlap hw (t := t) (h := h) (i := i) (j := j)
      (hs (hk ▸ hp₀)) ah ev.self_of_nhds.2.2.1
    refine ⟨jetL jets aφ ?_,jetR jets (aμ.mul aρ) ?_,
      jetL jets (analyticAt_const.sub ((aρ.pow 6).mul aβ)) ?_,jetL jets (analyticAt_const.sub aβ) ?_⟩
    · exact ev.mono fun _ h' => h'.2.2.2.1
    · exact ev.mono fun _ h' => h'.2.2.2.2.1
    · exact ev.mono fun _ h' => h'.2.2.2.2.2.1
    · exact ev.mono fun _ h' => h'.2.2.2.2.2.2
  · intro z hz i j hi hj n t h e' μ β lam₀ β₀ ρ σ
    have ev := hEq z hz i j hi hj
    obtain ⟨_,_,_,_,_,_,hS,_,_,_,_,_,_,_,ar,_,_,_,_,vals⟩ := hInv false i z hz.le hi
    have ah : AnalyticAt ℂ h t := (hD false i).2.1 _ hi
    have aρ : AnalyticAt ℂ ρ t := ar _ hS
    have nz : ρ t ≠ 0 := (vals _ hS).2.2.2.1
    have aβ₀ : AnalyticAt ℂ β₀ t := hβ _ ⟨hKJ hp₀,hcov z (by rw [hz]; norm_num) (by rw [hz]; norm_num)⟩
    obtain ⟨aφ,aμ,aβ⟩ := pulledOverlap hw (t := t) (h := h) (i := i) (j := j)
      (hs (hk ▸ hp₀)) ah ev.self_of_nhds.2.2.2.2.1
    refine ⟨jetL jets aφ ?_,jetR jets (aμ.mul aρ) ?_,
      jetL jets (aβ₀.sub ((aρ.pow 6).mul aβ)) ?_,jetL jets ((((aρ.inv nz).pow 6).mul aβ₀).sub aβ) ?_⟩
    · exact ev.mono fun _ h' => h'.2.2.2.2.2.1
    · exact ev.mono fun _ h' => h'.2.2.2.2.2.2.1
    · exact ev.mono fun _ h' => h'.2.2.2.2.2.2.2.1
    · exact ev.mono fun _ h' => h'.2.2.2.2.2.2.2.2

end ProjectiveTwistorEinsteinGerms.Cards
end
