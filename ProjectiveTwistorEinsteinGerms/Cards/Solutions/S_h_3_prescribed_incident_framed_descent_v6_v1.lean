module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_subordinate_triples_v6

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_incident_framed_descent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_complete_marked_atlas_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_nested_standard_comparison_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

private theorem h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩


private lemma h3WindowSubset {A B : Set H3ModQ} {z t z' t' : ℝ}
    (h : A ⊆ B) (l : z ≤ z') (m : t ≤ t') :
    h3Tube A z t ⊆ h3Tube B z' t' := by
  rintro x ⟨a,b,c,d,e⟩
  exact ⟨a,h b,c.trans_le l,d.trans_le m,e.trans_le m⟩

theorem S_h_3_prescribed_incident_framed_descent_v6_v1
    (uniform : T_h_3_prescribed_subordinate_triples_v6)
    (supply : T_h_3_prescribed_complete_marked_atlas_v6)
    (frame : T_h_3_nested_standard_comparison_v5) :
    T_h_3_prescribed_incident_framed_descent_v6 := by
  classical
  intro pres src pick unit ret Extension Descent Original
  have old := @supply pres src (@unit) ret
  refine ⟨old.1, @old.2.1, ?_, @old.2.2.2⟩
  intro D ι _ _ _ seed init admissible Q geom
  obtain ⟨d,_,orig⟩ := old.2.2.1 seed init admissible Q geom
  refine ⟨d,?_,orig⟩
  intro Ω L S A τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang Old
  obtain ⟨old₀,central,W,ow,zw,wp,refineW⟩ :=
    uniform seed Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal P R op hp subP loc sq an units coc ang
  refine ⟨old₀,central,W,ow,zw,wp,?_⟩
  intro B cb hb X₀ γ₀ lab₀ dom₀ odom hit₀
  obtain ⟨n,slot,σ,K,r,hr,hK,cover,compact,all,parents,fields,δ,pos,S₁,Z,V,g,
    local₀,full,hg,rule,change,M,index,angle,core,η,hη,hC,hh,cp,fin⟩ := refineW B cb hb lab₀ dom₀ odom hit₀
  let ref := lab₀ ∘ slot
  refine ⟨n,slot,σ,K,r,hr,hK,cover,compact,all,parents,fields,δ,pos,S₁,Z,V,g,
    local₀,full,hg,rule,change,M,index,angle,core,η,hη,hC,hh,cp,?_⟩
  intro I up lower back i k E Vs Vt zs ts zt tt Φ ΦInv χInv scale ref' send rev move value
    Tile Good hits base h
  obtain ⟨J',fj,l,L',t,keep,atlas,hr',hL,good,hits',triple,joint,compat⟩ :=
    fin I up lower back i k E Vs Vt zs ts zt tt Φ ΦInv χInv scale hits base h
  refine ⟨J',fj,l,L',t,keep,atlas,hr',hL,good,hits',triple,joint,?_,@compat⟩
  intro α Ω₁ Z₁ o I₀ V₁ anchor X Y T H R₁ R₂ J₀ u v σ' x y U W' p read lead e₀ f₀ semi
    localHom glue carries framed roots eqMap oΩ hV cov aσ mσ fr₁ fr₂ ru₁ ru₂ pair
  refine frame Ω₁ Z₁ o I₀ V₁ anchor X Y T H R₁ R₂ J₀ u v σ' x y
    oΩ hV cov aσ mσ fr₁ fr₂ ru₁ ru₂ ?_
  intro μ hm a b z hz src₁ tgt₁ T₀
  obtain ⟨ox,cx,sx,mx,oy,cy,sy,my,e,j,hj,m,xe,y₀,te,hin,hout⟩ := pair μ hm a b z hz
  refine ⟨ox,cx,sx,mx,oy,cy,sy,my,zs (l e),ts (l e),send (i (l e)) (k (l e)) μ,?_⟩
  obtain ⟨_,_,bo,oi,_,_,mti,ok₀,ck₀,ne,vk₀,zip,lz,tip,lt',zkp,sz,tkp,st,oi₀,_,_,vi₀,
    rp,rz,rt,one,_,_,_,_,law⟩ := good e j hj
  obtain ⟨_,ok,_,_,_,zsp,tsp,_,_,_,_,_,_,_,_,_,_,motion,phase,fop,_⟩ := h (l e)
  obtain ⟨inv,_,back',_,mv₀,f₀,mark,_,_,hsemi,_⟩ := one μ m
  have ms := bo m
  have mv : MapsTo (move (i (l e)) (k (l e)) μ) (atlas e j).2.1 (Vs (l e)) :=
    fun q hq => (motion μ ms q (mti hq)).1
  have fwd : MapsTo (Φ (l e) μ)
      (h3Tube (atlas e j).2.1 (atlas e j).2.2.2.2.1 (atlas e j).2.2.2.2.2.1)
      (h3Tube (Vs (l e)) (zs (l e)) (ts (l e))) :=
    fun _ hq => (phase μ ms).1 (h3WindowSubset mti lz lt' hq)
  let q := (![ (p a z).1.1, (p a z).1.2] : H3ModQ)
  have mq : q ∈ (atlas e j).2.2.2.1 := y₀ my.1
  have uniq := (law μ m _ _ _ _ _ _ _ _ _ _ _ _ q (Subset.refl _) (Subset.refl _)
    (Subset.refl _) mq le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl mv inv mv₀ f₀
    rp rp rz rt oi₀ vi₀ oi ok₀ ck₀ ⟨_,ne⟩ vk₀ ok zip tip zkp tkp sz st fwd back').1

  have eq : src₁ = Vs (l e) := xe
  have eq' : T₀ = (atlas e j).2.2.2.2.2.2.2.2.2.1 μ := te
  change semi src₁ tgt₁ _ _ _ _ at hin
  change semi src₁ (atlas e j).2.1 _ _ _ _ at hout
  rw [eq] at hin hout
  rw [eq,eq']
  refine ⟨zsp,tsp,?_,hin,Or.inr ⟨(atlas e j).2.1,_,_,oi,y₀.trans vi₀,zip,tip,?_,hout,?_⟩⟩
  · exact hsemi _ _ _ _ _ _ ok (Subset.refl _) oy (y₀.trans vi₀) zsp le_rfl tsp le_rfl
      rp rz rp rt (fun _ hq => mv (vi₀ (y₀ hq))) (fun _ hq => fwd (h3WindowSubset (y₀.trans vi₀) rz rt hq))
  · have transfer := fop μ ms _ _ (h4c2_isOpen_h3Tube ok _ _) (h4c2_isConic_h3Tube _ _ _)
      (Subset.refl _) (h4c2_isOpen_h3Tube oi _ _) (h4c2_isConic_h3Tube _ _ _)
      (h3WindowSubset mti lz lt') fwd
    exact fun d' P' hp' => (transfer.2.2.2.2.1 d' P' hp').1
  intro F hf hpr d' w hw l' pt hpt
  have ev : e₀ μ a b z = value (i (l e)) (k (l e)) μ q := by
    change opModPrincipal 0 (T₀ opModGen0) (p a z).1 (p a z).2 = _
    rw [eq']
    exact mark _ ⟨vi₀ mq,my.2⟩
  exact uniq F hf (hpr.trans ev) d' w hw l' pt ⟨y₀ hpt.1,hpt.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
