module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joined_zero_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_pairs_v1_projective_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Keep the order, cone and all coefficients. The same Gevrey constants
-- for the compact image give the bounds on the parameter compact.
private lemma pullJointZero {E B : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Ω : Set E} {Δ : Set B} {V : Set H3ModQ} {l : ℤ} {v : E → OpModSec}
    (f : B → E) (hf : ∀ p, AnalyticAt ℂ f p) (hm : MapsTo f Δ Ω)
    (hv : h4JointModuleFamilyV1 Ω V l v) :
    h4JointModuleFamilyV1 Δ V l (fun p => v (f p)) := by
  refine ⟨fun p hp => hv.1 (f p) (hm hp), ?_, ?_⟩
  · intro n x hx
    have hg : AnalyticAt ℂ (fun y : B × H3ModPt => (f y.1,y.2)) x :=
      ((hf x.1).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
    exact (hv.2.1 n (f x.1,x.2) ⟨hm hx.1,hx.2⟩).comp_of_eq hg rfl
  · intro K W hK hk hW hw
    have hc : Continuous f := continuous_iff_continuousAt.mpr fun p => (hf p).continuousAt
    obtain ⟨M,A,h⟩ := hv.2.2 (f '' K) W (hK.image hc)
      (image_subset_iff.mpr fun _ hp => hm (hk hp)) hW hw
    exact ⟨M,A,h.1,h.2.1,fun p hp => h.2.2 (f p) (mem_image_of_mem f hp)⟩

set_option maxHeartbeats 1200000 in
/-- Use the two charts without changing their centres. Lift input families
along the projection on the open overlap, apply the old transition or its
chosen inverse, then restrict the result along the zero section. -/
theorem S_9_12_joined_zero_v1_projective_v1_v1 (pairs : T_9_12_quantized_module_pairs_v1_projective_v1) :
    T_9_12_joined_zero_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F N W cover
    c d si sj qi rj Bi Bj Ui Uj I J p₀ q r P Q z i j σ τ ρ ρ' tr A
    hc hd same hi hj hq hr
  obtain ⟨u,hu⟩ := cover.covers c (z p₀) q hc
  obtain ⟨v,hv⟩ := cover.covers d (z p₀) r hd
  obtain ⟨_,_,_,_,_,pair⟩ := pairs cover (z p₀) c u q hc hu
  obtain ⟨hρ,_,_,_,b,Ω₀,W₀,Z₀,B,S,T,V',R₀,ψ,
      _,_,_,_,_,_,_,_,_,_,_,_,_,charts⟩ := pair d v r ⟨hd,hv,same⟩
  obtain ⟨⟨Rv,hRv⟩,useInv⟩ := charts I J hi hj hq hr
  obtain ⟨Ω,Ω',Vt,Vs,St,Ss,zt,ht,zs,hs,
      _,_,hΩ₀,_,hI,hJ,_,_,hVt,_,_,hVs,
      _,_,_,_,_,_,_,_,_,_,_,_,_,
      ho,hs₀,hΩ,hot,_,hqt,hSt,hos,_,hrs,hSs,himage,hback,hoverlap,
      _,_,_,_,_,_,laws⟩ :=
    useInv Rv hRv univ univ isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)
  have hz : Continuous z := continuous_id.prodMk continuous_const
  refine ⟨hρ,z ⁻¹' Ω',St,Ss,(fun p => Rv (z p)),ho.preimage hz,hs₀,
    fun _ hp => hI (hΩ hp),fun _ hp => hJ (hΩ hp),
    hot,hqt,hSt.trans hVt,hos,hrs,hSs.trans hVs,
    ⟨b,Ω',fun _ hp => hp,hoverlap⟩,
    fun p hp X Y => hRv (z p) (hΩ₀ (hΩ hp)) Y X,himage,hback,?_⟩
  intro X Y hX hx hY hy hxy
  obtain ⟨pt,fam⟩ := laws Y X hY hy hX hx
  refine ⟨fun hyx p hp => pt (z p) hp hxy hyx,?_⟩
  intro Δ hΔ hsub
  let Γ : Set (H1PassivePointV1 k) := Ω' ∩ Prod.fst ⁻¹' Δ
  have hopen : IsOpen Γ := ho.inter (hΔ.preimage continuous_fst)
  have hproj : MapsTo Prod.fst Γ Δ := fun _ hp => hp.2
  have hzΓ : MapsTo z Δ Γ := fun _ hp => ⟨hsub hp,hp⟩
  have az : ∀ p, AnalyticAt ℂ z p := fun _ => analyticAt_id.prod analyticAt_const
  obtain ⟨fw,bw,_⟩ := fam Γ hopen inter_subset_left
  constructor
  · intro l w hw
    have h := pullJointZero Prod.fst (fun _ => analyticAt_fst) hproj hw
    exact pullJointZero z az hzΓ (fw hxy l _ h)
  · intro hyx l w hw
    have h := pullJointZero Prod.fst (fun _ => analyticAt_fst) hproj hw
    exact pullJointZero z az hzΓ (bw hyx l _ h)

end ProjectiveTwistorEinsteinGerms.Cards
end
