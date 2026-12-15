module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_optical_columns_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_marked_density_frame_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_sub
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E × ℂ} {τ σ : E × ℂ → ℂ}

private theorem vertical (h : AnalyticAt ℂ τ x) :
    AnalyticAt ℂ (opticalDtV6 τ) x := by
  have a : AnalyticAt ℂ (fun z => fderiv ℂ τ z ((0 : E), (1 : ℂ))) x :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).analyticAt _ |>.comp h.fderiv
  apply a.congr
  filter_upwards [h.eventually_analyticAt] with z hz
  have hi : HasFDerivAt (fun t : ℂ => (z.1, t)) (ContinuousLinearMap.inr ℂ E ℂ) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  exact (hz.differentiableAt.hasFDerivAt.comp z.2 hi).hasDerivAt.deriv.symm

private theorem sliced (h : AnalyticAt ℂ τ x) :
    AnalyticAt ℂ (fun t => τ (x.1,t)) x.2 :=
  h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

private theorem v6_nonzero {a b : ℂ} (h : a ^ 2 * b = 1) : a ≠ 0 ∧ b ≠ 0 := by
  constructor <;> intro ha <;> simp [ha] at h

private theorem v6_unique (ha : AnalyticAt ℂ σ x)
    (hr : ∀ᶠ z in 𝓝 x, σ z ^ 2 * opticalDtV6 τ z = 1)
    {B : Type} [TopologicalSpace B] (p : B) (f : B → E × ℂ) (r : B → ℂ)
    (hf : ContinuousAt f p) (he : f p = x) (hs : ContinuousAt r p) (h0 : r p = σ x)
    (hh : ∀ᶠ b in 𝓝 p, r b ^ 2 * opticalDtV6 τ (f b) = 1) :
    r =ᶠ[𝓝 p] σ ∘ f := by
  subst x
  have nz : r p + σ (f p) ≠ 0 := by
    rw [h0,← two_mul]
    exact mul_ne_zero two_ne_zero (v6_nonzero hr.self_of_nhds).1
  have hn := (hs.add (ha.continuousAt.comp hf)).eventually_ne nz
  filter_upwards [hf.eventually hr,hh,hn] with b hb hb' hne
  have eq : r b ^ 2 = σ (f b) ^ 2 :=
    mul_right_cancel₀ (v6_nonzero hb).2 (hb'.trans hb.symm)
  have hz : (r b - σ (f b)) * (r b + σ (f b)) = 0 := by
    calc
      _ = r b ^ 2 - σ (f b) ^ 2 := by ring
      _ = 0 := by rw [eq,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hne)

private theorem v6_ode (jet : T_5_7_d78_projective_jet_and_root_v1)
    (ha : AnalyticAt ℂ τ x) (hb : AnalyticAt ℂ σ x)
    (hr : ∀ᶠ z in 𝓝 x, σ z ^ 2 * opticalDtV6 τ z = 1) :
    let s := fun t => σ (x.1,t)
    let c := fun t => s t * τ (x.1,t)
    let k := scalarSchwarzian (fun t => τ (x.1,t)) x.2 / 2
    iteratedDeriv 2 s x.2 + k * s x.2 = 0 ∧
    iteratedDeriv 2 c x.2 + k * c x.2 = 0 := by
  intro s c k
  let w := fun t => τ (x.1,t)
  let K := fun t => scalarSchwarzian w t / 2
  have hw : AnalyticAt ℂ w x.2 := sliced ha
  obtain ⟨ns,nw⟩ := v6_nonzero hr.self_of_nhds
  have h2 : AnalyticAt ℂ (iteratedDeriv 2 w) x.2 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hw.deriv.deriv
  have h3 : AnalyticAt ℂ (iteratedDeriv 3 w) x.2 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hw.deriv.deriv.deriv
  have hk : AnalyticAt ℂ K x.2 :=
    ((h3.div hw.deriv nw).sub (analyticAt_const.mul ((h2.div hw.deriv nw).pow 2))).div
      analyticAt_const two_ne_zero
  have he : ∀ᶠ t in 𝓝 x.2, scalarSchwarzian w t = 2 * K t := by
    filter_upwards with t
    exact (mul_div_cancel₀ _ two_ne_zero).symm
  obtain ⟨r,_,_,hp,hu⟩ := jet.2.1.1 w K x.2 (s x.2) hw hk nw ns hr.self_of_nhds he
  have hi : Tendsto (fun t => (x.1,t)) (𝓝 x.2) (𝓝 x) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hsr : s =ᶠ[𝓝 x.2] r := hu s (sliced hb).continuousAt rfl (hi.eventually hr)
  have hcr : c =ᶠ[𝓝 x.2] fun t => r t * w t :=
    hsr.mul (EventuallyEq.refl _ w)
  change iteratedDeriv 2 s x.2 + k * s x.2 = 0 ∧
    iteratedDeriv 2 c x.2 + k * c x.2 = 0
  rw [hsr.iteratedDeriv_eq 2,hcr.iteratedDeriv_eq 2,hsr.eq_of_nhds,hcr.eq_of_nhds]
  exact ⟨hp.self_of_nhds.2.2.2.1,hp.self_of_nhds.2.2.2.2.1⟩

private theorem v6_w (ha : AnalyticAt ℂ τ x) (hb : AnalyticAt ℂ σ x)
    (hr : σ x ^ 2 * opticalDtV6 τ x = 1) :
    σ x * opticalDtV6 (fun z => σ z * τ z) x - opticalDtV6 σ x * (σ x * τ x) = 1 := by
  have h : opticalDtV6 (fun z => σ z * τ z) x =
      opticalDtV6 σ x * τ x + σ x * opticalDtV6 τ x :=
    ((sliced hb).differentiableAt.hasDerivAt.mul (sliced ha).differentiableAt.hasDerivAt).deriv
  rw [h,← hr]
  ring

private theorem v6_jet {f g : E × ℂ → ℂ}
    (h : AnalyticAt ℂ g x) (e : f =ᶠ[𝓝 x] g) (n : ℕ) : h5JetEq n x f g :=
  ⟨h.congr e.symm,h,fun j _ => (Filter.EventuallyEq.iteratedFDeriv ℂ e j).eq_of_nhds⟩

private theorem v6_frame (jet : T_5_7_d78_projective_jet_and_root_v1)
    (ringJet : T_6_jet_trunc_ring_hom) (germ : T_6_3_jet_trunc_congr_germ)
    (sub : T_6_3_jet_trunc_sub)
    (ha : AnalyticAt ℂ τ x) (hb : AnalyticAt ℂ σ x)
    (hr : ∀ᶠ z in 𝓝 x, σ z ^ 2 * opticalDtV6 τ z = 1) : IsJointOpticalFrameV6 τ σ x := by
  let y := fun z => σ z * τ z
  let W := fun z => σ z * opticalDtV6 y z - opticalDtV6 σ z * y z
  obtain ⟨ns,nd⟩ := v6_nonzero hr.self_of_nhds
  have hw : W =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hr,ha.eventually_analyticAt,hb.eventually_analyticAt] with z hz hτ hσ
    exact v6_w hτ hσ hz
  have hc : (fun z => y z / σ z) =ᶠ[𝓝 x] τ := by
    filter_upwards [hr] with z hz
    exact mul_div_cancel_left₀ _ (v6_nonzero hz).1
  have ode := v6_ode jet ha hb hr
  refine ⟨ha,hb,hb.mul ha,vertical ha,ns,nd,hr,hw.eq_of_nhds,ode.1,ode.2,?_,?_,
    fun p f r => v6_unique hb hr p f r,?_⟩
  · change (σ x)⁻¹ * (1 * σ x + 0 * y x) = 1
    simp [ns]
  · change (σ x)⁻¹ * (0 * σ x + 1 * (σ x * τ x)) = τ x
    simp [ns]
  intro N
  refine ⟨v6_jet analyticAt_const hw N,v6_jet ha hc N,?_⟩
  intro a h0 hx j
  have ht : Tendsto a (𝓝 0) (𝓝 x) := hx ▸ h0.continuousAt.tendsto
  have hs := hb.comp_of_eq h0 hx
  have hτ := ha.comp_of_eq h0 hx
  have hy := (hb.mul ha).comp_of_eq h0 hx
  have hd := (vertical ha).comp_of_eq h0 hx
  have hs' := (vertical hb).comp_of_eq h0 hx
  have hy' := (vertical (hb.mul ha)).comp_of_eq h0 hx
  have one : jetTrunc N (fun _ => 1) = 1 := by
    rw [(ringJet N _ _ hs hτ).2.2 1,map_one]
  have sq : j σ ^ 2 * j (opticalDtV6 τ) = 1 := by
    rw [sq]
    unfold j
    rw [← (ringJet N _ _ hs hs).2.1]
    refine (ringJet N _ _ (hs.mul hs) hd).2.1.symm.trans ?_
    refine (germ N ?_).trans one
    filter_upwards [ht.eventually hr] with t ht'
    rw [pow_two] at ht'
    exact ht'
  have un : IsUnit (j σ) := by
    refine isUnit_iff_exists_inv.mpr ⟨j σ * j (opticalDtV6 τ),?_⟩
    rw [← mul_assoc,← pow_two,sq]
  refine ⟨un,sq,?_,(ringJet N _ _ hs hτ).2.1,germ N (hc.comp_tendsto ht)⟩
  unfold j
  refine (congrArg₂ (· - ·) (ringJet N _ _ hs hy').2.1.symm
    (ringJet N _ _ hs' hy).2.1.symm).trans ?_
  refine (sub N _ _ (hs.mul hy') (hs'.mul hy)).symm.trans ?_
  exact (germ N (hw.comp_tendsto ht)).trans one

/-- Apply the marked square-map comparison to the joint vertical derivative.
Identify the result with the optical solution by continuous uniqueness.
A frame change then uses the same calculation on the transformed pair. -/
theorem S_8_1_joint_optical_columns_v6_v1
    (root : T_d_1_marked_density_frame_comparison)
    (jet : T_5_7_d78_projective_jet_and_root_v1)
    (ringJet : T_6_jet_trunc_ring_hom) (germ : T_6_3_jet_trunc_congr_germ)
    (sub : T_6_3_jet_trunc_sub) :
    T_8_1_joint_optical_columns_v6 := by
  intro E _ _ τ x e ha he
  obtain ⟨ne,nd⟩ := v6_nonzero he
  obtain ⟨σ,hσ,h0,hs,_⟩ := root x (fun _ => 1) (opticalDtV6 τ) e
    analyticAt_const (vertical ha) nd ne he
  have sq := hs.mono fun _ h => h.2
  refine ⟨σ,h0,?_,?_,?_⟩
  · filter_upwards [ha.eventually_analyticAt,hσ.eventually_analyticAt,
      eventually_eventually_nhds.mpr sq] with z hz hs' he'
    exact v6_frame jet ringJet germ sub hz hs' he'
  · intro d u r hd hu hr hd0 hsq τ' σ'
    have ha' : AnalyticAt ℂ τ' x :=
      (((hd.inv hd0).comp_of_eq analyticAt_fst rfl).mul ha).add (hu.comp_of_eq analyticAt_fst rfl)
    have hb' : AnalyticAt ℂ σ' x := (hr.comp_of_eq analyticAt_fst rfl).mul hσ
    have law : ∀ᶠ z in 𝓝 x, σ' z ^ 2 * opticalDtV6 τ' z = 1 ∧
        d z.1 * opticalDtV6 τ' z = opticalDtV6 τ z ∧
        σ' z * τ' z = (r z.1)⁻¹ * (σ z * τ z) + (r z.1 * u z.1) * σ z := by
      have ft : Tendsto (fun z : E × ℂ => z.1) (𝓝 x) (𝓝 x.1) := continuous_fst.continuousAt
      filter_upwards [ha.eventually_analyticAt,sq,ft.eventually hsq,
        ft.eventually (hd.continuousAt.eventually_ne hd0)] with z hz hs' hh hn
      have hv : opticalDtV6 τ' z = (d z.1)⁻¹ * opticalDtV6 τ z :=
        (((sliced hz).differentiableAt.hasDerivAt.const_mul (d z.1)⁻¹).add_const (u z.1)).deriv
      have hD : d z.1 * opticalDtV6 τ' z = opticalDtV6 τ z := by rw [hv,mul_inv_cancel_left₀ hn]
      refine ⟨?_,hD,?_⟩
      · unfold σ'
        rw [mul_pow,hh,mul_comm (d z.1),mul_assoc,hD,hs']
      · have nr : r z.1 ≠ 0 := fun h => hn (by rw [← hh,h,zero_pow (by decide : 2 ≠ 0)])
        unfold σ' τ'
        rw [← hh]
        field_simp
    filter_upwards [ha'.eventually_analyticAt,hb'.eventually_analyticAt,
      eventually_eventually_nhds.mpr law] with z hz hz' hl
    exact ⟨v6_frame jet ringJet germ sub hz hz' (hl.mono fun _ h => h.1),hl.self_of_nhds.2⟩
  · intro B _ p f s hf hf0 hs' he' hsq
    have hu := v6_unique hσ sq p f (fun b => star (s b)) hf hf0 hs'.star
      (by rw [he',star_star,h0]) (by
        filter_upwards [hsq] with b hb
        simpa only [star_mul,star_star,star_pow,star_one,mul_comm] using congrArg star hb)
    filter_upwards [hu] with b hb
    exact (star_star (s b)).symm.trans (congrArg star hb)

end ProjectiveTwistorEinsteinGerms.Cards
end
