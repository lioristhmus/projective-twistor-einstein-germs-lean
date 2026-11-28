module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_geodesic_covariant_jacobi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_geodesic_first_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_connection_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_raised_curvature_contract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_christoffel_levi_civita
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
noncomputable section
open Filter Topology
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator

private theorem add₂ (g : MetricField) (x k u v : Point) :
    christoffelAction g x k (u+v) = christoffelAction g x k u + christoffelAction g x k v := by
  funext m
  simp only [christoffelAction, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem neg₂ (g : MetricField) (x k u : Point) :
    christoffelAction g x k (-u) = -christoffelAction g x k u := by
  funext m
  simp only [christoffelAction, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem S_5_3_geodesic_covariant_jacobi_v1 (var : T_5_3_geodesic_first_variation)
    (conn : T_5_3_connection_variation) (curv : T_4_raised_curvature_contract)
    (lc : T_4_christoffel_levi_civita) : T_5_3_geodesic_covariant_jacobi := by
  intro g F γ ρ r K T hit x k dx dk hx hk X V d f v J L B
  obtain ⟨hr,hrT,_,_,ball,_,flow,_,interior,han,_⟩ := hit
  have hT : 0 < T := by linarith
  obtain ⟨J0,L0,variation⟩ := var g γ r K T hT flow han x k dx dk hx hk
  change J 0 = dx at J0
  change L 0 = dk at L0
  have f0 : f 0 = x := (flow.2 x k hx hk).1
  have v0 : v 0 = k := (flow.2 x k hx hk).2.1
  refine ⟨J0,by change L 0 + christoffelAction g (f 0) (J 0) (v 0) = _; rw [f0,v0,J0,L0],?_⟩
  intro t ht
  let p := (x,k,t)
  have hp : p ∈ flowDom r K T := ⟨hx,hk,ht⟩
  have hfρ : ‖f t‖ < ρ := interior x k t hx hk ht
  obtain ⟨hg,_,hdet⟩ := ball (f t) hfρ
  have hopen : IsOpen (flowDom r K T) := by
    unfold flowDom
    exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hX : AnalyticOnNhd ℂ X (flowDom r K T) := han
  let e := ((0:Point),(0:Point),(1:ℂ))
  have hline (y l : Point) (s : ℂ) : HasDerivAt (fun u : ℂ => (y,l,u)) e s :=
    (hasDerivAt_const s y).prodMk ((hasDerivAt_const s l).prodMk (hasDerivAt_id s))
  have hvel (q : Point × Point × ℂ) (hq : q ∈ flowDom r K T) :
      HasDerivAt (γ q.1 q.2.1) (fderiv ℂ X q e) q.2.2 := by
    have h := (hX q hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2.2 (hline q.1 q.2.1 q.2.2)
    exact h
  have hV : DifferentiableAt ℂ V p := by
    have h := (ContinuousLinearMap.apply ℂ Point e).differentiableAt.comp p (hX.fderiv p hp).differentiableAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hp] with q hq using (hvel q hq).deriv
  have hgerm : ∀ᶠ y in 𝓝 (f t), ∀ a b, g y a b = g y b a := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hfρ] with y hy using (ball y hy).2.1
  have hΓ := (lc g (ordinaryMetricInverse g) (f t) (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)) hgerm).1
  have eqsym : christoffelAction g (f t) (J t) (v t) = christoffelAction g (f t) (v t) (J t) := by
    funext m
    unfold christoffelAction
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hΓ a b m]; ring
  have hBe : B t = L t + christoffelAction g (f t) (v t) (J t) := congrArg (L t + ·) eqsym
  obtain ⟨hJ,hL⟩ := variation t ht
  change HasDerivAt J (L t) t at hJ
  have hf : HasDerivAt f (v t) t := (hvel p hp).differentiableAt.hasDerivAt
  have hv : HasDerivAt v (-christoffelAction g (f t) (v t) (v t)) t := (flow.2 x k hx hk).2.2 t ht
  have hsp := conn _ g X V V p hg hdet (hX p hp).differentiableAt hV hV
  have hti := conn ℂ g f J v t hg hdet hf.differentiableAt hJ.differentiableAt hv.differentiableAt
  let P := fun s => christoffelAction g (f s) (J s) (v s)
  have hP : HasDerivAt P (fderiv ℂ P t 1) t :=
    hti.1.hasDerivAt
  refine ⟨hBe,by simpa only [hBe,add_sub_cancel_right] using hJ,?_⟩
  apply (hL.add hP).congr_deriv
  funext m
  change (fderiv ℂ (fun q => -christoffelAction g (X q) (V q) (V q)) p d) m +
    fderiv ℂ P t 1 m = _
  have timev : fderiv ℂ v t 1 = -christoffelAction g (f t) (v t) (v t) := by
    exact hv.deriv
  have timef : fderiv ℂ f t 1 = v t := by exact hf.deriv
  have timeJ : fderiv ℂ J t 1 = L t := by exact hJ.deriv
  have ht1 := hti.2 1 m
  change fderiv ℂ P t 1 m = _ at ht1
  rw [timef,timev,timeJ,neg₂] at ht1
  have hs1 := hsp.2 d m
  change fderiv ℂ (fun q => christoffelAction g (X q) (V q) (V q)) p d m =
    (∑ a, J t a * ∑ b, ∑ c, v t b * v t c * _) +
    christoffelAction g (f t) (L t) (v t) m + christoffelAction g (f t) (v t) (L t) m at hs1
  have hn := congrArg (fun M : (Point × Point × ℂ) →L[ℂ] Point => M d m) hsp.1.hasFDerivAt.neg.fderiv
  change (fderiv ℂ (fun q => -christoffelAction g (X q) (V q) (V q)) p d) m =
    -(fderiv ℂ (fun q => christoffelAction g (X q) (V q) (V q)) p d m) at hn
  rw [hn,hs1,ht1]
  simp only [Pi.neg_apply,Pi.sub_apply]
  rw [curv g (f t) (J t) (v t) (v t) m]
  change _ = -(christoffelAction g (f t) (v t)
    (L t + christoffelAction g (f t) (J t) (v t)) m) - _
  rw [add₂]
  simp only [Pi.add_apply]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
