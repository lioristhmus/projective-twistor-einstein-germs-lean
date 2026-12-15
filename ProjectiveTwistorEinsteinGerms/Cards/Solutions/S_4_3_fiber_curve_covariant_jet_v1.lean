module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_curve_covariant_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_curve_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_curve_solder_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_curve_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_frame_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_pointwise_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_regularity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_metric_pair_theta

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

private theorem eval_inj (e : Fin 6 → Fin 6 → ℂ) (h : LinearIndependent ℂ e) :
    Function.Injective (fun v : Fin 6 → ℂ => ∑ k, v k • e k) := by
  intro u v huv
  have h0 : ∑ k, (u k - v k) • e k = 0 := by
    simpa only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using huv
  exact funext fun k => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h _ h0 k)

private theorem gram_eval (M H : Matrix (Fin 6) (Fin 6) ℂ) (e : Fin 6 → Fin 6 → ℂ)
    (h : ∀ k l, M k l = bundleForm H (e k) (e l)) (u : Fin 6 → ℂ) :
    bundleForm M u u = bundleForm H (∑ k, u k • e k) (∑ k, u k • e k) := by
  unfold bundleForm
  rw [Matrix.mulVec_sum, sum_dotProduct]
  simp only [smul_dotProduct, dotProduct_sum, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, h, bundleForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem S_4_3_fiber_curve_covariant_jet_v1 (htr : T_4_3_fiber_curve_transport)
    (hsolder : T_4_3_curve_solder_derivative) (haff : T_4_3_affine_curve_velocity)
    (hframe : T_4_3_fiber_frame_velocity) (hpoint : T_4_3_frame_pointwise_data)
    (hreg : T_4_3_frame_regularity) (hchart : T_4_3_sky_coord_chart)
    (hmetric : T_4_3_metric_pair_theta) : T_4_3_fiber_curve_covariant_jet := by
  intro Λ ι U O φ α c Q G H I Y T hd E A ιI ξ Hm hE hN
  have hp := hpoint _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ _ _ _ _ hE
  have hr := hreg A ξ Hm (by
    filter_upwards [hE,hp] with x he hp'
    exact ⟨he.2.1, he.2.2.1, hp'.2.2.2.2.2.2.1⟩)
  have htrn := htr _ _ _ _ _ _ _ _ _ _ _ _ _ hd _ _ _ _ _ hE
  filter_upwards [htrn.eventually_nhds,hE,hN,hr.1,hchart _ _ _ _ _ _ _ hd.1]
    with x htr' he hn hreg' hc
  intro a b i γ V z W s d hx hm hcur hdV hneq hconst
  subst x
  let e := fun k r => E (γ r) k a b (z r) i
  let P := fun r => rayTheta A ξ (γ r) (V r)
  let q := fun r => atlasCoord φ (Q (γ r) a b (z r)) i
  let B := fun l j => A (γ s) l j (V s)
  let acc := fderiv ℂ (fun y => rayTheta A ξ y (V s)) (γ s) (V s) + rayTheta A ξ (γ s) d
  obtain ⟨hγ,hz⟩ := hcur.self_of_nhds
  obtain ⟨hv,he',u,hu⟩ := htr'.self_of_nhds a b i γ z s (V s) (W s) rfl hm hγ hz hconst
  have hvs := hv hneq
  have heAt := he.2.2.2 a b (z s) i hm
  have hU : q s ∈ U i :=
    (hd.1.1.2.1 i _).2 (hd.1.1.2.2.2.2.1 _ i hm)
  have hT := hd.2.2.2.2.1.2.1 i _ hU
  have hTT := (hd.2.2.2.2.2.2.1 i _ hU).2.2.1
  have hnull : metricPair (rayMetric A ξ Hm (γ s)) (V s) (V s) = 0 := by
    rw [hmetric, gram_eval _ _ _ heAt.2.2.2.2.1,hu]
    simp only [bundleForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hTT ⊢
    change u * (u * (T i (q s) ⬝ᵥ (H i (q s)).mulVec (T i (q s)))) = 0
    rw [hTT, mul_zero, mul_zero]
  have heinj := eval_inj _ heAt.1
  have hu0 : u ≠ 0 := by
    intro hz0
    rw [hz0,zero_smul] at hu
    have hP : rayTheta A ξ (γ s) (V s) = 0 := heinj (hu.trans (by simp))
    apply hvs
    apply hn.1
    rw [hP]
    funext l
    simp [rayTheta]
  have hP : HasDerivAt P acc s := hsolder A ξ γ V d s hγ hdV hreg'.2.2.2
  have hvel := hframe e P B acc s hP he'
  have hmem := (hγ.prodMk hz).continuousAt.tendsto.eventually (hc a b (z s) i hm).1
  have hline : ∀ᶠ r in 𝓝 s, ∃ u : ℂ, (∑ k, P r k • e k r) = 0 + u • T i (q s) := by
    filter_upwards [hγ.continuousAt.tendsto.eventually htr', hcur, hmem,
      hconst.eventually_nhds, hconst] with r htrr hcr hmr hconst' heq
    obtain ⟨k,hk⟩ := (htrr a b i γ z r _ _ rfl hmr hcr.1 hcr.2
      (hconst'.mono (fun y hy => hy.trans heq.symm))).2.2
    exact ⟨k, by simpa only [P,e,q,zero_add,heq] using hk⟩
  obtain ⟨k,hk⟩ := haff _ 0 _ _ s hT hline hvel
  refine ⟨hvs,hnull,k/u,?_⟩
  apply heinj
  change (∑ l, (acc l + ∑ j, B l j * P s j) • e l s) =
    ∑ l, ((k/u) • P s) l • e l s
  rw [hk]
  simp only [Pi.smul_apply,smul_eq_mul,← smul_smul,← Finset.smul_sum]
  change k • T i (q s) = (k/u) • (∑ l, rayTheta A ξ (γ s) (V s) l • E (γ s) l a b (z s) i)
  rw [hu, smul_smul, div_mul_cancel₀ _ hu0]

end ProjectiveTwistorEinsteinGerms.Cards
