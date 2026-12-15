module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_relative_taylor_factor_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_joint_taylor_line_test_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_jet_vanishing_factor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology

variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]

private lemma ef_near (factor : T_6_2_jet_vanishing_factor) (N : ℕ) (F : ℂ × X → ℂ)
    {z : X} (hF : AnalyticAt ℂ F (0,z))
    (hz : ∀ᶠ y in 𝓝 z, jetTrunc N (fun t => F (t,y)) = 0) :
    ∃ G : ℂ × X → ℂ, AnalyticAt ℂ G (0,z) ∧
      ∀ᶠ q in 𝓝 ((0 : ℂ),z), F q = q.1 ^ (N+1) * G q := by
  let f := fun q : ℂ × X => F (q.1,q.2+z)
  have ha : AnalyticAt ℂ f (0,0) := by
    have hq : AnalyticAt ℂ (fun w : ℂ × X => (w.1,w.2+z)) (0,0) :=
      ((ContinuousLinearMap.fst ℂ ℂ X).analyticAt _).prod
        (((ContinuousLinearMap.snd ℂ ℂ X).analyticAt _).fun_add analyticAt_const)
    exact hF.comp_of_eq hq (by simp)
  have h0 : Tendsto (fun w : X => w+z) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun w : X => w+z) := continuous_id.add continuous_const
    simpa only [zero_add] using hc.tendsto (0 : X)
  obtain ⟨Q,hQ,he⟩ := factor N f ha (h0.eventually hz)
  let m := fun q : ℂ × X => (q.1,q.2-z)
  have hm : AnalyticAt ℂ m (0,z) :=
    ((ContinuousLinearMap.fst ℂ ℂ X).analyticAt _).prod
      (((ContinuousLinearMap.snd ℂ ℂ X).analyticAt _).fun_sub analyticAt_const)
  have hm0 : m (0,z) = (0,0) := by simp [m]
  refine ⟨fun q => Q (m q), hQ.comp_of_eq hm hm0, ?_⟩
  have hm' := hm.continuousAt.tendsto
  rw [hm0] at hm'
  filter_upwards [hm'.eventually he] with q hq
  simpa only [m,f,sub_add_cancel,Prod.mk.eta] using hq

/-- The value on the exceptional slice is forced by the punctured formula.
This is what permits gluing all division germs without a uniform radius in z. -/
private lemma ef_glue (factor : T_6_2_jet_vanishing_factor) (N : ℕ) (F : ℂ × X → ℂ)
    {W : Set ℂ} {D : Set X} (_h0 : (0 : ℂ) ∈ W) (hD : IsOpen D)
    (ha : AnalyticOnNhd ℂ F (W ×ˢ D))
    (hz : ∀ y ∈ D, jetTrunc N (fun t => F (t,y)) = 0) :
    ∃ G : ℂ × X → ℂ, AnalyticOnNhd ℂ G (W ×ˢ D) ∧
      ∀ q ∈ W ×ˢ D, F q = q.1 ^ (N+1) * G q := by
  let L := fun z : X => limUnder (𝓝[≠] (0 : ℂ)) (fun t => F (t,z) / t ^ (N+1))
  let G := fun q : ℂ × X => if q.1 = 0 then L q.2 else F q / q.1 ^ (N+1)
  have heq (Q : ℂ × X → ℂ) (q : ℂ × X) (hq : AnalyticAt ℂ Q q)
      (h : ∀ᶠ w in 𝓝 q, F w = w.1 ^ (N+1) * Q w) : G q = Q q := by
    by_cases hq0 : q.1 = 0
    · simp only [G,ite_eq_left hq0]
      have hs : Tendsto (fun t : ℂ => (t,q.2)) (𝓝[≠] 0) (𝓝 q) := by
        have hc := (continuous_id.prodMk (continuous_const (y := q.2))).tendsto (0 : ℂ)
        have he : ((0 : ℂ),q.2) = q := by rw [← hq0]
        change Tendsto (fun t : ℂ => (t,q.2)) (𝓝 0) (𝓝 (0,q.2)) at hc
        rw [he] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      have hd : Tendsto (fun t => F (t,q.2) / t ^ (N+1)) (𝓝[≠] 0) (𝓝 (Q q)) := by
        apply (hq.continuousAt.tendsto.comp hs).congr'
        filter_upwards [hs.eventually h, self_mem_nhdsWithin] with t ht hn
        change t ≠ 0 at hn
        change Q (t,q.2) = _
        rw [ht]
        exact (mul_div_cancel_left₀ _ (pow_ne_zero _ hn)).symm
      exact hd.limUnder_eq
    · simp only [G,ite_eq_right hq0,h.self_of_nhds,mul_div_cancel_left₀ _ (pow_ne_zero _ hq0)]
  have point (q : ℂ × X) (hq : q ∈ W ×ˢ D) :
      AnalyticAt ℂ G q ∧ F q = q.1 ^ (N+1) * G q := by
    by_cases hq0 : q.1 = 0
    · have he : ((0 : ℂ),q.2) = q := by rw [← hq0]
      obtain ⟨Q,hQ,h⟩ := ef_near factor N F (z := q.2) (by rw [he]; exact ha q hq)
        (Filter.Eventually.mono (hD.mem_nhds hq.2) hz)
      rw [he] at hQ h
      refine ⟨hQ.congr ?_, ?_⟩
      · obtain ⟨S,hS,ho,hqS⟩ := mem_nhds_iff.mp
          (show {w | F w = w.1 ^ (N+1) * Q w} ∈ 𝓝 q from h)
        filter_upwards [hQ.eventually_analyticAt, ho.mem_nhds hqS] with w hw hwS
        exact (heq Q w hw (Filter.mem_of_superset (ho.mem_nhds hwS) hS)).symm
      · rw [heq Q q hQ h]
        exact h.self_of_nhds
    · have hfst := (ContinuousLinearMap.fst ℂ ℂ X).analyticAt q
      constructor
      · have hdiv : AnalyticAt ℂ (fun w : ℂ × X => F w / w.1 ^ (N+1)) q :=
          (ha q hq).div (hfst.pow _) (pow_ne_zero _ hq0)
        apply hdiv.congr
        filter_upwards [continuousAt_fst.eventually_ne hq0] with w hw
        simp only [G, ite_eq_right hw]
      · rw [show G q = F q / q.1 ^ (N+1) from ite_eq_right hq0]
        exact (mul_div_cancel₀ _ (pow_ne_zero _ hq0)).symm
  exact ⟨G, fun q hq => (point q hq).1, fun q hq => (point q hq).2⟩

theorem S_e_5_relative_taylor_factor_v5_v1
    (line : T_e_5_joint_taylor_line_test_v5)
    (factor : T_6_2_jet_vanishing_factor)
    (ringJet : T_6_jet_trunc_ring_hom) : T_e_5_relative_taylor_factor_v5 := by
  intro P X _ _ _ _ _ _ I D p _hI hD hp N f g hf hg hj v
  let γ := fun t : ℂ => p + t • v
  let W := {t : ℂ | γ t ∈ I}
  have hγ (u : ℂ) : AnalyticAt ℂ γ u :=
    analyticAt_const.fun_add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).analyticAt u)
  have h0 : (0 : ℂ) ∈ W := by simpa [W,γ] using hp
  have hc (a : P → X → ℂ) (ha : AnalyticOnNhd ℂ (fun q : P × X => a q.1 q.2) (I ×ˢ D)) :
      AnalyticOnNhd ℂ (fun q : ℂ × X => a (γ q.1) q.2) (W ×ˢ D) := by
    intro q hq
    have hmap : AnalyticAt ℂ (fun w : ℂ × X => (γ w.1,w.2)) q :=
      ((hγ q.1).comp ((ContinuousLinearMap.fst ℂ ℂ X).analyticAt q)).prod
        ((ContinuousLinearMap.snd ℂ ℂ X).analyticAt q)
    exact (ha (γ q.1,q.2) ⟨hq.1,hq.2⟩).comp_of_eq hmap rfl
  let F := fun q : ℂ × X => f (γ q.1) q.2 - g (γ q.1) q.2
  have hF : AnalyticOnNhd ℂ F (W ×ˢ D) := fun q hq => (hc f hf q hq).fun_sub (hc g hg q hq)
  have hz (z : X) (h : z ∈ D) : jetTrunc N (fun t => F (t,z)) = 0 := by
    have hj' := hj z h
    have he := (line N p _ _ hj'.1 hj'.2.1).mp hj' v
    have ha : AnalyticAt ℂ (fun t => f (γ t) z) 0 :=
      hj'.1.comp_of_eq (hγ 0) (by simp [γ])
    have hb : AnalyticAt ℂ (fun t => g (γ t) z) 0 :=
      hj'.2.1.comp_of_eq (hγ 0) (by simp [γ])
    have hadd := (ringJet N _ _ (ha.fun_sub hb) hb).1
    change jetTrunc N (fun t => f (γ t) z) = jetTrunc N (fun t => g (γ t) z) at he
    simp only [sub_add_cancel,he] at hadd
    exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
  obtain ⟨G,hG,h⟩ := ef_glue factor N F h0 hD hF hz
  exact ⟨fun t z => G (t,z), hG, fun t ht z hz => h (t,z) ⟨ht,hz⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
