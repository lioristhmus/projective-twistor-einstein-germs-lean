module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_inverse_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_darboux_inverse_edge_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

private theorem contactEvalAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → P9Pt} {u : E} (hf : AnalyticAt ℂ f u) (hg : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun x => p81ContactForm (f x) (g x)) u := by
  have ha (i : Fin 5) : AnalyticAt ℂ (fun x => f x i) u :=
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt _).comp hf
  have hb (i : Fin 5) : AnalyticAt ℂ (fun x => g x i) u :=
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt _).comp hg
  exact ((hb 0).add ((ha 2).mul (hb 1))).add ((ha 3).mul (hb 4))

/-- The vertical derivative in the contact identity is the derivative
of the joint map evaluated on a constant vertical vector. -/
private theorem pullbackEvalAnalytic {k : ℕ} (Φ : H1PassiveParameterV1 k → P9Pt → P9Pt)
    {u : H1PassiveParameterV1 k × P9Pt}
    (hf : AnalyticAt ℂ (fun t : H1PassiveParameterV1 k × P9Pt => Φ t.1 t.2) u)
    (v : P9Pt) :
    AnalyticAt ℂ (fun t : H1PassiveParameterV1 k × P9Pt =>
      p81ContactForm (Φ t.1 t.2) (fderiv ℂ (Φ t.1) t.2 v)) u := by
  let E := H1PassiveParameterV1 k
  let F := fun t : E × P9Pt => Φ t.1 t.2
  have hd : AnalyticAt ℂ (fun t => fderiv ℂ F t (0,v)) u :=
    ((ContinuousLinearMap.apply ℂ P9Pt ((0,v) : E × P9Pt)).analyticAt _).comp hf.fderiv
  apply contactEvalAnalytic hf
  apply hd.congr
  filter_upwards [hf.eventually_analyticAt] with t ht
  have d := ht.differentiableAt.hasFDerivAt.comp t.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) t.1 t.2)
  change fderiv ℂ F t (0,v) = fderiv ℂ (F ∘ fun z => (t.1,z)) t.2 v
  rw [d.fderiv]
  rfl

private theorem firstContactEval (y w : P9Pt) (D : P9Pt →L[ℂ] P9Pt) (a : ℂ)
    (h : ∀ v, p81ContactForm w (D v) = a * p81ContactForm y v) :
    p81ContactForm w (D (Pi.single 0 1)) = a := by
  rw [h]
  simp [p81ContactForm]

private theorem mixedBox {E : Type} [NormedAddCommGroup E]
    (z : E × P9Pt) {P : E × P9Pt → Prop} (h : ∀ᶠ t in 𝓝 z, P t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball z.1 r ×ˢ Metric.ball z.2 r, P t := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r,hr,fun t ht => hb ?_⟩
  exact (show dist t z < r by
    rw [Prod.dist_eq]
    exact max_lt ht.1 ht.2)

/-- Recover the multiplier before shrinking. Only the analytic maps,
nonvanishing and the inverse laws are localized jointly. For each fixed
parameter use the identity theorem on the connected source ball to
extend the contact equation from its own germ. Quantize this pair. -/
theorem S_9_12_mixed_inverse_edge_v1_v1
    (inv : T_6_2_compact_parameter_inverse)
    (edge : T_9_12_darboux_inverse_edge_v1) :
    T_9_12_mixed_inverse_edge_v1 := by
  intro k μ₀ y₀ R Φ hR hf hinj hc c
  let E := H1PassiveParameterV1 k
  let F := fun t : E × P9Pt => Φ t.1 t.2
  let u₀ : E × P9Pt := (μ₀,y₀)
  let v₀ : E × P9Pt := (μ₀,Φ μ₀ y₀)
  have hreg : ∃ L : P9Pt ≃L[ℂ] P9Pt, HasFDerivAt (Φ μ₀) (L : P9Pt →L[ℂ] P9Pt) y₀ := by
    have hfy : AnalyticAt ℂ (Φ μ₀) y₀ :=
      hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℂ (Φ μ₀) y₀).toLinearMap) rfl).mp hinj
    let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ (Φ μ₀) y₀)
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr sur)
    refine ⟨e,?_⟩
    rw [show (e : P9Pt →L[ℂ] P9Pt) = fderiv ℂ (Φ μ₀) y₀ from
      ContinuousLinearEquiv.coe_ofBijective _ _ _]
    exact hfy.differentiableAt.hasFDerivAt
  obtain ⟨U,V,G,hu,hU,hv,hV,_,hl,hr,hg⟩ :=
    inv F {u₀} isCompact_singleton (Set.injOn_singleton _ _)
      (fun t h => by rw [Set.mem_singleton_iff.mp h]; exact hf)
      (fun t h => by rw [Set.mem_singleton_iff.mp h]; exact hreg)
  let Ψ := fun p z => G (p,z)
  have hv₀ : v₀ ∈ V := hV (Set.mem_image_of_mem _ (Set.mem_singleton u₀))
  have hu₀ : u₀ ∈ U := hU (Set.mem_singleton u₀)
  have hc₀ : c μ₀ y₀ ≠ 0 := by
    obtain ⟨a,ha,he⟩ := hc.self_of_nhds.self_of_nhds
    exact fun h => ha ((firstContactEval _ _ _ a he).symm.trans h)
  have hca : AnalyticAt ℂ (fun t : E × P9Pt => c t.1 t.2) u₀ :=
    pullbackEvalAnalytic Φ hf (Pi.single 0 1)
  have hpar := continuous_fst.continuousAt (x := u₀) |>.eventually hc
  have hw := hf.eventually_analyticAt.and (hca.eventually_analyticAt.and
    ((hca.continuousAt.eventually_ne hc₀).and (hpar.and (hu.mem_nhds hu₀))))
  obtain ⟨r₁,h₁,b₁⟩ := mixedBox u₀ hw
  obtain ⟨r₂,h₂,b₂⟩ := mixedBox v₀ (hv.mem_nhds hv₀ : ∀ᶠ t in 𝓝 v₀, t ∈ V)
  let r := min R (min r₁ r₂)
  have hrp : 0 < r := lt_min hR (lt_min h₁ h₂)
  let Ω := Metric.ball μ₀ r
  let Y := Metric.ball y₀ r
  let Z := Metric.ball (Φ μ₀ y₀) r
  have hs₁ : r ≤ r₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs₂ : r ≤ r₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  have b := fun (t : E × P9Pt) (ht : t ∈ Ω ×ˢ Y) =>
    b₁ t ⟨Metric.ball_subset_ball hs₁ ht.1,Metric.ball_subset_ball hs₁ ht.2⟩
  have b' := fun (t : E × P9Pt) (ht : t ∈ Ω ×ˢ Z) =>
    b₂ t ⟨Metric.ball_subset_ball hs₂ ht.1,Metric.ball_subset_ball hs₂ ht.2⟩
  have af : AnalyticOnNhd ℂ F (Ω ×ˢ Y) := fun t ht => (b t ht).1
  have ag : AnalyticOnNhd ℂ G (Ω ×ˢ Z) := fun t ht => hg t (b' t ht)
  have ac : AnalyticOnNhd ℂ (fun t : E × P9Pt => c t.1 t.2) (Ω ×ˢ Y) :=
    fun t ht => (b t ht).2.1
  have hcontact (p : E) (hp : p ∈ Ω) (y : P9Pt) (hy : y ∈ Y) (v : P9Pt) :
      p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v := by
    let A := fun z => p81ContactForm (Φ p z) (fderiv ℂ (Φ p) z v)
    let B := fun z => c p z * p81ContactForm z v
    have ha : AnalyticOnNhd ℂ A Y := by
      intro z hz
      exact (pullbackEvalAnalytic Φ (af (p,z) ⟨hp,hz⟩) v).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
    have hb : AnalyticOnNhd ℂ B Y := by
      intro z hz
      have hcz : AnalyticAt ℂ (c p) z :=
        (ac (p,z) ⟨hp,hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have hα : AnalyticAt ℂ (fun t => p81ContactForm t v) z :=
        contactEvalAnalytic analyticAt_id analyticAt_const
      exact hcz.mul hα
    have heq : A =ᶠ[𝓝 y₀] B := by
      filter_upwards [(b (p,y) ⟨hp,hy⟩).2.2.2.1] with z hz
      obtain ⟨a,_,he⟩ := hz
      have hec : c p z = a := firstContactEval _ _ _ a he
      exact (he v).trans (congrArg (fun d => d * p81ContactForm z v) hec.symm)
    exact ha.eqOn_of_preconnected_of_eventuallyEq hb (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self hrp) heq hy
  refine ⟨r,Ψ,hrp,min_le_left _ _,af,ag,ac,?_,?_,?_,?_⟩
  · intro p hp y hy
    refine ⟨(b (p,y) ⟨hp,hy⟩).2.2.1,fun a => ⟨fun h => (firstContactEval _ _ _ a h).symm,?_⟩⟩
    intro h
    subst a
    exact hcontact p hp y hy
  · exact fun p hp y hy => hl (p,y) (b (p,y) ⟨hp,hy⟩).2.2.2.2
  · exact fun p hp y hy => hr (p,y) (b' (p,y) ⟨hp,hy⟩)
  · refine edge Ω μ₀ y₀ r Φ Ψ c Metric.isOpen_ball (Metric.mem_ball_self hrp)
      hrp af ag ac hc₀ hcontact ?_ ?_
    · filter_upwards [hu.mem_nhds hu₀] with t ht
      exact hl t ht
    · filter_upwards [hv.mem_nhds hv₀] with t ht
      exact hr t ht

end ProjectiveTwistorEinsteinGerms.Cards
end
