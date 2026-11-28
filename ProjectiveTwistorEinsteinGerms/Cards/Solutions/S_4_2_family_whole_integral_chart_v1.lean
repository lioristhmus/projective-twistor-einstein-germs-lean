module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_whole_integral_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_family_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_free_parent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_plaque_invariance
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_plaque_step
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_core_cover
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_hit_return
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_plaque_homeomorphism
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_integral_graph_derivative
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric WithLp Set Filter Topology
open scoped Matrix

theorem S_4_2_family_whole_integral_chart_v1 (graphs : T_4_2_short_family_graph)
    (parent : T_4_2_short_free_parent) (est : T_4_2_hit_estimates)
    (spin : T_4_2_null_readout) (inv : T_4_2_short_plaque_invariance)
    (step : T_4_2_short_plaque_step) (covering : T_4_2_short_core_cover)
    (back : T_4_2_short_hit_return) (model : T_4_2_short_plaque_homeomorphism) (jet : T_4_2_integral_graph_derivative) :
    T_4_2_family_whole_integral_chart := by
  intro ρ₀ R K T hRp hRT hρ
  let d := T/32
  let C := 4*ρ₀/d^2
  let δ := min (min d R) ((1/72)/(C+1))
  obtain ⟨hδ,hR,_,_,allGraphs⟩ := graphs ρ₀ R K T hRp hRT hρ
  change 0 < δ at hδ
  change δ ≤ R at hR
  have hT : 0 < T := by linarith
  refine ⟨min (δ/5) (T/32),lt_min (by linarith) (by linarith),?_⟩
  intro g F γ hf
  have hall := allGraphs g F γ hf
  have chart : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart δ c →
    let p := (p1Hat c.1,p1Hat c.2)
    let f := γ (hitBase c w) (canonDir F c w)
    ∃ θ : ℂ → ℂ, DifferentiableOn ℂ θ (ball 0 δ) ∧
      (∀ u ∈ ball 0 δ, ‖θ u‖ < T/2 ∧ f (θ u) p = u) ∧
      ∀ r : ℝ, 0 < r → r ≤ δ/5 → r ≤ T/32 →
      let U := {u ∈ ball 0 δ | ‖(toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)‖ < r}
      IsOpen U ∧ Convex ℝ U ∧ (∃ e : U ≃ₜ shortGraphPlaque g r δ f θ,
        (∀ u : U, shortRep (e u).val (f (θ u)) (deriv f (θ u))) ∧
        ∀ (Q : shortGraphPlaque g r δ f θ) (x v : Point), shortRep Q.val x v → (e.symm Q).val = x p) ∧
      ∀ P ∈ shortGraphPlaque g r δ f θ, ∀ Q : ShortDirection g r,
        shortFlowRelated g γ r R K T P Q ↔ Q ∈ shortGraphPlaque g r δ f θ := by
    intro c w hw
    let x := hitBase c w
    let k := canonDir F c w
    let p := (p1Hat c.1,p1Hat c.2)
    let f := γ x k
    obtain ⟨θ,_,hd,hi,jet,hsub⟩ := hall c w hw
    have hx : ‖x‖ < R := hw.1.trans_le hR
    have hwR : w ∈ canonChart R c := ⟨hx,hw.2⟩
    obtain ⟨_,hnear,hk⟩ := (est g F γ ρ₀ R K T hf).1 c w hx hw.2.1 hw.2.2
    have hp : 1/50 < ‖k p‖ := by
      have h := norm_sub_le (k p) (k p-1)
      rw [sub_sub_cancel,norm_one] at h
      change ‖k p-1‖ ≤ _ at hnear
      linarith
    have hnull : metricPair (g x) k k = 0 := by
      let v := nullDir c (hitDir w)
      have he : metricPair (((F x)ᵀ * g x) * F x) v v = metricPair (g x) k k := by
        unfold metricPair
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
        rfl
      rw [← he, (hf.2.2.2.2.2.1.2 x (mem_ball_zero_iff.mpr hx)).2.1]
      exact spin.1 c (hitDir w)
    obtain ⟨θ₀,_,_,hparent⟩ := parent g F γ ρ₀ R K T hf c w hwR
    have hT : 0 < T := by linarith [hf.1,hf.2.1]
    have htime (u : ℂ) (hu : u ∈ ball 0 δ) : ‖θ u‖ ≤ 4*‖u‖ ∧ f (θ u) p = u := by
      obtain ⟨ht,hproj⟩ := hi u hu
      refine ⟨?_,hproj⟩
      by_cases small : ‖u‖ < T/8
      · obtain ⟨hb,_,_,huniq⟩ := hparent u (mem_ball_zero_iff.mpr small)
        rw [huniq (θ u) (by linarith) hproj]
        exact hb
      · linarith [le_of_not_gt small]
    refine ⟨θ,hd,hi,?_⟩
    intro r hr hrδ hrT
    let U := {u ∈ ball 0 δ | ‖(toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)‖ < r}
    have tlim (u : ℂ) (hu : u ∈ ball 0 δ) : ‖θ u‖ < T := by linarith [(hi u hu).1]
    obtain ⟨_,_,_,_,_,_,flow,_,_,_,_,conserve,_⟩ := id hf
    have base : ContinuousOn (fun u => f (θ u)) (ball 0 δ) := by
      have h : ContinuousOn (fun u => (toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)) (ball 0 δ) :=
        fun u hu => (jet u hu).1.continuousAt.continuousWithinAt
      exact (PiLp.continuous_ofLp 2 _).comp_continuousOn h
    have speed : ContinuousOn (fun u => deriv f (θ u)) (ball 0 δ) := by
      intro u hu
      exact ((flow.2 x k hx hk).2.2 _ (tlim u hu)).continuousAt.comp_continuousWithinAt (hd.continuousOn u hu)
    have reg (u : ℂ) (hu : u ∈ ball 0 δ) :
        f (θ u) p = u ∧ deriv f (θ u) ≠ 0 ∧ metricPair (g (f (θ u))) (deriv f (θ u)) (deriv f (θ u)) = 0 := by
      obtain ⟨hn,hg⟩ := conserve x k (θ u) hx hk (tlim u hu)
      refine ⟨(hi u hu).2,?_,hg.trans hnull⟩
      intro hz
      change ‖deriv f (θ u) - k‖ ≤ 1/100 at hn
      rw [hz,zero_sub,norm_neg] at hn
      linarith [norm_le_pi_norm k p]
    have openU : IsOpen U := by
      apply isOpen_iff_mem_nhds.mpr
      intro u hu
      have h := (jet u hu.1).1.continuousAt.norm.eventually_lt continuousAt_const hu.2
      filter_upwards [isOpen_ball.mem_nhds hu.1,h] with v hv hvb
      exact ⟨hv,hvb⟩
    refine ⟨openU,(hsub r hr).1,model g r δ f θ p base speed reg,?_⟩
    intro P hP Q
    constructor
    · intro rel
      exact (inv g F γ ρ₀ R K T hf x k p hx hk hp δ r θ (by linarith) (by linarith)
        hi P Q rel).mp hP
    · intro hQ
      exact Relation.EqvGen.rel _ _ (step g F γ ρ₀ R K T hf x k p hx hk hp hnull
        δ r θ hrT hd.continuousOn htime (hsub r hr).1.isPreconnected P Q hP hQ)
  intro r hr hr₀ P
  obtain ⟨q,rfl⟩ := Quotient.exists_rep P
  let x := q.val.1
  let k := q.val.2
  have hx : ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r := q.property.1
  have hrδ := hr₀.trans (min_le_left (δ/5) (T/32))
  have hrT := hr₀.trans (min_le_right (δ/5) (T/32))
  obtain ⟨c,z,a,hz₁,hz₂,hk,hits,_,_,_⟩ :=
    covering g F γ ρ₀ R K T hf δ hδ hR x k (hx.trans_le hrδ) q.property.2.1 q.property.2.2
  let b := skyBranch F γ T δ x c z
  let w := b.1
  let s := b.2.1
  let τ := b.2.2
  change skyHits F γ T δ x c z w s τ at hits
  obtain ⟨θ,hd,ht,classes⟩ := chart c w hits.1
  let f := γ (hitBase c w) (canonDir F c w)
  let u := x (p1Hat c.1,p1Hat c.2)
  obtain ⟨hu,_,hpos,hvel,_⟩ :=
    back g F γ ρ₀ R K T hf δ r hδ hR hrδ x c z hx hz₁ hz₂ w s τ hits θ ht
  let v := deriv f (θ u)
  let scale : ℂˣ := a * Units.mk0 s hits.2.1
  have hkv : k = (scale:ℂ) • v := by
    rw [hk,← hvel,smul_smul]
    rfl
  have vne : v ≠ 0 := by
    intro hv
    exact q.property.2.1 (by simpa [hv] using hkv)
  have nullv : metricPair (g x) v v = 0 := by
    have h : metricPair (g x) k k = 0 := q.property.2.2
    rw [hkv] at h
    simpa [metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,scale.ne_zero] using h
  let q' : ShortNullCone g r := ⟨(x,v),hx,vne,nullv⟩
  have hrep : shortRep (Quotient.mk _ q) (f (θ u)) v := by
    refine ⟨q',Quotient.sound ?_,hpos.symm,rfl⟩
    exact ⟨rfl,scale,hkv⟩
  let U := {u ∈ ball 0 δ | ‖(toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)‖ < r}
  let P := Quotient.mk (shortLineSetoid g r) q
  have inP : P ∈ shortGraphPlaque g r δ f θ := ⟨u,hu,hrep⟩
  obtain ⟨op,conv,⟨e,reps,inverse⟩,eqv⟩ := classes r hr hrδ hrT
  let X := {Q : ShortDirection g r | shortFlowRelated g γ r R K T P Q}
  have same : shortGraphPlaque g r δ f θ = X := Set.ext fun Q => (eqv P inP Q).symm
  let h := e.trans (Homeomorph.setCongr same)
  let C := fun z => f (θ z)
  let K₁ := fun z => deriv f (θ z)
  refine ⟨U,(p1Hat c.1,p1Hat c.2),C,K₁,op,conv,⟨(e.symm ⟨P,inP⟩).val,(e.symm ⟨P,inP⟩).property⟩,h,fun u => reps u,?_,?_⟩
  · intro y hy
    have inner : y ∈ ball (0:ℂ) δ := hy.1
    have launch := hits.1
    have hx₁ : ‖hitBase c w‖ < R := launch.1.trans_le hR
    have hk₁ := ((est g F γ ρ₀ R K T hf).1 c w hx₁ launch.2.1 launch.2.2).2.2
    have time : ‖θ y‖ < T := by linarith [(ht y inner).1]
    obtain ⟨_,_,_,_,_,_,flow,_,_,aj,_,_,_⟩ := id hf
    have args : AnalyticAt ℂ (fun z : ℂ => (hitBase c w,canonDir F c w,z)) (θ y) :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    have hol : AnalyticAt ℂ f (θ y) := (aj _ (show (hitBase c w,canonDir F c w,θ y) ∈ flowDom R K T from
      ⟨hx₁,hk₁,time⟩)).comp (f := fun z : ℂ => (hitBase c w,canonDir F c w,z)) args
    have inv : ∀ᶠ z in 𝓝 y, f (θ z) (p1Hat c.1,p1Hat c.2) = z := by
      filter_upwards [isOpen_ball.mem_nhds inner] with z hz
      exact (ht z hz).2
    obtain ⟨ch,kh,unit,regular,dc,dk⟩ := jet g f θ y (p1Hat c.1,p1Hat c.2) hol
      (hd.analyticOnNhd isOpen_ball y inner) ((flow.2 _ _ hx₁ hk₁).2.2 _ time) inv
    obtain ⟨w₀,_,ew,ev⟩ := reps ⟨y,hy⟩
    have nul := w₀.property.2
    rw [ew,ev] at nul
    exact ⟨ch,kh,(ht y inner).2,unit,hy.2,regular,nul.1,nul.2,⟨_,dc⟩,dk⟩
  intro y x' v' rep
  have hh : shortRep (e y).val x' v' := rep
  simpa only [e.symm_apply_apply] using (inverse (e y) x' v' hh).symm
end ProjectiveTwistorEinsteinGerms.Cards
