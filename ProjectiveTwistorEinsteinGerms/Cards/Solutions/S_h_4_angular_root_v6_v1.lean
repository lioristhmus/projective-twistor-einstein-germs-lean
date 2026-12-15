module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_angular_root_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holo_root_near_one
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 1400000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

private lemma localFrame (nearOne : T_7_1_holo_root_near_one)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Set E} {p : E} {s : E → ℂ}
    (ho : IsOpen X) (hp : p ∈ X) (ha : AnalyticOnNhd ℂ s X) (hn : ∀ y ∈ X, s y ≠ 0) :
    ∃ (r : ℝ) (f : E → ℂ), 0 < r ∧ ball p r ⊆ X ∧ AnalyticOnNhd ℂ f (ball p r) ∧
      ∀ y ∈ ball p r, f y ≠ 0 ∧ f y ^ 2 = s y := by
  obtain ⟨d,h,hd,_,_,hA,hS⟩ := nearOne 2 (by norm_num) 1 zero_lt_one
  have h₀ := hn p hp
  let u := fun y => s y / s p
  have hu : AnalyticOnNhd ℂ u X := fun y hy => (ha y hy).div analyticAt_const h₀
  have op : IsOpen (X ∩ u ⁻¹' ball 1 d) :=
    hu.continuousOn.isOpen_inter_preimage ho isOpen_ball
  have hit : p ∈ X ∩ u ⁻¹' ball 1 d := by
    refine ⟨hp,?_⟩
    change s p / s p ∈ ball (1 : ℂ) d
    rw [div_self h₀]
    exact mem_ball_self hd
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp op p hit
  let z := Complex.exp (Complex.log (s p) / 2)
  have hz : z ^ 2 = s p := by
    dsimp only [z]
    rw [pow_two, ← Complex.exp_add, show Complex.log (s p) / 2 + Complex.log (s p) / 2 =
      Complex.log (s p) by ring, Complex.exp_log h₀]
  refine ⟨r,fun y => z * h (u y),hr,hsub.trans inter_subset_left,?_,?_⟩
  · intro y hy
    exact analyticAt_const.mul ((hA _ (hsub hy).2).comp (hu _ (hsub hy).1))
  · intro y hy
    have eq : (z * h (u y)) ^ 2 = s y := by
      rw [mul_pow, hz, (hS _ (hsub hy).2).1]
      dsimp only [u]
      field_simp [h₀]
    refine ⟨?_,eq⟩
    intro zero
    change z * h (u y) = 0 at zero
    exact hn y (hsub hy).1 (by rw [← eq, zero, zero_pow (by decide)])

private lemma derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → H3ModQ → ℂ) (p : E) (v w : H3ModQ)
    (hf : AnalyticAt ℂ (fun x : E × H3ModQ => f x.1 x.2) (p,v)) :
    AnalyticAt ℂ (fun x : E × H3ModQ => fderiv ℂ (f x.1) x.2 w) (p,v) := by
  let F : E × H3ModQ → ℂ := fun x => f x.1 x.2
  have eq : (fun x : E × H3ModQ => fderiv ℂ (f x.1) x.2 w) =ᶠ[𝓝 (p,v)]
      (fun x => fderiv ℂ F x (0,w)) := by
    filter_upwards [hf.eventually_analyticAt] with x h
    have hh : HasFDerivAt F (fderiv ℂ F x) x := h.differentiableAt.hasFDerivAt
    have e : fderiv ℂ (f x.1) x.2 = (fderiv ℂ F x).comp (ContinuousLinearMap.inr ℂ E H3ModQ) :=
      by
        have right : HasFDerivAt (fun v : H3ModQ => (x.1,v)) (ContinuousLinearMap.inr ℂ E H3ModQ) x.2 := hasFDerivAt_prodMk_right _ _
        have df : HasFDerivAt F (fderiv ℂ F x) ((fun v : H3ModQ => (x.1,v)) x.2) := hh
        have dj := df.comp x.2 right
        exact dj.fderiv
    rw [e]
    rfl
  exact (analyticAt_congr eq).mpr
    (((ContinuousLinearMap.apply ℂ ℂ ((0 : E),w)).analyticAt (fderiv ℂ F (p,v))).comp hf.fderiv)

private lemma injectJac (A : H3ModQ →L[ℂ] H3ModQ) (hin : Function.Injective A) :
    A ![1,0] 0 * A ![0,1] 1 - A ![0,1] 0 * A ![1,0] 1 ≠ 0 := by
  intro e
  have go (u t : ℂ) (h : ∀ i, u * A ![1,0] i - t * A ![0,1] i = 0) : u = 0 ∧ t = 0 := by
    have eq : u • (![1,0] : H3ModQ) - t • (![0,1] : H3ModQ) = 0 := by
      apply hin
      rw [map_sub,map_smul,map_smul,map_zero]
      exact funext h
    have a := congrFun eq 0
    have b := congrFun eq 1
    simp at a b
    exact ⟨a,b⟩
  have h0 := go (A ![0,1] 0) (A ![1,0] 0) (by
    intro i
    fin_cases i
    · exact sub_eq_zero.mpr (mul_comm _ _)
    · exact sub_eq_zero.mpr (sub_eq_zero.mp e).symm)
  have h1 := go (A ![0,1] 1) (A ![1,0] 1) (by
    intro i
    fin_cases i
    · exact sub_eq_zero.mpr ((mul_comm (A ![0,1] 1) (A ![1,0] 0)).trans ((sub_eq_zero.mp e).trans (mul_comm _ _)))
    · exact sub_eq_zero.mpr (mul_comm _ _))
  have hz : (![1,0] : H3ModQ) = 0 := by
    apply hin
    rw [map_zero]
    funext i
    fin_cases i
    · exact h0.2
    · exact h1.2
  simpa using congrFun hz 0

theorem S_h_4_angular_root_v6_v1 (nearOne : T_7_1_holo_root_near_one) :
    T_h_4_angular_root_v6 := by
  intro E _ _ p v χ ψ d hx hy he
  have a := analyticAt_pi_iff.mp hx
  have da (i : Fin 2) (w : H3ModQ) := derivative (fun μ q => χ μ q i) p v w (a i)
  let D := fun r : E × H3ModQ => d r.1 r.2
  have an : AnalyticAt ℂ D (p,v) :=
    ((da 0 ![1,0]).mul (da 1 ![0,1])).sub ((da 0 ![0,1]).mul (da 1 ![1,0]))
  have lift (w : H3ModQ) : AnalyticAt ℂ (fun r => (p,r)) w :=
    analyticAt_const.prod analyticAt_id
  have ha : DifferentiableAt ℂ (χ p) v := (hx.comp_of_eq (lift v) rfl).differentiableAt
  have hb : DifferentiableAt ℂ (ψ p) (χ p v) :=
    (hy.comp_of_eq (lift _) rfl).differentiableAt
  have ev : (ψ p ∘ χ p) =ᶠ[𝓝 v] id := (lift v).continuousAt.eventually he
  have eq := (hb.hasFDerivAt.comp v ha.hasFDerivAt).fderiv
  have inj : Function.Injective (fderiv ℂ (χ p) v) := by
    have left : Function.LeftInverse (fderiv ℂ (ψ p) (χ p v)) (fderiv ℂ (χ p) v) := by
      intro w
      change ((fderiv ℂ (ψ p) (χ p v)).comp (fderiv ℂ (χ p) v)) w = w
      rw [← eq,ev.fderiv_eq,fderiv_id]
      rfl
    exact left.injective
  have ana (i : Fin 2) :
      fderiv ℂ (fun q => χ p q i) v =
        (ContinuousLinearMap.proj (R := ℂ) i).comp (fderiv ℂ (χ p) v) :=
    ((ContinuousLinearMap.proj i : H3ModQ →L[ℂ] ℂ).hasFDerivAt.comp v ha.hasFDerivAt).fderiv
  have nd : D (p,v) ≠ 0 := by
    dsimp only [D,d]
    rw [ana,ana]
    exact injectJac _ inj
  refine ⟨nd,?_⟩
  obtain ⟨X,sub,op,hp⟩ := _root_.mem_nhds_iff.mp
    (an.eventually_analyticAt.and (an.continuousAt.eventually_ne nd))
  obtain ⟨r,j,hr,_,aj,js⟩ := localFrame nearOne (s := D) op hp
    (fun _ h => (sub h).1) (fun _ h => (sub h).2)
  have m : (p,v) ∈ ball (p,v) r := mem_ball_self hr
  refine ⟨fun μ q => j (μ,q),aj _ m,(show ∀ᶠ u in 𝓝 (p,v), u ∈ ball (p,v) r from ball_mem_nhds _ hr).mono (fun u hu => js u hu),?_⟩
  intro t ht
  have hj := js _ m
  have h : (t / j (p,v)) ^ 2 = 1 := by
    rw [div_pow,hj.2,ht]
    exact div_self nd
  refine ⟨_,h,div_mul_cancel₀ t hj.1,?_⟩
  filter_upwards [ball_mem_nhds (p,v) hr] with r hr'
  rw [mul_pow,h,one_mul]
  exact (js _ hr').2

end ProjectiveTwistorEinsteinGerms.Cards

end
