module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_affine_section_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_coeff_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_frame_const
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_analytic_linear_observation_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix


set_option maxHeartbeats 1700000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {k : ℕ}
private abbrev Sec (ι : Type) := Fin 6 → Bool → Bool → R4Z → ι → R4V

private abbrev Valid (S : RayTuple ι) (x : MPt) (E : Sec ι) :=
  (∀ m, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E m)) ∧
  ∀ a b z i, r4Sees S x a b z i → LinearIndependent ℂ (fun m => E m a b z i)

private abbrev Aff (S : RayTuple ι) (x : MPt) (E : Sec ι) (c : R4V) :=
  ∀ a b z i, r4Sees S x a b z i →
    ∃ t : ℂ, ∑ l, c l • E l a b z i =
      r4Y S i (r4Coord S x a b z i) + t • r4T S i (r4Coord S x a b z i)

private abbrev Reading (S : RayTuple ι) (x : MPt) (E : Sec ι) (c : R4V) :=
  ∀ F A u v H,
    IsRayFrameAt (r4O S) (r4Phi S) (r4Q S) (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S)
      F A u v H x →
    ∀ a b z i, r4Sees S x a b z i →
      ∑ l, c l • E l a b z i = ∑ l, v x l • F x l a b z i

private theorem transfer (co : T_4_3_sky_frame_const) (S : RayTuple ι)
    (x : MPt) (E : Sec ι) (hE : Valid S x E)
    (atlas : IsHoloAtlas 5 (r4U S) (r4O S) (r4Phi S))
    (compat : IsSkyChartCompatible (r4O S) (r4Phi S) (r4Q S x))
    (op : ∀ a b z, ∃ j, ∀ᶠ z' in 𝓝 z, r4Sees S x a b z' j)
    (F A u v H)
    (hf : IsRayFrameAt (r4O S) (r4Phi S) (r4Q S) (r4G S) (r4H S) (r4I S)
      (r4Y S) (r4T S) F A u v H x) :
    ∃ c, Aff S x E c ∧ ∀ a b z i, r4Sees S x a b z i →
      ∑ l, c l • E l a b z i = ∑ l, v x l • F x l a b z i := by
  obtain ⟨M,hM⟩ := co ι _ _ _ _ _ E (F x) atlas compat op hE.1 hf.1 hE.2
  let c : R4V := fun j => ∑ l, v x l * M j l
  have he (a b z i) (hi : r4Sees S x a b z i) :
      ∑ l, c l • E l a b z i = ∑ l, v x l • F x l a b z i := by
    simp only [c,hM _ _ _ _ hi,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
  refine ⟨c,?_,he⟩
  intro a b z i hi
  rw [he _ _ _ _ hi]
  exact (hf.2.2.2 _ _ _ _ hi).2.2.2.1

private theorem existsAff (co : T_4_3_sky_frame_const) (un : T_4_3_affine_coeff_unique)
    {S : RayTuple ι} {l : ℂ} (h : IsRayObjectT l S) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ E, Valid S x E →
      (∃ c, Aff S x E c) ∧ (∀ c d, Aff S x E c → Aff S x E d → c = d) ∧
        (∀ c, Aff S x E c → Reading S x E c) ∧
        ∀ a b z i, r4Sees S x a b z i → r4T S i (r4Coord S x a b z i) ≠ 0 := by
  have obj : IsRayObject l (r4U S) (r4O S) (r4Phi S) (r4Alpha S) (r4C S) (r4Q S)
      (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S) := by
    rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
    exact h
  obtain ⟨D,⟨F,A,u,v,H,hf,_⟩,_⟩ := obj
  obtain ⟨W,hw,hw'⟩ := D.1.2.2.1
  filter_upwards [hf,D.1.2.2.2,hw,D.2.2.2.2.2.2.2.2,un l ι _ _ _ _ _ _ _ _ _ _ _ D]
    with x hx hc w nz uniq
  have op (a b : Bool) (z : R4Z) : ∃ i, ∀ᶠ z' in 𝓝 z, r4Sees S x a b z' i := by
    obtain ⟨i,hi,_⟩ := hw' a b (x,z) ⟨w,mem_univ _⟩
    exact ⟨i,((continuous_const.prodMk continuous_id).tendsto z :
      Tendsto (fun z' : R4Z => (x,z')) (𝓝 z) (𝓝 (x,z))).eventually hi⟩
  intro E he
  have base := transfer co S x E he D.1.1 hc.1 op
  obtain ⟨c,hc',_⟩ := base _ _ _ _ _ hx.1
  refine ⟨⟨c,hc'⟩,uniq E he.1 he.2,?_,?_⟩
  · intro d hd F' A' u' v' H' h'
    obtain ⟨d',hd',eq⟩ := base _ _ _ _ _ h'
    rw [uniq E he.1 he.2 d d' hd hd']
    exact eq
  · intro a b z i hi hn
    obtain ⟨t,_,n,hT⟩ := nz
    obtain ⟨c',hc'⟩ := hT a b z i hi
    apply n _ _ _ _ hi
    rw [hc',hn,smul_zero]

private def minor (T : R4V) (m n : Fin 6) (v : R4V) := v m * T n - v n * T m

private theorem minor_eval (v : Fin 6 → R4V) (c T : R4V) (m n : Fin 6) :
    ∑ l, minor T m n (v l) * c l = minor T m n (∑ l, c l • v l) := by
  simp only [minor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_mul,Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem minor_dep (v T : R4V) (nz : T ≠ 0) (h : ∀ m n, minor T m n v = 0) :
    ∃ t : ℂ, v = t • T := by
  obtain ⟨n,hn⟩ : ∃ n, T n ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  refine ⟨v n / T n,funext (fun m => ?_)⟩
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hn]
  exact sub_eq_zero.mp (h m n)

private theorem regular {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (os : T_holo_osgood) {v : B → R4V} {y : B}
    (h : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ v t) : AnalyticAt ℂ v y := by
  obtain ⟨U,sub,op,mem⟩ := _root_.mem_nhds_iff.mp h
  exact AnalyticAt.pi fun i => os B U (fun b => v b i) op
    (fun w hw => (differentiableAt_pi.mp (sub hw) i).differentiableWithinAt) y mem

private theorem minor_hol {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {v t : B → R4V} {y : B} (a : AnalyticAt ℂ v y) (b : AnalyticAt ℂ t y) (m n) :
    AnalyticAt ℂ (fun z => minor (t z) m n (v z)) y := by
  have h (v : B → R4V) (hv : AnalyticAt ℂ v y) (i : Fin 6) :
      AnalyticAt ℂ (fun z => v z i) y :=
    ((ContinuousLinearMap.proj i : R4V →L[ℂ] ℂ).analyticAt (v y)).comp hv
  exact ((h _ a m).mul (h _ b n)).sub ((h _ a n).mul (h _ b m))

private structure Row (S : RayTuple ι) where
  a : Bool
  b : Bool
  z : R4Z
  i : ι
  hi : r4Sees S 0 a b z i
  m : Fin 6
  n : Fin 6

theorem S_4_3_joint_affine_section_v4_v1 (co : T_4_3_sky_frame_const)
    (un : T_4_3_affine_coeff_unique) (lin : T_4_3_analytic_linear_observation_v4)
    (os : T_holo_osgood) : T_4_3_joint_affine_section_v4 := by
  intro ι k Ω L S h p hp E hE
  let o : R4Base k := (p,0)
  let D := Row (S p)
  let Z (r : D) (y : R4Base k) := fun l => E y l r.a r.b r.z r.i
  let T (r : D) (y : R4Base k) := r4T (S y.1) r.i (r4Chart S r.a r.b r.i (y,r.z))
  let Y (r : D) (y : R4Base k) := r4Y (S y.1) r.i (r4Chart S r.a r.b r.i (y,r.z))
  let A (r : D) (y : R4Base k) (l : Fin 6) := minor (T r y) r.m r.n (Z r y l)
  let b (r : D) (y : R4Base k) := minor (T r y) r.m r.n (Y r y)
  let OK (y : R4Base k) := Aff (S y.1) y.2 (E y)
  have lift (r : D) : AnalyticAt ℂ (fun y : R4Base k => (y,r.z)) o :=
    analyticAt_id.prod analyticAt_const
  have aT (r : D) : AnalyticAt ℂ (T r) o :=
    ((h.2.2.2 p hp).2 _ _ _ _ r.hi).2.2.2.2.2.2.comp (f := fun y : R4Base k => (y,r.z)) (x := o) (lift r)
  have aY (r : D) : AnalyticAt ℂ (Y r) o :=
    ((h.2.2.2 p hp).2 _ _ _ _ r.hi).2.2.2.2.2.1.comp (f := fun y : R4Base k => (y,r.z)) (x := o) (lift r)
  have aE (r : D) (l : Fin 6) : AnalyticAt ℂ (fun y => Z r y l) o :=
    (regular os (hE.2 l _ _ _ _ r.hi)).comp (f := fun y : R4Base k => (y,r.z)) (x := o) (lift r)
  have aA (r : D) (l : Fin 6) : AnalyticAt ℂ (fun y => A r y l) o :=
    minor_hol (aE r l) (aT r) r.m r.n
  have ab (r : D) : AnalyticAt ℂ (b r) o := minor_hol (aY r) (aT r) _ _
  have rows (r : D) : ∀ᶠ y in 𝓝 o, ∀ c, OK y c → ∑ j, A r y j * c j = b r y := by
    filter_upwards [(lift r).continuousAt.eventually (((h.2.2.2 p hp).2 _ _ _ _ r.hi).1)] with y hy
    intro c hc
    obtain ⟨u,hu⟩ := hc _ _ _ _ hy
    change (∑ l, c l • Z r y l) = Y r y + u • T r y at hu
    rw [show (∑ l, A r y l * c l) = _ from minor_eval (Z r y) c (T r y) r.m r.n,hu]
    simp only [b,minor,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have sep (c : R4V) (zero : ∀ r, ∑ j, A r o j * c j = 0) : c = 0 := by
    obtain ⟨⟨d,hd⟩,unique,_,nz⟩ :=
      (existsAff co un (h.2.2.1 p hp)).self_of_nhds (E o) hE.1.self_of_nhds
    have eq : c + d = d := by
      apply unique _ _ _ hd
      intro a b z i hi
      obtain ⟨u,hu⟩ := hd a b z i hi
      obtain ⟨v,hv⟩ := minor_dep (∑ j, c j • E o j a b z i) _ (nz a b z i hi) (by
        intro m n
        let r : D := ⟨a,b,z,i,hi,m,n⟩
        exact (minor_eval (Z r o) c (T r o) m n).symm.trans (zero r))
      refine ⟨u+v,?_⟩
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      change (∑ j, c j • E o j a b z i) + (∑ j, d j • E o j a b z i) = _
      rw [hv,hu,add_comm,add_assoc]
    exact add_right_cancel (eq.trans (zero_add d).symm)
  obtain ⟨X,hX,unique⟩ := lin o A b OK aA ab rows sep
  refine ⟨X,hX,?_⟩
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp (hE.1.and unique)
  filter_upwards [hu,h.1.mem_nhds hp] with q hq hq'
  filter_upwards [hv,existsAff co un (h.2.2.1 q hq')] with x hx hx'
  obtain ⟨he,eq⟩ := sub (show (q,x) ∈ U ×ˢ V from ⟨hq,hx⟩)
  obtain ⟨⟨c,hc⟩,_,rd,_⟩ := hx' (E (q,x)) he
  rw [eq c hc]
  exact ⟨hc,rd c hc⟩

end ProjectiveTwistorEinsteinGerms.Cards
