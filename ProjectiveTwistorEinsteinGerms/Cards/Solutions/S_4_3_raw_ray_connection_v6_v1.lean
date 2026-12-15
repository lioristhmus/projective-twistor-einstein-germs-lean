module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_ray_connection_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_raw_ray_coeff_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_qfiber_span
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_analytic_linear_observation_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

private abbrev Space := MPt × R4Z
private abbrev J := FixedTangent.Index × Fin 6

variable {ι : Type}

private theorem kernel {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (L : P → Space →L[ℂ] R4Y) (p : P)
    (reg : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ L q)
    (onto : Function.Surjective (L p)) (w : Space) (hw : L p w = 0) :
    ∃ v : P → Space, v p = w ∧ ∀ᶠ q in 𝓝 p,
      DifferentiableAt ℂ v q ∧ L q (v q) = 0 := by
  have hr : LinearMap.range (L p).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr onto
  obtain ⟨s,hs⟩ := (L p).toLinearMap.exists_rightInverse_of_surjective hr
  let R : R4Y →L[ℂ] Space := s.toContinuousLinearMap
  let A (q : P) := (L q).comp R
  have he : A p = 1 := ContinuousLinearMap.ext (fun y => LinearMap.congr_fun hs y)
  have da : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ A q := reg.mono
    fun _ h => h.clm_comp (differentiableAt_const R)
  have unit : ∀ᶠ q in 𝓝 p, IsUnit (A q) :=
    da.self_of_nhds.continuousAt.eventually (Units.isOpen.eventually_mem (by rw [he]; exact isUnit_one))
  let v (q : P) := w - R (Ring.inverse (A q) (L q w))
  refine ⟨v,by simp [v,hw],?_⟩
  filter_upwards [unit,da,reg] with q hu ha hl
  constructor
  · have hn : AnalyticAt ℂ Ring.inverse (A q) := analyticAt_inverse hu.unit
    exact (differentiableAt_const _).sub (R.differentiableAt.comp q
      ((hn.differentiableAt.comp q ha).clm_apply (hl.clm_apply (differentiableAt_const w))))
  · unfold v
    rw [map_sub,sub_eq_zero]
    exact (congrArg (fun T : R4Y →L[ℂ] R4Y => T (L q w)) (Ring.mul_inverse_cancel (A q) hu)).symm

private theorem osa {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (os : T_holo_osgood)
    {f : P → ℂ} {p : P} (h : ∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) :
    AnalyticAt ℂ f p := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  exact os _ U f ho (fun y hy => (hU hy : DifferentiableAt ℂ f y).differentiableWithinAt) p hx

private structure Observation (s : RayTuple ι) where
  a : Bool
  b : Bool
  z : R4Z
  i : ι
  visible : r4Sees s 0 a b z i
  tangent : Space
  zero : fderiv ℂ (fun y : Space => r4Coord s y.1 a b y.2 i) (0,z) tangent = 0

private def coeff (C : J → ℂ) (m : Fin 6) : MPt →ₗ[ℂ] ℂ :=
  { toFun := fun v => ∑ j, v j * C (j,m)
    map_add' := by intro x y; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum] }

private theorem evalRow (v : MPt) (E : Fin 6 → R4V) (n : Fin 6) (C : J → ℂ) :
    (∑ z : J, v z.1 * E z.2 n * C z) = (∑ m, (coeff C m v) • E m) n := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coeff,LinearMap.coe_mk,
    AddHom.coe_mk,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _)

private abbrev Inc (s : RayTuple ι) :=
  IsSkyIncidence (r4U s) (r4O s) (r4Phi s) (r4Alpha s) (r4C s) (r4Q s)

private theorem spanRows (sp : T_4_3_qfiber_span) {s : RayTuple ι}
    (inc : Inc s) (C : J → ℂ)
    (H : ∀ r : Observation s, ∀ m, coeff C m r.tangent.1 = 0) : C = 0 := by
  have hh := (sp ι _ _ _ _ _ _ inc).self_of_nhds
  funext ⟨j,m⟩
  have z : ⊤ ≤ LinearMap.ker (coeff C m) := by
    rw [← hh]
    apply Submodule.span_le.mpr
    rintro v ⟨a,b,z,i,w,hi,_,hz⟩
    exact H ⟨a,b,z,i,hi.self_of_nhds,(v,w),hz⟩ m
  have zz : coeff C m (Pi.single j 1) = 0 := @z (Pi.single j 1) trivial
  simpa [coeff, Pi.single_apply] using zz

private abbrev Frame (ι : Type) := MPt → Fin 6 → Bool → Bool → R4Z → ι → R4V
private abbrev Q (S : RayTuple ι) (a b : Bool) (i : ι) (y : Space) :=
  r4Coord S y.1 a b y.2 i
private abbrev Col (E : Frame ι) (k : Fin 6) (a b : Bool) (i : ι) (y : Space) :=
  E y.1 k a b y.2 i
private abbrev Solves (S : RayTuple ι) (E : Frame ι) (k : Fin 6) (y : MPt) (C : J → ℂ) :=
  ∀ a b z i, r4Sees S y a b z i → ∀ w : Space, fderiv ℂ (Q S a b i) (y,z) w = 0 →
    (∑ m, (coeff C m w.1) • E y m a b z i) = fderiv ℂ (Col E k a b i) (y,z) w

/-- Each central observation extends separately. Finite linear
reconstruction uses only finitely many such extensions at once. -/
private theorem observe (chart : T_4_3_sky_coord_chart) (sp : T_4_3_qfiber_span)
    (lin : T_4_3_analytic_linear_observation_v4) (os : T_holo_osgood)
    (S : RayTuple ι) (inc : Inc S) (E : Frame ι)
    (hE : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, r4Sees S x a b z i →
      LinearIndependent ℂ (fun k => E x k a b z i) ∧
      ∀ k, DifferentiableAt ℂ (Col E k a b i) (x,z)) (k : Fin 6) :
    ∃ C : MPt → J → ℂ, AnalyticAt ℂ C 0 ∧
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ D, Solves S E k x D → C x = D := by
  let R := Observation S
  have hc := (chart _ _ _ _ _ _ _ inc).self_of_nhds
  have sight (r : R) : ∀ᶠ y in 𝓝 (0 : MPt), r4Sees S y r.a r.b r.z r.i :=
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) r.z).differentiableAt.continuousAt.eventually
      (hc _ _ _ _ r.visible).1
  have vv (r : R) : ∃ v : MPt → Space, v 0 = r.tangent ∧ ∀ᶠ t in 𝓝 (0 : MPt),
      DifferentiableAt ℂ v t ∧ fderiv ℂ (Q S r.a r.b r.i) (t,r.z) (v t) = 0 := by
    refine kernel (fun t => fderiv ℂ (Q S r.a r.b r.i) (t,r.z)) 0 ?_
      (inc.2.2.2.self_of_nhds.2.2.2.2.2.2 _ _ _ _ r.visible) _ r.zero
    have hq : ContDiffAt ℂ 2 (Q S r.a r.b r.i) (0,r.z) := (hc _ _ _ _ r.visible).2
    have ct : Tendsto (fun t : MPt => (t,r.z)) (𝓝 (0 : MPt)) (𝓝 (0,r.z)) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    filter_upwards [ct.eventually (hq.eventually (by decide))] with t h
    exact ((h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) t r.z).differentiableAt
  choose v hv using vv
  let A (r : R × Fin 6) (t : MPt) (j : J) : ℂ :=
    (v r.1 t).1 j.1 * E t j.2 r.1.a r.1.b r.1.z r.1.i r.2
  let B (r : R × Fin 6) (y : MPt) : ℂ :=
    fderiv ℂ (Col E k r.1.a r.1.b r.1.i) (y,r.1.z) (v r.1 y) r.2
  have holA (r : R × Fin 6) (j : J) : AnalyticAt ℂ (fun t => A r t j) 0 := by
    apply osa os
    filter_upwards [(hv r.1).2,hE,sight r.1] with y hy he hi
    have d := ((he _ _ _ _ hi).2 j.2).comp y (hasFDerivAt_prodMk_left (𝕜 := ℂ)
      y r.1.z).differentiableAt
    exact (differentiableAt_pi.mp hy.1.fst j.1).mul (differentiableAt_pi.mp d r.2)
  have holB (r : R × Fin 6) : AnalyticAt ℂ (B r) 0 := by
    let f := Col E k r.1.a r.1.b r.1.i
    have h : ∀ᶠ p in 𝓝 ((0 : MPt),r.1.z), DifferentiableAt ℂ f p := by
      have ct : Tendsto Prod.fst (𝓝 ((0 : MPt),r.1.z)) (𝓝 (0 : MPt)) := continuousAt_fst
      filter_upwards [(hc _ _ _ _ r.1.visible).1,ct.eventually hE] with p hp he
      exact (he _ _ _ _ hp).2 k
    have ha : AnalyticAt ℂ f (0,r.1.z) :=
      analyticAt_pi_iff.mpr fun j => osa os (h.mono fun _ h' => differentiableAt_pi.mp h' j)
    have ct : Tendsto (fun t : MPt => (t,r.1.z)) (𝓝 (0 : MPt)) (𝓝 (0,r.1.z)) :=
      (continuous_id.prodMk continuous_const).tendsto 0
    apply osa os
    filter_upwards [(hv r.1).2,ct.eventually ha.fderiv.eventually_analyticAt] with y hy dy
    have d := dy.differentiableAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℂ)
      y r.1.z).differentiableAt
    exact differentiableAt_pi.mp (d.clm_apply hy.1) r.2
  have rows (r : R × Fin 6) : ∀ᶠ y in 𝓝 (0 : MPt),
      ∀ C, Solves S E k y C → ∑ j, A r y j * C j = B r y := by
    filter_upwards [(hv r.1).2,sight r.1] with y hy hi
    intro C ok
    exact (evalRow _ (fun m => E y m r.1.a r.1.b r.1.z r.1.i) r.2 C).trans
      (congrFun (ok _ _ _ _ hi _ hy.2) r.2)
  refine lin 0 A B (Solves S E k) holA holB rows ?_
  intro C hC
  apply spanRows sp inc C
  intro r m
  refine Fintype.linearIndependent_iff.mp (hE.self_of_nhds _ _ _ _ r.visible).1
    (fun j => coeff C j r.tangent.1) ?_ m
  funext n
  rw [← evalRow r.tangent.1 (fun j => E 0 j r.a r.b r.z r.i) n C, ← (hv r).1]
  exact hC (r,n)

private def form (C : J → ℂ) (l : Fin 6) : MPt →L[ℂ] ℂ :=
  ∑ j : FixedTangent.Index, C (j,l) • (ContinuousLinearMap.proj j : MPt →L[ℂ] ℂ)

private theorem formApply (C : J → ℂ) (l : Fin 6) (v : MPt) :
    form C l v = coeff C l v := by
  simp only [form,sum_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Use the pointwise solution on each whole sky to identify the
analytic reconstruction. Take a common germ over the six columns. -/
theorem S_4_3_raw_ray_connection_v6_v1 (pointwise : T_4_3_raw_ray_coeff_v6)
    (chart : T_4_3_sky_coord_chart) (sp : T_4_3_qfiber_span)
    (lin : T_4_3_analytic_linear_observation_v4) (os : T_holo_osgood) :
    T_4_3_raw_ray_connection_v6 := by
  intro ι Λ S h E he
  have ob := observe chart sp lin os S h.1 E (he.mono fun _ hx => hx.2)
  choose C hc using ob
  have solved : ∀ᶠ x in 𝓝 (0 : MPt), ∀ k, Solves S E k x (C k x) := by
    filter_upwards [pointwise Λ S h E he,eventually_all.mpr (fun k => (hc k).2)] with x hx ho
    intro k
    obtain ⟨D,hD⟩ := hx k
    rw [ho k D hD]
    exact hD
  refine ⟨fun x l k => form (C k x) l,?_⟩
  filter_upwards [solved,eventually_all.mpr (fun k => (hc k).1.eventually_analyticAt),
    eventually_all.mpr (fun k => (hc k).2)] with x hx ha uniq
  refine ⟨?_,?_,?_⟩
  · intro l k
    unfold form
    exact DifferentiableAt.fun_sum (u := Finset.univ) fun j _ =>
      (differentiableAt_pi.mp (ha k).differentiableAt (j,l)).smul (differentiableAt_const _)
  · intro a b z i hi v w hk k
    simp only [formApply]
    exact (hx k a b z i hi (v,w) hk).symm
  · intro D hd
    funext l k
    let F : J → ℂ := fun j => D j.2 k (Pi.single j.1 1)
    have expansion (m : Fin 6) (v : MPt) : coeff F m v = D m k v := by
      have hv : ∑ j, v j • (Pi.single j 1 : MPt) = v := by
        funext r
        simp [Finset.sum_apply,Pi.single_apply]
      change ∑ j, v j * D m k (Pi.single j 1) = D m k v
      simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (D m k) hv
    have sol : Solves S E k x F := by
      intro a b z i hi r hk
      simp only [expansion]
      exact (hd a b z i hi r.1 r.2 hk k).symm
    apply ContinuousLinearMap.ext
    intro v
    rw [uniq k F sol,formApply,expansion]

end ProjectiveTwistorEinsteinGerms.Cards
