module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_solder_observation_v4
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

variable {k : ℕ} {ι : Type}

private def incl : Space →L[ℂ] (R4Base k × R4Z) :=
  (((0 : Space →L[ℂ] GenerationParam k).prod (ContinuousLinearMap.fst ℂ MPt R4Z)).prod
    (ContinuousLinearMap.snd ℂ MPt R4Z))

private theorem dincl (p : GenerationParam k) (w : Space) :
    HasFDerivAt (fun t : Space => ((p,t.1),t.2)) incl w :=
  ((hasFDerivAt_const p w).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd

private def partialD {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (f : R4Base k × R4Z → W) (z : R4Z) (t : R4Base k) : Space →L[ℂ] W :=
  fderiv ℂ (fun y : Space => f ((t.1,y.1),y.2)) (t.2,z)

private theorem Dreg {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {f : R4Base k × R4Z → W} {z : R4Z} {t : R4Base k}
    (hf : AnalyticAt ℂ f (t,z)) :
    ∀ᶠ y in 𝓝 t, DifferentiableAt ℂ (partialD f z) y := by
  let g (y : R4Base k) := (fderiv ℂ f (y,z)).comp (incl (k := k))
  have hg : ∀ᶠ y in 𝓝 t, partialD f z y = g y := by
    have hc : ContinuousAt (fun y : R4Base k => (y,z)) t :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually hf.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasFDerivAt.comp (y.2,z) (dincl y.1 (y.2,z))).fderiv
  have hc : ContinuousAt (fun y : R4Base k => (y,z)) t :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hc.eventually hf.fderiv.eventually_analyticAt,eventually_eventually_nhds.mpr hg] with y hy he
  have diff : DifferentiableAt ℂ g y := (hy.differentiableAt.comp y
    (f := fun w => (w,z)) (differentiableAt_id.prodMk (differentiableAt_const z))).clm_comp
    (differentiableAt_const _)
  exact diff.congr_of_eventuallyEq he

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

private theorem spanRows (sp : T_4_3_qfiber_span) {s : RayTuple ι} {l : ℂ}
    (h : IsRayObjectT l s) (C : J → ℂ)
    (H : ∀ r : Observation s, ∀ m, coeff C m r.tangent.1 = 0) : C = 0 := by
  have inc : IsSkyIncidence (r4U s) (r4O s) (r4Phi s) (r4Alpha s) (r4C s) (r4Q s) := by
    rcases s with ⟨U,O,φ,α,c,Q,G,F,I,Y,T⟩
    exact h.1.1
  have hh := (sp ι _ _ _ _ _ _ inc).self_of_nhds
  funext ⟨j,m⟩
  have z : ⊤ ≤ LinearMap.ker (coeff C m) := by
    rw [← hh]
    apply Submodule.span_le.mpr
    rintro v ⟨a,b,z,i,w,hi,_,hz⟩
    exact H ⟨a,b,z,i,hi.self_of_nhds,(v,w),hz⟩ m
  have zz : coeff C m (Pi.single j 1) = 0 := @z (Pi.single j 1) trivial
  simpa [coeff, Pi.single_apply] using zz

theorem S_4_3_joint_solder_observation_v4_v1
    (sp : T_4_3_qfiber_span) (lin : T_4_3_analytic_linear_observation_v4)
    (os : T_holo_osgood) : T_4_3_joint_solder_observation_v4 := by
  intro ι k Ω L S h p hp E hE Z hZ
  let o : R4Base k := (p,0)
  have inc : IsSkyIncidence (r4U (S p)) (r4O (S p)) (r4Phi (S p))
      (r4Alpha (S p)) (r4C (S p)) (r4Q (S p)) := by
    have obj := h.2.2.1 p hp
    generalize S p = s at *
    rcases s with ⟨U,O,φ,α,c,Q,G,F,I,Y,T⟩
    exact obj.1.1
  let R := Observation (S p)
  have vv (r : R) : ∃ v : R4Base k → Space, v o = r.tangent ∧ ∀ᶠ t in 𝓝 o,
      DifferentiableAt ℂ v t ∧ partialD (r4Chart S r.a r.b r.i) r.z t (v t) = 0 :=
    kernel _ o (Dreg (((h.2.2.2 p hp).2 _ _ _ _ r.visible).2.1))
      (inc.2.2.2.self_of_nhds.2.2.2.2.2.2 _ _ _ _ r.visible) _ r.zero
  choose v hv using vv
  let A (r : R × Fin 6) (t : R4Base k) (j : J) : ℂ :=
    (v r.1 t).1 j.1 * E t j.2 r.1.a r.1.b r.1.z r.1.i r.2
  let B (r : R × Fin 6) (y : R4Base k) : ℂ :=
    partialD (Z r.1.a r.1.b r.1.i) r.1.z y (v r.1 y) r.2
  let OK (y : R4Base k) (C : J → ℂ) :=
    ∀ a b z i, r4Sees (S y.1) y.2 a b z i → ∀ w : Space, partialD (r4Chart S a b i) z y w = 0 →
     (∑ m, (coeff C m w.1) • E y m a b z i) = partialD (Z a b i) z y w
  have holA (r : R × Fin 6) (j : J) : AnalyticAt ℂ (fun t => A r t j) o := by
    have hc : ContinuousAt (fun y : R4Base k => (y,r.1.z)) o :=
      continuousAt_id.prodMk continuousAt_const
    apply osa os
    filter_upwards [(hv r.1).2,hc.eventually (hE.2 j.2 _ _ _ _ r.1.visible)] with y hy he
    have hp' := he.comp y (f := fun w : R4Base k => (w,r.1.z))
      (differentiableAt_id.prodMk (differentiableAt_const _))
    exact (differentiableAt_pi.mp hy.1.fst j.1).mul (differentiableAt_pi.mp hp' r.2)
  have holB (r : R × Fin 6) : AnalyticAt ℂ (B r) o := by
    apply osa os
    filter_upwards [(hv r.1).2,Dreg (hZ _ _ _ _ r.1.visible)] with y hy he
    exact differentiableAt_pi.mp (he.clm_apply hy.1) r.2
  have rows (r : R × Fin 6) : ∀ᶠ y in 𝓝 o, ∀ C, OK y C → ∑ j, A r y j * C j = B r y := by
    have hc : ContinuousAt (fun y : R4Base k => (y,r.1.z)) o :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [(hv r.1).2,hc.eventually (((h.2.2.2 p hp).2 _ _ _ _ r.1.visible).1)] with y hy he
    intro C ok
    exact (evalRow _ (fun m => E y m r.1.a r.1.b r.1.z r.1.i) r.2 C).trans
      (congrFun (ok _ _ _ _ he _ hy.2) r.2)
  refine lin o A B OK holA holB rows ?_
  intro C hC
  apply spanRows sp (h.2.2.1 p hp) C
  intro r m
  refine Fintype.linearIndependent_iff.mp (hE.1.self_of_nhds.2 _ _ _ _ r.visible)
    (fun j => coeff C j r.tangent.1) ?_ m
  funext n
  rw [← evalRow r.tangent.1 (fun j => E o j r.a r.b r.z r.i) n C, ← (hv r).1]
  exact hC (r,n)

end ProjectiveTwistorEinsteinGerms.Cards
