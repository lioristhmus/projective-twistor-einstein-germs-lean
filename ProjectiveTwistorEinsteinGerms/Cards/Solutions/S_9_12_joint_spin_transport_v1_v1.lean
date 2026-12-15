module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_spin_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_star
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]

/- Work on the star of the open analytic locus, which still contains
the entire real interval. Only its complex transverse width may shrink. -/
omit [NormedSpace ℂ P] in
private theorem spinStar (p₀ : P) (U : Set (P × ℂ)) (ho : IsOpen U)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1, (p₀, (t : ℂ)) ∈ U) :
    ∃ Ω : Set (P × ℂ), IsOpen Ω ∧
      (∀ p ∈ Ω, ∀ σ ∈ Set.Icc (0 : ℝ) 1, (p.1, (σ : ℂ) * p.2) ∈ Ω) ∧
      (∀ p ∈ Ω, p ∈ U) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (p₀, (t : ℂ)) ∈ Ω) := by
  let Ω := {p : P × ℂ | ∀ r ∈ Set.Icc (0 : ℝ) 1, (p.1,(r : ℂ) * p.2) ∈ U}
  have mulI {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      r * s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hr.1 hs.1, (mul_le_of_le_one_right hr.1 hs.2).trans hr.2⟩
  refine ⟨Ω, isOpen_iff_mem_nhds.mpr ?_, ?_, ?_, ?_⟩
  · intro p hp
    let f := fun a : (P × ℂ) × ℝ => (a.1.1,(a.2 : ℂ) * a.1.2)
    have hf : Continuous f :=
      continuous_fst.fst.prodMk ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst.snd)
    have hs : ({p} : Set (P × ℂ)) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ f ⁻¹' U := by
      rintro ⟨q,r⟩ ⟨hq,hr⟩
      change q = p at hq
      subst q
      exact hp r hr
    obtain ⟨V,W,hV,_,hpV,hW,hsub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc (ho.preimage hf) hs
    exact mem_of_superset (hV.mem_nhds (hpV (mem_singleton p)))
      (fun q hq r hr => hsub (show (q,r) ∈ V ×ˢ W from ⟨hq, hW hr⟩))
  · intro p hp s hs r hr
    change (p.1, (r : ℂ) * ((s : ℂ) * p.2)) ∈ U
    rw [← mul_assoc, ← Complex.ofReal_mul]
    exact hp (r * s) (mulI hr hs)
  · intro p hp
    simpa only [Complex.ofReal_one, one_mul] using hp 1 ⟨zero_le_one, le_rfl⟩
  · intro t ht r hr
    simpa only [Complex.ofReal_mul] using hU (r * t) (mulI hr ht)

/- Extend a two-dimensional equation by zero columns. The first two rows
of the equation close on themselves, so projecting the first two solution
columns gives the initialized two-dimensional equation. -/
private theorem spinMatrixSolution [FiniteDimensional ℂ P]
    (ode : T_holo_linear_ode_star) (osg : T_holo_osgood)
    (Ω : Set (P × ℂ)) (hΩ : IsOpen Ω)
    (hstar : ∀ p ∈ Ω, ∀ σ ∈ Icc (0 : ℝ) 1, (p.1,(σ : ℂ) * p.2) ∈ Ω)
    (A : P × ℂ → SpinConnectionAlgebra.SpinMatrix)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun y => A y i j) Ω) :
    ∃ Y : P × ℂ → SpinConnectionAlgebra.SpinMatrix,
      (∀ i j, AnalyticOnNhd ℂ (fun y => Y y i j) Ω) ∧
      ∀ q, (q,1) ∈ Ω → Y (q,0) = 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, HasDerivWithinAt (fun s : ℝ => Y (q,(s : ℂ)) i j)
          (-((A (q,(t : ℂ)) * Y (q,(t : ℂ))) i j)) (Icc (0 : ℝ) 1) t := by
  let e : SpinIndex → Fin 6 := Fin.castLE (by decide : 2 ≤ 6)
  let r : Fin 6 → SpinIndex := fun i => if i = 0 then 0 else 1
  have hleft : ∀ i, r (e i) = i := by unfold r e; decide
  let B := fun p : P × ℂ => Matrix.of fun i j : Fin 6 =>
    ∑ k : SpinIndex, if e k = j then A p (r i) k else 0
  have hB (i j : Fin 6) : DifferentiableOn ℂ (fun p => B p i j) Ω := by
    simp only [B, Matrix.of_apply]
    apply DifferentiableOn.fun_sum
    intro k _
    by_cases hk : e k = j
    · simp only [ite_eq_left hk]
      intro p hp
      exact (ha (r i) k p hp).differentiableAt.differentiableWithinAt
    · simp only [ite_eq_right hk]
      exact differentiableOn_const _
  obtain ⟨Z,hZ,h0,hd⟩ := ode P Ω B hΩ hstar hB
  let Y := fun y => (Z y).submatrix e e
  refine ⟨Y, fun i j => osg _ Ω _ hΩ (hZ (e i) (e j)), ?_⟩
  intro q hq
  have hI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (q,(t : ℂ)) ∈ Ω := by
    simpa only [mul_one] using hstar _ hq t ht
  constructor
  · have hz : Z (q,0) = 1 := h0 _ hq
    have he : Function.Injective e := Function.LeftInverse.injective hleft
    ext i j
    change Z (q,0) (e i) (e j) = _
    rw [hz]
    simp only [Matrix.one_apply, he.eq_iff]
  · intro t ht i j
    have hdj := hd _ (hI t ht) (Pi.single (e j) 1)
    simp only [Matrix.mulVec_single_one] at hdj
    have hdij := (ContinuousLinearMap.proj (e i) : (Fin 6 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt
      (t : ℂ) hdj
    have heq : (B (q, (t : ℂ)) * Z (q, (t : ℂ))) (e i) (e j) =
        (A (q,(t : ℂ)) * Y (q,(t : ℂ))) i j := by
      simp only [Matrix.mul_apply, B, Matrix.of_apply, hleft, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rfl
    change HasDerivAt (fun z => Z (q,z) (e i) (e j))
      (-((B (q, (t : ℂ)) * Z (q, (t : ℂ))) (e i) (e j))) (t : ℂ) at hdij
    rw [heq] at hdij
    exact hdij.comp_ofReal.hasDerivWithinAt

private theorem sp_det_eq_one_on_Icc (U A : ℝ → SpinConnectionAlgebra.SpinMatrix)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, SpinConnectionAlgebra.TraceFree (A t))
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun s => U s i j) (-((A t * U t) i j)) (Set.Icc (0 : ℝ) 1) t)
    (h0 : U 0 = 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (U t).det = 1 := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s => (U s).det) 0 (Set.Icc (0 : ℝ) 1) t := by
    have h1 := ((hU t ht 0 0).fun_mul (hU t ht 1 1)).fun_sub
      ((hU t ht 0 1).fun_mul (hU t ht 1 0))
    have htr : A t 0 0 + A t 1 1 = 0 := by
      have ht' := hA t ht
      unfold SpinConnectionAlgebra.TraceFree at ht'
      rwa [Fin.sum_univ_two] at ht'
    have he :
        (-((A t * U t) 0 0) * U t 1 1 + U t 0 0 * -((A t * U t) 1 1)) -
          (-((A t * U t) 0 1) * U t 1 0 + U t 0 1 * -((A t * U t) 1 0)) = 0 := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(U t 0 0 * U t 1 1 - U t 0 1 * U t 1 0) * htr
    have h2 := h1.congr_deriv he
    have hfun : (fun s => (U s).det) = fun s => U s 0 0 * U s 1 1 - U s 0 1 * U s 1 0 :=
      funext fun s => Matrix.det_fin_two (U s)
    rw [hfun]
    exact h2
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => (U s).det) (C := 0) hd (fun _ _ => (norm_zero (E := ℂ)).le)
  intro t ht
  have hle := hmv t ht
  rw [zero_mul] at hle
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  rw [heq, h0, Matrix.det_one]

/- Evaluate the full derivative on a vertical vector before restricting
to a slice. This computes the spatial derivative of the frame. -/
private theorem spatialAnalytic (F : P × Point → ℂ) {u : P × ℂ}
    {c v : P × ℂ → Point} (hc : AnalyticAt ℂ c u) (hv : AnalyticAt ℂ v u)
    (hf : AnalyticAt ℂ F (u.1,c u)) :
    AnalyticAt ℂ (fun z : P × ℂ =>
      fderiv ℂ (fun x => F (z.1,x)) (c z) (v z)) u := by
  let f := fun z : P × ℂ => (z.1,c z)
  have ha : AnalyticAt ℂ f u := analyticAt_fst.prod hc
  have hd : AnalyticAt ℂ (fun z => fderiv ℂ F (f z) (0,v z)) u :=
    ((ContinuousLinearMap.id ℂ ((P × Point) →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂
      (hf.fderiv.comp (f := f) (x := u) ha) (analyticAt_const.prod hv)
  apply hd.congr
  filter_upwards [ha.continuousAt.eventually hf.eventually_analyticAt] with z hz
  have hd' := hz.differentiableAt.hasFDerivAt.comp (c z)
    (hasFDerivAt_prodMk_right z.1 (c z))
  change fderiv ℂ F (f z) (0,v z) = fderiv ℂ (F ∘ fun x => (z.1,x)) (c z) (v z)
  rw [hd'.fderiv]
  rfl

private theorem connectionAnalytic (g : P → MetricField)
    (E : P → Point → Matrix Index Index ℂ) (c v : P × ℂ → Point)
    (u : P × ℂ) (hc : AnalyticAt ℂ c u) (hv : AnalyticAt ℂ v u)
    (hg : ∀ i j, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 i j) (u.1,c u))
    (he : ∀ i j, AnalyticAt ℂ (fun y : P × Point => E y.1 y.2 i j) (u.1,c u))
    (dg : (g u.1 (c u)).det ≠ 0) (de : (E u.1 (c u)).det ≠ 0) :
    ∀ i j, AnalyticAt ℂ (fun y => spinConnectionPlus (g y.1) (E y.1) (c y) (v y) i j) u ∧
      AnalyticAt ℂ (fun y => spinConnectionMinus (g y.1) (E y.1) (c y) (v y) i j) u := by
  let f := fun y : P × ℂ => (y.1,c y)
  have hf : AnalyticAt ℂ f u := analyticAt_fst.prod hc
  have einv (i j : Index) :
      AnalyticAt ℂ (fun y : P × ℂ => (E y.1 (c y))⁻¹ i j) u :=
    (AnalyticMatrixInverse.analyticAt_inverse_component (fun z : P × Point => E z.1 z.2)
      he de i j).comp (f := f) (x := u) hf
  have conn (a b m : Index) : AnalyticAt ℂ (fun y : P × ℂ =>
      connection (g y.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g y.1))
        (c y) a b m) u :=
    (GenericAnalyticGeodesic.analyticAt_connection_joint g hg dg a b m).comp
      (f := f) (x := u) hf
  have vc (a : Index) : AnalyticAt ℂ (fun y => v y a) u :=
    ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt _).comp (f := v) hv
  have cov (m k : Index) : AnalyticAt ℂ (fun y : P × ℂ =>
      frameCovariantDeriv (g y.1) (E y.1) (c y) (v y) m k) u := by
    unfold frameCovariantDeriv
    apply (spatialAnalytic _ hc hv (he m k)).fun_add
    apply Finset.analyticAt_fun_sum; intro a _
    apply Finset.analyticAt_fun_sum; intro b _
    exact ((conn a b m).fun_mul (vc a)).fun_mul ((he b k).comp (f := f) (x := u) hf)
  have fc (i j : Index) : AnalyticAt ℂ (fun y : P × ℂ =>
      orthonormalFrameConnection (g y.1) (E y.1) (c y) (v y) i j) u := by
    change AnalyticAt ℂ (fun y : P × ℂ => ∑ m : Index,
      (E y.1 (c y))⁻¹ i m * frameCovariantDeriv (g y.1) (E y.1) (c y) (v y) m j) u
    exact Finset.analyticAt_fun_sum _ fun m _ => (einv i m).fun_mul (cov m j)
  intro i j
  constructor
  · change AnalyticAt ℂ (fun y : P × ℂ => (1 / 2 : ℂ) * ∑ d : SpinIndex,
      orthonormalFrameConnection (g y.1) (E y.1) (c y) (v y) (i,d) (j,d)) u
    exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun d _ => fc (i,d) (j,d))
  · change AnalyticAt ℂ (fun y : P × ℂ => (1 / 2 : ℂ) * ∑ d : SpinIndex,
      orthonormalFrameConnection (g y.1) (E y.1) (c y) (v y) (d,i) (d,j)) u
    exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun d _ => fc (d,i) (d,j))

private theorem velocityEq (c : P × ℂ → Point) (q : P)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hc : AnalyticAt ℂ c (q,(t : ℂ)))
    (w : Point) (hw : HasDerivWithinAt (fun s : ℝ => c (q,(s : ℂ))) w (Icc (0 : ℝ) 1) t) :
    fderiv ℂ c (q,(t : ℂ)) (0,1) = w := by
  have hd : HasDerivAt (fun z : ℂ => c (q,z)) (fderiv ℂ c (q,(t : ℂ)) (0,1)) (t : ℂ) :=
    (hc.differentiableAt.hasFDerivAt.comp (t : ℂ)
      (hasFDerivAt_prodMk_right q (t : ℂ))).hasDerivAt
  have hr : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    have hr := Complex.ofRealCLM.hasDerivAt (x := t)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at hr
    exact hr
  have h := hd.scomp t hr
  rw [one_smul] at h
  have hdiff := uniqueDiffOn_Icc zero_lt_one t ht
  exact (h.hasDerivWithinAt.derivWithin hdiff).symm.trans (hw.derivWithin hdiff)

set_option maxHeartbeats 650000 in
/-- Solve both linear systems on the same open star. On a physical
slice their coefficients are trace free, hence the two matrix solutions
have determinant one throughout the prescribed real segment. -/
theorem S_9_12_joint_spin_transport_v1_v1 (ode : T_holo_linear_ode_star)
    (osg : T_holo_osgood) (spin : T_8_3_spin_transport_and_lift_v1) :
    T_9_12_joint_spin_transport_v1 := by
  intro P _ _ _ p g E c ha
  let v := fun z => fderiv ℂ c z (0,1)
  let A := fun y : P × ℂ => spinConnectionPlus (g y.1) (E y.1) (c y) (v y)
  let B := fun y : P × ℂ => spinConnectionMinus (g y.1) (E y.1) (c y) (v y)
  let W := {z | AnalyticAt ℂ c z} ∩
    (⋂ i, ⋂ j, {z | AnalyticAt ℂ (fun y => A y i j) z} ∩
      {z | AnalyticAt ℂ (fun y => B y i j) z})
  have ho : IsOpen W := (isOpen_analyticAt _ _).inter (isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => (isOpen_analyticAt _ _).inter (isOpen_analyticAt _ _))
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (p,(t : ℂ)) ∈ W := by
    obtain ⟨hc,dg,de,h⟩ := ha t ht
    have hv : AnalyticAt ℂ v (p,(t : ℂ)) :=
      ((ContinuousLinearMap.id ℂ ((P × ℂ) →L[ℂ] Point)).analyticAt_bilinear _).comp₂
        hc.fderiv analyticAt_const
    exact ⟨hc,mem_iInter.mpr fun i => mem_iInter.mpr fun j =>
      connectionAnalytic g E c v _ hc hv (fun a b => (h a b).1) (fun a b => (h a b).2)
        dg de i j⟩
  obtain ⟨Ω,hΩ,hstar,hsub,hi⟩ := spinStar p W ho hW
  have hab (i j : SpinIndex) (z : P × ℂ) (hz : z ∈ Ω) :
      AnalyticAt ℂ (fun y => A y i j) z ∧ AnalyticAt ℂ (fun y => B y i j) z :=
    mem_iInter.mp (mem_iInter.mp (hsub z hz).2 i) j
  obtain ⟨U,hu,du⟩ := spinMatrixSolution ode osg Ω hΩ hstar A
    (fun i j z hz => (hab i j z hz).1)
  obtain ⟨V,hv,dv⟩ := spinMatrixSolution ode osg Ω hΩ hstar B
    (fun i j z hz => (hab i j z hz).2)
  have hp : (p,1) ∈ Ω := by simpa only [Complex.ofReal_one] using hi 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨Ω,U,V,hΩ,hp,hstar,fun i j => ⟨hu i j,hv i j⟩,?_⟩
  intro q hq Λ r w hg he hseg
  have hvel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : v (q,(t : ℂ)) = w t := by
    have hm : (q,(t : ℂ)) ∈ Ω := by simpa only [mul_one] using hstar _ hq t ht
    exact velocityEq c q t ht (hsub _ hm).1 (w t) (hseg t ht).2
  have htr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      SpinConnectionAlgebra.TraceFree (A (q,(t : ℂ))) ∧
      SpinConnectionAlgebra.TraceFree (B (q,(t : ℂ))) := by
    let x := c (q,(t : ℂ))
    have hm : x ∈ Metric.ball (0 : Point) r := (hseg t ht).1
    have hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g q y i j = g q y j i := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hm] with y hy
      exact (hg.2.2 y hy).2.2.1
    have hGram : ∀ᶠ y in 𝓝 x, (E q y)ᵀ * g q y * E q y = metric := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hm] with y hy
      exact (he.2 y hy).2.1
    have hd := spin.1 (g q) (E q) x (v (q,(t : ℂ)))
      (hg.2.2 _ hm).1 hsym (hg.2.2 _ hm).2.1 (he.2 _ hm).1 hGram
    exact ⟨hd.2.2.1, hd.2.2.2.1⟩
  let X := fun t : ℝ => U (q,(t : ℂ))
  let Y := fun t : ℝ => V (q,(t : ℂ))
  have h0 : X 0 = 1 := by simpa only [X,Complex.ofReal_zero] using (du q hq).1
  have h1 : Y 0 = 1 := by simpa only [Y,Complex.ofReal_zero] using (dv q hq).1
  have dX := sp_det_eq_one_on_Icc X (fun t => A (q,(t : ℂ)))
    (fun t ht => (htr t ht).1) (du q hq).2 h0
  have dY := sp_det_eq_one_on_Icc Y (fun t => B (q,(t : ℂ)))
    (fun t ht => (htr t ht).2) (dv q hq).2 h1
  let S : ℝ → FullSpinGroup.Spin := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then
      (⟨X t, dX t ht⟩, ⟨Y t, dY t ht⟩)
    else 1
  have hS (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      S s = (⟨X s, dX s hs⟩, ⟨Y s, dY s hs⟩) := dite_eq_left hs
  refine ⟨S,⟨?_,fun t ht => (hseg t ht).2,?_,?_⟩,?_⟩
  · rw [hS 0 ⟨le_rfl,zero_le_one⟩]
    exact Prod.ext (Subtype.ext h0) (Subtype.ext h1)
  · intro t ht i j
    have heq : Set.EqOn (fun s => (S s).1.val i j) (fun s => X s i j)
        (Set.Icc (0 : ℝ) 1) :=
      fun s hs => congrArg (fun a : FullSpinGroup.Spin => a.1.val i j) (hS s hs)
    apply (((du q hq).2 t ht i j).congr heq (heq ht)).congr_deriv
    rw [hS t ht, ← hvel t ht]
  · intro t ht i j
    have heq : Set.EqOn (fun s => (S s).2.val i j) (fun s => Y s i j)
        (Set.Icc (0 : ℝ) 1) :=
      fun s hs => congrArg (fun a : FullSpinGroup.Spin => a.2.val i j) (hS s hs)
    apply (((dv q hq).2 t ht i j).congr heq (heq ht)).congr_deriv
    rw [hS t ht, ← hvel t ht]
  · intro t ht
    rw [hS t ht]
    exact ⟨rfl,rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
