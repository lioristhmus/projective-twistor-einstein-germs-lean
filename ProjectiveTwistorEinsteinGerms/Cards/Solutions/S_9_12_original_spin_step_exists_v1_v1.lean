module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_spin_step_exists_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_star
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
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

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/- Work on the star of the open analytic locus, which still contains
the entire real interval. Only its complex transverse width may shrink. -/
private theorem spinStar (U : Set ℂ) (ho : IsOpen U)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) ∈ U) :
    ∃ Ω : Set (ℂ × ℂ), IsOpen Ω ∧
      (∀ p ∈ Ω, ∀ σ ∈ Set.Icc (0 : ℝ) 1, (p.1, (σ : ℂ) * p.2) ∈ Ω) ∧
      (∀ p ∈ Ω, p.2 ∈ U) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((0 : ℂ), (t : ℂ)) ∈ Ω) := by
  let Ω := {p : ℂ × ℂ | ∀ r ∈ Set.Icc (0 : ℝ) 1, (r : ℂ) * p.2 ∈ U}
  have mulI {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      r * s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hr.1 hs.1, (mul_le_of_le_one_right hr.1 hs.2).trans hr.2⟩
  refine ⟨Ω, isOpen_iff_mem_nhds.mpr ?_, ?_, ?_, ?_⟩
  · intro p hp
    let f := fun a : (ℂ × ℂ) × ℝ => (a.2 : ℂ) * a.1.2
    have hf : Continuous f :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst.snd
    have hs : ({p} : Set (ℂ × ℂ)) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ f ⁻¹' U := by
      rintro ⟨q,r⟩ ⟨hq,hr⟩
      change q = p at hq
      subst q
      exact hp r hr
    obtain ⟨V,W,hV,_,hpV,hW,hsub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc (ho.preimage hf) hs
    exact mem_of_superset (hV.mem_nhds (hpV (mem_singleton p)))
      (fun q hq r hr => hsub (show (q,r) ∈ V ×ˢ W from ⟨hq, hW hr⟩))
  · intro p hp s hs r hr
    change (r : ℂ) * ((s : ℂ) * p.2) ∈ U
    rw [← mul_assoc, ← Complex.ofReal_mul]
    exact hp (r * s) (mulI hr hs)
  · intro p hp
    simpa only [Complex.ofReal_one, one_mul] using hp 1 ⟨zero_le_one, le_rfl⟩
  · intro t ht r hr
    simpa only [Complex.ofReal_mul] using hU (r * t) (mulI hr ht)

/- Extend a two-dimensional equation by zero columns. The first two rows
of the equation close on themselves, so projecting the first two solution
columns gives the initialized two-dimensional equation. -/
private theorem spinMatrixSolution (ode : T_holo_linear_ode_star)
    (A : ℂ → SpinConnectionAlgebra.SpinMatrix)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, AnalyticAt ℂ (fun z => A z i j) (t : ℂ)) :
    ∃ Y : ℝ → SpinConnectionAlgebra.SpinMatrix, Y 0 = 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, HasDerivWithinAt (fun s => Y s i j)
        (-((A (t : ℂ) * Y t) i j)) (Set.Icc (0 : ℝ) 1) t := by
  let U := ⋂ i, ⋂ j, {z | AnalyticAt ℂ (fun w => A w i j) z}
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_analyticAt _ _
  have hU (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (t : ℂ) ∈ U :=
    mem_iInter.mpr fun i => mem_iInter.mpr fun j => ha t ht i j
  obtain ⟨Ω,hΩ,hstar,hsub,hI⟩ := spinStar U ho hU
  let e : SpinIndex → Fin 6 := Fin.castLE (by decide : 2 ≤ 6)
  let r : Fin 6 → SpinIndex := fun i => if i = 0 then 0 else 1
  have hleft : ∀ i, r (e i) = i := by unfold r e; decide
  let B := fun p : ℂ × ℂ => Matrix.of fun i j : Fin 6 =>
    ∑ k : SpinIndex, if e k = j then A p.2 (r i) k else 0
  have hB (i j : Fin 6) : DifferentiableOn ℂ (fun p => B p i j) Ω := by
    simp only [B, Matrix.of_apply]
    apply DifferentiableOn.fun_sum
    intro k _
    by_cases hk : e k = j
    · simp only [ite_eq_left hk]
      intro p hp
      have hh : AnalyticAt ℂ (fun w => A w (r i) k) p.2 :=
        mem_iInter.mp (mem_iInter.mp (hsub p hp) (r i)) k
      exact (hh.comp (f := Prod.snd) (x := p) analyticAt_snd).differentiableAt.differentiableWithinAt
    · simp only [ite_eq_right hk]
      exact differentiableOn_const _
  obtain ⟨Z,_,h0,hd⟩ := ode ℂ Ω B hΩ hstar hB
  let Y := fun t : ℝ => (Z (0, (t : ℂ))).submatrix e e
  refine ⟨Y, ?_, ?_⟩
  · have hz := h0 _ (hI 0 ⟨le_rfl, zero_le_one⟩)
    have he : Function.Injective e := Function.LeftInverse.injective hleft
    ext i j
    change Z (0, ((0 : ℝ) : ℂ)) (e i) (e j) = _
    rw [Complex.ofReal_zero, hz]
    simp only [Matrix.one_apply, he.eq_iff]
  · intro t ht i j
    have hdj := hd _ (hI t ht) (Pi.single (e j) 1)
    simp only [Matrix.mulVec_single_one] at hdj
    have hdij := (ContinuousLinearMap.proj (e i) : (Fin 6 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt
      (t : ℂ) hdj
    have heq : (B (0, (t : ℂ)) * Z (0, (t : ℂ))) (e i) (e j) =
        (A (t : ℂ) * Y t) i j := by
      simp only [Matrix.mul_apply, B, Matrix.of_apply, hleft, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rfl
    change HasDerivAt (fun z => Z (0,z) (e i) (e j))
      (-((B (0, (t : ℂ)) * Z (0, (t : ℂ))) (e i) (e j))) (t : ℂ) at hdij
    rw [heq] at hdij
    exact hdij.comp_ofReal.hasDerivWithinAt

private theorem sp_analyticAt_connection (h : MetricField) (x₀ : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => h y i j) x₀) (hdet : (h x₀).det ≠ 0)
    (a b m : Index) :
    AnalyticAt ℂ (fun y : Point =>
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) y a b m) x₀ := by
  have hG (p q : Index) : AnalyticAt ℂ (fun z : ℂ × Point => h z.2 p q) ((0 : ℂ), x₀) :=
    AnalyticAt.comp (g := fun y => h y p q) (f := Prod.snd) (x := ((0 : ℂ), x₀))
      (hg p q) analyticAt_snd
  have h1 : AnalyticAt ℂ (fun z : ℂ × Point =>
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) z.2 a b m)
      ((0 : ℂ), x₀) :=
    GenericAnalyticGeodesic.analyticAt_connection_joint (fun _ : ℂ => h) hG hdet a b m
  exact AnalyticAt.comp
    (g := fun z : ℂ × Point =>
      connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) z.2 a b m)
    (f := fun y : Point => ((0 : ℂ), y)) (x := x₀)
    h1 (analyticAt_const.prod analyticAt_id)

private theorem sp_frame_det_ne_zero (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (hGram : (E x)ᵀ * g x * E x = metric) : (E x).det ≠ 0 := by
  have he := congrArg Matrix.det hGram
  rw [Matrix.det_mul, Matrix.det_mul] at he
  intro hz
  rw [hz, mul_zero] at he
  exact (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero he.symm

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

private theorem sp_analyticAt_spinConnections (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (x₀ v₀ : Point) (hx₀ : x₀ ∈ Metric.ball (0 : Point) ρ) :
    (∀ i j, AnalyticAt ℂ (fun p : Point × Point =>
      spinConnectionPlus h E p.1 p.2 i j) (x₀, v₀)) ∧
    (∀ i j, AnalyticAt ℂ (fun p : Point × Point =>
      spinConnectionMinus h E p.1 p.2 i j) (x₀, v₀)) := by
  have hball := hh.2.2 x₀ hx₀
  have hEball := hE.2 x₀ hx₀
  have hdetE : (E x₀).det ≠ 0 := sp_frame_det_ne_zero h E x₀ hEball.2.1
  have hEinv (i j : Index) :
      AnalyticAt ℂ (fun p : Point × Point => (E p.1)⁻¹ i j) (x₀, v₀) :=
    AnalyticAt.comp (g := fun y : Point => (E y)⁻¹ i j) (f := Prod.fst) (x := (x₀, v₀))
      (AnalyticMatrixInverse.analyticAt_inverse_component E hEball.1 hdetE i j)
      analyticAt_fst
  have hconn (a b m : Index) :
      AnalyticAt ℂ (fun p : Point × Point =>
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h)
          p.1 a b m) (x₀, v₀) :=
    AnalyticAt.comp
      (g := fun y : Point =>
        connection h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) y a b m)
      (f := Prod.fst) (x := (x₀, v₀))
      (sp_analyticAt_connection h x₀ hball.1 hball.2.1 a b m) analyticAt_fst
  have hv_coord (a : Index) : AnalyticAt ℂ (fun p : Point × Point => p.2 a) (x₀, v₀) :=
    AnalyticAt.comp (f := Prod.snd) (x := (x₀, v₀))
      ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt v₀) analyticAt_snd
  have hcov (m k : Index) :
      AnalyticAt ℂ (fun p : Point × Point => frameCovariantDeriv h E p.1 p.2 m k) (x₀, v₀) := by
    unfold frameCovariantDeriv
    have hfd : AnalyticAt ℂ (fun p : Point × Point =>
        fderiv ℂ (fun y => E y m k) p.1 p.2) (x₀, v₀) := by
      have hf1 : AnalyticAt ℂ (fun y : Point => fderiv ℂ (fun z => E z m k) y) x₀ :=
        (hEball.1 m k).fderiv
      have hf1' : AnalyticAt ℂ (fun p : Point × Point => fderiv ℂ (fun z => E z m k) p.1)
          (x₀, v₀) :=
        AnalyticAt.comp (f := Prod.fst) (x := (x₀, v₀)) hf1 analyticAt_fst
      exact ((ContinuousLinearMap.id ℂ (Point →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂
        hf1' analyticAt_snd
    apply hfd.fun_add
    apply Finset.analyticAt_fun_sum; intro a _
    apply Finset.analyticAt_fun_sum; intro b _
    exact ((hconn a b m).fun_mul (hv_coord a)).fun_mul
      (AnalyticAt.comp (g := fun y : Point => E y b k) (f := Prod.fst) (x := (x₀, v₀))
        (hEball.1 b k) analyticAt_fst)
  have hfc (i j : Index) :
      AnalyticAt ℂ (fun p : Point × Point =>
        orthonormalFrameConnection h E p.1 p.2 i j) (x₀, v₀) := by
    change AnalyticAt ℂ (fun p : Point × Point =>
      ∑ m : Index, (E p.1)⁻¹ i m * frameCovariantDeriv h E p.1 p.2 m j) (x₀, v₀)
    apply Finset.analyticAt_fun_sum; intro m _
    exact (hEinv i m).fun_mul (hcov m j)
  constructor
  · intro i j
    change AnalyticAt ℂ (fun p : Point × Point =>
      (1 / 2 : ℂ) * ∑ c : SpinIndex,
        orthonormalFrameConnection h E p.1 p.2 (i, c) (j, c)) (x₀, v₀)
    exact analyticAt_const.fun_mul
      (Finset.analyticAt_fun_sum _ fun c _ => hfc (i, c) (j, c))
  · intro i j
    change AnalyticAt ℂ (fun p : Point × Point =>
      (1 / 2 : ℂ) * ∑ c : SpinIndex,
        orthonormalFrameConnection h E p.1 p.2 (c, i) (c, j)) (x₀, v₀)
    exact analyticAt_const.fun_mul
      (Finset.analyticAt_fun_sum _ fun c _ => hfc (c, i) (c, j))

/- The image need only be regular on the prescribed segment. In
particular, neither the size of its velocity nor a smaller endpoint
neighborhood is an input to the transport equation. -/
private theorem spinAlongImage (ode : T_holo_linear_ode_star)
    (spin : T_8_3_spin_transport_and_lift_v1)
    (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    (G : Point → Point) (b : Point)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ G ((t : ℂ) • b) ∧
      G ((t : ℂ) • b) ∈ Metric.ball (0 : Point) ρ) :
    ∃ S, IsSpinTransportAlong h E (fun t => G ((t : ℂ) • b))
      (fun t => (ActualNonlinearMetricPullback.jacobian G ((t : ℂ) • b)).mulVec b) S := by
  let c := fun z : ℂ => G (z • b)
  let v := fun z : ℂ => fderiv ℂ G (z • b) b
  have hv : (fun t : ℝ =>
      (ActualNonlinearMetricPullback.jacobian G ((t : ℂ) • b)).mulVec b) =
      fun t : ℝ => v (t : ℂ) := by
    funext t
    exact LinearMap.toMatrix'_mulVec (fderiv ℂ G ((t : ℂ) • b)).toLinearMap b
  rw [hv]
  have hline (z : ℂ) : AnalyticAt ℂ (fun w : ℂ => w • b) z :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight b).analyticAt z
  have hvel (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun s : ℝ => c (s : ℂ)) (v (t : ℂ)) (Set.Icc (0 : ℝ) 1) t := by
    have hl : HasDerivAt (fun w : ℂ => w • b) b (t : ℂ) := by
      simpa only [one_smul] using (hasDerivAt_id' (t : ℂ)).smul_const b
    have hd : HasDerivAt c (v (t : ℂ)) (t : ℂ) :=
      (hseg t ht).1.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hl
    have hr : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      have hr := Complex.ofRealCLM.hasDerivAt (x := t)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at hr
      exact hr
    have hdr : HasDerivAt (fun s : ℝ => c (s : ℂ)) (v (t : ℂ)) t := by
      have hd' := hd.scomp t hr
      rw [one_smul] at hd'
      exact hd'
    exact hdr.hasDerivWithinAt
  let P := fun z => spinConnectionPlus h E (c z) (v z)
  let Q := fun z => spinConnectionMinus h E (c z) (v z)
  have han (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (∀ i j, AnalyticAt ℂ (fun z => P z i j) (t : ℂ)) ∧
      (∀ i j, AnalyticAt ℂ (fun z => Q z i j) (t : ℂ)) := by
    have hc : AnalyticAt ℂ c (t : ℂ) := (hseg t ht).1.comp (f := fun z : ℂ => z • b) (x := (t : ℂ)) (hline _)
    have hv' : AnalyticAt ℂ v (t : ℂ) :=
      ((ContinuousLinearMap.id ℂ (Point →L[ℂ] Point)).analyticAt_bilinear _).comp₂
        ((hseg t ht).1.fderiv.comp (f := fun z : ℂ => z • b) (x := (t : ℂ)) (hline _)) analyticAt_const
    have hconn := sp_analyticAt_spinConnections Λ h ρ E hh hE (c t) (v t) (hseg t ht).2
    exact ⟨fun i j => (hconn.1 i j).comp (f := fun z => (c z, v z)) (x := (t : ℂ)) (hc.prod hv'),
      fun i j => (hconn.2 i j).comp (f := fun z => (c z, v z)) (x := (t : ℂ)) (hc.prod hv')⟩
  have htr (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      SpinConnectionAlgebra.TraceFree (P (t : ℂ)) ∧
      SpinConnectionAlgebra.TraceFree (Q (t : ℂ)) := by
    have hm : c (t : ℂ) ∈ Metric.ball (0 : Point) ρ := (hseg t ht).2
    have hsym : ∀ᶠ y in 𝓝 (c (t : ℂ)), ∀ i j, h y i j = h y j i := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hm] with y hy
      exact (hh.2.2 y hy).2.2.1
    have hGram : ∀ᶠ y in 𝓝 (c (t : ℂ)), (E y)ᵀ * h y * E y = metric := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hm] with y hy
      exact (hE.2 y hy).2.1
    have hd := spin.1 h E (c t) (v t)
      (hh.2.2 _ hm).1 hsym (hh.2.2 _ hm).2.1 (hE.2 _ hm).1 hGram
    exact ⟨hd.2.2.1, hd.2.2.2.1⟩
  obtain ⟨U,hU0,hU⟩ := spinMatrixSolution ode P (fun t ht => (han t ht).1)
  obtain ⟨V,hV0,hV⟩ := spinMatrixSolution ode Q (fun t ht => (han t ht).2)
  have dU := sp_det_eq_one_on_Icc U (fun t => P t) (fun t ht => (htr t ht).1) hU hU0
  have dV := sp_det_eq_one_on_Icc V (fun t => Q t) (fun t ht => (htr t ht).2) hV hV0
  let S : ℝ → FullSpinGroup.Spin := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then
      (⟨U t, dU t ht⟩, ⟨V t, dV t ht⟩)
    else 1
  have hS (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      S s = (⟨U s, dU s hs⟩, ⟨V s, dV s hs⟩) := dite_eq_left hs
  refine ⟨S, ?_, hvel, ?_, ?_⟩
  · rw [hS 0 ⟨le_rfl, zero_le_one⟩]
    exact Prod.ext (Subtype.ext hU0) (Subtype.ext hV0)
  · intro t ht i j
    have heq : Set.EqOn (fun s => (S s).1.val i j) (fun s => U s i j)
        (Set.Icc (0 : ℝ) 1) :=
      fun s hs => congrArg (fun g : FullSpinGroup.Spin => g.1.val i j) (hS s hs)
    apply ((hU t ht i j).congr heq (heq ht)).congr_deriv
    rw [hS t ht]
  · intro t ht i j
    have heq : Set.EqOn (fun s => (S s).2.val i j) (fun s => V s i j)
        (Set.Icc (0 : ℝ) 1) :=
      fun s hs => congrArg (fun g : FullSpinGroup.Spin => g.2.val i j) (hS s hs)
    apply ((hV t ht i j).congr heq (heq ht)).congr_deriv
    rw [hS t ht]

/-- Use the original target frame for both chiral factors of the
transport. Keep all original arrow and sky witnesses unchanged. -/
theorem S_9_12_original_spin_step_exists_v1_v1
    (ode : T_holo_linear_ode_star)
    (spin : T_8_3_spin_transport_and_lift_v1) : T_9_12_original_spin_step_exists_v1 := by
  intro ι κ Λ O Q x y M N h A C D G b hxy hp hi hsky hseg
  exact ⟨hxy, hp, hi, hsky, hseg, spinAlongImage ode spin Λ N.hN N.r N.E
    N.calibrated.1.1 N.calibrated.1.2.1 G b hseg⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
