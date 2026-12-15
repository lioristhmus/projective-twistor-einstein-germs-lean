module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_prop81_contact_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_comparison_frame_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_formal_marked_normal_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_contact_scalars
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_kodaira_injective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_source_comparison_coherence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_recovered_affine_clock
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_buffered_hit_join
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_affine_operator_and_cauchy_translation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_marked_density_frame_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_canonical
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_1_prop81_contact_affine_comparison_v1`

Stage-1 proof (zero `Closed.C_*` imports) assembling Proposition 8.1 and §8.1
(the v1.1 manuscript L1517–1585) from `T_8_1_contact_dual_calibration_v1`,
`T_8_1_comparison_frame_pullback_v1`, and closed Section A.4, 4.1, 4.2, 4.3, D.1, and 8.1 cards.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open GenericGeodesicVelocityJacobian (Input)
open ActualNonlinearMetricPullback ActualMetricCovariantSlotCommutator
open ActualFullRiemannJets ActualPointMarkedScalarProjection
open scoped Topology BigOperators Matrix

/-! ### Part 1: Marked exponential comparison and base fixed-mark isometry germ uniqueness -/

private theorem continuousAt_finset_sum_o3 {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℂ) (x : X) (hf : ∀ k ∈ s, ContinuousAt (f k) x) :
    ContinuousAt (fun y => ∑ k ∈ s, f k y) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | @insert a s ha ih =>
    have hEq : (fun y => ∑ k ∈ insert a s, f k y) = fun y => f a y + ∑ k ∈ s, f k y := by
      ext y; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem connection_congr_germ_o3 (g₁ g₂ : MetricField) (z : Point)
    (h : g₁ =ᶠ[𝓝 z] g₂) (a b m : Index) :
    connection g₁ (ordinaryMetricInverse g₁) z a b m =
      connection g₂ (ordinaryMetricInverse g₂) z a b m := by
  have h0 : g₁ z = g₂ z := h.self_of_nhds
  have hFirst : metricFirst g₁ z = metricFirst g₂ z := by
    ext i p q
    have hShift : Tendsto (shift z i) (𝓝 (0 : ℂ)) (𝓝 z) := by
      simpa only [shift_zero] using ((continuous_shift z i).continuousAt (x := (0 : ℂ))).tendsto
    have hEv : (fun t : ℂ => g₁ (shift z i t) p q) =ᶠ[𝓝 (0 : ℂ)]
        (fun t : ℂ => g₂ (shift z i t) p q) :=
      (hShift.eventually h).mono fun t ht => congrArg (fun M : Matrix Index Index ℂ => M p q) ht
    exact hEv.deriv_eq
  simp only [connection, ordinaryMetricInverse, h0, hFirst]

private theorem hasDerivAt_comp_ofReal_o3 {f : ℂ → Point} {v : Point} {t : ℝ}
    (hf : HasDerivAt f v (t : ℂ)) :
    HasDerivAt (fun s : ℝ => f (s : ℂ)) v t := by
  have h := AnalyticLinearODE.hasDerivAt_real_complex_line f (1 : ℂ) t v
    (by simpa only [mul_one] using hf)
  simpa only [mul_one, one_smul] using h

private theorem hasDerivAt_prodMk_o3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {u : E} {v : F} {t : ℝ}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => (f s, g s)) (u, v) t := by
  have h := hf.hasFDerivAt.prodMk hg.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  have hEq : (ContinuousLinearMap.toSpanSingleton ℝ u).prod
      (ContinuousLinearMap.toSpanSingleton ℝ v) =
      ContinuousLinearMap.toSpanSingleton ℝ (u, v) := by
    apply ContinuousLinearMap.ext
    intro r
    simp
  rwa [hEq] at h

private theorem existsSourceMarkedNormal_p81 (Λ : ℂ) (g : MetricField)
    (marked : IsMarkedEinsteinGerm Λ g) :
    ∃ χ ψ : Point → Point, IsSourceMarkedExponential g χ ψ ∧
      let m := pullback χ g
      IsMarkedEinsteinGerm Λ m ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ p : Index,
        (∑ a : Index, ∑ b : Index,
          connection m (ordinaryMetricInverse m) x a b p * x a * x b) = 0) := by
  obtain ⟨hg, hSym, hMark, hEinstein⟩ := marked
  let G : Point → MetricField := fun _ => g
  let E := LinearEquiv.refl ℂ Point
  have hFamily : ∀ i j, AnalyticAt ℂ (fun y : Point × Point => G y.1 y.2 i j) (0, 0) :=
    fun i j => (hg i j).comp_of_eq analyticAt_snd rfl
  have hdet : (g 0).det ≠ 0 := by
    rw [hMark]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse metric_mul_self)
  have hGram : (ActualMarkedMetricTaylor.frameMatrix E).transpose * g 0 *
      ActualMarkedMetricTaylor.frameMatrix E = metric := by
    rw [show ActualMarkedMetricTaylor.frameMatrix E = 1 from
      OriginalHorizontalNormalCoordinates.identity_frameMatrix, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one, hMark]
  obtain ⟨X, V, r, h, χ, ψ, hr, hh, hhr, hχ, hψ, hχ0, hψ0, hD, hχX, hLeft, hRight,
    hODE, hScale⟩ := ActualMarkedGeodesicChart.exists_same_marked_geodesic_chart G 0 0 hFamily hdet E
  have hD' : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0 := by
    have hLinear : E.toContinuousLinearEquiv.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ Point := ContinuousLinearMap.ext (fun _ => rfl)
    simpa only [hLinear] using hD
  have hExp : IsSourceMarkedExponential g χ ψ :=
    ⟨hχ, hψ, hχ0, hψ0, hD', hLeft, hRight, X, V, r, h, hr, hh, hhr, hχX, hODE⟩
  let m := pullback χ g
  have hA := pullback_analytic χ hχ g 0 hχ0 hg
  have hAtMark := pullback_origin χ g 0 E hχ0 hD hGram
  have hs := pullback_symmetric_germ χ hχ g 0 hχ0 hSym
  have hdetNear := pullback_det_germ χ hχ g 0 E hχ0 hg hD hGram
  have hRad := ActualGeodesicNormality.radial_zero_of_same_geodesic G 0 0 r h hhr E X V χ
    hχ hχ0 hg hSym hdetNear hχX (fun y hy => (hODE y hy).2.2)
    (fun t ht q v s hL hR => (hScale t ht q v s hL hR).1)
  refine ⟨χ, ψ, hExp, ⟨hA, hs, hAtMark, ?_⟩, hRad⟩
  have ht : Tendsto χ (𝓝 (0 : Point)) (𝓝 0) := by
    simpa only [hχ0] using hχ.continuousAt.tendsto
  have hAn : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, AnalyticAt ℂ (fun y => g y i j) x :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hg i j).eventually_analyticAt))
  filter_upwards [hχ.eventually_analyticAt, ht.eventually hAn, ht.eventually hSym.eventually_nhds,
    hdetNear, ht.eventually hEinstein] with x hχx hAnx hSymx hdx hRicx
  exact ActualRicciCoordinateNaturality.einstein_pullback χ g x hχx hAnx hSymx hdx Λ hRicx

private theorem sourceExpInverseIsometry_p81 (g : MetricField) (χ ψ : Point → Point)
    (hexp : IsSourceMarkedExponential g χ ψ) :
    IsFixedMarkIsometryVia ψ g (pullback χ g) := by
  obtain ⟨hχ, hψ, hχ0, hψ0, hD, _, hRight, _⟩ := hexp
  have hDχ : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) (ψ 0) := by rwa [hψ0]
  have hf := (hDχ.comp 0 hψ.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (fun x => χ (ψ x)) 0 =
    (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ ψ 0) at hf
  have hId : fderiv ℂ (fun x : Point => x) 0 = ContinuousLinearMap.id ℂ Point :=
    (hasFDerivAt_id (0 : Point)).fderiv
  rw [ContinuousLinearMap.id_comp, hRight.fderiv_eq, hId] at hf
  have hDψ : HasFDerivAt ψ (ContinuousLinearMap.id ℂ Point) 0 := by
    rw [hf]
    exact hψ.differentiableAt.hasFDerivAt
  exact ⟨hψ, hψ0, hDψ,
    (OriginalAnalyticFormalRealization.pullback_comp_germ ψ χ g hψ hψ0 hχ).symm.trans
      (OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id (fun x => χ (ψ x)) g hRight)⟩

private def geoAcc_o3 (mf : MetricField) (x v : Point) : Point := fun m =>
  -(∑ a : Index, ∑ b : Index,
    connection mf (ordinaryMetricInverse mf) x a b m * v a * v b)

private def geoVFBase_o3 (mf : MetricField) (z : Point × Point) : Point × Point :=
  (z.2, geoAcc_o3 mf z.1 z.2)

private def geoVF_o3 (mf : MetricField) (p : ℂ × (Point × Point)) : Point × Point :=
  geoVFBase_o3 mf p.2

private theorem analyticAt_geoVFBase_o3 (mf : MetricField) (z : Point × Point)
    (hmAn : ∀ i j, AnalyticAt ℂ (fun x => mf x i j) z.1)
    (hdet : (mf z.1).det ≠ 0) :
    AnalyticAt ℂ (geoVFBase_o3 mf) z := by
  change AnalyticAt ℂ (fun y : Point × Point => (y.2, geoAcc_o3 mf y.1 y.2)) z
  refine analyticAt_snd.prod ?_
  apply AnalyticAt.pi
  intro m
  change AnalyticAt ℂ (fun y : Point × Point =>
    -(∑ a : Index, ∑ b : Index,
      connection mf (ordinaryMetricInverse mf) y.1 a b m * y.2 a * y.2 b)) z
  apply AnalyticAt.neg
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  have hc := (ActualMetricCovariantSlotCommutator.analyticAt_connection mf z.1 hmAn hdet a b m).comp
    (f := fun y : Point × Point => y.1) analyticAt_fst
  have hv (i : Index) :=
    ((ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt z.2).comp
      (f := fun y : Point × Point => y.2) analyticAt_snd
  exact (hc.fun_mul (hv a)).fun_mul (hv b)

private theorem analyticAt_geoVF_o3 (mf : MetricField)
    (hmAn : ∀ i j, AnalyticAt ℂ (fun x => mf x i j) 0)
    (hdet0 : (mf 0).det ≠ 0) :
    AnalyticAt ℂ (geoVF_o3 mf) ((0 : ℂ), ((0 : Point), (0 : Point))) := by
  have hBase := analyticAt_geoVFBase_o3 mf ((0 : Point), (0 : Point)) hmAn hdet0
  have hComp := hBase.comp_of_eq
    (analyticAt_snd : AnalyticAt ℂ (fun p : ℂ × (Point × Point) => p.2)
      ((0 : ℂ), ((0 : Point), (0 : Point)))) rfl
  exact hComp

private theorem velCont_o3 (H : Point → Point) (hHAn : AnalyticAt ℂ H 0) :
    ContinuousAt (fun p : Point × Point => jacobian H p.1 *ᵥ p.2) ((0 : Point), (0 : Point)) := by
  rw [continuousAt_pi]
  intro i
  have hEqSum : (fun p : Point × Point => (jacobian H p.1 *ᵥ p.2) i) =
      fun p => ∑ j : Index, jacobian H p.1 i j * p.2 j := by
    ext p; simp [Matrix.mulVec, dotProduct]
  rw [hEqSum]
  refine continuousAt_finset_sum_o3 Finset.univ _ ((0 : Point), (0 : Point)) fun j _ => ?_
  have hJcont := (ActualCoordinateCalculus.jacobian_analytic_at H 0 hHAn i j).continuousAt.comp_of_eq
    (continuousAt_fst : ContinuousAt Prod.fst ((0 : Point), (0 : Point))) rfl
  have hPcont := ((continuous_apply j).continuousAt (x := (0 : Point))).comp_of_eq
    (continuousAt_snd : ContinuousAt Prod.snd ((0 : Point), (0 : Point))) rfl
  exact hJcont.mul hPcont

private theorem radial_vel_hasDerivAt_o3 (H : Point → Point) (y : Point) (t : ℂ)
    (hHx : AnalyticAt ℂ H (t • y)) :
    HasDerivAt (fun s : ℂ => jacobian H (s • y) *ᵥ y)
      (ActualGeodesicAcceleration.hessianAction H (t • y) y) t := by
  have hComp (p : Index) :
      HasDerivAt (fun s : ℂ => (jacobian H (s • y) *ᵥ y) p)
        (ActualGeodesicAcceleration.hessianAction H (t • y) y p) t := by
    have hd (b : Index) :=
      (ActualGeodesicAcceleration.radial_scalar_derivative
        (fun z => jacobian H z p b) y t
        (ActualCoordinateCalculus.jacobian_analytic_at H (t • y) hHx p b).differentiableAt).mul_const (y b)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => hd b)
    apply hsum.congr_deriv
    simp only [ActualGeodesicAcceleration.hessianAction, Finset.sum_mul]
    exact Finset.sum_comm
  have hVec : HasDerivAt
      (fun s : ℂ => ∑ p : Index, (jacobian H (s • y) *ᵥ y) p • (Pi.single p (1 : ℂ) : Point))
      (∑ p : Index, ActualGeodesicAcceleration.hessianAction H (t • y) y p •
        (Pi.single p (1 : ℂ) : Point)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun p _ => (hComp p).smul_const _
  have hFunEq : (fun s : ℂ => ∑ p : Index, (jacobian H (s • y) *ᵥ y) p •
      (Pi.single p (1 : ℂ) : Point)) = fun s : ℂ => jacobian H (s • y) *ᵥ y := by
    ext s q; simp [Finset.sum_apply, Pi.single_apply]
  have hValEq : (∑ p : Index, ActualGeodesicAcceleration.hessianAction H (t • y) y p •
      (Pi.single p (1 : ℂ) : Point)) = ActualGeodesicAcceleration.hessianAction H (t • y) y := by
    ext q; simp [Finset.sum_apply, Pi.single_apply]
  rw [hFunEq, hValEq] at hVec
  exact hVec

private theorem hessian_eq_geoAcc_o3 (mf : MetricField) (H : Point → Point) (x y : Point)
    (hHx : AnalyticAt ℂ H x)
    (hmfHx : ∀ p q, AnalyticAt ℂ (fun z => mf z p q) (H x))
    (hsHx : ∀ᶠ z in 𝓝 (H x), ∀ p q, mf z p q = mf z q p)
    (hpbHx : pullback H mf =ᶠ[𝓝 x] mf)
    (hdetHx : (pullback H mf x).det ≠ 0)
    (hRadx : ∀ m : Index, (∑ a : Index, ∑ b : Index,
      connection mf (ordinaryMetricInverse mf) x a b m * y a * y b) = 0) :
    ActualGeodesicAcceleration.hessianAction H x y =
      geoAcc_o3 mf (H x) (jacobian H x *ᵥ y) := by
  ext p
  have hLC (a b : Index) :
      (∑ m : Index, jacobian H x p m * connection mf (ordinaryMetricInverse mf) x a b m) =
        coordPartial a (fun z => jacobian H z p b) x +
        ∑ r : Index, ∑ q : Index,
          connection mf (ordinaryMetricInverse mf) (H x) q r p *
            jacobian H x q a * jacobian H x r b := by
    have hRaw := ActualLCTransformation.LC_coordinate_formula H mf x hHx hmfHx hsHx hdetHx a p b
    rw [← hRaw]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    have hInvEq : (fun z => (pullback H mf z)⁻¹) = ordinaryMetricInverse (pullback H mf) := by
      unfold ordinaryMetricInverse; rfl
    rw [hInvEq]
    exact (connection_congr_germ_o3 (pullback H mf) mf x hpbHx a b m).symm
  have hZero :
      (∑ a : Index, ∑ b : Index,
        (∑ m : Index, jacobian H x p m * connection mf (ordinaryMetricInverse mf) x a b m) *
          y a * y b) = 0 := by
    have hSwap :
        (∑ a : Index, ∑ b : Index,
          (∑ m : Index, jacobian H x p m * connection mf (ordinaryMetricInverse mf) x a b m) *
            y a * y b) =
        ∑ m : Index, jacobian H x p m *
          (∑ a : Index, ∑ b : Index,
            connection mf (ordinaryMetricInverse mf) x a b m * y a * y b) := by
      calc (∑ a : Index, ∑ b : Index,
            (∑ m : Index, jacobian H x p m * connection mf (ordinaryMetricInverse mf) x a b m) *
              y a * y b)
          = ∑ a : Index, ∑ b : Index, ∑ m : Index,
              jacobian H x p m * (connection mf (ordinaryMetricInverse mf) x a b m * y a * y b) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m : Index, ∑ a : Index, ∑ b : Index,
              jacobian H x p m * (connection mf (ordinaryMetricInverse mf) x a b m * y a * y b) := by
                conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
        _ = ∑ m : Index, jacobian H x p m *
              (∑ a : Index, ∑ b : Index,
                connection mf (ordinaryMetricInverse mf) x a b m * y a * y b) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
    rw [hSwap]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [hRadx m, mul_zero]
  have hSum :
      ActualGeodesicAcceleration.hessianAction H x y p +
        (∑ q : Index, ∑ r : Index,
          connection mf (ordinaryMetricInverse mf) (H x) q r p *
            (jacobian H x *ᵥ y) q * (jacobian H x *ᵥ y) r) = 0 := by
    rw [← ActualGeodesicNormality.quadratic_jacobian_contraction (jacobian H x)
      (fun q r : Index => connection mf (ordinaryMetricInverse mf) (H x) q r p) y]
    change (∑ a : Index, ∑ b : Index, coordPartial a (fun z => jacobian H z p b) x * y a * y b) +
      (∑ a : Index, ∑ b : Index,
        (∑ r : Index, ∑ q : Index,
          connection mf (ordinaryMetricInverse mf) (H x) q r p *
            jacobian H x q a * jacobian H x r b) * y a * y b) = 0
    rw [← Finset.sum_add_distrib]
    have hCombine :
        (∑ a : Index,
          ((∑ b : Index, coordPartial a (fun z => jacobian H z p b) x * y a * y b) +
            ∑ b : Index,
              (∑ r : Index, ∑ q : Index,
                connection mf (ordinaryMetricInverse mf) (H x) q r p *
                  jacobian H x q a * jacobian H x r b) * y a * y b)) =
        ∑ a : Index, ∑ b : Index,
          (∑ m : Index, jacobian H x p m * connection mf (ordinaryMetricInverse mf) x a b m) *
            y a * y b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hLC a b]
      ring
    exact hCombine.trans hZero
  exact eq_neg_of_add_eq_zero_left hSum

private theorem fixedMarkAutoIsometry_eq_id_o3
    (hFlow : T_4_1_flow_uniqueness) (mf : MetricField) (H : Point → Point)
    (hmAn : ∀ i j, AnalyticAt ℂ (fun x => mf x i j) 0)
    (hmSym : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, mf x i j = mf x j i)
    (hm0 : mf 0 = metric)
    (hRad : ∀ᶠ x in 𝓝 (0 : Point), ∀ m : Index,
      (∑ a : Index, ∑ b : Index,
        connection mf (ordinaryMetricInverse mf) x a b m * x a * x b) = 0)
    (hHAn : AnalyticAt ℂ H 0) (hH0 : H 0 = 0)
    (hJ0v : ∀ y : Point, jacobian H 0 *ᵥ y = y)
    (hHpb : pullback H mf =ᶠ[𝓝 (0 : Point)] mf) :
    H =ᶠ[𝓝 (0 : Point)] fun y => y := by
  let G_vf : ℂ × (Point × Point) → Point × Point := geoVF_o3 mf
  have hdet0 : (mf 0).det ≠ 0 := by
    rw [hm0]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse metric_mul_self)
  have hG_an : AnalyticAt ℂ G_vf ((0 : ℂ), ((0 : Point), (0 : Point))) :=
    analyticAt_geoVF_o3 mf hmAn hdet0
  let M : ℝ := ‖G_vf ((0 : ℂ), ((0 : Point), (0 : Point)))‖ + 1
  have hG_near : ∀ᶠ p in 𝓝 ((0 : ℂ), ((0 : Point), (0 : Point))),
      AnalyticAt ℂ G_vf p ∧ ‖G_vf p‖ < M := by
    filter_upwards [hG_an.eventually_analyticAt,
      hG_an.continuousAt.norm.eventually
        (Iio_mem_nhds (lt_add_one ‖G_vf ((0 : ℂ), ((0 : Point), (0 : Point)))‖))]
      with p h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨R, hR, hRprop⟩ := Metric.eventually_nhds_iff.mp hG_near
  have hG_on : AnalyticOnNhd ℂ G_vf (Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : Point × Point) R) := by
    intro p hp
    exact (hRprop (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2))).1
  have hG_bound : ∀ p ∈ Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : Point × Point) R, ‖G_vf p‖ ≤ M := by
    intro p hp
    exact le_of_lt (hRprop (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2))).2
  have hConnCont : ∀ a b m : Index,
      ContinuousAt (fun x : Point => connection mf (ordinaryMetricInverse mf) x a b m) 0 :=
    fun a b m => (ActualMetricCovariantSlotCommutator.analyticAt_connection mf (0 : Point) hmAn hdet0 a b m).continuousAt
  have hHTend : Tendsto H (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hH0] using hHAn.continuousAt.tendsto
  have hAn_mf : ∀ᶠ x in 𝓝 (0 : Point), ∀ p q, AnalyticAt ℂ (fun y => mf y p q) x :=
    eventually_all.mpr fun p => eventually_all.mpr fun q => (hmAn p q).eventually_analyticAt
  have hDet_mf : ∀ᶠ x in 𝓝 (0 : Point), (mf x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det mf hmAn).continuousAt.eventually_ne hdet0
  have hAllNear : ∀ᶠ x in 𝓝 (0 : Point),
      AnalyticAt ℂ H x ∧
      (∀ p q, AnalyticAt ℂ (fun y => mf y p q) (H x)) ∧
      (∀ᶠ y in 𝓝 (H x), ∀ p q, mf y p q = mf y q p) ∧
      pullback H mf =ᶠ[𝓝 x] mf ∧
      (pullback H mf x).det ≠ 0 ∧
      (∀ m : Index, (∑ a : Index, ∑ b : Index,
        connection mf (ordinaryMetricInverse mf) x a b m * x a * x b) = 0) ∧
      ‖x‖ < R / 2 ∧
      ‖H x‖ < R / 2 := by
    filter_upwards [hHAn.eventually_analyticAt, hHTend.eventually hAn_mf,
      hHTend.eventually hmSym.eventually_nhds, hHpb.eventually_nhds, hHpb, hDet_mf, hRad,
      Metric.ball_mem_nhds (0 : Point) (half_pos hR),
      hHTend.eventually (Metric.ball_mem_nhds (0 : Point) (half_pos hR))]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9
    refine ⟨h1, h2, h3, h4, ?_, h7, ?_, ?_⟩
    · rw [h5]; exact h6
    · simpa only [Metric.mem_ball, dist_zero_right] using h8
    · simpa only [Metric.mem_ball, dist_zero_right] using h9
  obtain ⟨δ₀, hδ₀pos, hδ₀prop⟩ := Metric.eventually_nhds_iff.mp hAllNear
  have hVelNear : ∀ᶠ p in 𝓝 ((0 : Point), (0 : Point)), ‖jacobian H p.1 *ᵥ p.2‖ < R / 2 := by
    have h0 : jacobian H 0 *ᵥ (0 : Point) = 0 := Matrix.mulVec_zero _
    have hMem : Metric.ball (0 : Point) (R / 2) ∈ 𝓝 (jacobian H 0 *ᵥ (0 : Point)) := by
      rw [h0]; exact Metric.ball_mem_nhds (0 : Point) (half_pos hR)
    have hEv := (velCont_o3 H hHAn).eventually hMem
    filter_upwards [hEv] with p hp
    simpa only [Metric.mem_ball, dist_zero_right] using hp
  obtain ⟨δ₁, hδ₁pos, hδ₁prop⟩ := Metric.eventually_nhds_iff.mp hVelNear
  let δ : ℝ := min δ₀ δ₁
  have hδpos : 0 < δ := lt_min hδ₀pos hδ₁pos
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hδpos] with y hyBall
  have hyδ : ‖y‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hyBall
  have htxProp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist ((t : ℂ) • y) 0 < δ₀ ∧ dist ((t : ℂ) • y, y) ((0 : Point), (0 : Point)) < δ₁ := by
    intro t ht
    have htxNorm : ‖(t : ℂ) • y‖ ≤ ‖y‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg y) ht.2
    refine ⟨?_, ?_⟩
    · rw [dist_zero_right]
      exact lt_of_le_of_lt htxNorm (lt_of_lt_of_le hyδ (min_le_left _ _))
    · rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt
        (lt_of_le_of_lt htxNorm (lt_of_lt_of_le hyδ (min_le_right _ _)))
        (lt_of_lt_of_le hyδ (min_le_right _ _))
  have hRad_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ m : Index,
      (∑ a : Index, ∑ b : Index,
        connection mf (ordinaryMetricInverse mf) ((t : ℂ) • y) a b m * y a * y b) = 0 := by
    intro t ht m
    have h0 := (hδ₀prop (htxProp t ⟨le_of_lt ht.1, ht.2⟩).1).2.2.2.2.2.1 m
    have hPull : ((t : ℂ) * (t : ℂ)) *
        (∑ a : Index, ∑ b : Index,
          connection mf (ordinaryMetricInverse mf) ((t : ℂ) • y) a b m * y a * y b) = 0 := by
      rw [← h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)
    exact (mul_eq_zero.mp hPull).resolve_left (mul_ne_zero htC htC)
  have hRad_y : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m : Index,
      (∑ a : Index, ∑ b : Index,
        connection mf (ordinaryMetricInverse mf) ((t : ℂ) • y) a b m * y a * y b) = 0 := by
    intro t ht m
    by_cases ht0 : t = 0
    · subst ht0
      let φ : ℝ → ℂ := fun s =>
        ∑ a : Index, ∑ b : Index,
          connection mf (ordinaryMetricInverse mf) ((s : ℂ) • y) a b m * y a * y b
      have hLineCont : ContinuousAt (fun s : ℝ => (s : ℂ) • y) 0 :=
        (Complex.continuous_ofReal.smul continuous_const).continuousAt
      have hφCont : ContinuousAt φ 0 := by
        refine continuousAt_finset_sum_o3 Finset.univ _ 0 fun a _ =>
          continuousAt_finset_sum_o3 Finset.univ _ 0 fun b _ => ?_
        exact (((hConnCont a b m).comp_of_eq hLineCont (by simp)).mul continuousAt_const).mul
          continuousAt_const
      change φ 0 = 0
      by_contra hne
      have hpos : 0 < ‖φ 0‖ := norm_pos_iff.mpr hne
      obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.mp hφCont (‖φ 0‖) hpos
      let s : ℝ := min (1 / 2) (η / 2)
      have hs0 : 0 < s := lt_min (by linarith) (half_pos hηpos)
      have hs1 : s ≤ 1 := le_trans (min_le_left _ _) (by linarith)
      have hsDist : dist s 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hηpos)
      have hlt : dist (φ s) (φ 0) < ‖φ 0‖ := hη hsDist
      have hφs : φ s = 0 := hRad_pos s ⟨hs0, hs1⟩ m
      rw [hφs, dist_zero_left] at hlt
      exact lt_irrefl _ hlt
    · exact hRad_pos t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩ m
  let γ₁ : ℝ → Point × Point := fun t => ((t : ℂ) • y, y)
  let γ₂ : ℝ → Point × Point := fun t => (H ((t : ℂ) • y), jacobian H ((t : ℂ) • y) *ᵥ y)
  have hγ0 : γ₁ 0 = γ₂ 0 := by
    simp only [γ₁, γ₂, Complex.ofReal_zero, zero_smul, hH0, hJ0v]
  have hyNorm : ‖y‖ < R / 2 := by
    have h1 := (hδ₀prop (htxProp 1 ⟨zero_le_one, le_rfl⟩).1).2.2.2.2.2.2.1
    simpa only [Complex.ofReal_one, one_smul] using h1
  have hγ1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ₁ (G_vf (0, γ₁ t)) (Set.Icc (0 : ℝ) 1) t ∧ ‖γ₁ t‖ ≤ R / 2 := by
    intro t ht
    have hNear := hδ₀prop (htxProp t ht).1
    have hAcc0 : geoAcc_o3 mf ((t : ℂ) • y) y = 0 := by
      ext m
      simp only [geoAcc_o3, Pi.zero_apply, hRad_y t ht m, neg_zero]
    have hD1 : HasDerivAt (fun s : ℝ => (s : ℂ) • y) y t :=
      hasDerivAt_comp_ofReal_o3 (ActualGeodesicAcceleration.radial_parameter_derivative y (t : ℂ))
    have hD2 : HasDerivAt (fun _ : ℝ => y) (0 : Point) t := hasDerivAt_const t y
    refine ⟨?_, ?_⟩
    · have hP := (hasDerivAt_prodMk_o3 hD1 hD2).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
      simpa only [G_vf, geoVF_o3, geoVFBase_o3, γ₁, hAcc0] using hP
    · rw [Prod.norm_def]
      exact max_le (le_of_lt hNear.2.2.2.2.2.2.1) (le_of_lt hyNorm)
  have hγ2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt γ₂ (G_vf (0, γ₂ t)) (Set.Icc (0 : ℝ) 1) t ∧ ‖γ₂ t‖ ≤ R / 2 := by
    intro t ht
    let x : Point := (t : ℂ) • y
    obtain ⟨hHx, hmfHx, hsHx, hpbHx, hdetHx, _, _, hHxNorm⟩ := hδ₀prop (htxProp t ht).1
    have hVelNorm := hδ₁prop (htxProp t ht).2
    have hPosC : HasDerivAt (fun s : ℂ => H (s • y)) (jacobian H x *ᵥ y) (t : ℂ) :=
      ActualGeodesicAcceleration.radial_curve_derivative H y (t : ℂ) hHx.differentiableAt
    have hVelC : HasDerivAt (fun s : ℂ => jacobian H (s • y) *ᵥ y)
        (ActualGeodesicAcceleration.hessianAction H x y) (t : ℂ) :=
      radial_vel_hasDerivAt_o3 H y (t : ℂ) hHx
    have hHessEq : ActualGeodesicAcceleration.hessianAction H x y =
        geoAcc_o3 mf (H x) (jacobian H x *ᵥ y) :=
      hessian_eq_geoAcc_o3 mf H x y hHx hmfHx hsHx hpbHx hdetHx (hRad_y t ht)
    refine ⟨?_, ?_⟩
    · have hD1 := hasDerivAt_comp_ofReal_o3 hPosC
      have hD2 := hasDerivAt_comp_ofReal_o3 hVelC
      rw [hHessEq] at hD2
      have hP := (hasDerivAt_prodMk_o3 hD1 hD2).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
      simpa only [G_vf, geoVF_o3, geoVFBase_o3, γ₂, x] using hP
    · rw [Prod.norm_def]
      exact max_le (le_of_lt hHxNorm) (le_of_lt hVelNorm)
  have hEq1 := congrArg Prod.fst
    (hFlow ℂ (Point × Point) (Metric.ball (0 : ℂ) R) G_vf R M (R / 2) 1
      (half_lt_self hR) hG_on hG_bound 0 (Metric.mem_ball_self hR) γ₁ γ₂ hγ0 hγ1 hγ2
      1 ⟨zero_le_one, le_rfl⟩)
  simpa only [γ₁, γ₂, Complex.ofReal_one, one_smul] using hEq1.symm

private theorem fixedMarkIsometry_unique_o3
    (hFlow : T_4_1_flow_uniqueness)
    (Λ : ℂ) (g₁ g₂ : MetricField) (χ₁ ψ₁ χ₂ ψ₂ : Point → Point)
    (exp₁ : IsSourceMarkedExponential g₁ χ₁ ψ₁)
    (exp₂ : IsSourceMarkedExponential g₂ χ₂ ψ₂)
    (hM₂ : IsMarkedEinsteinGerm Λ (pullback χ₂ g₂))
    (hRad₂ : ∀ᶠ x in 𝓝 (0 : Point), ∀ m : Index,
      (∑ a : Index, ∑ b : Index,
        connection (pullback χ₂ g₂) (ordinaryMetricInverse (pullback χ₂ g₂)) x a b m *
          x a * x b) = 0)
    (hEq : pullback χ₁ g₁ =ᶠ[𝓝 (0 : Point)] pullback χ₂ g₂)
    (F : Point → Point) (hF : IsFixedMarkIsometryVia F g₁ g₂) :
    F =ᶠ[𝓝 (0 : Point)] (χ₂ ∘ ψ₁) := by
  have hψ₂Iso := sourceExpInverseIsometry_p81 g₂ χ₂ ψ₂ exp₂
  obtain ⟨hχ₁, hψ₁, hχ₁0, hψ₁0, hDχ₁, _, hRight₁, _⟩ := exp₁
  obtain ⟨_, hψ₂, _, hψ₂0, _, _, hRight₂, _⟩ := exp₂
  obtain ⟨a₂, s₂, z₂, _⟩ := hM₂
  obtain ⟨hFAn, hF0, hDF, hFpb⟩ := hF
  obtain ⟨_, _, hDψ₂, hψ₂pb⟩ := hψ₂Iso
  let H : Point → Point := ψ₂ ∘ (F ∘ χ₁)
  have hFχ₁An : AnalyticAt ℂ (F ∘ χ₁) 0 := hFAn.comp_of_eq hχ₁ hχ₁0
  have hFχ₁0 : (F ∘ χ₁) 0 = 0 := by simp only [Function.comp_apply, hχ₁0, hF0]
  have hHAn : AnalyticAt ℂ H 0 := hψ₂.comp_of_eq hFχ₁An hFχ₁0
  have hH0 : H 0 = 0 := by simp only [H, Function.comp_apply, hχ₁0, hF0, hψ₂0]
  have hDF' : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) (χ₁ 0) := by rwa [hχ₁0]
  have hDFχ₁ := hDF'.comp 0 hDχ₁
  rw [ContinuousLinearMap.id_comp] at hDFχ₁
  have hDψ₂' : HasFDerivAt ψ₂ (ContinuousLinearMap.id ℂ Point) ((F ∘ χ₁) 0) := by rwa [hFχ₁0]
  have hDH := hDψ₂'.comp 0 hDFχ₁
  rw [ContinuousLinearMap.id_comp] at hDH
  have hJ0v : ∀ y : Point, jacobian H 0 *ᵥ y = y := by
    intro y
    change LinearMap.toMatrix' (fderiv ℂ H 0).toLinearMap *ᵥ y = y
    rw [LinearMap.toMatrix'_mulVec, hDH.fderiv]
    rfl
  have hHpb : pullback H (pullback χ₂ g₂) =ᶠ[𝓝 (0 : Point)] pullback χ₂ g₂ := by
    have h1 : pullback H (pullback χ₂ g₂) =ᶠ[𝓝 (0 : Point)]
        pullback (F ∘ χ₁) (pullback ψ₂ (pullback χ₂ g₂)) :=
      OriginalAnalyticFormalRealization.pullback_comp_germ (F ∘ χ₁) ψ₂ (pullback χ₂ g₂) hFχ₁An hFχ₁0 hψ₂
    have h2 : pullback (F ∘ χ₁) (pullback ψ₂ (pullback χ₂ g₂)) =ᶠ[𝓝 (0 : Point)]
        pullback (F ∘ χ₁) g₂ :=
      OriginalAnalyticFormalRealization.pullback_congr_germ (F ∘ χ₁) (pullback ψ₂ (pullback χ₂ g₂)) g₂
        hFχ₁An hFχ₁0 hψ₂pb
    have h3 : pullback (F ∘ χ₁) g₂ =ᶠ[𝓝 (0 : Point)] pullback χ₁ (pullback F g₂) :=
      OriginalAnalyticFormalRealization.pullback_comp_germ χ₁ F g₂ hχ₁ hχ₁0 hFAn
    have h4 : pullback χ₁ (pullback F g₂) =ᶠ[𝓝 (0 : Point)] pullback χ₁ g₁ :=
      OriginalAnalyticFormalRealization.pullback_congr_germ χ₁ (pullback F g₂) g₁ hχ₁ hχ₁0 hFpb
    exact h1.trans (h2.trans (h3.trans (h4.trans hEq)))
  have hHId : H =ᶠ[𝓝 (0 : Point)] fun y => y :=
    fixedMarkAutoIsometry_eq_id_o3 hFlow (pullback χ₂ g₂) H a₂ s₂ z₂ hRad₂ hHAn hH0 hJ0v hHpb
  have hψ₁Tend : Tendsto ψ₁ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hψ₁0] using hψ₁.continuousAt.tendsto
  have hFTend : Tendsto F (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hF0] using hFAn.continuousAt.tendsto
  filter_upwards [hψ₁Tend.eventually hHId, hRight₁, hFTend.eventually hRight₂] with x hxH hx1 hx2
  change F x = χ₂ (ψ₁ x)
  have h1 : ψ₂ (F x) = ψ₁ x := by
    have hH' : ψ₂ (F (χ₁ (ψ₁ x))) = ψ₁ x := hxH
    rwa [hx1] at hH'
  calc F x = χ₂ (ψ₂ (F x)) := hx2.symm
    _ = χ₂ (ψ₁ x) := by rw [h1]

private theorem sourceMarkedExponentialComparison_p81
    (normalUnique : T_a_4_formal_marked_normal_uniqueness)
    (recordInvariant : T_4_1_record_fixed_mark_invariant)
    (hFlow : T_4_1_flow_uniqueness) (Λ : ℂ) (g₁ g₂ : MetricField)
    (h₁ : IsMarkedEinsteinGerm Λ g₁) (h₂ : IsMarkedEinsteinGerm Λ g₂)
    (plus : germPlusRecord Λ g₁ = germPlusRecord Λ g₂)
    (minus : germMinusRecord Λ g₁ = germMinusRecord Λ g₂) :
    ∃ χ₁ ψ₁ χ₂ ψ₂ : Point → Point,
      IsSourceMarkedExponential g₁ χ₁ ψ₁ ∧ IsSourceMarkedExponential g₂ χ₂ ψ₂ ∧
      IsFixedMarkIsometryVia (χ₂ ∘ ψ₁) g₁ g₂ ∧
      ∀ F : Point → Point, IsFixedMarkIsometryVia F g₁ g₂ →
        F =ᶠ[𝓝 (0 : Point)] (χ₂ ∘ ψ₁) := by
  obtain ⟨χ₁, ψ₁, exp₁, hM₁, hRad₁⟩ := existsSourceMarkedNormal_p81 Λ g₁ h₁
  obtain ⟨χ₂, ψ₂, exp₂, hM₂, hRad₂⟩ := existsSourceMarkedNormal_p81 Λ g₂ h₂
  let m₁ := pullback χ₁ g₁
  let m₂ := pullback χ₂ g₂
  obtain ⟨hχ₁, _, hχ₁0, _, hD₁, _, _, _⟩ := id exp₁
  obtain ⟨hχ₂, _, hχ₂0, _, hD₂, _, _, _⟩ := id exp₂
  obtain ⟨hp₁, hm₁⟩ := recordInvariant Λ m₁ g₁ hM₁ h₁ ⟨χ₁, hχ₁, hχ₁0, hD₁, EventuallyEq.rfl⟩
  obtain ⟨hp₂, hm₂⟩ := recordInvariant Λ m₂ g₂ hM₂ h₂ ⟨χ₂, hχ₂, hχ₂0, hD₂, EventuallyEq.rfl⟩
  have hp := hp₁.trans (plus.trans hp₂.symm)
  have hm := hm₁.trans (minus.trans hm₂.symm)
  obtain ⟨a₁, s₁, z₁, e₁⟩ := id hM₁
  obtain ⟨a₂, s₂, z₂, e₂⟩ := id hM₂
  have hEq : m₁ =ᶠ[𝓝 (0 : Point)] m₂ :=
    normalUnique.2.2 m₁ m₂ Λ a₁ a₂ s₁ s₂ z₁ z₂ e₁ e₂ hRad₁ hRad₂
      (fun r => Prod.ext (congrFun hp r) (congrFun hm r))
  obtain ⟨hψ, hψ0, hDψ, hBack⟩ := sourceExpInverseIsometry_p81 g₁ χ₁ ψ₁ exp₁
  refine ⟨χ₁, ψ₁, χ₂, ψ₂, exp₁, exp₂, ⟨hχ₂.comp_of_eq hψ hψ0, ?_, ?_, ?_⟩,
    fixedMarkIsometry_unique_o3 hFlow Λ g₁ g₂ χ₁ ψ₁ χ₂ ψ₂ exp₁ exp₂ hM₂ hRad₂ hEq⟩
  · simp only [Function.comp_apply, hψ0, hχ₂0]
  · have hDχ : HasFDerivAt χ₂ (ContinuousLinearMap.id ℂ Point) (ψ₁ 0) := by rwa [hψ0]
    simpa only [ContinuousLinearMap.id_comp] using hDχ.comp 0 hDψ
  · exact (OriginalAnalyticFormalRealization.pullback_comp_germ ψ₁ χ₂ g₂ hψ hψ0 hχ₂).trans
      ((OriginalAnalyticFormalRealization.pullback_congr_germ ψ₁ m₂ m₁ hψ hψ0 hEq.symm).trans hBack)

/-! ### Part 2: Atlas, sky-section, fderiv surjectivity, and affine-homeomorphism helpers -/

private theorem atlasSame_refl_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private theorem atlasSame_symm_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]; exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private theorem atlasSame_trans_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2

private theorem atlasCoord_overlap_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ (i, atlasCoord φ p i) p := atlasSame_symm_o3 hA ⟨hi, rfl⟩
  have h2 : AtlasSame O φ p (j, atlasCoord φ p j) := ⟨hj, rfl⟩
  exact atlasSame_trans_o3 hA h1 h2

private theorem atlasInChart_of_atlasSame_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (hpq : AtlasSame O φ p q) (hq : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hq' : AtlasSame O φ q (j, atlasCoord φ q j) := ⟨hq, rfl⟩
  have h := atlasSame_trans_o3 hA hpq hq'
  exact ⟨h.1, h.2⟩

private theorem skyVecSection_eq_of_p1p1Same_o3 {ι : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {s : Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) (hCompat : IsSkyChartCompatible O φ σ)
    (hSec : IsSkyVecSection O φ G σ 0 0 s)
    {a b a' b' : Bool} {z z' : ℂ × ℂ} {i : ι}
    (hSame : P1P1Same a b z a' b' z')
    (hIn1 : AtlasInChart O (σ a b z) i) (hIn2 : AtlasInChart O (σ a' b' z') i) :
    s a b z i = s a' b' z' i := by
  have hMidSame : P1P1Same a b z a' b (z'.1, z.2) :=
    ⟨hSame.1, Or.inl ⟨rfl, rfl⟩⟩
  have hMidIn : AtlasInChart O (σ a' b (z'.1, z.2)) i :=
    (atlasInChart_of_atlasSame_o3 hA (atlasSame_symm_o3 hA (hCompat _ _ _ _ _ _ hMidSame)) hIn1).1
  have hStep1 : s a b z i = s a' b (z'.1, z.2) i := by
    rcases hSame.1 with ⟨rfl, h1⟩ | ⟨hne, hz1, hz1'⟩
    · rcases z with ⟨z1, z2⟩; dsimp only at h1; rw [h1]
    · cases a <;> cases a'
      · exact absurd rfl hne
      · have h := hSec.2.2.1 b z i hz1 hIn1 (by rwa [← hz1'])
        simpa only [zpow_zero, one_smul, hz1'] using h
      · have hz1'ne : z'.1 ≠ 0 := by rw [hz1']; exact inv_ne_zero hz1
        have hz1inv : z'.1⁻¹ = z.1 := by rw [hz1', inv_inv]
        have h := hSec.2.2.1 b (z'.1, z.2) i hz1'ne hMidIn (by simpa only [hz1inv] using hIn1)
        simpa only [zpow_zero, one_smul, hz1inv] using h.symm
      · exact absurd rfl hne
  have hStep2 : s a' b (z'.1, z.2) i = s a' b' z' i := by
    rcases hSame.2 with ⟨rfl, h2⟩ | ⟨hne, hz2, hz2'⟩
    · rcases z' with ⟨z1', z2'⟩; dsimp only at h2; rw [h2]
    · cases b <;> cases b'
      · exact absurd rfl hne
      · have hEq : (z'.1, z.2⁻¹) = z' := by rw [← hz2']
        have h := hSec.2.2.2 a' (z'.1, z.2) i hz2 hMidIn (by rwa [hEq])
        simpa only [zpow_zero, one_smul, hEq] using h
      · have hz2'ne : z'.2 ≠ 0 := by rw [hz2']; exact inv_ne_zero hz2
        have hz2inv : z'.2⁻¹ = z.2 := by rw [hz2', inv_inv]
        have h := hSec.2.2.2 a' z' i hz2'ne hIn2 (by simpa only [hz2inv] using hMidIn)
        simpa only [zpow_zero, one_smul, hz2inv] using h.symm
      · exact absurd rfl hne
  exact hStep1.trans hStep2

private theorem fderiv_surjective_near_zero_o3 {ψ : MPt → MPt}
    (hAn : AnalyticAt ℂ ψ 0) (hD0 : HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0) :
    ∀ᶠ x in 𝓝 (0 : MPt), Function.Surjective (fderiv ℂ ψ x) := by
  let M : MPt → Matrix Index Index ℂ := fun x =>
    Matrix.of fun p q => fderiv ℂ ψ x (Pi.single q 1) p
  have hFCont : ContinuousAt (fderiv ℂ ψ) 0 := hAn.fderiv.continuousAt
  have hEntryCont : ∀ p q : Index, ContinuousAt (fun x => M x p q) 0 := by
    intro p q
    have hEval : ContinuousAt (fun L : MPt →L[ℂ] MPt => L (Pi.single q 1) p) (fderiv ℂ ψ 0) :=
      (continuous_apply p).continuousAt.comp
        ((ContinuousLinearMap.apply ℂ MPt (Pi.single q 1)).continuous.continuousAt)
    exact hEval.comp hFCont
  have hDetCont : ContinuousAt (fun x => (M x).det) 0 := by
    have hEq : (fun x => (M x).det) =
        fun x => ∑ σ : Equiv.Perm Index, (Equiv.Perm.sign σ : ℂ) * ∏ i : Index, M x (σ i) i := by
      ext x
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
    rw [hEq]
    refine continuousAt_finset_sum_o3 Finset.univ _ 0 fun σ _ => ?_
    have hProdCont : ∀ (t : Finset Index), ContinuousAt (fun x => ∏ i ∈ t, M x (σ i) i) 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact continuousAt_const
      | @insert i t hi ihp =>
        have hPEq : (fun x => ∏ j ∈ insert i t, M x (σ j) j) =
            fun x => M x (σ i) i * ∏ j ∈ t, M x (σ j) j := by
          ext x; exact Finset.prod_insert hi
        rw [hPEq]
        exact (hEntryCont (σ i) i).mul ihp
    exact continuousAt_const.mul (hProdCont Finset.univ)
  have hM0 : M 0 = 1 := by
    ext p q
    simp only [M, Matrix.of_apply, hD0.fderiv, ContinuousLinearMap.id_apply, Pi.single_apply,
      Matrix.one_apply]
  have hDet0 : (M 0).det ≠ 0 := by rw [hM0, Matrix.det_one]; exact one_ne_zero
  filter_upwards [hDetCont.eventually_ne hDet0] with x hxDet w
  have hMulInv : M x * (M x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hxDet)
  have hMulVec : ∀ v : MPt, fderiv ℂ ψ x v = (M x).mulVec v := by
    intro v
    have hv : v = ∑ q : Index, v q • (Pi.single q (1 : ℂ) : MPt) := by
      ext p; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    ext p
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun q _ => mul_comm _ _
  refine ⟨(M x)⁻¹.mulVec w, ?_⟩
  rw [hMulVec, Matrix.mulVec_mulVec, hMulInv, Matrix.one_mulVec]

private def affineHomeo_o3 (hCoh : T_8_1_source_comparison_coherence)
    (Φ : P81SourceComparison) (α β : P81ContactForm)
    (hΦ : Φ.IsContactAffine α β) (hAff : AnalyticOnNhd ℂ Φ.affine Φ.affineSource) :
    OpenPartialHomeomorph P81AffineChart P81AffineChart :=
  let hInv := hCoh.2.1 Φ α β hΦ
  { toFun := Φ.affine
    invFun := Φ.inverse.affine
    source := Φ.affineSource
    target := Φ.inverse.affineSource
    map_source' := hInv.2.2.1
    map_target' := hInv.2.2.2.1
    left_inv' := hInv.2.2.2.2.1
    right_inv' := hInv.2.2.2.2.2
    open_source := Φ.ray.open_source.prod isOpen_univ
    open_target := Φ.ray.open_target.prod isOpen_univ
    continuousOn_toFun := hAff.continuousOn
    continuousOn_invFun := hInv.2.1.continuousOn }

/-! ### Part 3: Clause (1) — Existence, unique `f = Exp₂ ∘ Exp₁⁻¹`, saturation, coverage, chart comparisons, and square root -/

private theorem prop81_clause1_o3
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hNormalUniq : T_a_4_formal_marked_normal_uniqueness)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hFlow : T_4_1_flow_uniqueness)
    (hRecog : T_4_3_ray_recognition)
    (hCongr : T_4_3_marked_einstein_germ_congr)
    (hDensRoot : T_d_1_marked_density_frame_comparison) :
    ∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
      ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ),
        IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
        ∀ (g₁ g₂ : MetricField), RayRecoversT S₁ g₁ → RayRecoversT S₂ g₂ →
          germPlusRecord Λ g₁ = germPlusRecord Λ g₂ →
          germMinusRecord Λ g₁ = germMinusRecord Λ g₂ →
          ∃ (χ₁ ψ₁ χ₂ ψ₂ : Point → Point) (h : RayHom ι κ)
            (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
            (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
            IsSourceMarkedExponential g₁ χ₁ ψ₁ ∧
            IsSourceMarkedExponential g₂ χ₂ ψ₂ ∧
            IsFixedMarkIsometryVia (χ₂ ∘ ψ₁) g₁ g₂ ∧
            (∀ F : Point → Point, IsFixedMarkIsometryVia F g₁ g₂ →
              F =ᶠ[𝓝 (0 : Point)] (χ₂ ∘ ψ₁)) ∧
            IsRayComparisonT S₁ S₂ h ∧
            (RayHom.base h) =ᶠ[𝓝 (0 : MPt)] (χ₂ ∘ ψ₁) ∧
            IsContactDualTranslation S₁ V₁ Tcal₁ ∧
            IsContactDualTranslation S₂ V₂ Tcal₂ ∧
            match S₁, S₂, h with
            | (_, O₁, φ₁, _, _, Q₁, _, H₁, I₁, _, _),
              (_, O₂, φ₂, _, _, Q₂, _, H₂, I₂, _, _),
              (_, V, V', f, _, _) =>
              (∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι), AtlasInChart O₁ (Q₁ 0 a b z₀) i →
                atlasCoord φ₁ (Q₁ 0 a b z₀) i ∈ V₁ i) ∧
              (∀ (a b : Bool) (z₀ : ℂ × ℂ) (j : κ), AtlasInChart O₂ (Q₂ 0 a b z₀) j →
                atlasCoord φ₂ (Q₂ 0 a b z₀) j ∈ V₂ j) ∧
              (∀ (a b : Bool) (z₀ : ℂ × ℂ), ∃ (i : ι) (j : κ),
                AtlasInChart O₁ (Q₁ 0 a b z₀) i ∧
                let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
                y₀ ∈ V i ∧ y₀ ∈ V₁ i ∧
                AtlasInChart O₂ (f (i, y₀)) j ∧
                atlasCoord φ₂ (f (i, y₀)) j ∈ V' j ∧
                atlasCoord φ₂ (f (i, y₀)) j ∈ V₂ j) ∧
              ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ),
                AtlasInChart O₁ (Q₁ 0 a b z₀) i →
                let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
                y₀ ∈ V i → y₀ ∈ V₁ i →
                AtlasInChart O₂ (f (i, y₀)) j →
                atlasCoord φ₂ (f (i, y₀)) j ∈ V' j →
                atlasCoord φ₂ (f (i, y₀)) j ∈ V₂ j →
                ∃ A : P81SourceComparison,
                  y₀ ∈ A.ray.source ∧
                  IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A ∧
                  (∀ y ∈ A.ray.source,
                    bundleForm (H₁ i y) (I₁ i y) (I₁ i y) = -Λ / 3 ∧
                    bundleForm (H₂ j (A.ray y)) (I₂ j (A.ray y)) (I₂ j (A.ray y)) = -Λ / 3) ∧
                  ∀ r₀ : ℂ, r₀ ^ 2 = A.unit y₀ →
                    ∃ r : P81RayChart → ℂ, AnalyticAt ℂ r y₀ ∧ r y₀ = r₀ ∧
                      (∀ᶠ z in 𝓝 y₀, r z ≠ 0 ∧ r z ^ 2 = A.unit z) ∧
                      ∀ s : P81RayChart → ℂ, ContinuousAt s y₀ → s y₀ = r₀ →
                        (∀ᶠ z in 𝓝 y₀, s z ^ 2 = A.unit z) → s =ᶠ[𝓝 y₀] r := by
  intro Λ ι κ hι hκ S₁ S₂ hS₁ hS₂ g₁ g₂ hg₁ hg₂ hPlus hMinus
  have hRec₁ := hRecog Λ ι hι S₁ hS₁
  have hRec₂ := hRecog Λ κ hκ S₂ hS₂
  obtain ⟨g₁₀, hg₁₀Rec, hg₁₀Ein⟩ := hRec₁.1.1
  obtain ⟨g₂₀, hg₂₀Rec, hg₂₀Ein⟩ := hRec₂.1.1
  have hg₁Ein : IsMarkedEinsteinGerm Λ g₁ :=
    hCongr Λ g₁ g₁₀ (hRec₁.1.2 g₁ g₁₀ hg₁ hg₁₀Rec) hg₁₀Ein
  have hg₂Ein : IsMarkedEinsteinGerm Λ g₂ :=
    hCongr Λ g₂ g₂₀ (hRec₂.1.2 g₂ g₂₀ hg₂ hg₂₀Rec) hg₂₀Ein
  obtain ⟨χ₁, ψ₁, χ₂, ψ₂, hExp₁, hExp₂, hIso, hIsoUniq⟩ :=
    sourceMarkedExponentialComparison_p81 hNormalUniq hRecInv hFlow Λ g₁ g₂ hg₁Ein hg₂Ein hPlus hMinus
  obtain ⟨h, hComp, hBaseEq⟩ := (hRec₁.2.2 κ hκ S₂ hS₂ g₁ g₂ hg₁ hg₂).2.1 (χ₂ ∘ ψ₁) hIso
  obtain ⟨V₁, Tcal₁, hDual₁, hSat₁⟩ := (hCal.2.1 Λ ι hι S₁ hS₁).1
  obtain ⟨V₂, Tcal₂, hDual₂, hSat₂⟩ := (hCal.2.1 Λ κ hκ S₂ hS₂).1
  refine ⟨χ₁, ψ₁, χ₂, ψ₂, h, V₁, Tcal₁, V₂, Tcal₂, hExp₁, hExp₂, hIso, hIsoUniq, hComp, hBaseEq,
    hDual₁, hDual₂, ?_⟩
  have hChartAll := hCal.2.2.2 Λ ι κ hι hκ S₁ S₂ h hS₁ hS₂ hComp V₁ Tcal₁ V₂ Tcal₂ hDual₁ hDual₂
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  refine ⟨hSat₁, hSat₂, ?_, ?_⟩
  · intro a b z₀
    obtain ⟨r₁m, r₂m, hMap0⟩ := hComp.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
    obtain ⟨⟨i, y⟩, hSameP0, hyV, hSameQ2⟩ := hMap0 a b z₀
    rw [hComp.2.1] at hSameQ2
    let a2 := (r₁m a z₀.1).1
    let b2 := (r₂m b z₀.2).1
    let z2 := ((r₁m a z₀.1).2, (r₂m b z₀.2).2)
    have hInI : AtlasInChart O₁ (Q₁ 0 a b z₀) i := hSameP0.1
    have hCoordI : atlasCoord φ₁ (Q₁ 0 a b z₀) i = y := hSameP0.2
    obtain ⟨⟨j, y'⟩, hSameQ2J, hy'V'⟩ := hComp.2.2.2.2.1.2 (Q₂ 0 a2 b2 z2) ⟨a2, b2, z2, rfl⟩
    have hSameFJ : AtlasSame O₂ φ₂ (f (i, y)) (j, y') :=
      atlasSame_trans_o3 hS₂.1.1.1 hSameQ2 hSameQ2J
    have hInJ : AtlasInChart O₂ (f (i, y)) j := hSameFJ.1
    have hCoordJ : atlasCoord φ₂ (f (i, y)) j = y' := hSameFJ.2
    have hInQ2J : AtlasInChart O₂ (Q₂ 0 a2 b2 z2) j := hSameQ2J.1
    have hCoordQ2J : atlasCoord φ₂ (Q₂ 0 a2 b2 z2) j = y' := hSameQ2J.2
    have hy'V₂ : y' ∈ V₂ j := by rw [← hCoordQ2J]; exact hSat₂ a2 b2 z2 j hInQ2J
    refine ⟨i, j, hInI, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hCoordI]; exact hyV
    · exact hSat₁ a b z₀ i hInI
    · rw [hCoordI]; exact hInJ
    · rw [hCoordI, hCoordJ]; exact hy'V'
    · rw [hCoordI, hCoordJ]; exact hy'V₂
  · intro a b z₀ i j hInI y₀ hy₀V hy₀V₁ hInJ hKy₀V' hKy₀V₂
    obtain ⟨A, hy₀A, hAProp⟩ := hChartAll a b z₀ i j hInI hy₀V hy₀V₁ hInJ hKy₀V' hKy₀V₂
    refine ⟨A, hy₀A, hAProp, ?_, ?_⟩
    · intro y hy
      have hPt := hAProp.2.2.1 y hy
      have hyU₁ : y ∈ U₁ i := (hComp.2.2.2.1.1 i).2 hPt.1
      have hAyU₂ : A.ray y ∈ U₂ j := (hComp.2.2.2.2.1.1 j).2 hPt.2.2.2.2.1
      exact ⟨hS₁.1.2.2.2.2.2.1 i y hyU₁, hS₂.1.2.2.2.2.2.1 j (A.ray y) hAyU₂⟩
    · intro r₀ hr₀Sq
      have hUnitAn : AnalyticAt ℂ A.unit y₀ := hAProp.1.2.2.1 y₀ hy₀A
      have hUnitNZ : A.unit y₀ ≠ 0 := hAProp.1.2.2.2.2.1 y₀ hy₀A
      have hr₀NZ : r₀ ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by decide : 2 ≠ 0)] at hr₀Sq
        exact hUnitNZ hr₀Sq.symm
      obtain ⟨r, hrAn, hr0, hrEv, hrUniq⟩ :=
        hDensRoot (E := P81RayChart) y₀ A.unit (fun _ => (1 : ℂ)) r₀
          hUnitAn analyticAt_const one_ne_zero hr₀NZ (by simpa only [mul_one] using hr₀Sq)
      refine ⟨r, hrAn, hr0, ?_, ?_⟩
      · filter_upwards [hrEv] with z hz
        exact ⟨hz.1, by simpa only [mul_one] using hz.2⟩
      · intro s hsCont hs0 hsEv
        exact hrUniq s hsCont hs0 (by filter_upwards [hsEv] with z hz; simpa only [mul_one] using hz)

/-! ### Part 4: Clause (2) — Overlap conjugacy for contact and calibrated affine transitions -/

private theorem prop81_clause2_o3
    (hCoh : T_8_1_source_comparison_coherence) :
    ∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
      ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ),
        IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ → IsRayComparisonT S₁ S₂ h →
        ∀ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
          IsContactDualTranslation S₁ V₁ Tcal₁ → IsContactDualTranslation S₂ V₂ Tcal₂ →
          match S₁, S₂, h with
          | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _),
            (_, _, φ₂, _, _, _, _, _, _, _, _),
            (_, _, _, f, _, _) =>
            ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ i₂ : ι) (j₁ j₂ : κ)
              (Φ₁ Φ₂ A₁ A₂ : P81SourceComparison),
              AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ → AtlasInChart O₁ (Q₁ 0 a b z₀) i₂ →
              let y₀₁ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
              let y₀₂ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₂
              y₀₁ ∈ Φ₁.ray.source → y₀₁ ∈ A₁.ray.source → y₀₂ ∈ A₂.ray.source →
              atlasCoord φ₂ (f (i₁, y₀₁)) j₁ ∈ Φ₂.ray.source →
              IsCalibratedChartTransition S₁ V₁ Tcal₁ i₁ i₂ Φ₁ →
              IsCalibratedChartTransition S₂ V₂ Tcal₂ j₁ j₂ Φ₂ →
              IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i₁ j₁ A₁ →
              IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i₂ j₂ A₂ →
              ∃ (S : Set P81RayChart)
                (Φ₁Aff Φ₂Aff : OpenPartialHomeomorph P81AffineChart P81AffineChart),
                IsOpen S ∧ y₀₁ ∈ S ∧
                Φ₁Aff.source = Φ₁.affineSource ∧ (∀ p, Φ₁Aff p = Φ₁.affine p) ∧
                Φ₂Aff.source = Φ₂.affineSource ∧ (∀ p, Φ₂Aff p = Φ₂.affine p) ∧
                P81OverlapSquare Φ₁.ray Φ₂.ray A₁.ray A₂.ray A₁.ray.source A₂.ray.source S ∧
                (∀ w ∈ A₁.ray '' S, Φ₂.ray w = A₂.ray (Φ₁.ray (A₁.ray.symm w))) ∧
                P81OverlapSquare Φ₁Aff Φ₂Aff A₁.affine A₂.affine
                  A₁.affineSource A₂.affineSource (S ×ˢ Set.univ) ∧
                ∀ p ∈ A₁.affine '' (S ×ˢ Set.univ),
                  Φ₂.affine p = A₂.affine (Φ₁.affine (A₁.inverse.affine p)) := by
  intro Λ ι κ _ _ S₁ S₂ h hS₁ hS₂ hComp V₁ Tcal₁ V₂ Tcal₂ _ hDual₂
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  have hAt₁ : IsHoloAtlas 5 U₁ O₁ φ₁ := hS₁.1.1.1
  have hAt₂ : IsHoloAtlas 5 U₂ O₂ φ₂ := hS₂.1.1.1
  have hAff₂ : IsAffineLineSubbundle U₂ O₂ φ₂ G₂ Y₂ T₂ := hS₂.1.2.2.2.2.1
  obtain ⟨r₂, _, hr₂Prop⟩ := hDual₂.2.1
  have hfMap : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f := hComp.2.2.2.2.2.1
  have hBcompat := hComp.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro a b z₀ i₁ i₂ j₁ j₂ Φ₁ Φ₂ A₁ A₂ hIn1 hIn2 y₀₁ y₀₂ hy₀₁Φ₁ hy₀₁A₁ hy₀₂A₂ hA₁Φ₂
    hΦ₁ hΦ₂ hA₁ hA₂
  let S₁set : Set P81RayChart := Φ₁.ray.source ∩ A₁.ray.source
  have hS₁open : IsOpen S₁set := Φ₁.ray.open_source.inter A₁.ray.open_source
  let S₂set : Set P81RayChart := S₁set ∩ A₁.ray ⁻¹' Φ₂.ray.source
  have hS₂open : IsOpen S₂set :=
    (A₁.ray.continuousOn.mono Set.inter_subset_right).isOpen_inter_preimage hS₁open Φ₂.ray.open_source
  let S : Set P81RayChart := S₂set ∩ Φ₁.ray ⁻¹' A₂.ray.source
  have hSopen : IsOpen S :=
    (Φ₁.ray.continuousOn.mono fun _ hx => hx.1.1).isOpen_inter_preimage hS₂open A₂.ray.open_source
  have hOv₁ : y₀₁ ∈ O₁ i₁ i₂ ∧ φ₁ i₁ i₂ y₀₁ = y₀₂ := atlasCoord_overlap_o3 hAt₁ hIn1 hIn2
  have hy₀₁S : y₀₁ ∈ S := by
    refine ⟨⟨⟨hy₀₁Φ₁, hy₀₁A₁⟩, ?_⟩, ?_⟩
    · change A₁.ray y₀₁ ∈ Φ₂.ray.source
      rw [(hA₁.2.2.1 y₀₁ hy₀₁A₁).2.2.2.1]
      exact hA₁Φ₂
    · change Φ₁.ray y₀₁ ∈ A₂.ray.source
      rw [(hΦ₁.2.2 y₀₁ hy₀₁Φ₁).2.2.2.1, hOv₁.2]
      exact hy₀₂A₂
  have hRayEq : ∀ y ∈ S, A₂.ray (Φ₁.ray y) = Φ₂.ray (A₁.ray y) := by
    intro y hy
    have hPΦ₁ := hΦ₁.2.2 y hy.1.1.1
    have hPA₁ := hA₁.2.2.1 y hy.1.1.2
    have hPΦ₂ := hΦ₂.2.2 (A₁.ray y) hy.1.2
    have hPA₂ := hA₂.2.2.1 (Φ₁.ray y) hy.2
    have hSame1 : AtlasSame O₁ φ₁ (i₁, y) (i₂, Φ₁.ray y) := ⟨hPΦ₁.1, hPΦ₁.2.2.2.1.symm⟩
    have hSameF : AtlasSame O₂ φ₂ (f (i₁, y)) (f (i₂, Φ₁.ray y)) :=
      hfMap.1 (i₁, y) (i₂, Φ₁.ray y) hPA₁.1 hPA₂.1 hSame1
    have hF1ToJ1 : AtlasSame O₂ φ₂ (f (i₁, y)) (j₁, A₁.ray y) := ⟨hPA₁.2.2.1, hPA₁.2.2.2.1.symm⟩
    have hJ1ToJ2 : AtlasSame O₂ φ₂ (j₁, A₁.ray y) (j₂, Φ₂.ray (A₁.ray y)) :=
      ⟨hPΦ₂.1, hPΦ₂.2.2.2.1.symm⟩
    have hF2ToJ2 : AtlasSame O₂ φ₂ (f (i₂, Φ₁.ray y)) (j₂, Φ₂.ray (A₁.ray y)) :=
      atlasSame_trans_o3 hAt₂ (atlasSame_symm_o3 hAt₂ hSameF)
        (atlasSame_trans_o3 hAt₂ hF1ToJ1 hJ1ToJ2)
    rw [hPA₂.2.2.2.1]
    exact hF2ToJ2.2
  have hRaySq : P81OverlapSquare Φ₁.ray Φ₂.ray A₁.ray A₂.ray A₁.ray.source A₂.ray.source S :=
    ⟨fun _ hy => hy.1.1.1, fun _ hy => hy.1.1.2, fun _ hy => hy.1.2, fun _ hy => hy.2,
      fun y hy => hRayEq y hy⟩
  have hAffEq : ∀ p ∈ S ×ˢ (Set.univ : Set ℂ), A₂.affine (Φ₁.affine p) = Φ₂.affine (A₁.affine p) := by
    rintro ⟨y, τ⟩ ⟨hy, _⟩
    have hPΦ₁ := hΦ₁.2.2 y hy.1.1.1
    have hPA₁ := hA₁.2.2.1 y hy.1.1.2
    have hPΦ₂ := hΦ₂.2.2 (A₁.ray y) hy.1.2
    have hPA₂ := hA₂.2.2.1 (Φ₁.ray y) hy.2
    have hBase : A₂.ray (Φ₁.ray y) = Φ₂.ray (A₁.ray y) := hRayEq y hy
    have hSame1 : AtlasSame O₁ φ₁ (i₁, y) (i₂, Φ₁.ray y) := ⟨hPΦ₁.1, hPΦ₁.2.2.2.1.symm⟩
    have hCompat : B i₂ j₂ (Φ₁.ray y) * G₁ i₁ i₂ y = G₂ j₁ j₂ (A₁.ray y) * B i₁ j₁ y := by
      have hC := hBcompat i₁ i₂ j₁ j₂ y (Φ₁.ray y) hPA₁.1 hPA₂.1 hSame1 hPA₁.2.2.1 hPA₂.2.2.1
      rwa [← hPA₁.2.2.2.1] at hC
    have hTcal₂NZ : Tcal₂ j₂ (Φ₂.ray (A₁.ray y)) ≠ 0 := by
      have hyV₂ : Φ₂.ray (A₁.ray y) ∈ V₂ j₂ := hPΦ₂.2.2.1
      rw [(hr₂Prop j₂ _ hyV₂).2]
      exact smul_ne_zero (hr₂Prop j₂ _ hyV₂).1 (hAff₂.2.1 j₂ _ ((hDual₂.1.1 j₂).2 hyV₂))
    obtain ⟨s, hsNZ⟩ : ∃ s : Fin 6, Tcal₂ j₂ (Φ₂.ray (A₁.ray y)) s ≠ 0 := by
      by_contra h
      apply hTcal₂NZ
      ext k
      by_contra hk
      exact h ⟨k, hk⟩
    have hUnitEq : (A₂.unit (Φ₁.ray y))⁻¹ * (Φ₁.unit y)⁻¹ =
        (Φ₂.unit (A₁.ray y))⁻¹ * (A₁.unit y)⁻¹ := by
      have hVec : ((A₂.unit (Φ₁.ray y))⁻¹ * (Φ₁.unit y)⁻¹) • Tcal₂ j₂ (Φ₂.ray (A₁.ray y)) =
          ((Φ₂.unit (A₁.ray y))⁻¹ * (A₁.unit y)⁻¹) • Tcal₂ j₂ (Φ₂.ray (A₁.ray y)) := by
        calc ((A₂.unit (Φ₁.ray y))⁻¹ * (Φ₁.unit y)⁻¹) • Tcal₂ j₂ (Φ₂.ray (A₁.ray y))
            = (Φ₁.unit y)⁻¹ • ((A₂.unit (Φ₁.ray y))⁻¹ • Tcal₂ j₂ (A₂.ray (Φ₁.ray y))) := by
                rw [hBase, smul_smul, mul_comm]
          _ = (B i₂ j₂ (Φ₁.ray y)).mulVec ((Φ₁.unit y)⁻¹ • Tcal₁ i₂ (Φ₁.ray y)) := by
                rw [Matrix.mulVec_smul, hPA₂.2.2.2.2.2.2.2.2.1]
          _ = (B i₂ j₂ (Φ₁.ray y)).mulVec ((G₁ i₁ i₂ y).mulVec (Tcal₁ i₁ y)) := by
                rw [hPΦ₁.2.2.2.2.2.1]
          _ = (G₂ j₁ j₂ (A₁.ray y)).mulVec ((B i₁ j₁ y).mulVec (Tcal₁ i₁ y)) := by
                rw [Matrix.mulVec_mulVec, hCompat, ← Matrix.mulVec_mulVec]
          _ = (A₁.unit y)⁻¹ • ((G₂ j₁ j₂ (A₁.ray y)).mulVec (Tcal₂ j₁ (A₁.ray y))) := by
                rw [hPA₁.2.2.2.2.2.2.2.2.1, Matrix.mulVec_smul]
          _ = ((Φ₂.unit (A₁.ray y))⁻¹ * (A₁.unit y)⁻¹) • Tcal₂ j₂ (Φ₂.ray (A₁.ray y)) := by
                rw [hPΦ₂.2.2.2.2.2.1, smul_smul, mul_comm]
      have hAtS := congrFun hVec s
      simp only [Pi.smul_apply, smul_eq_mul] at hAtS
      exact mul_right_cancel₀ hsNZ hAtS
    have hShiftEq : (A₂.unit (Φ₁.ray y))⁻¹ * Φ₁.shift y + A₂.shift (Φ₁.ray y) =
        (Φ₂.unit (A₁.ray y))⁻¹ * A₁.shift y + Φ₂.shift (A₁.ray y) := by
      have hVec : Y₂ j₂ (Φ₂.ray (A₁.ray y)) +
            ((A₂.unit (Φ₁.ray y))⁻¹ * Φ₁.shift y + A₂.shift (Φ₁.ray y)) •
              Tcal₂ j₂ (Φ₂.ray (A₁.ray y)) =
          Y₂ j₂ (Φ₂.ray (A₁.ray y)) +
            ((Φ₂.unit (A₁.ray y))⁻¹ * A₁.shift y + Φ₂.shift (A₁.ray y)) •
              Tcal₂ j₂ (Φ₂.ray (A₁.ray y)) := by
        calc Y₂ j₂ (Φ₂.ray (A₁.ray y)) +
              ((A₂.unit (Φ₁.ray y))⁻¹ * Φ₁.shift y + A₂.shift (Φ₁.ray y)) •
                Tcal₂ j₂ (Φ₂.ray (A₁.ray y))
            = (Y₂ j₂ (A₂.ray (Φ₁.ray y)) + A₂.shift (Φ₁.ray y) • Tcal₂ j₂ (A₂.ray (Φ₁.ray y))) +
                Φ₁.shift y • ((A₂.unit (Φ₁.ray y))⁻¹ • Tcal₂ j₂ (A₂.ray (Φ₁.ray y))) := by
                rw [hBase, smul_smul, add_assoc, ← add_smul]
                congr 2
                ring
          _ = (B i₂ j₂ (Φ₁.ray y)).mulVec (Y₁ i₂ (Φ₁.ray y) + Φ₁.shift y • Tcal₁ i₂ (Φ₁.ray y)) := by
                rw [Matrix.mulVec_add, Matrix.mulVec_smul, hPA₂.2.2.2.2.2.2.2.2.2,
                  hPA₂.2.2.2.2.2.2.2.2.1]
          _ = (B i₂ j₂ (Φ₁.ray y)).mulVec ((G₁ i₁ i₂ y).mulVec (Y₁ i₁ y)) := by
                rw [hPΦ₁.2.2.2.2.2.2]
          _ = (G₂ j₁ j₂ (A₁.ray y)).mulVec ((B i₁ j₁ y).mulVec (Y₁ i₁ y)) := by
                rw [Matrix.mulVec_mulVec, hCompat, ← Matrix.mulVec_mulVec]
          _ = (G₂ j₁ j₂ (A₁.ray y)).mulVec (Y₂ j₁ (A₁.ray y) + A₁.shift y • Tcal₂ j₁ (A₁.ray y)) := by
                rw [hPA₁.2.2.2.2.2.2.2.2.2]
          _ = (Y₂ j₂ (Φ₂.ray (A₁.ray y)) + Φ₂.shift (A₁.ray y) • Tcal₂ j₂ (Φ₂.ray (A₁.ray y))) +
                A₁.shift y • ((Φ₂.unit (A₁.ray y))⁻¹ • Tcal₂ j₂ (Φ₂.ray (A₁.ray y))) := by
                rw [Matrix.mulVec_add, Matrix.mulVec_smul, hPΦ₂.2.2.2.2.2.2, hPΦ₂.2.2.2.2.2.1]
          _ = Y₂ j₂ (Φ₂.ray (A₁.ray y)) +
              ((Φ₂.unit (A₁.ray y))⁻¹ * A₁.shift y + Φ₂.shift (A₁.ray y)) •
                Tcal₂ j₂ (Φ₂.ray (A₁.ray y)) := by
                rw [smul_smul, add_assoc, ← add_smul]
                congr 2
                ring
      have hAtS := congrFun (add_left_cancel hVec) s
      simp only [Pi.smul_apply, smul_eq_mul] at hAtS
      exact mul_right_cancel₀ hsNZ hAtS
    apply Prod.ext
    · exact hBase
    · change (A₂.unit (Φ₁.ray y))⁻¹ * ((Φ₁.unit y)⁻¹ * τ + Φ₁.shift y) + A₂.shift (Φ₁.ray y) =
        (Φ₂.unit (A₁.ray y))⁻¹ * ((A₁.unit y)⁻¹ * τ + A₁.shift y) + Φ₂.shift (A₁.ray y)
      calc (A₂.unit (Φ₁.ray y))⁻¹ * ((Φ₁.unit y)⁻¹ * τ + Φ₁.shift y) + A₂.shift (Φ₁.ray y)
          = ((A₂.unit (Φ₁.ray y))⁻¹ * (Φ₁.unit y)⁻¹) * τ +
              ((A₂.unit (Φ₁.ray y))⁻¹ * Φ₁.shift y + A₂.shift (Φ₁.ray y)) := by ring
        _ = ((Φ₂.unit (A₁.ray y))⁻¹ * (A₁.unit y)⁻¹) * τ +
              ((Φ₂.unit (A₁.ray y))⁻¹ * A₁.shift y + Φ₂.shift (A₁.ray y)) := by
              rw [hUnitEq, hShiftEq]
        _ = (Φ₂.unit (A₁.ray y))⁻¹ * ((A₁.unit y)⁻¹ * τ + A₁.shift y) + Φ₂.shift (A₁.ray y) := by
              ring
  let Φ₁Aff := affineHomeo_o3 hCoh Φ₁ (α₁ i₁) (α₁ i₂) hΦ₁.1 hΦ₁.2.1
  let Φ₂Aff := affineHomeo_o3 hCoh Φ₂ (α₂ j₁) (α₂ j₂) hΦ₂.1 hΦ₂.2.1
  refine ⟨S, Φ₁Aff, Φ₂Aff, hSopen, hy₀₁S, rfl, fun _ => rfl, rfl, fun _ => rfl, hRaySq, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [A₁.ray.left_inv hy.1.1.2]
    exact (hRayEq y hy).symm
  · refine ⟨fun p hp => ⟨hp.1.1.1.1, Set.mem_univ _⟩, fun p hp => ⟨hp.1.1.1.2, Set.mem_univ _⟩,
      fun p hp => ⟨hp.1.1.2, Set.mem_univ _⟩, fun p hp => ⟨hp.1.2, Set.mem_univ _⟩,
      fun p hp => hAffEq p hp⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hLeft := (hCoh.2.1 A₁ (α₁ i₁) (α₂ j₁) hA₁.1).2.2.2.2.1 ⟨hp.1.1.1.2, Set.mem_univ _⟩
    change A₁.inverse.affine (A₁.affine p) = p at hLeft
    rw [hLeft]
    exact (hAffEq p hp).symm

/-! ### Part 5: Clause (3a) — Composition coherence -/

private theorem prop81_clause3a_comp_o3
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hContactSc : T_4_3_ray_contact_scalars)
    (hKodInj : T_4_3_projective_kodaira_injective)
    (hCoh : T_8_1_source_comparison_coherence) :
    ∀ (Λ : ℂ) (ι κ μ : Type), Fintype ι → Fintype κ → Fintype μ →
      ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ) (S₃ : RayTuple μ)
        (h₁₂ : RayHom ι κ) (h₂₃ : RayHom κ μ) (h₁₃ : RayHom ι μ),
        IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ → IsRayObjectT Λ S₃ →
        IsRayComparisonT S₁ S₂ h₁₂ → IsRayComparisonT S₂ S₃ h₂₃ → IsRayComparisonT S₁ S₃ h₁₃ →
        (fun x => RayHom.base h₂₃ (RayHom.base h₁₂ x)) =ᶠ[𝓝 (0 : MPt)] RayHom.base h₁₃ →
        ∀ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (V₃ : μ → Set (Fin 5 → ℂ)) (Tcal₃ : μ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
          IsContactDualTranslation S₁ V₁ Tcal₁ →
          IsContactDualTranslation S₂ V₂ Tcal₂ →
          IsContactDualTranslation S₃ V₃ Tcal₃ →
          match S₁ with
          | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
            ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ : ι) (i₂ : κ) (i₃ : μ)
              (A₁₂ A₂₃ A₁₃ : P81SourceComparison),
              AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ →
              let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
              y₀ ∈ A₁₂.ray.source → A₁₂.ray y₀ ∈ A₂₃.ray.source → y₀ ∈ A₁₃.ray.source →
              IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i₁ i₂ A₁₂ →
              IsProp81ChartComparison S₂ S₃ V₂ Tcal₂ V₃ Tcal₃ h₂₃ i₂ i₃ A₂₃ →
              IsProp81ChartComparison S₁ S₃ V₁ Tcal₁ V₃ Tcal₃ h₁₃ i₁ i₃ A₁₃ →
              ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
                U ⊆ (A₁₂.comp A₂₃).ray.source ∧ U ⊆ A₁₃.ray.source ∧
                Set.EqOn (A₁₂.comp A₂₃).ray A₁₃.ray U ∧
                Set.EqOn (A₁₂.comp A₂₃).unit A₁₃.unit U ∧
                Set.EqOn (A₁₂.comp A₂₃).shift A₁₃.shift U ∧
                Set.EqOn (A₁₂.comp A₂₃).affine A₁₃.affine (U ×ˢ Set.univ) := by
  intro Λ ι κ μ hι _ _ S₁ S₂ S₃ h₁₂ h₂₃ h₁₃ hS₁ hS₂ hS₃ hC₁₂ hC₂₃ hC₁₃ hBaseEq
    V₁ Tcal₁ V₂ Tcal₂ V₃ Tcal₃ hDual₁ hDual₂ hDual₃
  have hCov₁ := hCal.1 Λ ι hι S₁ hS₁
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases S₃ with ⟨U₃, O₃, φ₃, α₃, c₃, Q₃, G₃, H₃, I₃, Y₃, T₃⟩
  rcases h₁₂ with ⟨ψ₁₂, V₁₂, V₁₂', f₁₂, f₁₂', B₁₂⟩
  rcases h₂₃ with ⟨ψ₂₃, V₂₃, V₂₃', f₂₃, f₂₃', B₂₃⟩
  rcases h₁₃ with ⟨ψ₁₃, V₁₃, V₁₃', f₁₃, f₁₃', B₁₃⟩
  have hA₁ : IsHoloAtlas 5 U₁ O₁ φ₁ := hS₁.1.1.1
  have hCt₁ : IsHoloContact U₁ O₁ φ₁ α₁ c₁ := hS₁.1.1.2.1
  have hA₂ : IsHoloAtlas 5 U₂ O₂ φ₂ := hS₂.1.1.1
  have hCt₂ : IsHoloContact U₂ O₂ φ₂ α₂ c₂ := hS₂.1.1.2.1
  have hA₃ : IsHoloAtlas 5 U₃ O₃ φ₃ := hS₃.1.1.1
  have hCt₃ : IsHoloContact U₃ O₃ φ₃ α₃ c₃ := hS₃.1.1.2.1
  obtain ⟨r₁, _, hr₁Prop⟩ := hDual₁.2.1
  obtain ⟨r₂, _, hr₂Prop⟩ := hDual₂.2.1
  obtain ⟨r₃, _, hr₃Prop⟩ := hDual₃.2.1
  obtain ⟨E₁, A₁, ιI₁, ξ₁, Hm₁, hFr₁Both, _⟩ := hS₁.2.1
  obtain ⟨E₂, A₂, ιI₂, ξ₂, Hm₂, hFr₂Both, _⟩ := hS₂.2.1
  obtain ⟨E₃, A₃, ιI₃, ξ₃, Hm₃, hFr₃Both, _⟩ := hS₃.2.1
  have hFr₁ : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₁ φ₁ Q₁ G₁ H₁ I₁ Y₁ T₁ E₁ A₁ ιI₁ ξ₁ Hm₁ x := by
    filter_upwards [hFr₁Both] with x hx; exact hx.1
  have hFr₂ : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₂ φ₂ Q₂ G₂ H₂ I₂ Y₂ T₂ E₂ A₂ ιI₂ ξ₂ Hm₂ x := by
    filter_upwards [hFr₂Both] with x hx; exact hx.1
  have hFr₃ : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₃ φ₃ Q₃ G₃ H₃ I₃ Y₃ T₃ E₃ A₃ ιI₃ ξ₃ Hm₃ x := by
    filter_upwards [hFr₃Both] with x hx; exact hx.1
  intro a b z₀ i₁ i₂ i₃ A₁₂ A₂₃ A₁₃ hIn1 y₀ hy₀12 hA12In23 hy₀13 hA12 hA23 hA13
  obtain ⟨d₁₂, _, hd₁₂Prop, _⟩ := (hContactSc ι κ U₁ O₁ φ₁ α₁ c₁ U₂ O₂ φ₂ α₂ c₂ V₁₂ f₁₂
    hA₁ hCt₁ hA₂ hCt₂ hC₁₂.2.2.2.1.1 hC₁₂.2.2.2.2.2.1 hC₁₂.2.2.2.2.2.2.2.2.2.1 i₁ i₂).2
  obtain ⟨d₂₃, _, hd₂₃Prop, _⟩ := (hContactSc κ μ U₂ O₂ φ₂ α₂ c₂ U₃ O₃ φ₃ α₃ c₃ V₂₃ f₂₃
    hA₂ hCt₂ hA₃ hCt₃ hC₂₃.2.2.2.1.1 hC₂₃.2.2.2.2.2.1 hC₂₃.2.2.2.2.2.2.2.2.2.1 i₂ i₃).2
  obtain ⟨d₁₃, _, hd₁₃Prop, _⟩ := (hContactSc ι μ U₁ O₁ φ₁ α₁ c₁ U₃ O₃ φ₃ α₃ c₃ V₁₃ f₁₃
    hA₁ hCt₁ hA₃ hCt₃ hC₁₃.2.2.2.1.1 hC₁₃.2.2.2.2.2.1 hC₁₃.2.2.2.2.2.2.2.2.2.1 i₁ i₃).2
  have hPull12 := hPull.2 Λ ι κ _ _ _ hS₁ hS₂ hC₁₂ E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hFr₁ hFr₂
    i₁ i₂ d₁₂ (fun y hy1 hy2 => hd₁₂Prop y ⟨hy1, hy2⟩)
  have hPull23 := hPull.2 Λ κ μ _ _ _ hS₂ hS₃ hC₂₃ E₂ A₂ ιI₂ ξ₂ Hm₂ E₃ A₃ ιI₃ ξ₃ Hm₃ hFr₂ hFr₃
    i₂ i₃ d₂₃ (fun y hy1 hy2 => hd₂₃Prop y ⟨hy1, hy2⟩)
  have hPull13 := hPull.2 Λ ι μ _ _ _ hS₁ hS₃ hC₁₃ E₁ A₁ ιI₁ ξ₁ Hm₁ E₃ A₃ ιI₃ ξ₃ Hm₃ hFr₁ hFr₃
    i₁ i₃ d₁₃ (fun y hy1 hy2 => hd₁₃Prop y ⟨hy1, hy2⟩)
  have hψ12Cont : ContinuousAt ψ₁₂ 0 := hC₁₂.1.continuousAt
  have hψ13Cont : ContinuousAt ψ₁₃ 0 := hC₁₃.1.continuousAt
  have hPull23Pull := hψ12Cont.eventually (by rw [hC₁₂.2.1]; exact hPull23)
  have hFr₂Pull := hψ12Cont.eventually (by rw [hC₁₂.2.1]; exact hFr₂)
  have hFr₃Pull := hψ13Cont.eventually (by rw [hC₁₃.2.1]; exact hFr₃)
  have hSky₃Pull := hψ13Cont.eventually (by rw [hC₁₃.2.1]; exact hS₃.1.1.2.2.2)
  have hAff12Ev := hA12.2.2.2 E₁ A₁ ιI₁ ξ₁ Hm₁ E₂ A₂ ιI₂ ξ₂ Hm₂ hFr₁ hFr₂
  have hAff23Ev := hψ12Cont.eventually (by rw [hC₁₂.2.1]; exact hA23.2.2.2 E₂ A₂ ιI₂ ξ₂ Hm₂ E₃ A₃ ιI₃ ξ₃ Hm₃ hFr₂ hFr₃)
  have hAff13Ev := hA13.2.2.2 E₁ A₁ ιI₁ ξ₁ Hm₁ E₃ A₃ ιI₃ ξ₃ Hm₃ hFr₁ hFr₃
  have hSurj13 := fderiv_surjective_near_zero_o3 hC₁₃.1 hC₁₃.2.2.1
  have hChainEv : ∀ᶠ x in 𝓝 (0 : MPt),
      ψ₂₃ (ψ₁₂ x) = ψ₁₃ x ∧
      ∀ v : MPt, fderiv ℂ ψ₂₃ (ψ₁₂ x) (fderiv ℂ ψ₁₂ x v) = fderiv ℂ ψ₁₃ x v := by
    have hD12 : ∀ᶠ x in 𝓝 (0 : MPt), DifferentiableAt ℂ ψ₁₂ x := by
      filter_upwards [hC₁₂.1.eventually_analyticAt] with x hx; exact hx.differentiableAt
    have hD23 : ∀ᶠ x in 𝓝 (0 : MPt), DifferentiableAt ℂ ψ₂₃ (ψ₁₂ x) := by
      filter_upwards [hψ12Cont.eventually (by rw [hC₁₂.2.1]; exact hC₂₃.1.eventually_analyticAt)]
        with x hx
      exact hx.differentiableAt
    filter_upwards [hBaseEq.eventually_nhds, hD12, hD23] with x hxEq h12D h23D
    refine ⟨hxEq.self_of_nhds, fun v => ?_⟩
    have hF1 : fderiv ℂ (ψ₂₃ ∘ ψ₁₂) x = fderiv ℂ ψ₁₃ x := Filter.EventuallyEq.fderiv_eq hxEq
    have hF2 : fderiv ℂ (ψ₂₃ ∘ ψ₁₂) x = (fderiv ℂ ψ₂₃ (ψ₁₂ x)).comp (fderiv ℂ ψ₁₂ x) :=
      fderiv_comp x h23D h12D
    have hEq := congrArg (fun L : MPt →L[ℂ] MPt => L v) (hF2.symm.trans hF1)
    exact hEq
  let W₀ : Set MPt := {x |
    IsRayFrameAt O₁ φ₁ Q₁ G₁ H₁ I₁ Y₁ T₁ E₁ A₁ ιI₁ ξ₁ Hm₁ x ∧
    IsRayFrameAt O₂ φ₂ Q₂ G₂ H₂ I₂ Y₂ T₂ E₂ A₂ ιI₂ ξ₂ Hm₂ (ψ₁₂ x) ∧
    IsRayFrameAt O₃ φ₃ Q₃ G₃ H₃ I₃ Y₃ T₃ E₃ A₃ ιI₃ ξ₃ Hm₃ (ψ₁₃ x) ∧
    IsSkyAt O₃ φ₃ α₃ c₃ Q₃ (ψ₁₃ x) ∧
    Function.Surjective (fderiv ℂ ψ₁₃ x) ∧
    (ψ₂₃ (ψ₁₂ x) = ψ₁₃ x ∧ ∀ v : MPt, fderiv ℂ ψ₂₃ (ψ₁₂ x) (fderiv ℂ ψ₁₂ x v) = fderiv ℂ ψ₁₃ x v) ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O₁ (Q₁ x a' b' z') i₁ →
      atlasCoord φ₁ (Q₁ x a' b' z') i₁ ∈ V₁₂ i₁ →
      AtlasInChart O₂ (f₁₂ (i₁, atlasCoord φ₁ (Q₁ x a' b' z') i₁)) i₂ →
      ∃ (a'' b'' : Bool) (z'' : ℂ × ℂ),
        AtlasSame O₂ φ₂ (f₁₂ (i₁, atlasCoord φ₁ (Q₁ x a' b' z') i₁)) (Q₂ (ψ₁₂ x) a'' b'' z'') ∧
        AtlasInChart O₂ (Q₂ (ψ₁₂ x) a'' b'' z'') i₂ ∧
        (B₁₂ i₁ i₂ (atlasCoord φ₁ (Q₁ x a' b' z') i₁)).mulVec (∑ k, ξ₁ x k • E₁ x k a' b' z' i₁) =
          (∑ k, ξ₂ (ψ₁₂ x) k • E₂ (ψ₁₂ x) k a'' b'' z'' i₂) ∧
        (∀ v : MPt,
          (B₁₂ i₁ i₂ (atlasCoord φ₁ (Q₁ x a' b' z') i₁)).mulVec
              (∑ k, rayTheta A₁ ξ₁ x v k • E₁ x k a' b' z' i₁) =
            (∑ k, rayTheta A₂ ξ₂ (ψ₁₂ x) (fderiv ℂ ψ₁₂ x v) k • E₂ (ψ₁₂ x) k a'' b'' z'' i₂)) ∧
        ∀ v : MPt,
          skyKod φ₂ α₂ Q₂ (ψ₁₂ x) (fderiv ℂ ψ₁₂ x v) a'' b'' z'' i₂ =
            d₁₂ (atlasCoord φ₁ (Q₁ x a' b' z') i₁) * skyKod φ₁ α₁ Q₁ x v a' b' z' i₁) ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O₂ (Q₂ (ψ₁₂ x) a' b' z') i₂ →
      atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂ ∈ V₂₃ i₂ →
      AtlasInChart O₃ (f₂₃ (i₂, atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂)) i₃ →
      ∃ (a'' b'' : Bool) (z'' : ℂ × ℂ),
        AtlasSame O₃ φ₃ (f₂₃ (i₂, atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂))
          (Q₃ (ψ₂₃ (ψ₁₂ x)) a'' b'' z'') ∧
        AtlasInChart O₃ (Q₃ (ψ₂₃ (ψ₁₂ x)) a'' b'' z'') i₃ ∧
        (B₂₃ i₂ i₃ (atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂)).mulVec
            (∑ k, ξ₂ (ψ₁₂ x) k • E₂ (ψ₁₂ x) k a' b' z' i₂) =
          (∑ k, ξ₃ (ψ₂₃ (ψ₁₂ x)) k • E₃ (ψ₂₃ (ψ₁₂ x)) k a'' b'' z'' i₃) ∧
        (∀ v : MPt,
          (B₂₃ i₂ i₃ (atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂)).mulVec
              (∑ k, rayTheta A₂ ξ₂ (ψ₁₂ x) v k • E₂ (ψ₁₂ x) k a' b' z' i₂) =
            (∑ k, rayTheta A₃ ξ₃ (ψ₂₃ (ψ₁₂ x)) (fderiv ℂ ψ₂₃ (ψ₁₂ x) v) k •
              E₃ (ψ₂₃ (ψ₁₂ x)) k a'' b'' z'' i₃)) ∧
        ∀ v : MPt,
          skyKod φ₃ α₃ Q₃ (ψ₂₃ (ψ₁₂ x)) (fderiv ℂ ψ₂₃ (ψ₁₂ x) v) a'' b'' z'' i₃ =
            d₂₃ (atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂) *
              skyKod φ₂ α₂ Q₂ (ψ₁₂ x) v a' b' z' i₂) ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O₁ (Q₁ x a' b' z') i₁ →
      atlasCoord φ₁ (Q₁ x a' b' z') i₁ ∈ V₁₃ i₁ →
      AtlasInChart O₃ (f₁₃ (i₁, atlasCoord φ₁ (Q₁ x a' b' z') i₁)) i₃ →
      ∃ (a'' b'' : Bool) (z'' : ℂ × ℂ),
        AtlasSame O₃ φ₃ (f₁₃ (i₁, atlasCoord φ₁ (Q₁ x a' b' z') i₁)) (Q₃ (ψ₁₃ x) a'' b'' z'') ∧
        AtlasInChart O₃ (Q₃ (ψ₁₃ x) a'' b'' z'') i₃ ∧
        (B₁₃ i₁ i₃ (atlasCoord φ₁ (Q₁ x a' b' z') i₁)).mulVec (∑ k, ξ₁ x k • E₁ x k a' b' z' i₁) =
          (∑ k, ξ₃ (ψ₁₃ x) k • E₃ (ψ₁₃ x) k a'' b'' z'' i₃) ∧
        (∀ v : MPt,
          (B₁₃ i₁ i₃ (atlasCoord φ₁ (Q₁ x a' b' z') i₁)).mulVec
              (∑ k, rayTheta A₁ ξ₁ x v k • E₁ x k a' b' z' i₁) =
            (∑ k, rayTheta A₃ ξ₃ (ψ₁₃ x) (fderiv ℂ ψ₁₃ x v) k • E₃ (ψ₁₃ x) k a'' b'' z'' i₃)) ∧
        ∀ v : MPt,
          skyKod φ₃ α₃ Q₃ (ψ₁₃ x) (fderiv ℂ ψ₁₃ x v) a'' b'' z'' i₃ =
            d₁₃ (atlasCoord φ₁ (Q₁ x a' b' z') i₁) * skyKod φ₁ α₁ Q₁ x v a' b' z' i₁) ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O₁ (Q₁ x a' b' z') i₁ →
      atlasCoord φ₁ (Q₁ x a' b' z') i₁ ∈ A₁₂.ray.source →
      ∃ (a'' b'' : Bool) (z'' : ℂ × ℂ),
        AtlasSame O₂ φ₂ (f₁₂ (i₁, atlasCoord φ₁ (Q₁ x a' b' z') i₁)) (Q₂ (ψ₁₂ x) a'' b'' z'') ∧
        AtlasInChart O₂ (Q₂ (ψ₁₂ x) a'' b'' z'') i₂ ∧
        ∀ τ₁ τ₂ : ℂ,
          (∑ k, ξ₁ x k • E₁ x k a' b' z' i₁) =
            Y₁ i₁ (atlasCoord φ₁ (Q₁ x a' b' z') i₁) + τ₁ • Tcal₁ i₁ (atlasCoord φ₁ (Q₁ x a' b' z') i₁) →
          (∑ k, ξ₂ (ψ₁₂ x) k • E₂ (ψ₁₂ x) k a'' b'' z'' i₂) =
            Y₂ i₂ (A₁₂.ray (atlasCoord φ₁ (Q₁ x a' b' z') i₁)) +
              τ₂ • Tcal₂ i₂ (A₁₂.ray (atlasCoord φ₁ (Q₁ x a' b' z') i₁)) →
          A₁₂.affine (atlasCoord φ₁ (Q₁ x a' b' z') i₁, τ₁) =
            (A₁₂.ray (atlasCoord φ₁ (Q₁ x a' b' z') i₁), τ₂)) ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O₂ (Q₂ (ψ₁₂ x) a' b' z') i₂ →
      atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂ ∈ A₂₃.ray.source →
      ∃ (a'' b'' : Bool) (z'' : ℂ × ℂ),
        AtlasSame O₃ φ₃ (f₂₃ (i₂, atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂))
          (Q₃ (ψ₂₃ (ψ₁₂ x)) a'' b'' z'') ∧
        AtlasInChart O₃ (Q₃ (ψ₂₃ (ψ₁₂ x)) a'' b'' z'') i₃ ∧
        ∀ τ₂ τ₃ : ℂ,
          (∑ k, ξ₂ (ψ₁₂ x) k • E₂ (ψ₁₂ x) k a' b' z' i₂) =
            Y₂ i₂ (atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂) +
              τ₂ • Tcal₂ i₂ (atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂) →
          (∑ k, ξ₃ (ψ₂₃ (ψ₁₂ x)) k • E₃ (ψ₂₃ (ψ₁₂ x)) k a'' b'' z'' i₃) =
            Y₃ i₃ (A₂₃.ray (atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂)) +
              τ₃ • Tcal₃ i₃ (A₂₃.ray (atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂)) →
          A₂₃.affine (atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂, τ₂) =
            (A₂₃.ray (atlasCoord φ₂ (Q₂ (ψ₁₂ x) a' b' z') i₂), τ₃)) ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O₁ (Q₁ x a' b' z') i₁ →
      atlasCoord φ₁ (Q₁ x a' b' z') i₁ ∈ A₁₃.ray.source →
      ∃ (a'' b'' : Bool) (z'' : ℂ × ℂ),
        AtlasSame O₃ φ₃ (f₁₃ (i₁, atlasCoord φ₁ (Q₁ x a' b' z') i₁)) (Q₃ (ψ₁₃ x) a'' b'' z'') ∧
        AtlasInChart O₃ (Q₃ (ψ₁₃ x) a'' b'' z'') i₃ ∧
        ∀ τ₁ τ₃ : ℂ,
          (∑ k, ξ₁ x k • E₁ x k a' b' z' i₁) =
            Y₁ i₁ (atlasCoord φ₁ (Q₁ x a' b' z') i₁) + τ₁ • Tcal₁ i₁ (atlasCoord φ₁ (Q₁ x a' b' z') i₁) →
          (∑ k, ξ₃ (ψ₁₃ x) k • E₃ (ψ₁₃ x) k a'' b'' z'' i₃) =
            Y₃ i₃ (A₁₃.ray (atlasCoord φ₁ (Q₁ x a' b' z') i₁)) +
              τ₃ • Tcal₃ i₃ (A₁₃.ray (atlasCoord φ₁ (Q₁ x a' b' z') i₁)) →
          A₁₃.affine (atlasCoord φ₁ (Q₁ x a' b' z') i₁, τ₁) =
            (A₁₃.ray (atlasCoord φ₁ (Q₁ x a' b' z') i₁), τ₃))}
  have hW₀ : W₀ ∈ 𝓝 (0 : MPt) := by
    filter_upwards [hFr₁, hFr₂Pull, hFr₃Pull, hSky₃Pull, hSurj13, hChainEv, hPull12, hPull23Pull,
      hPull13, hAff12Ev, hAff23Ev, hAff13Ev]
      with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  let C := A₁₂.comp A₂₃
  have hCohComp := hCoh.1 A₁₂ A₂₃ (α₁ i₁) (α₂ i₂) (α₃ i₃) hA12.1 hA23.1
  have hy₀C : y₀ ∈ C.ray.source := ⟨hy₀12, hA12In23⟩
  have hCovY := hCov₁ a b z₀ i₁ hIn1 W₀ hW₀
  have hAllEv : ∀ᶠ y in 𝓝 y₀,
      y ∈ C.ray.source ∧ y ∈ A₁₃.ray.source ∧
      ∃ x ∈ W₀, ∃ z : ℂ × ℂ, AtlasInChart O₁ (Q₁ x a b z) i₁ ∧ atlasCoord φ₁ (Q₁ x a b z) i₁ = y := by
    filter_upwards [C.ray.open_source.mem_nhds hy₀C, A₁₃.ray.open_source.mem_nhds hy₀13, hCovY]
      with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨U, hUsub, hUopen, hy₀U⟩ := _root_.mem_nhds_iff.mp hAllEv
  have hUsubC : U ⊆ C.ray.source := fun y hy => (hUsub hy).1
  have hUsub13 : U ⊆ A₁₃.ray.source := fun y hy => (hUsub hy).2.1
  have hRayAndHit : ∀ y ∈ U,
      C.ray y = A₁₃.ray y ∧ ∃ τ₁ : ℂ, C.affine (y, τ₁) = A₁₃.affine (y, τ₁) := by
    intro y hy
    obtain ⟨hyC, hy13, x, hxW₀, z, hInX, hCoordX⟩ := hUsub hy
    obtain ⟨hFr₁X, hFr₂X, hFr₃X, hSky₃X, hSurjX, ⟨hψEq, hDψEq⟩, hP12, hP23, hP13,
      hAf12, hAf23, hAf13⟩ := hxW₀
    have hPt12 := hA12.2.2.1 y hyC.1
    have hPt23 := hA23.2.2.1 (A₁₂.ray y) hyC.2
    have hPt13 := hA13.2.2.1 y hy13
    obtain ⟨a₂, b₂, z₂, hSame12, hIn2, _, _, hKod12⟩ :=
      hP12 a b z hInX (by rw [hCoordX]; exact hPt12.1) (by rw [hCoordX]; exact hPt12.2.2.1)
    rw [hCoordX] at hSame12 hKod12
    have hCoord2 : atlasCoord φ₂ (Q₂ (ψ₁₂ x) a₂ b₂ z₂) i₂ = A₁₂.ray y := by
      rw [hPt12.2.2.2.1]
      exact (atlasInChart_of_atlasSame_o3 hA₂ hSame12 hIn2).2.symm
    obtain ⟨a₃, b₃, z₃, hSame23, hIn3, _, _, hKod23⟩ :=
      hP23 a₂ b₂ z₂ hIn2 (by rw [hCoord2]; exact hPt23.1) (by rw [hCoord2]; exact hPt23.2.2.1)
    rw [hCoord2] at hSame23 hKod23
    obtain ⟨a₃', b₃', z₃', hSame13, hIn3', _, _, hKod13⟩ :=
      hP13 a b z hInX (by rw [hCoordX]; exact hPt13.1) (by rw [hCoordX]; exact hPt13.2.2.1)
    rw [hCoordX] at hSame13 hKod13
    have hIn3_13 : AtlasInChart O₃ (Q₃ (ψ₁₃ x) a₃ b₃ z₃) i₃ := by rwa [← hψEq]
    have hSame23_13 : AtlasSame O₃ φ₃ (f₂₃ (i₂, A₁₂.ray y)) (Q₃ (ψ₁₃ x) a₃ b₃ z₃) := by
      rwa [← hψEq]
    have hd13NZ : d₁₃ y ≠ 0 := (hd₁₃Prop y ⟨hPt13.1, hPt13.2.2.1⟩).1
    have hKodRatio : ∀ w : MPt,
        skyKod φ₃ α₃ Q₃ (ψ₁₃ x) w a₃ b₃ z₃ i₃ =
          (d₂₃ (A₁₂.ray y) * d₁₂ y * (d₁₃ y)⁻¹) * skyKod φ₃ α₃ Q₃ (ψ₁₃ x) w a₃' b₃' z₃' i₃ := by
      intro w
      obtain ⟨v, rfl⟩ := hSurjX w
      have hL : skyKod φ₃ α₃ Q₃ (ψ₁₃ x) (fderiv ℂ ψ₁₃ x v) a₃ b₃ z₃ i₃ =
          d₂₃ (A₁₂.ray y) * d₁₂ y * skyKod φ₁ α₁ Q₁ x v a b z i₁ := by
        rw [← hDψEq v, ← hψEq, hKod23 (fderiv ℂ ψ₁₂ x v), hKod12 v, mul_assoc]
      rw [hL, hKod13 v, ← mul_assoc, mul_assoc (d₂₃ (A₁₂.ray y) * d₁₂ y), inv_mul_cancel₀ hd13NZ,
        mul_one]
    have hSameQ3 : AtlasSame O₃ φ₃ (Q₃ (ψ₁₃ x) a₃ b₃ z₃) (Q₃ (ψ₁₃ x) a₃' b₃' z₃') :=
      hKodInj μ O₃ φ₃ α₃ c₃ Q₃ (ψ₁₃ x) hSky₃X a₃ b₃ z₃ a₃' b₃' z₃' i₃ i₃ hIn3_13 hIn3'
        (d₂₃ (A₁₂.ray y) * d₁₂ y * (d₁₃ y)⁻¹) hKodRatio
    have hCoord3Eq : atlasCoord φ₃ (Q₃ (ψ₁₃ x) a₃ b₃ z₃) i₃ =
        atlasCoord φ₃ (Q₃ (ψ₁₃ x) a₃' b₃' z₃') i₃ :=
      (atlasInChart_of_atlasSame_o3 hA₃ hSameQ3 hIn3').2
    have hRayEqY : C.ray y = A₁₃.ray y := by
      change A₂₃.ray (A₁₂.ray y) = A₁₃.ray y
      rw [hPt23.2.2.2.1, hPt13.2.2.2.1]
      have h1 := (atlasInChart_of_atlasSame_o3 hA₃ hSame23_13 hIn3_13).2
      have h2 := (atlasInChart_of_atlasSame_o3 hA₃ hSame13 hIn3').2
      rw [h1, hCoord3Eq, ← h2]
    refine ⟨hRayEqY, ?_⟩
    obtain ⟨a₂a, b₂a, z₂a, hSame12a, hIn2a, hAf12a⟩ :=
      hAf12 a b z hInX (by rw [hCoordX]; exact hyC.1)
    rw [hCoordX] at hSame12a hAf12a
    have hCoord2a : atlasCoord φ₂ (Q₂ (ψ₁₂ x) a₂a b₂a z₂a) i₂ = A₁₂.ray y := by
      rw [hPt12.2.2.2.1]
      exact (atlasInChart_of_atlasSame_o3 hA₂ hSame12a hIn2a).2.symm
    obtain ⟨a₃a, b₃a, z₃a, hSame23a, hIn3a, hAf23a⟩ :=
      hAf23 a₂a b₂a z₂a hIn2a (by rw [hCoord2a]; exact hyC.2)
    rw [hCoord2a] at hSame23a hAf23a
    obtain ⟨a₃b, b₃b, z₃b, hSame13b, hIn3b, hAf13b⟩ :=
      hAf13 a b z hInX (by rw [hCoordX]; exact hy13)
    rw [hCoordX] at hSame13b hAf13b
    have hIn3a_13 : AtlasInChart O₃ (Q₃ (ψ₁₃ x) a₃a b₃a z₃a) i₃ := by rwa [← hψEq]
    have hSame23a_13 : AtlasSame O₃ φ₃ (f₂₃ (i₂, A₁₂.ray y)) (Q₃ (ψ₁₃ x) a₃a b₃a z₃a) := by
      rwa [← hψEq]
    have hCoord3a : atlasCoord φ₃ (Q₃ (ψ₁₃ x) a₃a b₃a z₃a) i₃ = A₁₃.ray y := by
      rw [← hRayEqY]
      change atlasCoord φ₃ (Q₃ (ψ₁₃ x) a₃a b₃a z₃a) i₃ = A₂₃.ray (A₁₂.ray y)
      rw [hPt23.2.2.2.1]
      exact (atlasInChart_of_atlasSame_o3 hA₃ hSame23a_13 hIn3a_13).2.symm
    have hCoord3b : atlasCoord φ₃ (Q₃ (ψ₁₃ x) a₃b b₃b z₃b) i₃ = A₁₃.ray y := by
      rw [hPt13.2.2.2.1]
      exact (atlasInChart_of_atlasSame_o3 hA₃ hSame13b hIn3b).2.symm
    have hSame3ab : AtlasSame O₃ φ₃ (Q₃ (ψ₁₃ x) a₃a b₃a z₃a) (Q₃ (ψ₁₃ x) a₃b b₃b z₃b) := by
      have hToI3 : AtlasSame O₃ φ₃ (Q₃ (ψ₁₃ x) a₃a b₃a z₃a) (i₃, A₁₃.ray y) := ⟨hIn3a_13, hCoord3a⟩
      have hFromI3 : AtlasSame O₃ φ₃ (i₃, A₁₃.ray y) (Q₃ (ψ₁₃ x) a₃b b₃b z₃b) :=
        atlasSame_symm_o3 hA₃ ⟨hIn3b, hCoord3b⟩
      exact atlasSame_trans_o3 hA₃ hToI3 hFromI3
    have hP1P1_3 : P1P1Same a₃a b₃a z₃a a₃b b₃b z₃b := hSky₃X.2.1.1 _ _ _ _ _ _ hSame3ab
    have hX3Eq : (∑ k, ξ₃ (ψ₁₃ x) k • E₃ (ψ₁₃ x) k a₃a b₃a z₃a i₃) =
        ∑ k, ξ₃ (ψ₁₃ x) k • E₃ (ψ₁₃ x) k a₃b b₃b z₃b i₃ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      exact skyVecSection_eq_of_p1p1Same_o3 hA₃ hSky₃X.1 (hFr₃X.1 k) hP1P1_3 hIn3a_13 hIn3b
    obtain ⟨t₁, ht₁⟩ := (hFr₁X.2.2.2 a b z i₁ hInX).2.2.2.1
    rw [hCoordX] at ht₁
    have hr₁NZ : r₁ i₁ y ≠ 0 := (hr₁Prop i₁ y hPt12.2.1).1
    let τ₁ : ℂ := t₁ * (r₁ i₁ y)⁻¹
    have hX₁ : (∑ k, ξ₁ x k • E₁ x k a b z i₁) = Y₁ i₁ y + τ₁ • Tcal₁ i₁ y := by
      rw [ht₁, (hr₁Prop i₁ y hPt12.2.1).2, smul_smul]
      congr 2; exact (inv_mul_cancel_right₀ hr₁NZ t₁).symm
    obtain ⟨t₂, ht₂⟩ := (hFr₂X.2.2.2 a₂a b₂a z₂a i₂ hIn2a).2.2.2.1
    rw [hCoord2a] at ht₂
    have hr₂NZ : r₂ i₂ (A₁₂.ray y) ≠ 0 := (hr₂Prop i₂ (A₁₂.ray y) hPt12.2.2.2.2.2.1).1
    let τ₂ : ℂ := t₂ * (r₂ i₂ (A₁₂.ray y))⁻¹
    have hX₂ : (∑ k, ξ₂ (ψ₁₂ x) k • E₂ (ψ₁₂ x) k a₂a b₂a z₂a i₂) =
        Y₂ i₂ (A₁₂.ray y) + τ₂ • Tcal₂ i₂ (A₁₂.ray y) := by
      rw [ht₂, (hr₂Prop i₂ (A₁₂.ray y) hPt12.2.2.2.2.2.1).2, smul_smul]
      congr 2; exact (inv_mul_cancel_right₀ hr₂NZ t₂).symm
    obtain ⟨t₃, ht₃⟩ := (hFr₃X.2.2.2 a₃a b₃a z₃a i₃ hIn3a_13).2.2.2.1
    rw [hCoord3a] at ht₃
    have hr₃NZ : r₃ i₃ (A₁₃.ray y) ≠ 0 := (hr₃Prop i₃ (A₁₃.ray y) hPt13.2.2.2.2.2.1).1
    let τ₃ : ℂ := t₃ * (r₃ i₃ (A₁₃.ray y))⁻¹
    have hX₃a : (∑ k, ξ₃ (ψ₁₃ x) k • E₃ (ψ₁₃ x) k a₃a b₃a z₃a i₃) =
        Y₃ i₃ (A₁₃.ray y) + τ₃ • Tcal₃ i₃ (A₁₃.ray y) := by
      rw [ht₃, (hr₃Prop i₃ (A₁₃.ray y) hPt13.2.2.2.2.2.1).2, smul_smul]
      congr 2; exact (inv_mul_cancel_right₀ hr₃NZ t₃).symm
    have hX₃b : (∑ k, ξ₃ (ψ₁₃ x) k • E₃ (ψ₁₃ x) k a₃b b₃b z₃b i₃) =
        Y₃ i₃ (A₁₃.ray y) + τ₃ • Tcal₃ i₃ (A₁₃.ray y) := hX3Eq.symm.trans hX₃a
    have hStep12 : A₁₂.affine (y, τ₁) = (A₁₂.ray y, τ₂) := hAf12a τ₁ τ₂ hX₁ hX₂
    have hStep23 : A₂₃.affine (A₁₂.ray y, τ₂) = (A₂₃.ray (A₁₂.ray y), τ₃) := by
      have hX₃a' : (∑ k, ξ₃ (ψ₂₃ (ψ₁₂ x)) k • E₃ (ψ₂₃ (ψ₁₂ x)) k a₃a b₃a z₃a i₃) =
          Y₃ i₃ (A₂₃.ray (A₁₂.ray y)) + τ₃ • Tcal₃ i₃ (A₂₃.ray (A₁₂.ray y)) := by
        rw [hψEq, show A₂₃.ray (A₁₂.ray y) = A₁₃.ray y from hRayEqY]
        exact hX₃a
      exact hAf23a τ₂ τ₃ hX₂ hX₃a'
    have hStep13 : A₁₃.affine (y, τ₁) = (A₁₃.ray y, τ₃) := hAf13b τ₁ τ₃ hX₁ hX₃b
    refine ⟨τ₁, ?_⟩
    rw [hCohComp.2.2.2.2 ⟨hyC, Set.mem_univ τ₁⟩]
    change A₂₃.affine (A₁₂.affine (y, τ₁)) = A₁₃.affine (y, τ₁)
    rw [hStep12, hStep23, hStep13]
    exact Prod.ext hRayEqY rfl
  have hRayOn : Set.EqOn C.ray A₁₃.ray U := fun y hy => (hRayAndHit y hy).1
  open Classical in
  let j₁ : P81RayChart → P81AffineChart := fun y =>
    if h : y ∈ U then (y, Classical.choose (hRayAndHit y h).2) else (y, 0)
  let j₂ : P81RayChart → P81AffineChart := fun y => A₁₃.affine (j₁ y)
  have hαNZ : ∀ z ∈ U, α₁ i₁ z ≠ 0 := fun z hz =>
    hCt₁.2.2.1 i₁ z ((hC₁₂.2.2.2.1.1 i₁).2 (hA12.2.2.1 z (hUsubC hz).1).1)
  have hSame := hCoh.2.2.2.2.2.1 C A₁₃ (α₁ i₁) (α₃ i₃) U j₁ j₂ hCohComp.2.2.1 hA13.1
    hUopen hUsubC hUsub13 hαNZ hRayOn (by
      intro z hz
      have hEq : j₁ z = (z, Classical.choose (hRayAndHit z hz).2) := by
        dsimp only [j₁]; simp only [hz, ↓reduceDIte]
      refine ⟨by rw [hEq], ?_, rfl⟩
      dsimp only [j₂]
      rw [hEq]
      exact Classical.choose_spec (hRayAndHit z hz).2)
  exact ⟨U, hUopen, hy₀U, hUsubC, hUsub13, hRayOn, hSame.1, hSame.2.1, hSame.2.2⟩

/-! ### Part 6: Clauses (3b), (3c), (4) — Identity, inverse, and germ uniqueness -/

private theorem prop81_clause3b_id_o3
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hContactSc : T_4_3_ray_contact_scalars)
    (hKodInj : T_4_3_projective_kodaira_injective)
    (hCoh : T_8_1_source_comparison_coherence) :
    ∀ (Λ : ℂ) (ι : Type), Fintype ι →
      ∀ (S : RayTuple ι) (h : RayHom ι ι),
        IsRayObjectT Λ S → IsRayComparisonT S S h →
        RayHom.base h =ᶠ[𝓝 (0 : MPt)] id →
        ∀ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
          IsContactDualTranslation S V Tcal →
          match S with
          | (_, O, φ, _, _, Q, _, _, _, _, _) =>
            ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (A : P81SourceComparison),
              AtlasInChart O (Q 0 a b z₀) i →
              let y₀ := atlasCoord φ (Q 0 a b z₀) i
              y₀ ∈ A.ray.source →
              IsProp81ChartComparison S S V Tcal V Tcal h i i A →
              ∃ (U : Set P81RayChart) (hU : IsOpen U), y₀ ∈ U ∧ U ⊆ A.ray.source ∧
                Set.EqOn A.ray (P81SourceComparison.identity U hU).ray U ∧
                Set.EqOn A.unit (P81SourceComparison.identity U hU).unit U ∧
                Set.EqOn A.shift (P81SourceComparison.identity U hU).shift U ∧
                Set.EqOn A.affine (P81SourceComparison.identity U hU).affine (U ×ˢ Set.univ) := by
  intro Λ ι hι S h hS hComp hBaseId V Tcal hDual
  have hCov := hCal.1 Λ ι hι S hS
  rcases S with ⟨U_a, O, φ, α, c, Q, G, H, I, Y, T⟩
  rcases h with ⟨ψ, Vh, Vh', f, f', B⟩
  have hAt : IsHoloAtlas 5 U_a O φ := hS.1.1.1
  have hCt : IsHoloContact U_a O φ α c := hS.1.1.2.1
  obtain ⟨r, _, hrProp⟩ := hDual.2.1
  obtain ⟨E, Ac, ιI, ξ, Hm, hFrBoth, _⟩ := hS.2.1
  have hFr : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E Ac ιI ξ Hm x := by
    filter_upwards [hFrBoth] with x hx; exact hx.1
  intro a b z₀ i A hInI y₀ hy₀A hA
  obtain ⟨d, _, hdProp, _⟩ := (hContactSc ι ι U_a O φ α c U_a O φ α c Vh f
    hAt hCt hAt hCt hComp.2.2.2.1.1 hComp.2.2.2.2.2.1 hComp.2.2.2.2.2.2.2.2.2.1 i i).2
  have hPullII := hPull.2 Λ ι ι _ _ _ hS hS hComp E Ac ιI ξ Hm E Ac ιI ξ Hm hFr hFr i i d
    (fun y hy1 hy2 => hdProp y ⟨hy1, hy2⟩)
  have hAffEv := hA.2.2.2 E Ac ιI ξ Hm E Ac ιI ξ Hm hFr hFr
  have hIdEv : ∀ᶠ x in 𝓝 (0 : MPt), ψ x = x ∧ fderiv ℂ ψ x = ContinuousLinearMap.id ℂ MPt := by
    filter_upwards [hBaseId.eventually_nhds] with x hx
    refine ⟨hx.self_of_nhds, ?_⟩
    have hx' : ψ =ᶠ[𝓝 x] id := hx
    rw [hx'.fderiv_eq, (hasFDerivAt_id x).fderiv]
  let W₀ : Set MPt := {x |
    IsRayFrameAt O φ Q G H I Y T E Ac ιI ξ Hm x ∧
    IsSkyAt O φ α c Q x ∧
    (ψ x = x ∧ fderiv ℂ ψ x = ContinuousLinearMap.id ℂ MPt) ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O (Q x a' b' z') i →
      atlasCoord φ (Q x a' b' z') i ∈ Vh i →
      AtlasInChart O (f (i, atlasCoord φ (Q x a' b' z') i)) i →
      ∃ (a'' b'' : Bool) (z'' : ℂ × ℂ),
        AtlasSame O φ (f (i, atlasCoord φ (Q x a' b' z') i)) (Q (ψ x) a'' b'' z'') ∧
        AtlasInChart O (Q (ψ x) a'' b'' z'') i ∧
        (B i i (atlasCoord φ (Q x a' b' z') i)).mulVec (∑ k, ξ x k • E x k a' b' z' i) =
          (∑ k, ξ (ψ x) k • E (ψ x) k a'' b'' z'' i) ∧
        (∀ v : MPt,
          (B i i (atlasCoord φ (Q x a' b' z') i)).mulVec
              (∑ k, rayTheta Ac ξ x v k • E x k a' b' z' i) =
            (∑ k, rayTheta Ac ξ (ψ x) (fderiv ℂ ψ x v) k • E (ψ x) k a'' b'' z'' i)) ∧
        ∀ v : MPt,
          skyKod φ α Q (ψ x) (fderiv ℂ ψ x v) a'' b'' z'' i =
            d (atlasCoord φ (Q x a' b' z') i) * skyKod φ α Q x v a' b' z' i) ∧
    (∀ (a' b' : Bool) (z' : ℂ × ℂ), AtlasInChart O (Q x a' b' z') i →
      atlasCoord φ (Q x a' b' z') i ∈ A.ray.source →
      ∃ (a'' b'' : Bool) (z'' : ℂ × ℂ),
        AtlasSame O φ (f (i, atlasCoord φ (Q x a' b' z') i)) (Q (ψ x) a'' b'' z'') ∧
        AtlasInChart O (Q (ψ x) a'' b'' z'') i ∧
        ∀ τ₁ τ₂ : ℂ,
          (∑ k, ξ x k • E x k a' b' z' i) =
            Y i (atlasCoord φ (Q x a' b' z') i) + τ₁ • Tcal i (atlasCoord φ (Q x a' b' z') i) →
          (∑ k, ξ (ψ x) k • E (ψ x) k a'' b'' z'' i) =
            Y i (A.ray (atlasCoord φ (Q x a' b' z') i)) +
              τ₂ • Tcal i (A.ray (atlasCoord φ (Q x a' b' z') i)) →
          A.affine (atlasCoord φ (Q x a' b' z') i, τ₁) =
            (A.ray (atlasCoord φ (Q x a' b' z') i), τ₂))}
  have hW₀ : W₀ ∈ 𝓝 (0 : MPt) := by
    filter_upwards [hFr, hS.1.1.2.2.2, hIdEv, hPullII, hAffEv] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hCovY := hCov a b z₀ i hInI W₀ hW₀
  have hAllEv : ∀ᶠ y in 𝓝 y₀,
      y ∈ A.ray.source ∧
      ∃ x ∈ W₀, ∃ z : ℂ × ℂ, AtlasInChart O (Q x a b z) i ∧ atlasCoord φ (Q x a b z) i = y := by
    filter_upwards [A.ray.open_source.mem_nhds hy₀A, hCovY] with y h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨U, hUsub, hUopen, hy₀U⟩ := _root_.mem_nhds_iff.mp hAllEv
  have hUsubA : U ⊆ A.ray.source := fun y hy => (hUsub hy).1
  have hRayAndHit : ∀ y ∈ U, A.ray y = y ∧ ∃ τ : ℂ, A.affine (y, τ) = (y, τ) := by
    intro y hy
    obtain ⟨hyA, x, hxW₀, z, hInX, hCoordX⟩ := hUsub hy
    obtain ⟨hFrX, hSkyX, ⟨hψX, hDψX⟩, hPII, hAfII⟩ := hxW₀
    have hPt := hA.2.2.1 y hyA
    obtain ⟨a', b', z', hSameF, hIn', _, _, hKodII⟩ :=
      hPII a b z hInX (by rw [hCoordX]; exact hPt.1) (by rw [hCoordX]; exact hPt.2.2.1)
    rw [hCoordX, hψX] at hSameF
    rw [hψX] at hIn'
    rw [hCoordX, hψX, hDψX] at hKodII
    have hSameQ : AtlasSame O φ (Q x a' b' z') (Q x a b z) :=
      hKodInj ι O φ α c Q x hSkyX a' b' z' a b z i i hIn' hInX (d y)
        (fun v => by simpa only [ContinuousLinearMap.id_apply] using hKodII v)
    have hRayY : A.ray y = y := by
      rw [hPt.2.2.2.1]
      have h1 := (atlasInChart_of_atlasSame_o3 hAt hSameF hIn').2
      have h2 := (atlasInChart_of_atlasSame_o3 hAt hSameQ hInX).2
      rw [h1, h2, hCoordX]
    refine ⟨hRayY, ?_⟩
    obtain ⟨a'a, b'a, z'a, hSameFa, hIn'a, hAfa⟩ := hAfII a b z hInX (by rw [hCoordX]; exact hyA)
    rw [hCoordX, hψX] at hSameFa hAfa
    rw [hψX] at hIn'a
    have hCoord'a : atlasCoord φ (Q x a'a b'a z'a) i = y := by
      rw [← hRayY, hPt.2.2.2.1]
      exact (atlasInChart_of_atlasSame_o3 hAt hSameFa hIn'a).2.symm
    have hSameQa : AtlasSame O φ (Q x a b z) (Q x a'a b'a z'a) := by
      have hToI : AtlasSame O φ (Q x a b z) (i, y) := ⟨hInX, hCoordX⟩
      have hFromI : AtlasSame O φ (i, y) (Q x a'a b'a z'a) :=
        atlasSame_symm_o3 hAt ⟨hIn'a, hCoord'a⟩
      exact atlasSame_trans_o3 hAt hToI hFromI
    have hP1P1 : P1P1Same a b z a'a b'a z'a := hSkyX.2.1.1 _ _ _ _ _ _ hSameQa
    have hXEq : (∑ k, ξ x k • E x k a b z i) = ∑ k, ξ x k • E x k a'a b'a z'a i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      exact skyVecSection_eq_of_p1p1Same_o3 hAt hSkyX.1 (hFrX.1 k) hP1P1 hInX hIn'a
    obtain ⟨t, ht⟩ := (hFrX.2.2.2 a b z i hInX).2.2.2.1
    rw [hCoordX] at ht
    have hrNZ : r i y ≠ 0 := (hrProp i y hPt.2.1).1
    let τ : ℂ := t * (r i y)⁻¹
    have hX : (∑ k, ξ x k • E x k a b z i) = Y i y + τ • Tcal i y := by
      rw [ht, (hrProp i y hPt.2.1).2, smul_smul]
      congr 2; exact (inv_mul_cancel_right₀ hrNZ t).symm
    have hX' : (∑ k, ξ x k • E x k a'a b'a z'a i) = Y i (A.ray y) + τ • Tcal i (A.ray y) := by
      rw [hRayY]; exact hXEq.symm.trans hX
    refine ⟨τ, ?_⟩
    rw [hAfa τ τ hX hX', hRayY]
  let IdU := P81SourceComparison.identity U hUopen
  have hIdCoh := hCoh.2.2.1 U hUopen (α i)
  have hRayOn : Set.EqOn A.ray IdU.ray U := fun y hy => (hRayAndHit y hy).1
  open Classical in
  let j₁ : P81RayChart → P81AffineChart := fun y =>
    if h : y ∈ U then (y, Classical.choose (hRayAndHit y h).2) else (y, 0)
  have hαNZ : ∀ z ∈ U, α i z ≠ 0 := fun z hz =>
    hCt.2.2.1 i z ((hComp.2.2.2.1.1 i).2 (hA.2.2.1 z (hUsubA hz)).1)
  have hSame := hCoh.2.2.2.2.2.1 A IdU (α i) (α i) U j₁ j₁ hA.1 hIdCoh.1
    hUopen hUsubA Set.Subset.rfl hαNZ hRayOn (by
      intro z hz
      have hEq : j₁ z = (z, Classical.choose (hRayAndHit z hz).2) := by
        dsimp only [j₁]; simp only [hz, ↓reduceDIte]
      refine ⟨by rw [hEq], ?_, by rw [hEq]; exact hIdCoh.2.2 ⟨hz, Set.mem_univ _⟩⟩
      rw [hEq]
      exact Classical.choose_spec (hRayAndHit z hz).2)
  exact ⟨U, hUopen, hy₀U, hUsubA, hRayOn, hSame.1, hSame.2.1, hSame.2.2⟩

private theorem prop81_clause3c_inv_o3
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hContactSc : T_4_3_ray_contact_scalars)
    (hKodInj : T_4_3_projective_kodaira_injective)
    (hCoh : T_8_1_source_comparison_coherence) :
    ∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
      ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h₁₂ : RayHom ι κ) (h₂₁ : RayHom κ ι),
        IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
        IsRayComparisonT S₁ S₂ h₁₂ → IsRayComparisonT S₂ S₁ h₂₁ →
        (fun x => RayHom.base h₂₁ (RayHom.base h₁₂ x)) =ᶠ[𝓝 (0 : MPt)] id →
        ∀ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
          IsContactDualTranslation S₁ V₁ Tcal₁ → IsContactDualTranslation S₂ V₂ Tcal₂ →
          match S₁ with
          | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
            ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ) (A₁₂ A₂₁ : P81SourceComparison),
              AtlasInChart O₁ (Q₁ 0 a b z₀) i →
              let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
              y₀ ∈ A₁₂.ray.source → A₁₂.ray y₀ ∈ A₂₁.ray.source →
              IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i j A₁₂ →
              IsProp81ChartComparison S₂ S₁ V₂ Tcal₂ V₁ Tcal₁ h₂₁ j i A₂₁ →
              ∃ W : Set P81RayChart, IsOpen W ∧ A₁₂.ray y₀ ∈ W ∧
                W ⊆ A₂₁.ray.source ∧ W ⊆ A₁₂.inverse.ray.source ∧
                Set.EqOn A₂₁.ray A₁₂.inverse.ray W ∧
                Set.EqOn A₂₁.unit A₁₂.inverse.unit W ∧
                Set.EqOn A₂₁.shift A₁₂.inverse.shift W ∧
                Set.EqOn A₂₁.affine A₁₂.inverse.affine (W ×ˢ Set.univ) := by
  intro Λ ι κ hι hκ S₁ S₂ h₁₂ h₂₁ hS₁ hS₂ hC₁₂ hC₂₁ hCompId V₁ Tcal₁ V₂ Tcal₂ hDual₁ hDual₂
  have hIdSelf : IsRayComparisonT S₁ S₁ (id, S₁.1, S₁.1, id, id, fun i₁ i₂ y => S₁.2.2.2.2.2.2.1 i₁ i₂ y) := by
    rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
    have hA₁ := hS₁.1.1.1
    have hB₁ := hS₁.1.2.1
    have hQ₁ := hS₁.1.2.2.1
    have hI₁ := hS₁.1.2.2.2.1
    have hAf₁ := hS₁.1.2.2.2.2.1
    have hNbhd : IsAtlasNbhd U₁ O₁ φ₁ U₁ {p | ∃ a b z, p = Q₁ 0 a b z} := by
      refine ⟨fun i => ⟨hA₁.1 i, Set.Subset.rfl⟩, ?_⟩
      rintro p ⟨a, b, z, rfl⟩
      have hSky0 : IsSkyAt O₁ φ₁ α₁ c₁ Q₁ 0 := hS₁.1.1.2.2.2.self_of_nhds
      have hIn : (Q₁ 0 a b z).2 ∈ U₁ (Q₁ 0 a b z).1 := by
        have hSame := hSky0.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        exact (hA₁.2.1 _ _).2 hSame.1
      exact ⟨Q₁ 0 a b z, atlasSame_refl_o3 hA₁ hIn, hIn⟩
    have hMap : IsAtlasMapOn O₁ φ₁ O₁ φ₁ U₁ id := by
      refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
      · filter_upwards [(hA₁.1 p.1).mem_nhds hp] with w hw
        change w ∈ O₁ p.1 p.1
        rw [(hA₁.2.2.1 p.1).1]
        exact hw
      · have hEv : (fun x => atlasCoord φ₁ (p.1, x) p.1) =ᶠ[𝓝 p.2] id := by
          filter_upwards [(hA₁.1 p.1).mem_nhds hp] with w hw
          exact (hA₁.2.2.1 p.1).2 w hw
        exact differentiableAt_id.congr_of_eventuallyEq hEv
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd, hNbhd, hMap, hMap,
      fun _ _ ⟨r, h1, h2, h3⟩ => ⟨r, atlasSame_symm_o3 hA₁ h3, h2, atlasSame_symm_o3 hA₁ h1⟩,
      fun _ _ ⟨r, h1, h2, h3⟩ => ⟨r, atlasSame_symm_o3 hA₁ h3, h2, atlasSame_symm_o3 hA₁ h1⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro i y j hy hInJ
      refine ⟨c₁ i j y, ?_, fun w => hS₁.1.1.2.1.2.2.2.2 i j y hInJ w⟩
      have h1 : φ₁ i j y ∈ O₁ j i := hA₁.2.2.2.2.1 i j hInJ
      have hmul := hS₁.1.1.2.1.1.2.2 i j i y hInJ h1
      rw [hS₁.1.1.2.1.1.2.1 i y hy] at hmul
      intro h0; rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
    · filter_upwards [hS₁.1.1.2.2.2] with x hSkyX
      refine ⟨fun a ζ => (a, ζ), fun b η => (b, η), fun a b z => ?_⟩
      have hSame := hSkyX.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      have hIn : (Q₁ x a b z).2 ∈ U₁ (Q₁ x a b z).1 := (hA₁.2.1 _ _).2 hSame.1
      exact ⟨Q₁ x a b z, atlasSame_refl_o3 hA₁ hIn, hIn, atlasSame_refl_o3 hA₁ hIn⟩
    · intro i j a b
      exact (hB₁.1 i j a b).mono fun _ hy => hy.2
    · intro i i₂ j j₂ y y₂ _ _ hSame hInJ hInJ2
      have hInJ2' : AtlasInChart O₁ (i, y) j₂ :=
        (atlasInChart_of_atlasSame_o3 hA₁ hSame hInJ2).1
      have h1 : G₁ j j₂ (φ₁ i j y) * G₁ i j y = G₁ i j₂ y :=
        hB₁.2.2 i j j₂ y hInJ (atlasCoord_overlap_o3 hA₁ hInJ hInJ2').1
      have h2 : G₁ i₂ j₂ (φ₁ i i₂ y) * G₁ i i₂ y = G₁ i j₂ y :=
        hB₁.2.2 i i₂ j₂ y hSame.1 (by rw [hSame.2]; exact hInJ2)
      rw [hSame.2] at h2
      exact h2.trans h1.symm
    · intro i j y hy hInJ
      have hGinv : G₁ j i (φ₁ i j y) * G₁ i j y = 1 := by
        rw [hB₁.2.2 i j i y hInJ (hA₁.2.2.2.2.1 i j hInJ), hB₁.2.1 i y hy]
      have hDet : (G₁ i j y).det ≠ 0 := by
        have h := congrArg Matrix.det hGinv
        rw [Matrix.det_mul, Matrix.det_one] at h
        exact right_ne_zero_of_mul_eq_one h
      obtain ⟨aY, cT, hcT, hGT, hGY⟩ := hAf₁.2.2 i j y hInJ
      exact ⟨hQ₁.2.2 i j y hInJ, hDet,
        (hI₁.2 i j y hInJ hy ((hA₁.2.1 j i).2 (hA₁.2.2.2.2.1 i j hInJ))).symm,
        ⟨cT, hcT, hGT⟩, ⟨aY, hGY⟩⟩
  have hChartId := hCal.2.2.2 Λ ι ι hι hι S₁ S₁ _ hS₁ hS₁ hIdSelf V₁ Tcal₁ V₁ Tcal₁ hDual₁ hDual₁
  have hComp3a := prop81_clause3a_comp_o3 hPull hCal hContactSc hKodInj hCoh Λ ι κ ι hι hκ hι
    S₁ S₂ S₁ h₁₂ h₂₁ _ hS₁ hS₂ hS₁ hC₁₂ hC₂₁ hIdSelf hCompId V₁ Tcal₁ V₂ Tcal₂ V₁ Tcal₁
    hDual₁ hDual₂ hDual₁
  have hId3b := prop81_clause3b_id_o3 hPull hCal hContactSc hKodInj hCoh Λ ι hι S₁ _ hS₁ hIdSelf
    EventuallyEq.rfl V₁ Tcal₁ hDual₁
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  intro a b z₀ i j A₁₂ A₂₁ hIn1 y₀ hy₀12 hA12In21 hA12 hA21
  have hy₀V₁ : y₀ ∈ V₁ i := (hA12.2.2.1 y₀ hy₀12).2.1
  have hy₀U₁ : y₀ ∈ U₁ i := (hDual₁.1.1 i).2 hy₀V₁
  have hy₀Oii : AtlasInChart O₁ (i, y₀) i := by
    change y₀ ∈ O₁ i i; rw [(hS₁.1.1.1.2.2.1 i).1]; exact hy₀U₁
  have hy₀Self : atlasCoord φ₁ (i, y₀) i = y₀ := (hS₁.1.1.1.2.2.1 i).2 y₀ hy₀U₁
  obtain ⟨Aid, hy₀Aid, hAid⟩ := hChartId a b z₀ i i hIn1 hy₀U₁ hy₀V₁ hy₀Oii
    (by change atlasCoord φ₁ (i, y₀) i ∈ U₁ i; rw [hy₀Self]; exact hy₀U₁)
    (by change atlasCoord φ₁ (i, y₀) i ∈ V₁ i; rw [hy₀Self]; exact hy₀V₁)
  obtain ⟨U₁c, hU₁cOpen, hy₀U₁c, hU₁cSubC, hU₁cSubId, hRayC, hUnitC, hShiftC, _⟩ :=
    hComp3a a b z₀ i j i A₁₂ A₂₁ Aid hIn1 hy₀12 hA12In21 hy₀Aid hA12 hA21 hAid
  obtain ⟨U₂c, hU₂cOpen, hy₀U₂c, _, hRayId, hUnitId, hShiftId, _⟩ :=
    hId3b a b z₀ i Aid hIn1 hy₀Aid hAid
  let U := U₁c ∩ U₂c
  have hUopen : IsOpen U := hU₁cOpen.inter hU₂cOpen
  have hy₀U : y₀ ∈ U := ⟨hy₀U₁c, hy₀U₂c⟩
  let W : Set P81RayChart := A₁₂.ray.target ∩ A₁₂.ray.symm ⁻¹' U
  have hWopen : IsOpen W := A₁₂.ray.symm.continuousOn.isOpen_inter_preimage A₁₂.ray.open_target hUopen
  have hw₀W : A₁₂.ray y₀ ∈ W :=
    ⟨A₁₂.ray.map_source hy₀12, by change A₁₂.ray.symm (A₁₂.ray y₀) ∈ U; rw [A₁₂.ray.left_inv hy₀12]; exact hy₀U⟩
  have hWsub21 : W ⊆ A₂₁.ray.source := by
    intro w hw
    have hyU : A₁₂.ray.symm w ∈ U := hw.2
    have h1 := (hU₁cSubC hyU.1).2
    change A₁₂.ray (A₁₂.ray.symm w) ∈ A₂₁.ray.source at h1
    rwa [A₁₂.ray.right_inv hw.1] at h1
  have hWsubInv : W ⊆ A₁₂.inverse.ray.source := Set.inter_subset_left
  have hRayEq : Set.EqOn A₂₁.ray A₁₂.inverse.ray W := by
    intro w hw
    let y := A₁₂.ray.symm w
    have hyU : y ∈ U := hw.2
    have hCeq : A₂₁.ray (A₁₂.ray y) = y := (hRayC hyU.1).trans (hRayId hyU.2)
    rw [A₁₂.ray.right_inv hw.1] at hCeq
    exact hCeq
  have hUnitEq : Set.EqOn A₂₁.unit A₁₂.inverse.unit W := by
    intro w hw
    let y := A₁₂.ray.symm w
    have hyU : y ∈ U := hw.2
    have hCeq : A₂₁.unit (A₁₂.ray y) * A₁₂.unit y = 1 := (hUnitC hyU.1).trans (hUnitId hyU.2)
    rw [A₁₂.ray.right_inv hw.1] at hCeq
    have hNZ : A₁₂.unit y ≠ 0 := hA12.1.2.2.2.2.1 y (A₁₂.ray.map_target hw.1)
    apply mul_right_cancel₀ hNZ
    rw [hCeq]
    exact (inv_mul_cancel₀ hNZ).symm
  have hShiftEq : Set.EqOn A₂₁.shift A₁₂.inverse.shift W := by
    intro w hw
    let y := A₁₂.ray.symm w
    have hyU : y ∈ U := hw.2
    have hCeq : (A₂₁.unit (A₁₂.ray y))⁻¹ * A₁₂.shift y + A₂₁.shift (A₁₂.ray y) = 0 :=
      (hShiftC hyU.1).trans (hShiftId hyU.2)
    rw [A₁₂.ray.right_inv hw.1, hUnitEq hw] at hCeq
    change ((A₁₂.unit y)⁻¹)⁻¹ * A₁₂.shift y + A₂₁.shift w = 0 at hCeq
    rw [inv_inv] at hCeq
    change A₂₁.shift w = -(A₁₂.unit y * A₁₂.shift y)
    exact eq_neg_of_add_eq_zero_right hCeq
  refine ⟨W, hWopen, hw₀W, hWsub21, hWsubInv, hRayEq, hUnitEq, hShiftEq, ?_⟩
  rintro ⟨w, τ⟩ ⟨hw, _⟩
  apply Prod.ext
  · exact hRayEq hw
  · change (A₂₁.unit w)⁻¹ * τ + A₂₁.shift w = (A₁₂.inverse.unit w)⁻¹ * τ + A₁₂.inverse.shift w
    rw [hUnitEq hw, hShiftEq hw]

private theorem prop81_clause4_uniq_o3
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hRecog : T_4_3_ray_recognition) :
    ∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
      ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h h' : RayHom ι κ),
        IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
        IsRayComparisonT S₁ S₂ h → IsRayComparisonT S₁ S₂ h' →
        RayHom.base h =ᶠ[𝓝 (0 : MPt)] RayHom.base h' →
        ∀ (V₁ V₁' : ι → Set (Fin 5 → ℂ)) (Tcal₁ Tcal₁' : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (V₂ V₂' : κ → Set (Fin 5 → ℂ)) (Tcal₂ Tcal₂' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
          IsContactDualTranslation S₁ V₁ Tcal₁ → IsContactDualTranslation S₁ V₁' Tcal₁' →
          IsContactDualTranslation S₂ V₂ Tcal₂ → IsContactDualTranslation S₂ V₂' Tcal₂' →
          match S₁ with
          | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
            ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ) (A A' : P81SourceComparison),
              AtlasInChart O₁ (Q₁ 0 a b z₀) i →
              let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
              y₀ ∈ A.ray.source → y₀ ∈ A'.ray.source →
              IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A →
              IsProp81ChartComparison S₁ S₂ V₁' Tcal₁' V₂' Tcal₂' h' i j A' →
              ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
                U ⊆ A.ray.source ∧ U ⊆ A'.ray.source ∧
                Set.EqOn A.ray A'.ray U ∧
                Set.EqOn A.unit A'.unit U ∧
                Set.EqOn A.shift A'.shift U ∧
                Set.EqOn A.affine A'.affine (U ×ˢ Set.univ) := by
  intro Λ ι κ hι hκ S₁ S₂ h h' hS₁ hS₂ hC hC' hBaseEq V₁ V₁' Tcal₁ Tcal₁' V₂ V₂' Tcal₂ Tcal₂'
    hDual₁ hDual₁' hDual₂ hDual₂'
  have hRec₁ := hRecog Λ ι hι S₁ hS₁
  have hRec₂ := hRecog Λ κ hκ S₂ hS₂
  obtain ⟨g₁, hg₁, _⟩ := hRec₁.1.1
  obtain ⟨g₂, hg₂, _⟩ := hRec₂.1.1
  have hGerm : RayComparisonGermEqT S₁ S₂ h h' :=
    (hRec₁.2.2 κ hκ S₂ hS₂ g₁ g₂ hg₁ hg₂).2.2 h h' hC hC' hBaseEq
  have hUniq₁ := (hCal.2.1 Λ ι hι S₁ hS₁).2 V₁ V₁' Tcal₁ Tcal₁' hDual₁ hDual₁'
  have hUniq₂ := (hCal.2.1 Λ κ hκ S₂ hS₂).2 V₂ V₂' Tcal₂ Tcal₂' hDual₂ hDual₂'
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  rcases h with ⟨ψ, V, V', f, f', B⟩
  rcases h' with ⟨ψ', V_p, V_p', fp, fp', Bp⟩
  have hA₁ := hS₁.1.1.1
  have hBnd₁ := hS₁.1.2.1
  have hA₂ := hS₂.1.1.1
  have hAff₂ := hS₂.1.2.2.2.2.1
  obtain ⟨r₂, _, hr₂Prop⟩ := hDual₂.2.1
  obtain ⟨Wg, hWgNbhd, _, hWgMaps, hWgB⟩ := hGerm.2
  intro a b z₀ i j A A' hIn1 y₀ hy₀A hy₀A' hA hA'
  have hPtA0 := hA.2.2.1 y₀ hy₀A
  have hPtA'0 := hA'.2.2.1 y₀ hy₀A'
  obtain ⟨⟨iw, yw⟩, hSameW0, hywMem⟩ := hWgNbhd.2 (Q₁ 0 a b z₀) ⟨a, b, z₀, rfl⟩
  have hOvW0 := atlasCoord_overlap_o3 hA₁ hIn1 hSameW0.1
  have hOvW : y₀ ∈ O₁ i iw ∧ φ₁ i iw y₀ = yw := ⟨hOvW0.1, hOvW0.2.trans hSameW0.2⟩
  have hφWCont : ContinuousAt (φ₁ i iw) y₀ :=
    (hA₁.2.2.2.1 i iw).continuousOn.continuousAt ((hA₁.2.1 i iw).1.mem_nhds hOvW.1)
  have hInWgEv : ∀ᶠ y in 𝓝 y₀, AtlasIn O₁ φ₁ Wg (i, y) := by
    have hMem : ∀ᶠ y in 𝓝 y₀, φ₁ i iw y ∈ Wg iw :=
      hφWCont.eventually (by rw [hOvW.2]; exact (hWgNbhd.1 iw).1.mem_nhds hywMem)
    filter_upwards [(hA₁.2.1 i iw).1.mem_nhds hOvW.1, hMem] with y hyO hyW
    exact ⟨(iw, φ₁ i iw y), ⟨hyO, rfl⟩, hyW⟩
  have hT1EqEv : Tcal₁ i =ᶠ[𝓝 y₀] Tcal₁' i := hUniq₁ a b z₀ i hIn1 hPtA0.2.1 hPtA'0.2.1
  have hT2EqEv : ∀ᶠ y in 𝓝 y₀, Tcal₂ j (A.ray y) = Tcal₂' j (A.ray y) := by
    have hSkyMap0 := hC.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds
    obtain ⟨r₁m, r₂m, hMap0⟩ := hSkyMap0
    have hM := hMap0 a b z₀
    obtain ⟨p₀, hSameP0, hp₀V, hSameQ2⟩ := hM
    rw [hC.2.1] at hSameQ2
    let a2 := (r₁m a z₀.1).1
    let b2 := (r₂m b z₀.2).1
    let z2 := ((r₁m a z₀.1).2, (r₂m b z₀.2).2)
    have hSameF : AtlasSame O₂ φ₂ (f (i, y₀)) (f p₀) :=
      hC.2.2.2.2.2.1.1 (i, y₀) p₀ hPtA0.1 hp₀V
        (atlasSame_trans_o3 hA₁ (atlasSame_symm_o3 hA₁ ⟨hIn1, rfl⟩) hSameP0)
    have hSameFQ2 : AtlasSame O₂ φ₂ (f (i, y₀)) (Q₂ 0 a2 b2 z2) :=
      atlasSame_trans_o3 hA₂ hSameF hSameQ2
    have hInJ2 : AtlasInChart O₂ (Q₂ 0 a2 b2 z2) j ∧
        atlasCoord φ₂ (Q₂ 0 a2 b2 z2) j = A.ray y₀ := by
      have h := atlasInChart_of_atlasSame_o3 hA₂ (atlasSame_symm_o3 hA₂ hSameFQ2) hPtA0.2.2.1
      exact ⟨h.1, h.2.trans hPtA0.2.2.2.1.symm⟩
    have hInV2 : atlasCoord φ₂ (Q₂ 0 a2 b2 z2) j ∈ V₂ j := by
      rw [hInJ2.2]; exact hPtA0.2.2.2.2.2.1
    have hRay0Eq : A'.ray y₀ = A.ray y₀ := by
      have hMapsTo : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (i, y₀) (j, A.ray y₀) :=
        ⟨(i, y₀), atlasSame_refl_o3 hA₁ ((hC.2.2.2.1.1 i).2 hPtA0.1), hPtA0.1,
          ⟨hPtA0.2.2.1, hPtA0.2.2.2.1.symm⟩⟩
      have hMapsTo' := (hWgMaps (i, y₀) (j, A.ray y₀) hInWgEv.self_of_nhds).mp hMapsTo
      obtain ⟨p₁, hSame1, hp₁Vp, hSameFp⟩ := hMapsTo'
      have hSameFp2 : AtlasSame O₂ φ₂ (fp (i, y₀)) (fp p₁) :=
        hC'.2.2.2.2.2.1.1 (i, y₀) p₁ hPtA'0.1 hp₁Vp hSame1
      have hAll := atlasSame_trans_o3 hA₂ hSameFp2 hSameFp
      rw [hPtA'0.2.2.2.1]
      exact hAll.2
    have hInV2' : atlasCoord φ₂ (Q₂ 0 a2 b2 z2) j ∈ V₂' j := by
      rw [hInJ2.2, ← hRay0Eq]; exact hPtA'0.2.2.2.2.2.1
    have hUn2 := hUniq₂ a2 b2 z2 j hInJ2.1 hInV2 hInV2'
    rw [hInJ2.2] at hUn2
    exact (A.ray.continuousOn.continuousAt (A.ray.open_source.mem_nhds hy₀A)).eventually hUn2
  have hAllEv : ∀ᶠ y in 𝓝 y₀,
      y ∈ A.ray.source ∧ y ∈ A'.ray.source ∧ AtlasIn O₁ φ₁ Wg (i, y) ∧
      Tcal₁ i y = Tcal₁' i y ∧ Tcal₂ j (A.ray y) = Tcal₂' j (A.ray y) := by
    filter_upwards [A.ray.open_source.mem_nhds hy₀A, A'.ray.open_source.mem_nhds hy₀A',
      hInWgEv, hT1EqEv, hT2EqEv] with y h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨U, hUsub, hUopen, hy₀U⟩ := _root_.mem_nhds_iff.mp hAllEv
  have hRayEq : Set.EqOn A.ray A'.ray U := by
    intro y hy
    obtain ⟨hyA, hyA', hyWg, _, _⟩ := hUsub hy
    have hPt := hA.2.2.1 y hyA
    have hPt' := hA'.2.2.1 y hyA'
    have hMapsTo : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (i, y) (j, A.ray y) :=
      ⟨(i, y), atlasSame_refl_o3 hA₁ ((hC.2.2.2.1.1 i).2 hPt.1), hPt.1,
        ⟨hPt.2.2.1, hPt.2.2.2.1.symm⟩⟩
    obtain ⟨p₁, hSame1, hp₁Vp, hSameFp⟩ := (hWgMaps (i, y) (j, A.ray y) hyWg).mp hMapsTo
    have hSameFp2 : AtlasSame O₂ φ₂ (fp (i, y)) (fp p₁) :=
      hC'.2.2.2.2.2.1.1 (i, y) p₁ hPt'.1 hp₁Vp hSame1
    have hAll := atlasSame_trans_o3 hA₂ hSameFp2 hSameFp
    rw [hPt'.2.2.2.1]
    exact hAll.2.symm
  have hUnitShift : ∀ y ∈ U, A.unit y = A'.unit y ∧ A.shift y = A'.shift y := by
    intro y hy
    obtain ⟨hyA, hyA', hyWg, hT1y, hT2y⟩ := hUsub hy
    have hPt := hA.2.2.1 y hyA
    have hPt' := hA'.2.2.1 y hyA'
    have hRayY : A.ray y = A'.ray y := hRayEq hy
    have hBEq : Bp i j y = B i j y := by
      have hSame : AtlasSame O₁ φ₁ (i, y) (i, y) := atlasSame_refl_o3 hA₁ ((hC.2.2.2.1.1 i).2 hPt.1)
      have hB := hWgB i i j y y hPt.1 hPt'.1 hyWg hSame hPt.2.2.1
      rw [hBnd₁.2.1 i y ((hC.2.2.2.1.1 i).2 hPt.1), Matrix.mul_one] at hB
      exact hB
    have hT2NZ : Tcal₂ j (A.ray y) ≠ 0 := by
      have hyV2 := hPt.2.2.2.2.2.1
      rw [(hr₂Prop j _ hyV2).2]
      exact smul_ne_zero (hr₂Prop j _ hyV2).1 (hAff₂.2.1 j _ ((hDual₂.1.1 j).2 hyV2))
    obtain ⟨s, hsNZ⟩ : ∃ s : Fin 6, Tcal₂ j (A.ray y) s ≠ 0 := by
      by_contra h
      apply hT2NZ
      ext k
      by_contra hk
      exact h ⟨k, hk⟩
    have hUnitY : A.unit y = A'.unit y := by
      have hVec : (A.unit y)⁻¹ • Tcal₂ j (A.ray y) = (A'.unit y)⁻¹ • Tcal₂ j (A.ray y) := by
        rw [← hPt.2.2.2.2.2.2.2.2.1, ← hBEq, hT1y, hPt'.2.2.2.2.2.2.2.2.1, ← hRayY, ← hT2y]
      have hAtS := congrFun hVec s
      simp only [Pi.smul_apply, smul_eq_mul] at hAtS
      exact inv_injective (mul_right_cancel₀ hsNZ hAtS)
    have hShiftY : A.shift y = A'.shift y := by
      have hVec : Y₂ j (A.ray y) + A.shift y • Tcal₂ j (A.ray y) =
          Y₂ j (A.ray y) + A'.shift y • Tcal₂ j (A.ray y) := by
        rw [← hPt.2.2.2.2.2.2.2.2.2, ← hBEq, hPt'.2.2.2.2.2.2.2.2.2, ← hRayY, ← hT2y]
      have hAtS := congrFun (add_left_cancel hVec) s
      simp only [Pi.smul_apply, smul_eq_mul] at hAtS
      exact mul_right_cancel₀ hsNZ hAtS
    exact ⟨hUnitY, hShiftY⟩
  refine ⟨U, hUopen, hy₀U, fun y hy => (hUsub hy).1, fun y hy => (hUsub hy).2.1,
    hRayEq, fun y hy => (hUnitShift y hy).1, fun y hy => (hUnitShift y hy).2, ?_⟩
  rintro ⟨y, τ⟩ ⟨hy, _⟩
  apply Prod.ext
  · exact hRayEq hy
  · change (A.unit y)⁻¹ * τ + A.shift y = (A'.unit y)⁻¹ * τ + A'.shift y
    rw [(hUnitShift y hy).1, (hUnitShift y hy).2]

/-! ### Part 7: Main theorem `S_8_1_prop81_contact_affine_comparison_v1_v1` -/

/-- Proof of `T_8_1_prop81_contact_affine_comparison_v1` combining `T_8_1_contact_dual_calibration_v1`,
`T_8_1_comparison_frame_pullback_v1`, and closed Section A.4, 4.1, 4.2, 4.3, D.1, and 8.1 cards. -/
theorem S_8_1_prop81_contact_affine_comparison_v1_v1
    (hPull : T_8_1_comparison_frame_pullback_v1)
    (hCal : T_8_1_contact_dual_calibration_v1)
    (hNormalUniq : T_a_4_formal_marked_normal_uniqueness)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hFlow : T_4_1_flow_uniqueness)
    (hRecog : T_4_3_ray_recognition)
    (hContactSc : T_4_3_ray_contact_scalars)
    (hCongr : T_4_3_marked_einstein_germ_congr)
    (hKodInj : T_4_3_projective_kodaira_injective)
    (hCoh : T_8_1_source_comparison_coherence)
    (hClock : T_8_1_recovered_affine_clock)
    (hJoin : T_8_1_buffered_hit_join)
    (hAffOp : T_8_1_affine_operator_and_cauchy_translation)
    (hDensRoot : T_d_1_marked_density_frame_comparison)
    (hCanon : T_4_2_ray_canonical) :
    T_8_1_prop81_contact_affine_comparison_v1 := by
  refine ⟨prop81_clause1_o3 hCal hNormalUniq hRecInv hFlow hRecog hCongr hDensRoot,
    prop81_clause2_o3 hCoh,
    ⟨prop81_clause3a_comp_o3 hPull hCal hContactSc hKodInj hCoh,
      prop81_clause3b_id_o3 hPull hCal hContactSc hKodInj hCoh,
      prop81_clause3c_inv_o3 hPull hCal hContactSc hKodInj hCoh⟩,
    prop81_clause4_uniq_o3 hCal hRecog,
    ?_, hAffOp.1, hAffOp.2.1, hAffOp.2.2.2⟩
  intro Λ ι hι S hS g hgRec
  have hRecS := hRecog Λ ι hι S hS
  obtain ⟨g₀, hg₀Rec, hg₀Ein⟩ := hRecS.1.1
  have hgEin : IsMarkedEinsteinGerm Λ g := hCongr Λ g g₀ (hRecS.1.2 g g₀ hgRec hg₀Rec) hg₀Ein
  refine ⟨hgEin, ?_, ?_⟩
  · obtain ⟨κ, S', hS'Obj, hS'Can, lab, F, γ, tr, ρ, R, r₁, K, Tm,
      hr1, h5r1, h3R, hRρ, hK, _, hRadF, hGeo, hTr, _, _, hBody⟩ :=
      hClock Λ ι S hS g hgRec hgEin
    refine ⟨κ, S', hS'Obj, hS'Can, lab, F, γ, tr, ρ, R, r₁, K, Tm,
      hr1, h5r1, h3R, hRρ, hK, hRadF, hGeo, hTr, ?_⟩
    rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
    rcases S' with ⟨U', O', φ', α', c', Q', G', H', I', Y', T'⟩
    exact ⟨hBody.2.2.2.1, hBody.2.2.2.2⟩
  · obtain ⟨F, γ, _, ρ, R, K, T, hFlowData, _, _⟩ := hCanon Λ g hgEin
    exact ⟨F, γ, ρ, R, K, T, hFlowData, hJoin g F γ ρ R K T hFlowData⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
