module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.VolterraPrimitive
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# An actual nonlinear Volterra path from the analytic inverse theorem

The path residual is H((q,z),f)=f-const(x0)-z*P(N(q,f)), using the ordinary
primitive and the constructed pointwise analytic composition. At zero time
its state derivative is the identity. The parameter-preserving block map
has an explicit invertible shear derivative, so the actual analytic local
inverse constructs the initialized path. No solution field is assumed.

The theorem is autonomous in the state. Nonautonomous time augmentation,
endpoint reparameterization and the complex nonlinear ODE remain separate.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.AnalyticNonlinearVolterra

open AnalyticRadialLift
open scoped Topology Interval
open Filter

abbrev Path (F : Type*) [TopologicalSpace F] := C(Segment, F)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [CompleteSpace F]

def stateInput : (((E × ℂ) × Path F) →L[ℂ] E × Path F) :=
  ((ContinuousLinearMap.fst ℂ E ℂ).comp
    (ContinuousLinearMap.fst ℂ (E × ℂ) (Path F))).prod
      (ContinuousLinearMap.snd ℂ (E × ℂ) (Path F))

def timeProjection : (((E × ℂ) × Path F) →L[ℂ] ℂ) :=
  (ContinuousLinearMap.snd ℂ E ℂ).comp
    (ContinuousLinearMap.fst ℂ (E × ℂ) (Path F))

def residual (N : E × Path F → Path F) (x₀ : F)
    (y : (E × ℂ) × Path F) : Path F :=
  y.2 - ContinuousMap.const Segment x₀ -
    y.1.2 • (VolterraPrimitive.primitiveCLM (N (y.1.1, y.2)))

def blockMap (N : E × Path F → Path F) (x₀ : F)
    (y : (E × ℂ) × Path F) : (E × ℂ) × Path F :=
  (y.1, residual N x₀ y)

def shear (c : Path F) : ((E × ℂ) × Path F) ≃L[ℂ] ((E × ℂ) × Path F) :=
  (ContinuousLinearEquiv.refl ℂ (E × ℂ)).skewProd
    (ContinuousLinearEquiv.refl ℂ (Path F))
      (-((ContinuousLinearMap.snd ℂ E ℂ).smulRight c))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem blockMap_base (N : E × Path F → Path F) (q₀ : E) (x₀ : F) :
    blockMap N x₀ ((q₀, 0), ContinuousMap.const Segment x₀) = ((q₀, 0), 0) := by
  simp only [blockMap, residual, sub_self, zero_smul]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem residual_state_derivative_zero_time (N : E × Path F → Path F)
    (q : E) (x₀ : F) (f : Path F) :
    HasFDerivAt (fun g : Path F => residual N x₀ ((q, 0), g))
      (ContinuousLinearMap.id ℂ (Path F)) f := by
  simpa only [residual, zero_smul, sub_zero, id_eq] using!
    (hasFDerivAt_id f).sub_const (ContinuousMap.const Segment x₀)

theorem analyticAt_blockMap (N : E × Path F → Path F) (q₀ : E) (x₀ : F)
    (hN : AnalyticAt ℂ N (q₀, ContinuousMap.const Segment x₀)) :
    AnalyticAt ℂ (blockMap N x₀) ((q₀, 0), ContinuousMap.const Segment x₀) := by
  have hstate : AnalyticAt ℂ
      (fun y : (E × ℂ) × Path F => N (y.1.1, y.2))
      ((q₀, 0), ContinuousMap.const Segment x₀) := by
    simpa only [Function.comp_def] using!
      hN.comp (f := stateInput (E := E) (F := F))
        (stateInput.analyticAt ((q₀, 0), ContinuousMap.const Segment x₀))
  have hprim : AnalyticAt ℂ
      (fun y : (E × ℂ) × Path F => VolterraPrimitive.primitiveCLM (N (y.1.1, y.2)))
      ((q₀, 0), ContinuousMap.const Segment x₀) := by
    simpa only [Function.comp_def] using!
      (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := Path F) (F := Path F)
        (VolterraPrimitive.primitiveCLM (F := F)) (N (q₀, ContinuousMap.const Segment x₀))).comp
          (f := fun y : (E × ℂ) × Path F => N (y.1.1, y.2)) hstate
  have htime : AnalyticAt ℂ (fun y : (E × ℂ) × Path F => y.1.2)
      ((q₀, 0), ContinuousMap.const Segment x₀) := by
    simpa only using! (timeProjection (E := E) (F := F)).analyticAt
      ((q₀, 0), ContinuousMap.const Segment x₀)
  exact analyticAt_fst.prod
    ((analyticAt_snd.fun_sub analyticAt_const).fun_sub (htime.smul hprim))

theorem blockMap_hasStrictFDerivAt (N : E × Path F → Path F) (q₀ : E) (x₀ : F)
    (hN : AnalyticAt ℂ N (q₀, ContinuousMap.const Segment x₀)) :
    HasStrictFDerivAt (blockMap N x₀)
      (shear (E := E) (VolterraPrimitive.primitiveCLM
        (N (q₀, ContinuousMap.const Segment x₀))) :
        ((E × ℂ) × Path F) →L[ℂ] ((E × ℂ) × Path F))
      ((q₀, 0), ContinuousMap.const Segment x₀) := by
  have hstate : AnalyticAt ℂ
      (fun y : (E × ℂ) × Path F => N (y.1.1, y.2))
      ((q₀, 0), ContinuousMap.const Segment x₀) := by
    simpa only [Function.comp_def] using!
      hN.comp (f := stateInput (E := E) (F := F))
        (stateInput.analyticAt ((q₀, 0), ContinuousMap.const Segment x₀))
  have hprim : AnalyticAt ℂ
      (fun y : (E × ℂ) × Path F => VolterraPrimitive.primitiveCLM (N (y.1.1, y.2)))
      ((q₀, 0), ContinuousMap.const Segment x₀) := by
    simpa only [Function.comp_def] using!
      (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := Path F) (F := Path F)
        (VolterraPrimitive.primitiveCLM (F := F)) (N (q₀, ContinuousMap.const Segment x₀))).comp
          (f := fun y : (E × ℂ) × Path F => N (y.1.1, y.2)) hstate
  have ht : HasStrictFDerivAt
      (fun y : (E × ℂ) × Path F => y.1.2)
      (timeProjection (E := E) (F := F))
      ((q₀, 0), ContinuousMap.const Segment x₀) := by
    simpa only using! (timeProjection (E := E) (F := F)).hasStrictFDerivAt
      (x := ((q₀, 0), ContinuousMap.const Segment x₀))
  have hprod := ht.smul hprim.hasStrictFDerivAt
  have hres :=
    (hasStrictFDerivAt_snd.sub
      (hasStrictFDerivAt_const (ContinuousMap.const Segment x₀)
        ((q₀, 0), ContinuousMap.const Segment x₀))).sub hprod
  have hb := hasStrictFDerivAt_fst.prodMk hres
  apply hb.congr_fderiv
  apply ContinuousLinearMap.ext
  intro h
  apply Prod.ext
  · rfl
  · simp [shear, timeProjection, sub_eq_add_neg]

variable [CompleteSpace E]

/-- The analytic inverse of the actual block map constructs a path solving
the actual residual. The inverse is supplied by the Banach inverse theorem. -/
theorem exists_analytic_residual_solution (N : E × Path F → Path F) (q₀ : E) (x₀ : F)
    (hN : AnalyticAt ℂ N (q₀, ContinuousMap.const Segment x₀)) :
    ∃ Y : E × ℂ → Path F, AnalyticAt ℂ Y (q₀, 0) ∧
      Y (q₀, 0) = ContinuousMap.const Segment x₀ ∧
      ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)), residual N x₀ (y, Y y) = 0 := by
  let b : (E × ℂ) × Path F := ((q₀, 0), ContinuousMap.const Segment x₀)
  let G := blockMap N x₀
  let i := shear (E := E) (VolterraPrimitive.primitiveCLM
    (N (q₀, ContinuousMap.const Segment x₀)))
  have hd : HasStrictFDerivAt G (i : _ →L[ℂ] _) b := blockMap_hasStrictFDerivAt N q₀ x₀ hN
  let e := hd.toOpenPartialHomeomorph G
  have hs : b ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hG : AnalyticAt ℂ e b := analyticAt_blockMap N q₀ x₀ hN
  have hdf : fderiv ℂ e b = (i : _ →L[ℂ] _) := hd.hasFDerivAt.fderiv
  have hinv : AnalyticAt ℂ e.symm (e b) := e.analyticAt_symm' hs hG hdf
  have hb : e b = ((q₀, 0), (0 : Path F)) := blockMap_base N q₀ x₀
  have hinv' : AnalyticAt ℂ e.symm ((q₀, 0), (0 : Path F)) := by simpa only [hb] using hinv
  let L : E × ℂ → (E × ℂ) × Path F := fun y => e.symm (y, 0)
  let Y : E × ℂ → Path F := fun y => (L y).2
  have hL : AnalyticAt ℂ L (q₀, 0) :=
    hinv'.comp (f := fun y : E × ℂ => (y, (0 : Path F)))
      (analyticAt_id.prod analyticAt_const)
  have hY : AnalyticAt ℂ Y (q₀, 0) := analyticAt_snd.comp hL
  have hLb : L (q₀, 0) = b := by
    change e.symm ((q₀, 0), (0 : Path F)) = b
    rw [← hb]
    exact e.left_inv hs
  have hYb : Y (q₀, 0) = ContinuousMap.const Segment x₀ := congrArg Prod.snd hLb
  have hright : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)), G (L y) = (y, 0) := by
    have he := e.eventually_right_inverse' hs
    rw [hb] at he
    have ht : Tendsto (fun y : E × ℂ => (y, (0 : Path F)))
        (𝓝 (q₀, 0)) (𝓝 ((q₀, 0), (0 : Path F))) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    exact ht.eventually he
  refine ⟨Y, hY, hYb, hright.mono ?_⟩
  intro y hy
  have hfirst : (L y).1 = y := congrArg Prod.fst hy
  have hsecond : residual N x₀ (L y) = 0 := congrArg Prod.snd hy
  have hpoint : L y = (y, Y y) := Prod.ext hfirst rfl
  rwa [hpoint] at hsecond

/-- The genuine composition lift and the ordinary primitive give one joint
analytic initialized nonlinear Volterra path on a common parameter-time ball. -/
theorem exists_analytic_nonlinear_path (A : E × F → F) (q₀ : E) (x₀ : F)
    (hA : AnalyticAt ℂ A (q₀, x₀)) :
    ∃ (Y : E × ℂ → Path F) (r : ℝ), 0 < r ∧
      AnalyticOnNhd ℂ Y (Metric.ball (q₀, 0) r) ∧
      ∀ y ∈ Metric.ball (q₀, 0) r,
        Y y ⟨0, le_rfl, zero_le_one⟩ = x₀ ∧
        ∀ s : Segment, Y y s = x₀ + y.2 •
          (∫ t in (0 : ℝ)..(s : ℝ),
            A (y.1, Y y (Set.projIcc (0 : ℝ) 1 zero_le_one t))) := by
  obtain ⟨N, rho, hrho, hN, hactual⟩ :=
    AnalyticPathComposition.exists_path_composition_common_ball A q₀ x₀ hA
  obtain ⟨Y, hY, hYb, hzero⟩ := exists_analytic_residual_solution N q₀ x₀ hN
  have hstate : AnalyticAt ℂ (fun y : E × ℂ => (y.1, Y y)) (q₀, 0) :=
    analyticAt_fst.prod hY
  have hdomain : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)),
      (y.1, Y y) ∈ Metric.ball (q₀, ContinuousMap.const Segment x₀) rho := by
    have ht := hstate.continuousAt.tendsto
    rw [hYb] at ht
    exact ht.eventually (Metric.ball_mem_nhds _ hrho)
  have hgood : ∀ᶠ y in 𝓝 (q₀, (0 : ℂ)),
      AnalyticAt ℂ Y y ∧ Y y ⟨0, le_rfl, zero_le_one⟩ = x₀ ∧
        ∀ s : Segment, Y y s = x₀ + y.2 •
          (∫ t in (0 : ℝ)..(s : ℝ),
            A (y.1, Y y (Set.projIcc (0 : ℝ) 1 zero_le_one t))) := by
    filter_upwards [hzero, hdomain, hY.eventually_analyticAt] with y hz hy hYa
    have hpath : Y y = ContinuousMap.const Segment x₀ +
        y.2 • VolterraPrimitive.primitiveCLM (N (y.1, Y y)) := by
      have he : Y y - ContinuousMap.const Segment x₀ =
          y.2 • VolterraPrimitive.primitiveCLM (N (y.1, Y y)) := sub_eq_zero.mp hz
      exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
    have heval (s : Segment) : Y y s = x₀ + y.2 •
        (∫ t in (0 : ℝ)..(s : ℝ),
          A (y.1, Y y (Set.projIcc (0 : ℝ) 1 zero_le_one t))) := by
      have he := congrArg (fun f : Path F => f s) hpath
      simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
        VolterraPrimitive.primitiveCLM_apply, VolterraPrimitive.primitive_apply,
        hactual (y.1, Y y) hy] using he
    refine ⟨hYa, ?_, heval⟩
    simpa only [intervalIntegral.integral_same, smul_zero, add_zero] using
      heval ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨r, hr, he⟩ := Metric.eventually_nhds_iff.mp hgood
  exact ⟨Y, r, hr, fun y hy => (he hy).1, fun y hy => (he hy).2⟩

end ProjectiveTwistorEinsteinGerms.AnalyticNonlinearVolterra
