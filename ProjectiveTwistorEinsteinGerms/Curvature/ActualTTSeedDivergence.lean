module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualTTConstraintSeed

/-!
# Complex spatial divergence of the same selected TT seed

The Gaussian spatial coordinate line is carried by the same seedPointCLM
to the original physical frame line.  Holomorphy identifies its complex
derivative with the real-line derivative already used by PhysicalTT.
The original normalized TT identities are applied at the same complex Point.
The auxiliary negative sign and Gaussian time independence are retained.
No divergence witness, CK solution or Einstein family is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualTTConstraintSeed

open FixedTangent PlaneWaves CoordinateFields PhysicalFrame PhysicalTT RealTT TimeGauge
open FiniteMoments NormalizedProfiles NormalizedRealWaves SelectedCoherentBasis
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintJets CKConstraintNormal
open scoped BigOperators

theorem gaussian_shift_eq_affine (x : Point) (a : Fin 4) (t : ℂ) :
    shift x (chartIndex a) t = x + t • Pi.single (chartIndex a) 1 := by
  funext b
  by_cases h : b = chartIndex a <;> simp [shift, h]

theorem seedPoint_spatial_basis (i : SpatialIndex) :
    seedPointCLM (Pi.single (chartIndex i.succ) 1) = frame i.succ := by
  funext a
  simp [seedPointCLM, physicalSpatialCLM, gaussianSpatialCLM, Pi.single_apply,
    smul_eq_mul, mul_ite]

theorem seedPoint_time_basis : seedPointCLM (Pi.single (chartIndex 0) 1) = 0 := by
  funext a
  simp [seedPointCLM, physicalSpatialCLM, gaussianSpatialCLM, smul_eq_mul]

theorem seedPoint_spatial_shift (x : Point) (i : SpatialIndex) (t : ℂ) :
    seedPointCLM (shift x (chartIndex i.succ) t) = frameShift (seedPointCLM x) i.succ t := by
  change seedPointCLM (shift x (chartIndex i.succ) t) = seedPointCLM x + t • frame i.succ
  rw [gaussian_shift_eq_affine, map_add, map_smul, seedPoint_spatial_basis]

theorem seedPoint_time_shift (x : Point) (t : ℂ) :
    seedPointCLM (shift x (chartIndex 0) t) = seedPointCLM x := by
  simp only [gaussian_shift_eq_affine, map_add, map_smul, seedPoint_time_basis, smul_zero, add_zero]

theorem A_time_shift (N : ℕ) (nu : Mode N) (x : Point) (t : ℂ) :
    A N nu (shift x (chartIndex 0) t) = A N nu x := by
  funext i j
  simp only [A, physicalA, seedPoint_time_shift]

theorem B_time_shift (N : ℕ) (nu : Mode N) (x : Point) (t : ℂ) :
    B N nu (shift x (chartIndex 0) t) = B N nu x := by
  funext i j
  simp only [B, physicalB, seedPoint_time_shift]

theorem A_time_partial (N : ℕ) (nu : Mode N) (x : Point) (i j : SpatialIndex) :
    chartPartial 0 (fun y => A N nu y i j) x = 0 := by
  simp [chartPartial, coordPartial, A_time_shift]

theorem B_time_partial (N : ℕ) (nu : Mode N) (x : Point) (i j : SpatialIndex) :
    chartPartial 0 (fun y => B N nu y i j) x = 0 := by
  simp [chartPartial, coordPartial, B_time_shift]

private theorem gaussian_line_hasDerivAt {F : Point → ℂ} {x : Point}
    (hF : AnalyticAt ℂ F x) (i : SpatialIndex) :
    HasDerivAt (fun t : ℂ => F (shift x (chartIndex i.succ) t))
      (ActualConstraintPrincipal.spatialPartial i F x) 0 := by
  have hF' : AnalyticAt ℂ F (shift x (chartIndex i.succ) 0) := by
    simpa only [shift_zero] using hF
  exact (hF'.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex i.succ))).differentiableAt.hasDerivAt

theorem complex_partial_eq_physical_real (f : Point → ℂ) (x : Point)
    (hF : AnalyticAt ℂ (fun y => f (seedPointCLM y)) x) (i : SpatialIndex) :
    ActualConstraintPrincipal.spatialPartial i (fun y => f (seedPointCLM y)) x =
      framePartial i.succ f (seedPointCLM x) := by
  have hd := gaussian_line_hasDerivAt hF i
  simpa only [framePartial, seedPoint_spatial_shift] using! hd.comp_ofReal.deriv.symm

theorem realSlice_shift (y : SpatialIndex → ℝ) (i : SpatialIndex) (s : ℝ) :
    slicePoint 0 (fun a => (TTInitialData.spatialShift y i s a : ℂ)) =
      shift (slicePoint 0 (fun a => (y a : ℂ))) (chartIndex i.succ) (s : ℂ) := by
  calc
    _ = slicePoint 0 (fun a => (y a : ℂ) + if a = i then (s : ℂ) else 0) := by
      apply congrArg (slicePoint 0)
      funext a
      by_cases h : a = i <;> simp [TTInitialData.spatialShift, h]
    _ = _ := slicePoint_spatial_shift 0 (fun a => (y a : ℂ)) i (s : ℂ)

theorem realSlice_partial_eq_complex (F : Point → ℂ) (y : SpatialIndex → ℝ)
    (hF : AnalyticAt ℂ F (slicePoint 0 (fun a => (y a : ℂ)))) (i : SpatialIndex) :
    TTInitialData.spatialPartial i (fun u => F (slicePoint 0 (fun a => (u a : ℂ)))) y =
      ActualConstraintPrincipal.spatialPartial i F (slicePoint 0 (fun a => (y a : ℂ))) := by
  have hd := gaussian_line_hasDerivAt hF i
  simpa only [TTInitialData.spatialPartial, realSlice_shift] using! hd.comp_ofReal.deriv

theorem A_partial_real_restriction (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ)
    (i a b : SpatialIndex) :
    ActualConstraintPrincipal.spatialPartial i (fun x => A N nu x a b)
      (slicePoint 0 (fun j => (y j : ℂ))) =
        -TTInitialData.spatialPartial i (fun u => TTInitialData.initialA N nu.1.1
          (SelectedWaveAxes.unitAmplitude nu.2) (point N nu.1.1 nu.1.2) u a b) y := by
  calc
    _ = TTInitialData.spatialPartial i
        (fun u => A N nu (slicePoint 0 (fun j => (u j : ℂ))) a b) y :=
      (realSlice_partial_eq_complex (fun x => A N nu x a b) y
        (analyticAt_A N nu (slicePoint 0 (fun j => (y j : ℂ))) a b) i).symm
    _ = _ := by
      simp_rw [A, physicalA_real]
      simp only [TTInitialData.spatialPartial, deriv.fun_neg]

theorem B_partial_real_restriction (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ)
    (i a b : SpatialIndex) :
    ActualConstraintPrincipal.spatialPartial i (fun x => B N nu x a b)
      (slicePoint 0 (fun j => (y j : ℂ))) =
        -TTInitialData.spatialPartial i (fun u => TTInitialData.initialB N nu.1.1
          (SelectedWaveAxes.unitAmplitude nu.2) (point N nu.1.1 nu.1.2) u a b) y := by
  calc
    _ = TTInitialData.spatialPartial i
        (fun u => B N nu (slicePoint 0 (fun j => (u j : ℂ))) a b) y :=
      (realSlice_partial_eq_complex (fun x => B N nu x a b) y
        (analyticAt_B N nu (slicePoint 0 (fun j => (y j : ℂ))) a b) i).symm
    _ = _ := by
      simp_rw [B, physicalB_real]
      simp only [TTInitialData.spatialPartial, deriv.fun_neg]

theorem A_real_divergence_eq_complex (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ)
    (j : SpatialIndex) :
    (∑ i : SpatialIndex, ActualConstraintPrincipal.spatialPartial i (fun x => A N nu x i j)
      (slicePoint 0 (fun a => (y a : ℂ)) )) =
        -(∑ i : SpatialIndex, TTInitialData.spatialPartial i (fun u => TTInitialData.initialA N nu.1.1
          (SelectedWaveAxes.unitAmplitude nu.2) (point N nu.1.1 nu.1.2) u i j) y) := by
  simp_rw [A_partial_real_restriction]
  simp only [Finset.sum_neg_distrib]

theorem B_real_divergence_eq_complex (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ)
    (j : SpatialIndex) :
    (∑ i : SpatialIndex, ActualConstraintPrincipal.spatialPartial i (fun x => B N nu x i j)
      (slicePoint 0 (fun a => (y a : ℂ)) )) =
        -(∑ i : SpatialIndex, TTInitialData.spatialPartial i (fun u => TTInitialData.initialB N nu.1.1
          (SelectedWaveAxes.unitAmplitude nu.2) (point N nu.1.1 nu.1.2) u i j) y) := by
  simp_rw [B_partial_real_restriction]
  simp only [Finset.sum_neg_distrib]

theorem A_complex_divergence (N : ℕ) (nu : Mode N) (x : Point) (j : SpatialIndex) :
    (∑ i : SpatialIndex, ActualConstraintPrincipal.spatialPartial i (fun y => A N nu y i j) x) = 0 := by
  let f : Point → SpatialMatrix := fun z a b =>
    frameSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2)) z a.succ b.succ
  have ht : (∑ i : SpatialIndex, framePartial i.succ (fun z => f z i j) (seedPointCLM x)) = 0 :=
    (normalized_gauged_TT N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2)
      (point N nu.1.1 nu.1.2) (seedPointCLM x)).2 j
  calc
    _ = ∑ i : SpatialIndex, framePartial i.succ (fun z => -f z i j) (seedPointCLM x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact complex_partial_eq_physical_real (fun z => -f z i j) x (analyticAt_A N nu x i j) i
    _ = -(∑ i : SpatialIndex, framePartial i.succ (fun z => f z i j) (seedPointCLM x)) := by
      simp only [framePartial, deriv.fun_neg, Finset.sum_neg_distrib]
    _ = 0 := by rw [ht, neg_zero]

theorem B_complex_divergence (N : ℕ) (nu : Mode N) (x : Point) (j : SpatialIndex) :
    (∑ i : SpatialIndex, ActualConstraintPrincipal.spatialPartial i (fun y => B N nu y i j) x) = 0 := by
  let f : Point → SpatialMatrix := fun z a b =>
    frameSum (fun l => timeAmplitude
      (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l) (sourceFrequency N l)
        (nullCovector (point N nu.1.1 nu.1.2))) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2)) z a.succ b.succ
  have ht : (∑ i : SpatialIndex, framePartial i.succ (fun z => f z i j) (seedPointCLM x)) = 0 := by
    simpa only [frameSum_time_data] using
      (normalized_gauged_time_TT N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2)
        (point N nu.1.1 nu.1.2) (seedPointCLM x)).2 j
  calc
    _ = ∑ i : SpatialIndex, framePartial i.succ (fun z => -f z i j) (seedPointCLM x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact complex_partial_eq_physical_real (fun z => -f z i j) x (analyticAt_B N nu x i j) i
    _ = -(∑ i : SpatialIndex, framePartial i.succ (fun z => f z i j) (seedPointCLM x)) := by
      simp only [framePartial, deriv.fun_neg, Finset.sum_neg_distrib]
    _ = 0 := by rw [ht, neg_zero]

theorem A_complex_TT (N : ℕ) (nu : Mode N) (x : Point) :
    (∑ i : SpatialIndex, A N nu x i i) = 0 ∧
      (∀ j : SpatialIndex, (∑ i : SpatialIndex,
        ActualConstraintPrincipal.spatialPartial i (fun y => A N nu y i j) x) = 0) :=
  ⟨A_trace N nu x, A_complex_divergence N nu x⟩

theorem B_complex_TT (N : ℕ) (nu : Mode N) (x : Point) :
    (∑ i : SpatialIndex, B N nu x i i) = 0 ∧
      (∀ j : SpatialIndex, (∑ i : SpatialIndex,
        ActualConstraintPrincipal.spatialPartial i (fun y => B N nu y i j) x) = 0) :=
  ⟨B_trace N nu x, B_complex_divergence N nu x⟩

end ProjectiveTwistorEinsteinGerms.ActualTTConstraintSeed
