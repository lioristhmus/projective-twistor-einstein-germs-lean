module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualTTSeedDivergence
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualScalarConstraintAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.JointPartials

/-!
# Actual scalar-curvature variation of the selected TT constraint seed

The connection, Ricci and inverse trace are the same actual spatial objects
of barGamma.  Their amplitude derivatives are calculated from their formulas;
no linearization witness is supplied as input.  The flat scalar formula is
div div H - Delta tr H in the existing spatial coordinate convention.
The TT application is preparation for the scalar CK linear source, not an
existence or uniqueness theorem for delta phi.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TTScalarCurvatureVariation

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal ActualConstraintJets
open ActualTTConstraintSeed ActualScalarConstraintNormal GaussianSpatialEvolution
open scoped BigOperators Topology
open Filter

def linearLower (H : SpatialField) (x : Point) (i j k : SpatialIndex) : ℂ :=
  (spatialPartial i (fun y => H y j k) x + spatialPartial j (fun y => H y i k) x -
    spatialPartial k (fun y => H y i j) x) / 2

def linearRic (H : SpatialField) (x : Point) (i j : SpatialIndex) : ℂ :=
  ∑ a : SpatialIndex, (spatialPartial a (fun y => linearLower H y i j a) x -
    spatialPartial i (fun y => linearLower H y a j a) x)

def linearScalar (H : SpatialField) (x : Point) : ℂ := ∑ i : SpatialIndex, linearRic H x i i

def spatialTrace (H : SpatialField) (x : Point) : ℂ := ∑ i : SpatialIndex, H x i i

def flatDelta (f : Point → ℂ) (x : Point) : ℂ :=
  ∑ i : SpatialIndex, spatialPartial i (spatialPartial i f) x

def divDiv (H : SpatialField) (x : Point) : ℂ :=
  ∑ a : SpatialIndex, spatialPartial a (fun y => ∑ i : SpatialIndex,
    spatialPartial i (fun z => H z i a) y) x

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point} (hf : AnalyticAt ℂ f x)
    (i : SpatialIndex) : HasDerivAt (fun t : ℂ => f (shift x (chartIndex i.succ) t))
      (spatialPartial i f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x (chartIndex i.succ) 0) := by simpa only [shift_zero] using hf
  exact (hf'.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex i.succ))).differentiableAt.hasDerivAt

private theorem partial_finite_sum {I : Type*} [Fintype I] {F : I → Point → ℂ} {x : Point}
    (hF : ∀ k, AnalyticAt ℂ (F k) x) (i : SpatialIndex) :
    spatialPartial i (fun y => ∑ k, F k y) x = ∑ k, spatialPartial i (F k) x :=
  (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => line_hasDerivAt (hF k) i)).deriv

private theorem partial_sub' {f g : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (i : SpatialIndex) :
    spatialPartial i (fun y => f y - g y) x = spatialPartial i f x - spatialPartial i g x :=
  ((line_hasDerivAt hf i).fun_sub (line_hasDerivAt hg i)).deriv

private theorem partial_const_mul (c : ℂ) (f : Point → ℂ) (x : Point) (i : SpatialIndex) :
    spatialPartial i (fun y => c * f y) x = c * spatialPartial i f x :=
  WaveMetricGeometry.coordPartial_const_mul c f x (chartIndex i.succ)

private theorem partial_affine (c d : ℂ) (f : Point → ℂ) (x : Point) (i : SpatialIndex) :
    spatialPartial i (fun y => c + d * f y) x = d * spatialPartial i f x := by
  unfold spatialPartial chartPartial coordPartial
  rw [deriv_const_add, deriv_const_mul_field]

theorem barGamma_line_affine (N : ℕ) (w : Parameters N) (s : ℂ) (x : Point) (i j : SpatialIndex) :
    barGamma N (amplitudeLine N w s) x i j =
      (1 : SpatialMatrix) i j + s * aVariation N w x i j := by
  unfold barGamma amplitudeLine aVariation
  rw [Finset.mul_sum]
  apply congrArg (fun z : ℂ => (1 : SpatialMatrix) i j + z)
  apply Finset.sum_congr rfl
  intro nu _
  ring

theorem analyticAt_aVariation (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => aVariation N w y i j) x := by
  unfold aVariation
  apply Finset.analyticAt_fun_sum
  intro nu _
  exact analyticAt_const.fun_mul (analyticAt_A N nu x i j)

theorem aVariation_symmetric (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    aVariation N w x i j = aVariation N w x j i := by
  unfold aVariation
  apply Finset.sum_congr rfl
  intro nu _
  rw [A_symmetric]

theorem aVariation_trace (N : ℕ) (w : Parameters N) (x : Point) : spatialTrace (aVariation N w) x = 0 := by
  unfold spatialTrace aVariation
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, A_trace, mul_zero, Finset.sum_const_zero]

theorem aVariation_divergence (N : ℕ) (w : Parameters N) (x : Point) (j : SpatialIndex) :
    (∑ i : SpatialIndex, spatialPartial i (fun y => aVariation N w y i j) x) = 0 := by
  have hi (i : SpatialIndex) : spatialPartial i (fun y => aVariation N w y i j) x =
      ∑ nu, w nu * spatialPartial i (fun y => A N nu y i j) x := by
    unfold aVariation
    rw [partial_finite_sum (fun nu => analyticAt_const.fun_mul (analyticAt_A N nu x i j)) i]
    apply Finset.sum_congr rfl
    intro nu _
    exact partial_const_mul (w nu) (fun y => A N nu y i j) x i
  simp_rw [hi]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, A_complex_divergence, mul_zero, Finset.sum_const_zero]

theorem analyticAt_line_metric (N : ℕ) (w : Parameters N) (u : ℂ × Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : ℂ × Point => barGamma N (amplitudeLine N w v.1) v.2 i j) u := by
  simp_rw [barGamma_line_affine]
  exact analyticAt_const.fun_add (analyticAt_fst.fun_mul
    ((analyticAt_aVariation N w u.2 i j).comp (f := fun v : ℂ × Point => v.2) analyticAt_snd))

theorem spatialLower_line (N : ℕ) (w : Parameters N) (s : ℂ) (x : Point) (i j k : SpatialIndex) :
    spatialLowerConnection (barGamma N (amplitudeLine N w s)) x i j k =
      s * linearLower (aVariation N w) x i j k := by
  unfold spatialLowerConnection spatialFirst
  change (spatialPartial i (fun y => barGamma N (amplitudeLine N w s) y j k) x +
    spatialPartial j (fun y => barGamma N (amplitudeLine N w s) y i k) x -
      spatialPartial k (fun y => barGamma N (amplitudeLine N w s) y i j) x) / 2 = _
  simp_rw [barGamma_line_affine, partial_affine]
  unfold linearLower
  ring

theorem connection_line_zero (N : ℕ) (w : Parameters N) (x : Point) (i j k : SpatialIndex) :
    spatialConnection (barGamma N (amplitudeLine N w 0)) x i j k = 0 := by
  rw [spatialConnection_formula]
  simp only [spatialLower_line, zero_mul, mul_zero, Finset.sum_const_zero]

theorem curvature_line_zero (N : ℕ) (w : Parameters N) (x : Point) (a b c d : SpatialIndex) :
    spatialRaisedCurvature (barGamma N (amplitudeLine N w 0)) x a b c d = 0 := by
  unfold spatialRaisedCurvature
  simp_rw [connection_line_zero]
  simp [chartPartial, coordPartial]

theorem ric_line_zero (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    spatialRic (barGamma N (amplitudeLine N w 0)) x i j = 0 := by
  simp only [spatialRic, curvature_line_zero, Finset.sum_const_zero]

theorem analyticAt_line_inverse (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun s : ℂ => (barGamma N (amplitudeLine N w s) x)⁻¹ i j) 0 := by
  have hd : (barGamma N (amplitudeLine N w 0) x).det ≠ 0 := by
    rw [amplitudeLine_zero, barGamma_zero]
    simp
  exact (AnalyticMatrixInverse.analyticAt_inverse_component
    (fun v : ℂ × Point => barGamma N (amplitudeLine N w v.1) v.2)
      (analyticAt_line_metric N w (0, x)) hd i j).comp
        (f := fun s : ℂ => (s, x)) (analyticAt_id.prod analyticAt_const)

theorem connection_hasDerivAt_line (N : ℕ) (w : Parameters N) (x : Point) (i j k : SpatialIndex) :
    HasDerivAt (fun s : ℂ => spatialConnection (barGamma N (amplitudeLine N w s)) x i j k)
      (linearLower (aVariation N w) x i j k) 0 := by
  simp_rw [spatialConnection_formula, spatialLower_line]
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    (analyticAt_line_inverse N w x k l).differentiableAt.hasDerivAt.fun_mul
      ((hasDerivAt_id (0 : ℂ)).mul_const (linearLower (aVariation N w) x i j l)))
  apply h.congr_deriv
  simp [amplitudeLine_zero, barGamma_zero, Matrix.one_apply, ite_mul]

theorem analyticAt_line_connection (N : ℕ) (w : Parameters N) (x : Point) (i j k : SpatialIndex) :
    AnalyticAt ℂ (fun v : ℂ × Point =>
      spatialConnection (barGamma N (amplitudeLine N w v.1)) v.2 i j k) (0, x) := by
  apply ActualScalarConstraintNormal.analyticAt_joint_spatialConnection
    (fun s => barGamma N (amplitudeLine N w s)) (analyticAt_line_metric N w (0, x))
  rw [amplitudeLine_zero, barGamma_zero]
  simp

private theorem parameter_partial_hasDerivAt {F : ℂ × Point → ℂ} {x : Point}
    (hF : AnalyticAt ℂ F (0, x)) (a : SpatialIndex) :
    HasDerivAt (fun s : ℂ => spatialPartial a (fun y => F (s, y)) x)
      (spatialPartial a (fun y => deriv (fun s : ℂ => F (s, y)) 0) x) 0 := by
  have ha := (analyticAt_joint_spatialPartial hF a).comp
    (f := fun s : ℂ => (s, x)) (analyticAt_id.prod analyticAt_const)
  apply ha.differentiableAt.hasDerivAt.congr_deriv
  exact JointPartials.deriv_orderedPartial [chartIndex a.succ] hF

theorem partial_connection_hasDerivAt_line (N : ℕ) (w : Parameters N) (x : Point)
    (a i j k : SpatialIndex) :
    HasDerivAt (fun s : ℂ => spatialPartial a
      (fun y => spatialConnection (barGamma N (amplitudeLine N w s)) y i j k) x)
        (spatialPartial a (fun y => linearLower (aVariation N w) y i j k) x) 0 := by
  have h := parameter_partial_hasDerivAt (analyticAt_line_connection N w x i j k) a
  have he : (fun y => deriv (fun s : ℂ =>
      spatialConnection (barGamma N (amplitudeLine N w s)) y i j k) 0) =
      (fun y => linearLower (aVariation N w) y i j k) := by
    funext y
    exact (connection_hasDerivAt_line N w y i j k).deriv
  rw [he] at h
  exact h

theorem ric_hasDerivAt_line (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => spatialRic (barGamma N (amplitudeLine N w s)) x i j)
      (linearRic (aVariation N w) x i j) 0 := by
  unfold spatialRic spatialRaisedCurvature
  change HasDerivAt (fun s : ℂ => ∑ a : SpatialIndex,
    (spatialPartial a (fun y => spatialConnection (barGamma N (amplitudeLine N w s)) y i j a) x -
      spatialPartial i (fun y => spatialConnection (barGamma N (amplitudeLine N w s)) y a j a) x +
      ∑ n : SpatialIndex,
        (spatialConnection (barGamma N (amplitudeLine N w s)) x a n a *
          spatialConnection (barGamma N (amplitudeLine N w s)) x i j n -
        spatialConnection (barGamma N (amplitudeLine N w s)) x i n a *
          spatialConnection (barGamma N (amplitudeLine N w s)) x a j n))) _ 0
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    ((partial_connection_hasDerivAt_line N w x a i j a).fun_sub
      (partial_connection_hasDerivAt_line N w x i a j a)).fun_add
        (HasDerivAt.fun_sum (u := Finset.univ) (fun n _ =>
          ((connection_hasDerivAt_line N w x a n a).fun_mul
            (connection_hasDerivAt_line N w x i j n)).fun_sub
              ((connection_hasDerivAt_line N w x i n a).fun_mul
                (connection_hasDerivAt_line N w x a j n)))))
  apply h.congr_deriv
  simp only [connection_line_zero, mul_zero, zero_mul, add_zero, sub_self,
    Finset.sum_const_zero, linearRic]

theorem scalar_hasDerivAt_line (N : ℕ) (w : Parameters N) (x : Point) :
    HasDerivAt (fun s : ℂ => spatialScalar (barGamma N (amplitudeLine N w s)) x)
      (linearScalar (aVariation N w) x) 0 := by
  unfold spatialScalar
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (analyticAt_line_inverse N w x i j).differentiableAt.hasDerivAt.fun_mul
        (ric_hasDerivAt_line N w x i j)))
  apply h.congr_deriv
  simp only [ric_line_zero, mul_zero, zero_add]
  simp [amplitudeLine_zero, barGamma_zero, Matrix.one_apply, ite_mul, linearScalar]

private theorem second_partial_sum {F : SpatialIndex → Point → ℂ} {x : Point}
    (hF : ∀ k, AnalyticAt ℂ (F k) x) (a : SpatialIndex) :
    spatialPartial a (spatialPartial a (fun y => ∑ k, F k y)) x =
      ∑ k, spatialPartial a (spatialPartial a (F k)) x := by
  have he : spatialPartial a (fun y => ∑ k, F k y) =ᶠ[𝓝 x]
      (fun y => ∑ k, spatialPartial a (F k) y) :=
    (eventually_all.2 (fun k => (hF k).eventually_analyticAt)).mono
      (fun _ hy => partial_sum hy a)
  rw [partial_congr he a, partial_sum (fun k => analytic_partial (hF k) a) a]

theorem linearScalar_flat_formula (H : SpatialField) (x : Point)
    (hsym : ∀ y i j, H y i j = H y j i)
    (hH : ∀ i j, AnalyticAt ℂ (fun y => H y i j) x) :
    linearScalar H x = divDiv H x - flatDelta (spatialTrace H) x := by
  have hdiag (i a : SpatialIndex) : (fun y => linearLower H y i i a) =
      (fun y => spatialPartial i (fun z => H z i a) y -
        (1 / 2 : ℂ) * spatialPartial a (fun z => H z i i) y) := by
    funext y
    unfold linearLower
    ring
  have hcross (a i : SpatialIndex) : (fun y => linearLower H y a i a) =
      (fun y => (1 / 2 : ℂ) * spatialPartial i (fun z => H z a a) y) := by
    funext y
    have he : (fun z => H z i a) = (fun z => H z a i) := funext (fun z => hsym z i a)
    unfold linearLower
    rw [he]
    ring
  have hd (i a : SpatialIndex) : spatialPartial a (fun y => linearLower H y i i a) x =
      spatialPartial a (spatialPartial i (fun y => H y i a)) x -
        (1 / 2 : ℂ) * spatialPartial a (spatialPartial a (fun y => H y i i)) x := by
    rw [hdiag, partial_sub' (analytic_partial (hH i a) i)
      (analyticAt_const.fun_mul (analytic_partial (hH i i) a)) a, partial_const_mul]
  have hc (i a : SpatialIndex) : spatialPartial i (fun y => linearLower H y a i a) x =
      (1 / 2 : ℂ) * spatialPartial i (spatialPartial i (fun y => H y a a)) x := by
    rw [hcross]
    exact partial_const_mul (1 / 2 : ℂ) _ x i
  have hv : divDiv H x = ∑ i : SpatialIndex, ∑ a : SpatialIndex,
      spatialPartial a (spatialPartial i (fun y => H y i a)) x := by
    calc
      _ = ∑ a : SpatialIndex, ∑ i : SpatialIndex,
          spatialPartial a (spatialPartial i (fun y => H y i a)) x := by
        unfold divDiv
        apply Finset.sum_congr rfl
        intro a _
        exact partial_sum (fun i => analytic_partial (hH i a) i) a
      _ = _ := Finset.sum_comm
  have ht : flatDelta (spatialTrace H) x = ∑ i : SpatialIndex, ∑ a : SpatialIndex,
      spatialPartial i (spatialPartial i (fun y => H y a a)) x := by
    unfold flatDelta spatialTrace
    apply Finset.sum_congr rfl
    intro i _
    exact second_partial_sum (fun a => hH a a) i
  have he : (∑ i : SpatialIndex, ∑ a : SpatialIndex,
      spatialPartial a (spatialPartial a (fun y => H y i i)) x) =
      ∑ i : SpatialIndex, ∑ a : SpatialIndex,
        spatialPartial i (spatialPartial i (fun y => H y a a)) x := Finset.sum_comm
  have hhalf (f : SpatialIndex → SpatialIndex → ℂ) :
      (∑ i, ∑ a, (1 / 2 : ℂ) * f i a) = (1 / 2 : ℂ) * (∑ i, ∑ a, f i a) := by
    simp only [Finset.mul_sum]
  unfold linearScalar linearRic
  simp_rw [hd, hc]
  rw [hv, ht]
  simp only [Finset.sum_sub_distrib]
  rw [hhalf, hhalf, he]
  ring

theorem linearScalar_aVariation_zero (N : ℕ) (w : Parameters N) (x : Point) :
    linearScalar (aVariation N w) x = 0 := by
  rw [linearScalar_flat_formula (aVariation N w) x (aVariation_symmetric N w) (analyticAt_aVariation N w x)]
  unfold divDiv flatDelta spatialTrace
  simp_rw [aVariation_divergence]
  have ht (y : Point) : (∑ i : SpatialIndex, aVariation N w y i i) = 0 := aVariation_trace N w y
  simp_rw [ht]
  simp [spatialPartial, chartPartial, coordPartial]

theorem scalar_hasDerivAt_line_flat_formula (N : ℕ) (w : Parameters N) (x : Point) :
    HasDerivAt (fun s : ℂ => spatialScalar (barGamma N (amplitudeLine N w s)) x)
      (divDiv (aVariation N w) x - flatDelta (spatialTrace (aVariation N w)) x) 0 :=
  (scalar_hasDerivAt_line N w x).congr_deriv
    (linearScalar_flat_formula (aVariation N w) x (aVariation_symmetric N w) (analyticAt_aVariation N w x))

theorem scalar_hasDerivAt_line_zero (N : ℕ) (w : Parameters N) (x : Point) :
    HasDerivAt (fun s : ℂ => spatialScalar (barGamma N (amplitudeLine N w s)) x) 0 0 :=
  (scalar_hasDerivAt_line N w x).congr_deriv (linearScalar_aVariation_zero N w x)

theorem deriv_scalar_line_zero (N : ℕ) (w : Parameters N) (x : Point) :
    deriv (fun s : ℂ => spatialScalar (barGamma N (amplitudeLine N w s)) x) 0 = 0 :=
  (scalar_hasDerivAt_line_zero N w x).deriv

theorem fderiv_scalar_zero (N : ℕ) (x : Point) :
    fderiv ℂ (fun c : Parameters N => spatialScalar (barGamma N c) x) 0 = 0 := by
  have hd : (barGamma N 0 x).det ≠ 0 := by rw [barGamma_zero]; simp
  have hR : AnalyticAt ℂ (fun c : Parameters N => spatialScalar (barGamma N c) x) 0 :=
    (ActualScalarConstraintNormal.analyticAt_joint_spatialScalar (barGamma N)
      (analyticAt_barGamma N (0, x)) hd).comp
        (f := fun c : Parameters N => (c, x)) (analyticAt_id.prod analyticAt_const)
  ext w
  have hl : HasDerivAt (amplitudeLine N w) w 0 := by
    simpa only [amplitudeLine, id_eq, one_smul] using! ((hasDerivAt_id (0 : ℂ)).smul_const w)
  have h := hR.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (amplitudeLine_zero N w).symm
  exact h.unique (scalar_hasDerivAt_line_zero N w x)

end ProjectiveTwistorEinsteinGerms.TTScalarCurvatureVariation
