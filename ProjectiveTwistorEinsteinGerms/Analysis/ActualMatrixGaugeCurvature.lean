module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus

/-!
# Actual matrix gauge curvature from a first-order germ intertwiner

Only the same scalar entry's mixed coordinate partials are commuted. The
coframe is not assumed to be a Jacobian, and its inverse is not differentiated.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualMatrixGaugeCurvature

open FixedTangent PlaneWaves CoordinateFields ActualCoordinateCalculus Filter
open scoped Topology BigOperators

abbrev Field := Point → Matrix Index Index ℂ

def AnalyticEntries (F : Field) (x : Point) : Prop :=
  ∀ i j, AnalyticAt ℂ (fun y => F y i j) x

def matrixPartial (a : Index) (F : Field) (x : Point) : Matrix Index Index ℂ :=
  fun i j => coordPartial a (fun y => F y i j) x

theorem coordPartial_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : F →L[ℂ] ℂ) (f : Point → F) (x : Point) (hf : AnalyticAt ℂ f x) (a : Index) :
    coordPartial a (fun y => L (f y)) x = L (fderiv ℂ f x (Pi.single a (1 : ℂ))) := by
  have hd : HasFDerivAt (fun y => L (f y)) (L.comp (fderiv ℂ f x)) x :=
    L.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt
  rw [ActualSpinTaylor.coordPartial_eq_fderiv (fun y => L (f y)) x hd.differentiableAt a,
    hd.fderiv]
  rfl

theorem analyticEntries_mul (F G : Field) (x : Point)
    (hF : AnalyticEntries F x) (hG : AnalyticEntries G x) :
    AnalyticEntries (fun y => F y * G y) x := by
  intro i j
  change AnalyticAt ℂ (fun y => ∑ k : Index, F y i k * G y k j) x
  apply Finset.univ.analyticAt_fun_sum
  intro k _
  exact (hF i k).fun_mul (hG k j)

theorem partial_sub (F G : Field) (x : Point)
    (hF : AnalyticEntries F x) (hG : AnalyticEntries G x) (a : Index) :
    matrixPartial a (fun y => F y - G y) x = matrixPartial a F x - matrixPartial a G x := by
  ext i j
  exact coordPartial_sub (fun y => F y i j) (fun y => G y i j) x
    (hF i j).differentiableAt (hG i j).differentiableAt a

theorem partial_mul (F G : Field) (x : Point)
    (hF : AnalyticEntries F x) (hG : AnalyticEntries G x) (a : Index) :
    matrixPartial a (fun y => F y * G y) x = matrixPartial a F x * G x + F x * matrixPartial a G x := by
  ext i j
  have heq : (fun y => (F y * G y) i j) =
      fun y => ∑ k : Index, F y i k * G y k j := by funext y; exact Matrix.mul_apply
  change coordPartial a (fun y => (F y * G y) i j) x =
    (∑ k : Index, coordPartial a (fun y => F y i k) x * G x k j) +
      ∑ k : Index, F x i k * coordPartial a (fun y => G y k j) x
  rw [heq, coordPartial_finset_sum Finset.univ
    (fun k y => F y i k * G y k j) x
      (fun k _ => (hF i k).differentiableAt.fun_mul (hG k j).differentiableAt) a]
  have hp (k : Index) := coordPartial_mul (fun y => F y i k) (fun y => G y k j) x
    (hF i k).differentiableAt (hG k j).differentiableAt a
  simp_rw [hp]
  exact Finset.sum_add_distrib

theorem partial_congr {F G : Field} {x : Point} (h : F =ᶠ[nhds x] G) (a : Index) :
    matrixPartial a F x = matrixPartial a G x := by
  ext i j
  exact coordPartial_congr (h.mono (fun y hy => congrArg (fun M : Matrix Index Index ℂ => M i j) hy)) a

theorem partial_commute (F : Field) (x : Point) (hF : AnalyticEntries F x) (a b : Index) :
    matrixPartial a (matrixPartial b F) x = matrixPartial b (matrixPartial a F) x := by
  ext i j
  exact coordPartial_commute (fun y => F y i j) x (hF i j) a b

theorem partial_intertwiner_rhs (T G O : Field) (x : Point)
    (hT : AnalyticEntries T x) (hG : AnalyticEntries G x) (hO : AnalyticEntries O x) (a : Index) :
    matrixPartial a (fun y => T y * G y - O y * T y) x =
      (matrixPartial a T x * G x + T x * matrixPartial a G x) -
        (matrixPartial a O x * T x + O x * matrixPartial a T x) := by
  rw [partial_sub _ _ x (analyticEntries_mul T G x hT hG) (analyticEntries_mul O T x hO hT) a,
    partial_mul T G x hT hG a, partial_mul O T x hO hT a]

def curvature (G : Index → Field) (x : Point) (a b : Index) : Matrix Index Index ℂ :=
  matrixPartial a (G b) x - matrixPartial b (G a) x + (G a x * G b x - G b x * G a x)

/-- The input intertwiner is a neighborhood identity, not a desired-curvature
witness. In the native application it is derived from the actual LC connection. -/
theorem curvature_intertwiner (T : Field) (G O : Index → Field) (x : Point)
    (hT : AnalyticEntries T x) (hG : ∀ c, AnalyticEntries (G c) x)
    (hO : ∀ c, AnalyticEntries (O c) x)
    (hfirst : ∀ c, matrixPartial c T =ᶠ[nhds x] (fun y => T y * G c y - O c y * T y)) (a b : Index) :
    T x * curvature G x a b = curvature O x a b * T x := by
  have hab := (partial_congr (hfirst b) a).trans
    (partial_intertwiner_rhs T (G b) (O b) x hT (hG b) (hO b) a)
  have hba := (partial_congr (hfirst a) b).trans
    (partial_intertwiner_rhs T (G a) (O a) x hT (hG a) (hO a) b)
  have he : ((matrixPartial a T x * G b x + T x * matrixPartial a (G b) x) -
      (matrixPartial a (O b) x * T x + O b x * matrixPartial a T x)) -
      ((matrixPartial b T x * G a x + T x * matrixPartial b (G a) x) -
        (matrixPartial b (O a) x * T x + O a x * matrixPartial b T x)) = 0 := by
    rw [← hab, ← hba, partial_commute T x hT a b]
    simp
  have ha := (hfirst a).eq_of_nhds
  have hb := (hfirst b).eq_of_nhds
  rw [ha,hb] at he
  apply sub_eq_zero.mp
  calc
    _ = (((T x * G a x - O a x * T x) * G b x + T x * matrixPartial a (G b) x) -
        (matrixPartial a (O b) x * T x + O b x * (T x * G a x - O a x * T x))) -
        (((T x * G b x - O b x * T x) * G a x + T x * matrixPartial b (G a) x) -
          (matrixPartial b (O a) x * T x + O a x * (T x * G b x - O b x * T x))) := by
      unfold curvature
      noncomm_ring
    _ = 0 := he

theorem curvature_conjugate (T : Field) (G O : Index → Field) (S : Matrix Index Index ℂ)
    (x : Point) (hST : S * T x = 1) (hT : AnalyticEntries T x)
    (hG : ∀ c, AnalyticEntries (G c) x) (hO : ∀ c, AnalyticEntries (O c) x)
    (hfirst : ∀ c, matrixPartial c T =ᶠ[nhds x] (fun y => T y * G c y - O c y * T y)) (a b : Index) :
    curvature G x a b = S * curvature O x a b * T x := by
  calc
    _ = (S * T x) * curvature G x a b := by rw [hST]; simp
    _ = S * (T x * curvature G x a b) := mul_assoc _ _ _
    _ = S * (curvature O x a b * T x) := by
      rw [curvature_intertwiner T G O x hT hG hO hfirst a b]
    _ = _ := (mul_assoc _ _ _).symm

end ProjectiveTwistorEinsteinGerms.ActualMatrixGaugeCurvature
