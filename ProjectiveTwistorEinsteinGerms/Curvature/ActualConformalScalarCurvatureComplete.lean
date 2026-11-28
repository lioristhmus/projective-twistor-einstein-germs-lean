module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConformalScalarCurvature
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConformalDivergence
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualScalarConstraintAnalytic
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualTTConstraintSeed
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualGaussianConstraintBridge
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import ProjectiveTwistorEinsteinGerms.Analysis.CKScalarMajorant
public import ProjectiveTwistorEinsteinGerms.Curvature.TTScalarCurvatureVariation
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

set_option autoImplicit false

/-!
# Finite contractions for the actual conformal scalar-curvature correction

This revision preserves the fixed reduction and works with its same computed
LC correction.  The source below proves the scalar linear/quadratic finite
contractions as algebraic lemmas.  An actual endpoint is added only after
the local derivative identities have been derived, never as witness fields.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualConformalScalarCurvatureComplete

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualConformalConstraintTransform ActualConformalScalarCurvature
open scoped BigOperators Topology
open Filter

private abbrev Conn := SpatialIndex → SpatialIndex → SpatialIndex → ℂ

private def conformalC (M G : SpatialMatrix) (r : SpatialVector) : Conn := fun i j k =>
  2 * ((if k = i then 1 else 0) * r j + (if k = j then 1 else 0) * r i -
    M i j * (∑ l : SpatialIndex, G k l * r l))

private theorem conformalC_traces (M G : SpatialMatrix) (r : SpatialVector)
    (hGs : ∀ i j, G i j = G j i)
    (hp : ∀ j k, (∑ i : SpatialIndex, G i j * M i k) = if j = k then 1 else 0) :
    (∀ j : SpatialIndex, (∑ a : SpatialIndex, conformalC M G r a j a) = 6 * r j) ∧
    (∀ k : SpatialIndex, (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      G i j * conformalC M G r i j k) = -2 * (∑ l : SpatialIndex, G k l * r l)) := by
  classical
  have htr : (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * M i j) = 3 := by
    rw [Finset.sum_comm]
    simp_rw [hp]
    norm_num [Fin.sum_univ_three]
  have hMr (j : SpatialIndex) :
      (∑ a : SpatialIndex, M a j * (∑ l : SpatialIndex, G a l * r l)) = r j := by
    calc
      _ = ∑ l : SpatialIndex, r l * (∑ a : SpatialIndex, G a l * M a j) := by
        simp only [Fin.sum_univ_three]
        ring
      _ = _ := by simp_rw [hp]; simp [mul_ite]
  refine ⟨?_, ?_⟩
  · intro j
    have h := hMr j
    fin_cases j <;> simp [conformalC, Fin.sum_univ_three] at h ⊢ <;>
      linear_combination -2 * h
  · intro k
    have h1 : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        G i j * ((if k = i then 1 else 0) * r j)) = ∑ l : SpatialIndex, G k l * r l := by
      calc
        _ = ∑ i : SpatialIndex, if k = i then (∑ j : SpatialIndex, G k j * r j) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : k = i
          · subst i; simp
          · simp [hi]
        _ = _ := by simp
    have h2 : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        G i j * ((if k = j then 1 else 0) * r i)) = ∑ l : SpatialIndex, G k l * r l := by
      simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      apply Finset.sum_congr rfl
      intro i _
      rw [hGs i k]
    have h3 : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        G i j * (M i j * (∑ l : SpatialIndex, G k l * r l))) =
        3 * (∑ l : SpatialIndex, G k l * r l) := by
      calc
        _ = (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * M i j) *
            (∑ l : SpatialIndex, G k l * r l) := by
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [htr]
    calc
      _ = 2 * ((∑ i : SpatialIndex, ∑ j : SpatialIndex,
            G i j * ((if k = i then 1 else 0) * r j)) +
          (∑ i : SpatialIndex, ∑ j : SpatialIndex,
            G i j * ((if k = j then 1 else 0) * r i)) -
          (∑ i : SpatialIndex, ∑ j : SpatialIndex,
            G i j * (M i j * (∑ l : SpatialIndex, G k l * r l)))) := by
        simp only [conformalC, Fin.sum_univ_three]
        ring
      _ = _ := by rw [h1, h2, h3]; ring

private theorem quadratic_trace (M G : SpatialMatrix) (r : SpatialVector) (C : Conn)
    (hc : ∀ i j k, C i j k = conformalC M G r i j k)
    (hcs : ∀ i j k, C i j k = C j i k)
    (hp : ∀ j k, (∑ i : SpatialIndex, G i j * M i k) = if j = k then 1 else 0)
    (ht : ∀ j : SpatialIndex, (∑ a : SpatialIndex, C a j a) = 6 * r j)
    (hv : ∀ k : SpatialIndex, (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * C i j k) =
      -2 * (∑ l : SpatialIndex, G k l * r l)) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j *
      (∑ a : SpatialIndex, ∑ n : SpatialIndex,
        (C a n a * C i j n - C i n a * C a j n))) =
      -8 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * r i * r j) := by
  classical
  let u : SpatialVector := fun k => ∑ l : SpatialIndex, G k l * r l
  have h1 : (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
      G i j * (C a n a * C i j n)) =
      -12 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * r i * r j) := by
    calc
      _ = ∑ n : SpatialIndex, (∑ a : SpatialIndex, C a n a) *
          (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * C i j n) := by
        simp only [Fin.sum_univ_three]; ring
      _ = _ := by simp_rw [ht, hv]; simp only [Fin.sum_univ_three]; ring
  have h2a : (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
      2 * G i j * ((if a = i then 1 else 0) * r n) * C a j n) =
      -4 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * r i * r j) := by
    calc
      _ = 2 * (∑ n : SpatialIndex, r n *
          (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * C i j n)) := by
        simp [Fin.sum_univ_three]; ring
      _ = _ := by simp_rw [hv]; simp only [Fin.sum_univ_three]; ring
  have h2b : (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
      2 * G i j * ((if a = n then 1 else 0) * r i) * C a j n) =
      12 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * r i * r j) := by
    calc
      _ = 2 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * r i *
          (∑ a : SpatialIndex, C a j a)) := by
        simp [Fin.sum_univ_three]; ring
      _ = _ := by simp_rw [ht]; simp only [Fin.sum_univ_three]; ring
  have hct (a : SpatialIndex) : (∑ j : SpatialIndex, C a j j) = 6 * r a := by
    calc
      _ = ∑ j : SpatialIndex, C j a j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hcs a j j]
      _ = _ := ht a
  have h2c : (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
      2 * G i j * (M i n * u a) * C a j n) =
      12 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * r i * r j) := by
    calc
      _ = 2 * (∑ a : SpatialIndex, u a * (∑ j : SpatialIndex, ∑ n : SpatialIndex,
          (∑ i : SpatialIndex, G i j * M i n) * C a j n)) := by
        simp only [Fin.sum_univ_three]; ring
      _ = 2 * (∑ a : SpatialIndex, u a * (∑ j : SpatialIndex, C a j j)) := by
        simp_rw [hp]
        simp [ite_mul]
      _ = _ := by simp_rw [hct]; simp only [u, Fin.sum_univ_three]; ring
  have h2 : (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
      G i j * (C i n a * C a j n)) =
      -4 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * r i * r j) := by
    have he (i j a n : SpatialIndex) :
        G i j * (C i n a * C a j n) =
          2 * G i j * ((if a = i then 1 else 0) * r n) * C a j n +
          2 * G i j * ((if a = n then 1 else 0) * r i) * C a j n -
          2 * G i j * (M i n * u a) * C a j n := by
      rw [hc i n a]
      dsimp only [conformalC, u]
      ring
    simp_rw [he]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h2a, h2b, h2c]
    ring
  simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2]
  simp only [← Finset.mul_sum]
  ring

private theorem linear_trace (G : SpatialMatrix) (r : SpatialVector) (Gamma C : Conn)
    (DG : SpatialIndex → SpatialMatrix) (Dr : SpatialMatrix)
    (DC : SpatialIndex → Conn)
    (hTor : ∀ i j k, Gamma i j k = Gamma j i k)
    (hDG : ∀ a i j, DG a i j =
      -(∑ k : SpatialIndex, Gamma a k i * G k j) -
        (∑ k : SpatialIndex, Gamma a k j * G i k))
    (ht : ∀ j, (∑ a : SpatialIndex, C a j a) = 6 * r j)
    (hv : ∀ k, (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * C i j k) =
      -2 * (∑ l : SpatialIndex, G k l * r l))
    (hdt : ∀ i j, (∑ a : SpatialIndex, DC i a j a) = 6 * Dr i j)
    (hdv : ∀ a k, (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (DG a i j * C i j k + G i j * DC a i j k)) =
      -2 * (∑ l : SpatialIndex, (DG a k l * r l + G k l * Dr a l))) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j *
      ((∑ a : SpatialIndex, (DC a i j a - DC i a j a)) +
        (∑ a : SpatialIndex, ∑ n : SpatialIndex,
          (Gamma a n a * C i j n + C a n a * Gamma i j n -
            Gamma i n a * C a j n - C i n a * Gamma a j n)))) =
      -8 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j *
        (Dr i j - ∑ k : SpatialIndex, Gamma i j k * r k)) := by
  have hA : (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex,
      G i j * DC a i j a) =
      -2 * (∑ a : SpatialIndex, ∑ l : SpatialIndex, DG a a l * r l) -
      2 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * Dr i j) -
      (∑ a : SpatialIndex, ∑ i : SpatialIndex, ∑ j : SpatialIndex, DG a i j * C i j a) := by
    have hh : (∑ a : SpatialIndex, ∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (DG a i j * C i j a + G i j * DC a i j a)) =
        ∑ a : SpatialIndex, -2 * (∑ l : SpatialIndex, (DG a a l * r l + G a l * Dr a l)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact hdv a a
    simp only [Fin.sum_univ_three] at hh ⊢
    linear_combination hh
  have hB : (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j *
      (∑ a : SpatialIndex, DC i a j a)) =
      6 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * Dr i j) := by
    simp_rw [hdt]
    simp only [Fin.sum_univ_three]
    ring
  have hX1 : (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
      G i j * (Gamma a n a * C i j n)) =
      -2 * (∑ a : SpatialIndex, ∑ n : SpatialIndex, Gamma a n a *
        (∑ l : SpatialIndex, G n l * r l)) := by
    calc
      _ = ∑ a : SpatialIndex, ∑ n : SpatialIndex, Gamma a n a *
          (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * C i j n) := by
        simp only [Fin.sum_univ_three]; ring
      _ = _ := by simp_rw [hv]; simp only [Fin.sum_univ_three]; ring
  have hX2 : (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
      G i j * (C a n a * Gamma i j n)) =
      6 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ k : SpatialIndex,
        G i j * Gamma i j k * r k) := by
    calc
      _ = ∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ n : SpatialIndex,
          G i j * Gamma i j n * (∑ a : SpatialIndex, C a n a) := by
        simp only [Fin.sum_univ_three]; ring
      _ = _ := by simp_rw [ht]; simp only [Fin.sum_univ_three]; ring
  have hCancel :
      -(∑ a : SpatialIndex, ∑ i : SpatialIndex, ∑ j : SpatialIndex, DG a i j * C i j a) -
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
        G i j * (Gamma i n a * C a j n)) -
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
        G i j * (C i n a * Gamma a j n)) = 0 := by
    simp_rw [hDG]
    simp only [Fin.sum_univ_three]
    simp only [hTor 1 0 0, hTor 1 0 1, hTor 1 0 2,
      hTor 2 0 0, hTor 2 0 1, hTor 2 0 2,
      hTor 2 1 0, hTor 2 1 1, hTor 2 1 2]
    ring
  have hRest :
      -2 * (∑ a : SpatialIndex, ∑ l : SpatialIndex, DG a a l * r l) -
      2 * (∑ a : SpatialIndex, ∑ n : SpatialIndex, Gamma a n a *
        (∑ l : SpatialIndex, G n l * r l)) =
      2 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ k : SpatialIndex,
        G i j * Gamma i j k * r k) := by
    simp_rw [hDG]
    simp only [Fin.sum_univ_three]
    ring
  have hBflat : (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex,
      G i j * DC i a j a) =
      6 * (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * Dr i j) := by
    simpa only [Finset.mul_sum] using hB
  calc
    _ = (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, G i j * DC a i j a) -
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, G i j * DC i a j a) +
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
          G i j * (Gamma a n a * C i j n)) +
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
          G i j * (C a n a * Gamma i j n)) -
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
          G i j * (Gamma i n a * C a j n)) -
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ a : SpatialIndex, ∑ n : SpatialIndex,
          G i j * (C i n a * Gamma a j n)) := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      ring
    _ = -8 * ((∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * Dr i j) -
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ k : SpatialIndex,
          G i j * Gamma i j k * r k)) := by
      rw [hA, hBflat, hX1, hX2]
      linear_combination hCancel + hRest
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

private theorem inverse_pair (M : SpatialMatrix) (hd : M.det ≠ 0)
    (hs : ∀ i j, M i j = M j i) :
    (∀ i j, M⁻¹ i j = M⁻¹ j i) ∧
    (∀ j k, (∑ i : SpatialIndex, M⁻¹ i j * M i k) = if j = k then 1 else 0) := by
  have hG (i j : SpatialIndex) : M⁻¹ i j = M⁻¹ j i := by
    have ht : M.transpose = M := by ext a b; exact hs b a
    have hi : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht]
    exact congrArg (fun B : SpatialMatrix => B j i) hi
  refine ⟨hG, ?_⟩
  intro j k
  calc
    _ = ∑ i : SpatialIndex, M⁻¹ j i * M i k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hG i j]
    _ = _ := by
      simpa only [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun B : SpatialMatrix => B j k)
          (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hd))

private theorem connection_torsion (M : SpatialField) (x : Point)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, M y i j = M y j i) (i j k : SpatialIndex) :
    connection3 M x i j k = connection3 M x j i k := by
  simp only [connection3, chartConnection_spatial_spatial_spatial]
  apply Finset.sum_congr rfl
  intro l _
  have hd := partial_congr (hs.mono (fun _ hy => hy i j)) l
  change (M x)⁻¹ k l *
      ((spatialPartial i (fun y => M y j l) x + spatialPartial j (fun y => M y i l) x -
        spatialPartial l (fun y => M y i j) x) / 2) =
    (M x)⁻¹ k l *
      ((spatialPartial j (fun y => M y i l) x + spatialPartial i (fun y => M y j l) x -
        spatialPartial l (fun y => M y j i) x) / 2)
  rw [hd]
  ring

private theorem reciprocal_partial {phi : Point → ℂ} {x : Point}
    (hphi : AnalyticAt ℂ phi x) (h0 : phi x ≠ 0) (a : SpatialIndex) :
    spatialPartial a (fun y => (phi y)⁻¹) x = -(phi x ^ 2)⁻¹ * spatialPartial a phi x := by
  have he : (fun y => phi y * (phi y)⁻¹) =ᶠ[𝓝 x] (fun _ => (1 : ℂ)) :=
    (hphi.continuousAt.eventually_ne h0).mono (fun _ hy => mul_inv_cancel₀ hy)
  have hz : spatialPartial a (fun y => phi y * (phi y)⁻¹) x = 0 := by
    rw [partial_congr he a]
    simp [spatialPartial, chartPartial, coordPartial]
  rw [partial_mul hphi (hphi.fun_inv h0) a] at hz
  apply mul_left_cancel₀ h0
  have heq : phi x * spatialPartial a (fun y => (phi y)⁻¹) x =
      -spatialPartial a phi x * (phi x)⁻¹ := by linear_combination hz
  rw [heq]
  field_simp [h0]

/-- The actual conformal scalar-curvature law for the same ordinary inverse,
coordinate spatial LC, spatial Ricci and scalar/Laplacian constructions.
All metric symmetry assumptions are local germs. -/
theorem actual_conformal_scalar_curvature
    (M : SpatialField) (phi : Point → ℂ) (x : Point)
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x)
    (hphi : AnalyticAt ℂ phi x) (hdet : (M x).det ≠ 0) (h0 : phi x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, M y i j = M y j i) :
    let gamma : SpatialField := fun y i j => phi y ^ 4 * M y i j;
    spatialScalar gamma x = (phi x ^ 5)⁻¹ *
      (spatialScalar M x * phi x - 8 * spatialLaplacian M phi x) := by
  classical
  let gamma : SpatialField := fun y i j => phi y ^ 4 * M y i j
  let G : SpatialMatrix := (M x)⁻¹
  let r : Point → SpatialVector := fun y i => (phi y)⁻¹ * spatialPartial i phi y
  let C : Point → Conn := fun y i j k => 2 * (phi y)⁻¹ *
    ((if k = i then 1 else 0) * spatialPartial j phi y +
      (if k = j then 1 else 0) * spatialPartial i phi y -
      M y i j * (∑ l : SpatialIndex, (M y)⁻¹ k l * spatialPartial l phi y))
  let Gamma : Conn := connection3 M x
  let DG : SpatialIndex → SpatialMatrix := fun a i j => spatialPartial a (fun y => (M y)⁻¹ i j) x
  let Dr : SpatialMatrix := fun i j => spatialPartial i (fun y => r y j) x
  let DC : SpatialIndex → Conn := fun a i j k => spatialPartial a (fun y => C y i j k) x
  let Q : SpatialMatrix := fun i j =>
    (∑ a : SpatialIndex, (DC a i j a - DC i a j a)) +
    (∑ a : SpatialIndex, ∑ n : SpatialIndex,
      (Gamma a n a * C x i j n + C x a n a * Gamma i j n -
        Gamma i n a * C x a j n - C x i n a * Gamma a j n)) +
    (∑ a : SpatialIndex, ∑ n : SpatialIndex,
      (C x a n a * C x i j n - C x i n a * C x a j n))
  have hReduction := actual_conformal_scalar_curvature_reduction M phi x hM hphi hdet h0 hs
  rcases hReduction with ⟨hInverse, hMC, hScalar⟩
  have hs0 (i j : SpatialIndex) : M x i j = M x j i := by
    have he : (fun y => M y i j) =ᶠ[𝓝 x] (fun y => M y j i) :=
      hs.mono (fun _ hy => hy i j)
    exact he.eq_of_nhds
  have hPair := inverse_pair (M x) hdet hs0
  have hG (i j : SpatialIndex) : AnalyticAt ℂ (fun y => (M y)⁻¹ i j) x :=
    AnalyticMatrixInverse.analyticAt_inverse_component M hM hdet i j
  have hr (i : SpatialIndex) : AnalyticAt ℂ (fun y => r y i) x :=
    (hphi.fun_inv h0).fun_mul (analytic_partial hphi i)
  have hCform (y : Point) (i j k : SpatialIndex) :
      C y i j k = conformalC (M y) (M y)⁻¹ (r y) i j k := by
    simp only [C, r, conformalC, Fin.sum_univ_three]
    ring
  have hC (i j k : SpatialIndex) : AnalyticAt ℂ (fun y => C y i j k) x := by
    have hu : AnalyticAt ℂ (fun y => ∑ l : SpatialIndex, (M y)⁻¹ k l * spatialPartial l phi y) x := by
      apply Finset.analyticAt_fun_sum
      intro l _
      exact (hG k l).fun_mul (analytic_partial hphi l)
    exact (analyticAt_const.fun_mul (hphi.fun_inv h0)).fun_mul
      (((analyticAt_const.fun_mul (analytic_partial hphi j)).fun_add
        (analyticAt_const.fun_mul (analytic_partial hphi i))).fun_sub ((hM i j).fun_mul hu))
  have hnear : ∀ᶠ y in 𝓝 x, (M y).det ≠ 0 ∧ (∀ i j, M y i j = M y j i) :=
    ((AnalyticMatrixInverse.analyticAt_det M hM).continuousAt.eventually_ne hdet).and hs
  have htN (j : SpatialIndex) : (fun y => ∑ a : SpatialIndex, C y a j a) =ᶠ[𝓝 x]
      (fun y => 6 * r y j) := by
    filter_upwards [hnear] with y hy
    have hp := inverse_pair (M y) hy.1 hy.2
    simpa only [hCform] using (conformalC_traces (M y) (M y)⁻¹ (r y) hp.1 hp.2).1 j
  have hvN (k : SpatialIndex) :
      (fun y => ∑ i : SpatialIndex, ∑ j : SpatialIndex, (M y)⁻¹ i j * C y i j k) =ᶠ[𝓝 x]
        (fun y => -2 * (∑ l : SpatialIndex, (M y)⁻¹ k l * r y l)) := by
    filter_upwards [hnear] with y hy
    have hp := inverse_pair (M y) hy.1 hy.2
    simpa only [hCform] using (conformalC_traces (M y) (M y)⁻¹ (r y) hp.1 hp.2).2 k
  have ht (j : SpatialIndex) : (∑ a : SpatialIndex, C x a j a) = 6 * r x j :=
    (htN j).eq_of_nhds
  have hv (k : SpatialIndex) : (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * C x i j k) =
      -2 * (∑ l : SpatialIndex, G k l * r x l) := (hvN k).eq_of_nhds
  have hdt (i j : SpatialIndex) : (∑ a : SpatialIndex, DC i a j a) = 6 * Dr i j := by
    have he := partial_congr (htN j) i
    rw [partial_sum (fun a => hC a j a) i,
      partial_mul analyticAt_const (hr j) i] at he
    have hc : spatialPartial i (fun _ : Point => (6 : ℂ)) x = 0 := by
      simp [spatialPartial, chartPartial, coordPartial]
    rw [hc, zero_mul, zero_add] at he
    exact he
  have hdv (a k : SpatialIndex) :
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (DG a i j * C x i j k + G i j * DC a i j k)) =
      -2 * (∑ l : SpatialIndex, (DG a k l * r x l + G k l * Dr a l)) := by
    have hL : spatialPartial a
        (fun y => ∑ i : SpatialIndex, ∑ j : SpatialIndex, (M y)⁻¹ i j * C y i j k) x =
        ∑ i : SpatialIndex, ∑ j : SpatialIndex,
          (DG a i j * C x i j k + G i j * DC a i j k) := by
      rw [partial_sum (fun i => Finset.analyticAt_fun_sum Finset.univ
        (fun j _ => (hG i j).fun_mul (hC i j k))) a]
      apply Finset.sum_congr rfl
      intro i _
      rw [partial_sum (fun j => (hG i j).fun_mul (hC i j k)) a]
      apply Finset.sum_congr rfl
      intro j _
      exact partial_mul (hG i j) (hC i j k) a
    have hU : AnalyticAt ℂ (fun y => ∑ l : SpatialIndex, (M y)⁻¹ k l * r y l) x :=
      Finset.analyticAt_fun_sum Finset.univ (fun l _ => (hG k l).fun_mul (hr l))
    have hR : spatialPartial a
        (fun y => -2 * (∑ l : SpatialIndex, (M y)⁻¹ k l * r y l)) x =
        -2 * (∑ l : SpatialIndex, (DG a k l * r x l + G k l * Dr a l)) := by
      rw [partial_mul analyticAt_const hU a]
      have hc : spatialPartial a (fun _ : Point => (-2 : ℂ)) x = 0 := by
        simp [spatialPartial, chartPartial, coordPartial]
      rw [hc, zero_mul, zero_add, partial_sum (fun l => (hG k l).fun_mul (hr l)) a]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      exact partial_mul (hG k l) (hr l) a
    exact hL.symm.trans ((partial_congr (hvN k) a).trans hR)
  have hDG (a i j : SpatialIndex) : DG a i j =
      -(∑ k : SpatialIndex, Gamma a k i * G k j) -
        (∑ k : SpatialIndex, Gamma a k j * G i k) := by
    let H : SpatialMatrix := fun b c => spatialPartial a (fun y => M y b c) x
    let T : SpatialMatrix := fun b c => Gamma a c b
    have hH : H = T.transpose * M x + M x * T := by
      ext b c
      change spatialPartial a (fun y => M y b c) x =
        (∑ k : SpatialIndex, Gamma a b k * M x k c) +
        (∑ k : SpatialIndex, M x b k * Gamma a c k)
      have he := hMC a b c
      simpa only [Fin.sum_univ_three, mul_comm] using he
    have hD : DG a = -((G * H) * G) := by
      ext b c
      change spatialPartial a (fun y => (M y)⁻¹ b c) x = -(((G * H) * G) b c)
      rw [hInverse a b c]
      change -(∑ k : SpatialIndex, ∑ l : SpatialIndex, G b k * H k l * G l c) =
        -(∑ l : SpatialIndex, (∑ k : SpatialIndex, G b k * H k l) * G l c)
      congr 1
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    have hGM : G * M x = 1 := Matrix.nonsing_inv_mul (M x) (isUnit_iff_ne_zero.mpr hdet)
    have hMG : M x * G = 1 := Matrix.mul_nonsing_inv (M x) (isUnit_iff_ne_zero.mpr hdet)
    have hP : (G * H) * G = G * T.transpose + T * G := by
      calc
        _ = (G * T.transpose) * (M x * G) + (G * M x) * (T * G) := by
          rw [hH]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = _ := by rw [hMG, hGM, Matrix.mul_one, Matrix.one_mul]
    rw [hP] at hD
    have hij := congrArg (fun B : SpatialMatrix => B i j) hD
    change DG a i j = -((∑ k : SpatialIndex, G i k * Gamma a k j) +
      (∑ k : SpatialIndex, Gamma a k i * G k j)) at hij
    have hcomm : (∑ k : SpatialIndex, G i k * Gamma a k j) =
        (∑ k : SpatialIndex, Gamma a k j * G i k) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hij, hcomm]
    ring
  have hTor (i j k : SpatialIndex) : Gamma i j k = Gamma j i k := connection_torsion M x hs i j k
  have hcs (i j k : SpatialIndex) : C x i j k = C x j i k := by
    simp only [hCform]
    dsimp only [conformalC]
    rw [hs0 i j]
    ring
  have hLinear := linear_trace G (r x) Gamma (C x) DG Dr DC hTor hDG ht hv hdt hdv
  have hQuadratic := quadratic_trace (M x) G (r x) (C x) (hCform x) hcs hPair.2 ht hv
  have hTrace : (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * Q i j) =
      -8 * ((∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j *
        (Dr i j - ∑ k : SpatialIndex, Gamma i j k * r x k)) +
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * r x i * r x j)) := by
    calc
      _ = (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j *
          ((∑ a : SpatialIndex, (DC a i j a - DC i a j a)) +
            (∑ a : SpatialIndex, ∑ n : SpatialIndex,
              (Gamma a n a * C x i j n + C x a n a * Gamma i j n -
                Gamma i n a * C x a j n - C x i n a * Gamma a j n)))) +
          (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j *
            (∑ a : SpatialIndex, ∑ n : SpatialIndex,
              (C x a n a * C x i j n - C x i n a * C x a j n))) := by
        simp only [Q, mul_add, Finset.sum_add_distrib]
      _ = _ := by rw [hLinear, hQuadratic]; ring
  have hDr (i j : SpatialIndex) : Dr i j =
      -(phi x ^ 2)⁻¹ * spatialPartial i phi x * spatialPartial j phi x +
        (phi x)⁻¹ * spatialPartial j (spatialPartial i phi) x := by
    have he := partial_mul (hphi.fun_inv h0) (analytic_partial hphi j) i
    rw [reciprocal_partial hphi h0 i, spatialPartial_commute hphi i j] at he
    exact he
  have hSwap : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      G i j * spatialPartial j (spatialPartial i phi) x) =
      ∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * spatialPartial i (spatialPartial j phi) x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have he : G j i = G i j := hPair.1 j i
    rw [he]
  have hBq : (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j *
      (Dr i j - ∑ k : SpatialIndex, Gamma i j k * r x k)) +
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * r x i * r x j) =
      (phi x)⁻¹ * spatialLaplacian M phi x := by
    calc
      _ = (phi x)⁻¹ *
          ((∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * spatialPartial j (spatialPartial i phi) x) -
            (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j *
              (∑ k : SpatialIndex, Gamma i j k * spatialPartial k phi x))) := by
        simp_rw [hDr]
        simp only [r, Fin.sum_univ_three]
        field_simp [h0]; ring
      _ = _ := by
        rw [hSwap]
        simp only [spatialLaplacian, Gamma, G, Fin.sum_univ_three]
        ring
  have hQ : (∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * Q i j) =
      -8 * (phi x)⁻¹ * spatialLaplacian M phi x := by rw [hTrace, hBq]; ring
  have hR : spatialScalar gamma x = (phi x ^ 4)⁻¹ *
      (spatialScalar M x + ∑ i : SpatialIndex, ∑ j : SpatialIndex, G i j * Q i j) := hScalar
  rw [hQ] at hR
  change spatialScalar gamma x = _
  rw [hR]
  field_simp [h0]; ring

end ProjectiveTwistorEinsteinGerms.ActualConformalScalarCurvatureComplete


namespace ProjectiveTwistorEinsteinGerms.ActualConformalConstraintData

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualConformalConstraintTransform ActualConformalScalarCurvatureComplete
open ActualConformalDivergence
open scoped BigOperators Topology
open Filter

private theorem data_contractions
    (M : SpatialField) (phi : Point → ℂ) (A : Point → SpatialMatrix) (x : Point)
    (hM : ∀ i j : SpatialIndex, AnalyticAt ℂ (fun y => M y i j) x)
    (hphi : AnalyticAt ℂ phi x) (hdet : (M x).det ≠ 0) (h0 : phi x ≠ 0)
    (hs : ∀ i j : SpatialIndex, M x i j = M x j i) :
    let gamma : SpatialField := fun y i j => phi y ^ 4 * M y i j;
    let K : Point → SpatialMatrix := fun y i j => (phi y ^ 2)⁻¹ * A y i j;
    (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j * K x i j) =
      (phi x ^ 6)⁻¹ * (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M x)⁻¹ i j * A x i j) ∧
    bilinearSquare gamma x (K x) = (phi x ^ 12)⁻¹ * bilinearSquare M x (A x) := by
  classical
  let gamma : SpatialField := fun y i j => phi y ^ 4 * M y i j
  let K : Point → SpatialMatrix := fun y i j => (phi y ^ 2)⁻¹ * A y i j
  have hInv : (gamma x)⁻¹ =
      (show SpatialMatrix from fun i j => (phi x ^ 4)⁻¹ * (M x)⁻¹ i j) :=
    (actual_conformal_connection_transform M phi x hM hphi hdet h0 hs).1
  change (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j * K x i j) =
      (phi x ^ 6)⁻¹ * (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M x)⁻¹ i j * A x i j) ∧
    bilinearSquare gamma x (K x) = (phi x ^ 12)⁻¹ * bilinearSquare M x (A x)
  constructor
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [hInv]
    change ((phi x ^ 4)⁻¹ * (M x)⁻¹ i j) * ((phi x ^ 2)⁻¹ * A x i j) = _
    field_simp [h0]
  · simp only [bilinearSquare, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [hInv]
    change ((phi x ^ 4)⁻¹ * (M x)⁻¹ i k) * ((phi x ^ 4)⁻¹ * (M x)⁻¹ j l) *
      ((phi x ^ 2)⁻¹ * A x i j) * ((phi x ^ 2)⁻¹ * A x k l) = _
    field_simp [h0]

private theorem analytic_conformal_tensor
    (M : SpatialField) (X : VectorField) (x : Point)
    (hM : ∀ i j : SpatialIndex, AnalyticAt ℂ (fun y => M y i j) x)
    (hdet : (M x).det ≠ 0)
    (hX : ∀ k : SpatialIndex, AnalyticAt ℂ (fun y => X y k) x) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => conformalKilling M X y i j) x := by
  let F : Point → ℂ := fun y =>
    (∑ k : SpatialIndex, L0 M y i j k * X y k) +
      ∑ a : SpatialIndex, ∑ k : SpatialIndex, L1 M y i j a k * spatialPartial a (fun z => X z k) y
  have hF : AnalyticAt ℂ F x := by
    apply AnalyticAt.fun_add
    · apply Finset.analyticAt_fun_sum
      intro k _
      exact (analyticAt_L0 M hM hdet i j k).fun_mul (hX k)
    · apply Finset.analyticAt_fun_sum
      intro a _
      apply Finset.analyticAt_fun_sum
      intro k _
      exact (analyticAt_L1 M hM i j a k).fun_mul (analytic_partial (hX k) a)
  have he : (fun y => conformalKilling M X y i j) =ᶠ[𝓝 x] F := by
    filter_upwards [eventually_all.2 (fun a => eventually_all.2
      (fun b => (hM a b).eventually_analyticAt)),
      eventually_all.2 (fun k => (hX k).eventually_analyticAt)] with y hMy hXy
    exact conformalKilling_eq_coefficients M X y hMy hXy i j
  exact hF.congr he.symm

private theorem raised_div_add
    (M : SpatialField) (T U : Point → SpatialMatrix) (x : Point)
    (hT : ∀ i j : SpatialIndex, AnalyticAt ℂ (fun y => T y i j) x)
    (hU : ∀ i j : SpatialIndex, AnalyticAt ℂ (fun y => U y i j) x) (i : SpatialIndex) :
    raisedDivTensor M (fun y a b => T y a b + U y a b) x i =
      raisedDivTensor M T x i + raisedDivTensor M U x i := by
  have hc (b c a : SpatialIndex) :
      covariantTwo M (fun y j k => T y j k + U y j k) x b c a =
        covariantTwo M T x b c a + covariantTwo M U x b c a := by
    unfold covariantTwo
    rw [partial_add (hT c a) (hU c a) b]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  simp only [raisedDivTensor]
  simp_rw [hc]
  simp only [mul_add, Finset.sum_add_distrib]

/-- Actual independent conformal data: trace, bilinear square and scalar
constraint, including the trace correction and point-tracefree specialization.
Neither K = extrinsic gamma nor a Gaussian H00 identity is an input. -/
theorem actual_conformal_scalar_constraint_data
    (M : SpatialField) (Sigma : Point → SpatialMatrix) (X : VectorField)
    (phi : Point → ℂ) (Lambda : ℂ) (x : Point)
    (hM : ∀ i j : SpatialIndex, AnalyticAt ℂ (fun y => M y i j) x)
    (hphi : AnalyticAt ℂ phi x) (hdet : (M x).det ≠ 0) (h0 : phi x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j : SpatialIndex, M y i j = M y j i) :
    let A : Point → SpatialMatrix := fun y i j => Sigma y i j + conformalKilling M X y i j;
    let gamma : SpatialField := fun y i j => phi y ^ 4 * M y i j;
    let K : Point → SpatialMatrix := fun y i j => (phi y ^ 2)⁻¹ * A y i j;
    let tauM : ℂ := ∑ i : SpatialIndex, ∑ j : SpatialIndex, (M x)⁻¹ i j * A x i j;
    let tauK : ℂ := ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j * K x i j;
    let C3 : ℂ := spatialScalar gamma x + tauK ^ 2 - bilinearSquare gamma x (K x) - 2 * Lambda;
    tauK = (phi x ^ 6)⁻¹ * tauM ∧
    bilinearSquare gamma x (K x) = (phi x ^ 12)⁻¹ * bilinearSquare M x (A x) ∧
    C3 = (phi x ^ 12)⁻¹ * tauM ^ 2 - 8 * (phi x ^ 5)⁻¹ * scalarConstraint M Sigma X phi Lambda x ∧
    (tauM = 0 →
      C3 = -8 * (phi x ^ 5)⁻¹ * scalarConstraint M Sigma X phi Lambda x ∧
      (C3 = 0 ↔ scalarConstraint M Sigma X phi Lambda x = 0)) := by
  classical
  let A : Point → SpatialMatrix := fun y i j => Sigma y i j + conformalKilling M X y i j
  let gamma : SpatialField := fun y i j => phi y ^ 4 * M y i j
  let K : Point → SpatialMatrix := fun y i j => (phi y ^ 2)⁻¹ * A y i j
  let tauM : ℂ := ∑ i : SpatialIndex, ∑ j : SpatialIndex, (M x)⁻¹ i j * A x i j
  let tauK : ℂ := ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j * K x i j
  let C3 : ℂ := spatialScalar gamma x + tauK ^ 2 - bilinearSquare gamma x (K x) - 2 * Lambda
  have hs0 (i j : SpatialIndex) : M x i j = M x j i :=
    Filter.EventuallyEq.eq_of_nhds (hs.mono (fun _ hy => hy i j))
  have hc := data_contractions M phi A x hM hphi hdet h0 hs0
  have ht : tauK = (phi x ^ 6)⁻¹ * tauM := hc.1
  have hsq : bilinearSquare gamma x (K x) =
      (phi x ^ 12)⁻¹ * bilinearSquare M x (A x) := hc.2
  have hR : spatialScalar gamma x = (phi x ^ 5)⁻¹ *
      (spatialScalar M x * phi x - 8 * spatialLaplacian M phi x) :=
    actual_conformal_scalar_curvature M phi x hM hphi hdet h0 hs
  have hQ : bilinearSquare M x (A x) = actualQ M Sigma X x := rfl
  have hC3 : C3 = (phi x ^ 12)⁻¹ * tauM ^ 2 -
      8 * (phi x ^ 5)⁻¹ * scalarConstraint M Sigma X phi Lambda x := by
    dsimp only [C3]
    rw [hR, ht, hsq, hQ]
    unfold scalarConstraint
    field_simp [h0]; ring
  refine ⟨ht, hsq, hC3, ?_⟩
  intro htr
  have htr0 : tauM = 0 := htr
  have hf : C3 = -8 * (phi x ^ 5)⁻¹ * scalarConstraint M Sigma X phi Lambda x := by
    rw [hC3, htr0]
    ring
  refine ⟨hf, ?_⟩
  have hn : (-8 : ℂ) * (phi x ^ 5)⁻¹ ≠ 0 :=
    mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 5 h0))
  constructor
  · intro hz
    have he : ((-8 : ℂ) * (phi x ^ 5)⁻¹) * scalarConstraint M Sigma X phi Lambda x = 0 :=
      hf.symm.trans hz
    exact (mul_eq_zero.mp he).resolve_left hn
  · intro hz
    have hzero : C3 = 0 := by rw [hf, hz, mul_zero]
    exact hzero

/-- For the same literal Sigma+LX data, nearby tracefree implies the actual
derivative of trace K vanishes.  The resulting independent-data momentum is
the phi^-10 transform of the original vector-constraint residual. -/
theorem actual_conformal_momentum_constraint_data
    (M : SpatialField) (Sigma : Point → SpatialMatrix) (X : VectorField)
    (phi : Point → ℂ) (x : Point)
    (hM : ∀ i j : SpatialIndex, AnalyticAt ℂ (fun y => M y i j) x)
    (hSigma : ∀ i j : SpatialIndex, AnalyticAt ℂ (fun y => Sigma y i j) x)
    (hX : ∀ k : SpatialIndex, AnalyticAt ℂ (fun y => X y k) x)
    (hphi : AnalyticAt ℂ phi x) (hdet : (M x).det ≠ 0) (h0 : phi x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j : SpatialIndex, M y i j = M y j i)
    (hSigmaSym : ∀ i j : SpatialIndex, Sigma x i j = Sigma x j i)
    (hTraceNear : ∀ᶠ y in 𝓝 x,
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M y)⁻¹ i j *
        (Sigma y i j + conformalKilling M X y i j)) = 0) :
    let A : Point → SpatialMatrix := fun y i j => Sigma y i j + conformalKilling M X y i j;
    let gamma : SpatialField := fun y i j => phi y ^ 4 * M y i j;
    let K : Point → SpatialMatrix := fun y i j => (phi y ^ 2)⁻¹ * A y i j;
    let T : Point → ℂ := fun y => ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma y)⁻¹ i j * K y i j;
    (∀ a : SpatialIndex, spatialPartial a T x = 0) ∧
    (∀ i : SpatialIndex, raisedDivTensor gamma K x i -
      (∑ a : SpatialIndex, (gamma x)⁻¹ i a * spatialPartial a T x) =
        (phi x ^ 10)⁻¹ * (raisedDivTensor M Sigma x i + raisedDivL M X x i)) ∧
    ((∀ i : SpatialIndex, raisedDivL M X x i = -raisedDivTensor M Sigma x i) →
      ∀ i : SpatialIndex, raisedDivTensor gamma K x i -
        (∑ a : SpatialIndex, (gamma x)⁻¹ i a * spatialPartial a T x) = 0) := by
  classical
  let A : Point → SpatialMatrix := fun y i j => Sigma y i j + conformalKilling M X y i j
  let gamma : SpatialField := fun y i j => phi y ^ 4 * M y i j
  let K : Point → SpatialMatrix := fun y i j => (phi y ^ 2)⁻¹ * A y i j
  let T : Point → ℂ := fun y => ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma y)⁻¹ i j * K y i j
  have hs0 (i j : SpatialIndex) : M x i j = M x j i :=
    Filter.EventuallyEq.eq_of_nhds (hs.mono (fun _ hy => hy i j))
  have hL (i j : SpatialIndex) : AnalyticAt ℂ (fun y => conformalKilling M X y i j) x :=
    analytic_conformal_tensor M X x hM hdet hX i j
  have hA (i j : SpatialIndex) : AnalyticAt ℂ (fun y => A y i j) x :=
    (hSigma i j).fun_add (hL i j)
  have hAs (i j : SpatialIndex) : A x i j = A x j i := by
    dsimp only [A, conformalKilling]
    rw [hSigmaSym i j, hs0 i j]
    ring
  have ht0 : (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M x)⁻¹ i j * A x i j) = 0 :=
    Filter.EventuallyEq.eq_of_nhds hTraceNear
  have hTN : T =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
    filter_upwards [eventually_all.2 (fun i => eventually_all.2
      (fun j => (hM i j).eventually_analyticAt)), hphi.eventually_analyticAt,
      (AnalyticMatrixInverse.analyticAt_det M hM).continuousAt.eventually_ne hdet,
      hphi.continuousAt.eventually_ne h0, hs, hTraceNear]
      with y hMy hpy hdy hny hsy hty
    have hTy : T y = (phi y ^ 6)⁻¹ *
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M y)⁻¹ i j * A y i j) :=
      (data_contractions M phi A y hMy hpy hdy hny hsy).1
    have hty' : (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M y)⁻¹ i j * A y i j) = 0 := hty
    rw [hTy, hty', mul_zero]
  have hDT (a : SpatialIndex) : spatialPartial a T x = 0 := by
    rw [partial_congr hTN a]
    simp [spatialPartial, chartPartial, coordPartial]
  have hDiv (i : SpatialIndex) : raisedDivTensor gamma K x i =
      (phi x ^ 10)⁻¹ * raisedDivTensor M A x i :=
    (actual_conformal_raised_divergence M phi A x hM hphi hA hdet h0 hs0 hAs).2 ht0 i
  have hAdd (i : SpatialIndex) : raisedDivTensor M A x i =
      raisedDivTensor M Sigma x i + raisedDivL M X x i := by
    have he := raised_div_add M Sigma
      (fun y j k => conformalKilling M X y j k) x hSigma hL i
    simpa only [raisedDivTensor, raisedDivL, A] using he
  have hMomentum (i : SpatialIndex) : raisedDivTensor gamma K x i -
      (∑ a : SpatialIndex, (gamma x)⁻¹ i a * spatialPartial a T x) =
        (phi x ^ 10)⁻¹ * (raisedDivTensor M Sigma x i + raisedDivL M X x i) := by
    simp only [hDT, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [hDiv i, hAdd i]
  refine ⟨hDT, hMomentum, ?_⟩
  intro hVector i
  rw [hMomentum i, hVector i]
  ring

end ProjectiveTwistorEinsteinGerms.ActualConformalConstraintData


namespace ProjectiveTwistorEinsteinGerms.ActualConformalTracefreeSeed

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualConformalScalarCurvature
open scoped BigOperators Topology
open Filter

/-- The literal complex-bilinear tracefree projection with the SAME ordinary inverse. -/
def tracefreePart (M S : SpatialField) : SpatialField := fun x i j =>
  S x i j - (1 / 3 : ℂ) *
    (∑ a : SpatialIndex, ∑ b : SpatialIndex, (M x)⁻¹ a b * S x a b) * M x i j

private def traceAt (M T : SpatialMatrix) : ℂ :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex, M⁻¹ i j * T i j

private theorem trace_add (M T U : SpatialMatrix) :
    traceAt M (fun i j => T i j + U i j) = traceAt M T + traceAt M U := by
  simp only [traceAt, mul_add, Finset.sum_add_distrib]

private theorem trace_sub (M T U : SpatialMatrix) :
    traceAt M (fun i j => T i j - U i j) = traceAt M T - traceAt M U := by
  simp only [traceAt, mul_sub, Finset.sum_sub_distrib]

private theorem trace_scaled (M T : SpatialMatrix) (c : ℂ) :
    traceAt M (fun i j => c * T i j) = c * traceAt M T := by
  simp only [traceAt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Point symmetry/unit suffice for trace0. Symmetry of the actual S at that
point implies symmetry of its projection;S need not be tracefree beforehand. -/
theorem tracefreePart_trace_and_symmetry (M S : SpatialField) (x : Point)
    (hdet : (M x).det ≠ 0) (hs : ∀ i j, M x i j = M x j i) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (M x)⁻¹ i j * tracefreePart M S x i j) = 0 ∧
    ((∀ i j, S x i j = S x j i) →
      ∀ i j, tracefreePart M S x i j = tracefreePart M S x j i) := by
  constructor
  · change traceAt (M x) (fun i j => S x i j -
      ((1 / 3 : ℂ) * traceAt (M x) (S x)) * M x i j) = 0
    rw [trace_sub (M x) (S x)
      (fun i j => ((1 / 3 : ℂ) * traceAt (M x) (S x)) * M x i j),
      trace_scaled (M x) (M x) ((1 / 3 : ℂ) * traceAt (M x) (S x))]
    have htr : traceAt (M x) (M x) = 3 := inverse_metric_trace (M x) hs hdet
    rw [htr]
    ring
  · intro hS i j
    unfold tracefreePart
    rw [hS i j, hs i j]

private theorem inverse_symmetric (M : SpatialMatrix)
    (hs : ∀ i j, M i j = M j i) (i j : SpatialIndex) : M⁻¹ i j = M⁻¹ j i := by
  have ht : M.transpose = M := by ext a b; exact hs b a
  have hi : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht]
  exact congrArg (fun T : SpatialMatrix => T j i) hi

private theorem inverse_contract (M : SpatialMatrix) (hdet : M.det ≠ 0)
    (i k : SpatialIndex) :
    (∑ j : SpatialIndex, M⁻¹ i j * M j k) = if i = k then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun T : SpatialMatrix => T i k)
      (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet))

private theorem actual_compatibility (M : SpatialField) (x : Point)
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hdet : (M x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, M y i j = M y j i) (a i j : SpatialIndex) :
    spatialPartial a (fun y => M y i j) x =
      (∑ k : SpatialIndex, connection3 M x a i k * M x k j) +
        (∑ k : SpatialIndex, connection3 M x a j k * M x i k) := by
  exact (actual_conformal_scalar_curvature_reduction M (fun _ => 1) x hM
    analyticAt_const hdet one_ne_zero hs).2.1 a i j

private theorem lowerCoefficient_trace (M : SpatialField) (x : Point)
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hdet : (M x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, M y i j = M y j i) (k : SpatialIndex) :
    traceAt (M x) (fun i j => lowerCoefficient M x i j k) = traceCoefficient M x k := by
  have hLC (i j : SpatialIndex) : lowerCoefficient M x i j k =
      ∑ l : SpatialIndex, connection3 M x i k l * M x j l := by
    unfold lowerCoefficient
    rw [actual_compatibility M x hM hdet hs i j k]
    ring
  calc
    _ = ∑ i : SpatialIndex, ∑ j : SpatialIndex, ∑ l : SpatialIndex,
        (M x)⁻¹ i j * (connection3 M x i k l * M x j l) := by
      simp only [traceAt, hLC, Finset.mul_sum]
    _ = ∑ i : SpatialIndex, ∑ l : SpatialIndex,
        connection3 M x i k l * (∑ j : SpatialIndex, (M x)⁻¹ i j * M x j l) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : SpatialIndex, connection3 M x i k i := by
      simp_rw [inverse_contract (M x) hdet]
      simp [mul_ite]
    _ = _ := rfl

private theorem trace_finite_combination (M : SpatialMatrix)
    (C : SpatialIndex → SpatialIndex → SpatialIndex → ℂ) (X : SpatialVector) :
    traceAt M (fun i j => ∑ k : SpatialIndex, C i j k * X k) =
      ∑ k : SpatialIndex, traceAt M (fun i j => C i j k) * X k := by
  simp only [traceAt, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  calc
    _ = ∑ i : SpatialIndex, ∑ k : SpatialIndex, ∑ j : SpatialIndex,
        M⁻¹ i j * (C i j k * X k) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem trace_metric_derivative (M : SpatialMatrix) (hdet : M.det ≠ 0)
    (D : SpatialIndex → SpatialIndex → ℂ) :
    traceAt M (fun i j => ∑ k : SpatialIndex, M j k * D i k) =
      ∑ i : SpatialIndex, D i i := by
  calc
    _ = ∑ i : SpatialIndex, ∑ k : SpatialIndex,
        (∑ j : SpatialIndex, M⁻¹ i j * M j k) * D i k := by
      unfold traceAt
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by simp_rw [inverse_contract M hdet]; simp [ite_mul]

private theorem covariant_lower_trace (M : SpatialField) (X : VectorField) (x : Point)
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hdet : (M x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, M y i j = M y j i)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) :
    traceAt (M x) (fun i j => covariantLower M (lowerField M X) x i j) =
      divergenceUpper M X x := by
  have hF : (fun i j => covariantLower M (lowerField M X) x i j) =
      (fun i j => (∑ k : SpatialIndex, lowerCoefficient M x i j k * X x k) +
        ∑ k : SpatialIndex, M x j k * spatialPartial i (fun y => X y k) x) := by
    funext i j
    exact covariantLower_eq_coefficients M X x hM hX i j
  rw [hF, trace_add (M x)
    (fun i j => ∑ k : SpatialIndex, lowerCoefficient M x i j k * X x k)
    (fun i j => ∑ k : SpatialIndex, M x j k * spatialPartial i (fun y => X y k) x),
    trace_finite_combination (M x) (lowerCoefficient M x) (X x),
    trace_metric_derivative (M x) hdet (fun i k => spatialPartial i (fun y => X y k) x)]
  simp_rw [lowerCoefficient_trace M x hM hdet hs]
  rw [divergenceUpper_eq_coefficients]
  exact add_comm _ _

private theorem trace_transpose (M T : SpatialMatrix) (hs : ∀ i j, M i j = M j i) :
    traceAt M (fun i j => T j i) = traceAt M T := by
  unfold traceAt
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [inverse_symmetric M hs j i]

/-- The SAME actual conformalKilling is tracefree,derived through actual
LC compatibility and ordinary-inverse contractions,not a tracefree witness. -/
theorem conformalKilling_trace_zero (M : SpatialField) (X : VectorField) (x : Point)
    (hM : ∀ i j, AnalyticAt ℂ (fun y => M y i j) x) (hdet : (M x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, M y i j = M y j i)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (M x)⁻¹ i j * conformalKilling M X x i j) = 0 := by
  have hs0 (i j : SpatialIndex) : M x i j = M x j i :=
    (hs.mono (fun _ hy => hy i j)).self_of_nhds
  let T : SpatialMatrix := fun i j => covariantLower M (lowerField M X) x i j
  let c : ℂ := (2 / 3 : ℂ) * divergenceUpper M X x
  have hL : (show SpatialMatrix from fun i j => conformalKilling M X x i j) =
      (fun i j => (T i j + T j i) - c * M x i j) := by
    funext i j
    dsimp only [conformalKilling, T, c]
    ring
  change traceAt (M x) (fun i j => conformalKilling M X x i j) = 0
  rw [hL, trace_sub (M x) (fun i j => T i j + T j i) (fun i j => c * M x i j),
    trace_add (M x) T (fun i j => T j i), trace_scaled (M x) (M x) c,
    trace_transpose (M x) T hs0]
  have ht : traceAt (M x) T = divergenceUpper M X x :=
    covariant_lower_trace M X x hM hdet hs hX
  have hMtr : traceAt (M x) (M x) = 3 := inverse_metric_trace (M x) hs0 hdet
  rw [ht, hMtr]
  dsimp only [c]
  ring

section Joint

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- Actual joint component analyticity of the projected seed,and genuine
near trace0 for Sigma+LX. The final fixed-q spatial-near statement is exactly
the kind of trace hypothesis consumed by actual conformal momentum Data. -/
theorem joint_tracefree_seed (M S : P → SpatialField) (X : P → VectorField)
    (u : P × Point)
    (hM : ∀ i j, AnalyticAt ℂ (fun v : P × Point => M v.1 v.2 i j) u)
    (hS : ∀ i j, AnalyticAt ℂ (fun v : P × Point => S v.1 v.2 i j) u)
    (hX : ∀ k, AnalyticAt ℂ (fun v : P × Point => X v.1 v.2 k) u)
    (hdet : (M u.1 u.2).det ≠ 0)
    (hs : ∀ᶠ v in 𝓝 u, ∀ i j, M v.1 v.2 i j = M v.1 v.2 j i) :
    (∀ i j, AnalyticAt ℂ
      (fun v : P × Point => tracefreePart (M v.1) (S v.1) v.2 i j) u) ∧
    (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M u.1 u.2)⁻¹ i j *
      (tracefreePart (M u.1) (S u.1) u.2 i j + conformalKilling (M u.1) (X u.1) u.2 i j)) = 0 ∧
    (∀ᶠ v in 𝓝 u,
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (M v.1 v.2)⁻¹ i j * tracefreePart (M v.1) (S v.1) v.2 i j) = 0 ∧
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M v.1 v.2)⁻¹ i j *
        (tracefreePart (M v.1) (S v.1) v.2 i j +
          conformalKilling (M v.1) (X v.1) v.2 i j)) = 0) ∧
    ∀ᶠ y in 𝓝 u.2,
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M u.1 y)⁻¹ i j *
        (tracefreePart (M u.1) (S u.1) y i j + conformalKilling (M u.1) (X u.1) y i j)) = 0 := by
  have hInv (i j : SpatialIndex) :
      AnalyticAt ℂ (fun v : P × Point => (M v.1 v.2)⁻¹ i j) u :=
    AnalyticMatrixInverse.analyticAt_inverse_component (fun v : P × Point => M v.1 v.2)
      hM hdet i j
  have hTrace : AnalyticAt ℂ (fun v : P × Point =>
      ∑ i : SpatialIndex, ∑ j : SpatialIndex, (M v.1 v.2)⁻¹ i j * S v.1 v.2 i j) u := by
    apply Finset.analyticAt_fun_sum
    intro i _
    apply Finset.analyticAt_fun_sum
    intro j _
    exact (hInv i j).fun_mul (hS i j)
  have hSigma (i j : SpatialIndex) : AnalyticAt ℂ
      (fun v : P × Point => tracefreePart (M v.1) (S v.1) v.2 i j) u := by
    exact (hS i j).fun_sub ((analyticAt_const.fun_mul hTrace).fun_mul (hM i j))
  have hDetNear : ∀ᶠ v : P × Point in 𝓝 u, (M v.1 v.2).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun v : P × Point => M v.1 v.2) hM).continuousAt.eventually_ne hdet
  have hMNear : ∀ᶠ v : P × Point in 𝓝 u,
      ∀ i j, AnalyticAt ℂ (fun w : P × Point => M w.1 w.2 i j) v :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hM i j).eventually_analyticAt))
  have hXNear : ∀ᶠ v : P × Point in 𝓝 u,
      ∀ k, AnalyticAt ℂ (fun w : P × Point => X w.1 w.2 k) v :=
    Filter.eventually_all.mpr (fun k => (hX k).eventually_analyticAt)
  obtain ⟨r, hr, hBallSym⟩ := Metric.mem_nhds_iff.mp hs
  have hNear : ∀ᶠ v : P × Point in 𝓝 u,
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (M v.1 v.2)⁻¹ i j * tracefreePart (M v.1) (S v.1) v.2 i j) = 0 ∧
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M v.1 v.2)⁻¹ i j *
        (tracefreePart (M v.1) (S v.1) v.2 i j +
          conformalKilling (M v.1) (X v.1) v.2 i j)) = 0 := by
    filter_upwards [Metric.ball_mem_nhds u hr, hDetNear, hMNear, hXNear] with v hv hd hm hx
    have hInclude : Tendsto (fun y : Point => (v.1, y)) (𝓝 v.2) (𝓝 v) :=
      (show AnalyticAt ℂ (fun y : Point => (v.1, y)) v.2 from
        analyticAt_const.prod analyticAt_id).continuousAt.tendsto
    have hsFixed : ∀ᶠ y in 𝓝 v.2, ∀ i j, M v.1 y i j = M v.1 y j i :=
      (hInclude.eventually (Metric.isOpen_ball.mem_nhds hv)).mono
        (fun _ hy => hBallSym hy)
    have hmFixed (i j : SpatialIndex) : AnalyticAt ℂ (fun y => M v.1 y i j) v.2 :=
      (hm i j).comp (f := fun y : Point => (v.1, y)) (analyticAt_const.prod analyticAt_id)
    have hxFixed (k : SpatialIndex) : AnalyticAt ℂ (fun y => X v.1 y k) v.2 :=
      (hx k).comp (f := fun y : Point => (v.1, y)) (analyticAt_const.prod analyticAt_id)
    have hSeed := (tracefreePart_trace_and_symmetry (M v.1) (S v.1) v.2 hd (hBallSym hv)).1
    have hKill := conformalKilling_trace_zero (M v.1) (X v.1) v.2 hmFixed hd hsFixed hxFixed
    refine ⟨hSeed, ?_⟩
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hSeed, hKill, zero_add]
  have hNearA := hNear.mono (fun _ h => h.2)
  have hAt : (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M u.1 u.2)⁻¹ i j *
      (tracefreePart (M u.1) (S u.1) u.2 i j + conformalKilling (M u.1) (X u.1) u.2 i j)) = 0 :=
    hNearA.self_of_nhds
  have hFixed : ∀ᶠ y in 𝓝 u.2,
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, (M u.1 y)⁻¹ i j *
        (tracefreePart (M u.1) (S u.1) y i j + conformalKilling (M u.1) (X u.1) y i j)) = 0 := by
    have ht : Tendsto (fun y : Point => (u.1, y)) (𝓝 u.2) (𝓝 u) :=
      (show AnalyticAt ℂ (fun y : Point => (u.1, y)) u.2 from
        analyticAt_const.prod analyticAt_id).continuousAt.tendsto
    exact ht.eventually hNearA
  exact ⟨hSigma, hAt, hNear, hFixed⟩

end Joint

end ProjectiveTwistorEinsteinGerms.ActualConformalTracefreeSeed


namespace ProjectiveTwistorEinsteinGerms.ActualConformalConstraintExistence

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualConstraintFirstOrderSystem ActualConstraintFirstOrderIntegrability
open ActualConstraintSolution ActualConformalConstraintData ActualConformalTracefreeSeed
open scoped BigOperators Topology
open Filter

private theorem joint_vector_entry
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {X : P → VectorField} {v : CoefficientBase P}
    (hX : AnalyticAt ℂ (fun w : CoefficientBase P => X w.1 w.2) v)
    (k : SpatialIndex) :
    AnalyticAt ℂ (fun w : CoefficientBase P => X w.1 w.2 k) v := by
  let E : SpatialVector →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) k
  simpa only [E, Function.comp_def, ContinuousLinearMap.proj_apply] using!
    (E.analyticAt (X v.1 v.2)).comp
      (f := fun w : CoefficientBase P => X w.1 w.2) hX

/-- This is proved from actual joint coefficient/partial APIs. There is no
analytic-LX witness in the existence theorem's input. -/
private theorem joint_killing_analytic
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (M : P → SpatialField) (X : P → VectorField) (v : CoefficientBase P)
    (hM : ∀ i j, AnalyticAt ℂ
      (fun w : CoefficientBase P => M w.1 w.2 i j) v)
    (hX : ∀ k, AnalyticAt ℂ
      (fun w : CoefficientBase P => X w.1 w.2 k) v)
    (hdet : (M v.1 v.2).det ≠ 0) (i j : SpatialIndex) :
    AnalyticAt ℂ
      (fun w : CoefficientBase P => conformalKilling (M w.1) (X w.1) w.2 i j) v := by
  let F : CoefficientBase P → ℂ := fun w =>
    (∑ k : SpatialIndex, L0 (M w.1) w.2 i j k * X w.1 w.2 k) +
      ∑ a : SpatialIndex, ∑ k : SpatialIndex,
        L1 (M w.1) w.2 i j a k * spatialPartial a (fun y => X w.1 y k) w.2
  have hF : AnalyticAt ℂ F v := by
    apply AnalyticAt.fun_add
    · apply Finset.analyticAt_fun_sum
      intro k _
      exact (analyticAt_joint_L0 M hM hdet i j k).fun_mul (hX k)
    · apply Finset.analyticAt_fun_sum
      intro a _
      apply Finset.analyticAt_fun_sum
      intro k _
      exact (analyticAt_joint_L1 M hM i j a k).fun_mul
        (analyticAt_joint_spatialPartial (hX k) a)
  have he : (fun w : CoefficientBase P => conformalKilling (M w.1) (X w.1) w.2 i j)
      =ᶠ[𝓝 v] F := by
    filter_upwards [Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr
      (fun b => (hM a b).eventually_analyticAt)),
      Filter.eventually_all.mpr (fun k => (hX k).eventually_analyticAt)] with w hm hx
    have hmFixed (a b : SpatialIndex) : AnalyticAt ℂ (fun y => M w.1 y a b) w.2 :=
      (hm a b).comp (f := fun y : Point => (w.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hxFixed (k : SpatialIndex) : AnalyticAt ℂ (fun y => X w.1 y k) w.2 :=
      (hx k).comp (f := fun y : Point => (w.1, y))
        (analyticAt_const.prod analyticAt_id)
    exact conformalKilling_eq_coefficients (M w.1) (X w.1) w.2 hmFixed hxFixed i j
  exact hF.congr he.symm

/-- One actual unit-profile constraint construction, followed by genuine
nearby tracefree and actual conformal scalar/momentum identities. The sole
seed hypotheses are the stated actual germs, symmetries, and seed units. -/
theorem exists_actual_conformal_constraint_data (q : Nat)
    (M S : (Fin q → ℂ) → SpatialField) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (hM : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => M v.1 v.2 i j) (q0, 0))
    (hS : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => S v.1 v.2 i j) (q0, 0))
    (hMsym : ∀ p x i j, M p x i j = M p x j i)
    (hSsym : ∀ p x i j, S p x i j = S p x j i)
    (hdet : (M q0 (0 : Point)).det ≠ 0)
    (h00 : (M q0 (0 : Point))⁻¹ 0 0 ≠ 0) :
    let Sigma : (Fin q → ℂ) → SpatialField := fun p => tracefreePart (M p) (S p)
    ∃ r : ℝ, 0 < r ∧ ∃ U : CoefficientBase (Fin q → ℂ) → State,
      let X : (Fin q → ℂ) → VectorField := recoveredX U
      let phi : (Fin q → ℂ) → Point → ℂ := recoveredPhi U
      let gamma : (Fin q → ℂ) → SpatialField := fun p y i j => phi p y ^ 4 * M p y i j
      let K : (Fin q → ℂ) → SpatialField := fun p y i j =>
        (phi p y ^ 2)⁻¹ * (Sigma p y i j + conformalKilling (M p) (X p) y i j)
      let tau : (Fin q → ℂ) → Point → ℂ := fun p y =>
        ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma p y)⁻¹ i j * K p y i j
      AnalyticOnNhd ℂ U (Metric.ball (q0, (0 : Point)) r) ∧
      AnalyticOnNhd ℂ (fun v : CoefficientBase (Fin q → ℂ) => X v.1 v.2)
        (Metric.ball (q0, (0 : Point)) r) ∧
      AnalyticOnNhd ℂ (fun v : CoefficientBase (Fin q → ℂ) => phi v.1 v.2)
        (Metric.ball (q0, (0 : Point)) r) ∧
      (∀ v ∈ Metric.ball (q0, (0 : Point)) r,
        (∀ i j, AnalyticAt ℂ
          (fun w : CoefficientBase (Fin q → ℂ) => gamma w.1 w.2 i j) v) ∧
        (∀ i j, AnalyticAt ℂ
          (fun w : CoefficientBase (Fin q → ℂ) => K w.1 w.2 i j) v) ∧
        (M v.1 v.2).det ≠ 0 ∧ (M v.1 v.2)⁻¹ 0 0 ≠ 0 ∧ phi v.1 v.2 ≠ 0 ∧
        raisedDivL (M v.1) (X v.1) v.2 = -raisedDivTensor (M v.1) (Sigma v.1) v.2 ∧
        scalarConstraint (M v.1) (Sigma v.1) (X v.1) (phi v.1) Lambda0 v.2 = 0 ∧
        tau v.1 v.2 = 0 ∧
        spatialScalar (gamma v.1) v.2 + tau v.1 v.2 ^ 2 -
          bilinearSquare (gamma v.1) v.2 (K v.1 v.2) - 2 * Lambda0 = 0 ∧
        (∀ a : SpatialIndex, spatialPartial a (tau v.1) v.2 = 0) ∧
        ∀ i : SpatialIndex, raisedDivTensor (gamma v.1) (K v.1) v.2 i -
          (∑ a : SpatialIndex, (gamma v.1 v.2)⁻¹ i a * spatialPartial a (tau v.1) v.2) = 0) ∧
      (∀ v ∈ Metric.ball (q0, (0 : Point)) r, v.2 normalCoordinate = 0 →
        (∀ k : SpatialIndex, X v.1 v.2 k = 0) ∧ phi v.1 v.2 = 1 ∧
        (∀ k : SpatialIndex, spatialPartial 0 (fun y => X v.1 y k) v.2 = 0) ∧
        spatialPartial 0 (phi v.1) v.2 = 0) := by
  let Sigma : (Fin q → ℂ) → SpatialField := fun p => tracefreePart (M p) (S p)
  have hs0 : ∀ᶠ v : CoefficientBase (Fin q → ℂ) in 𝓝 (q0, (0 : Point)),
      ∀ i j, M v.1 v.2 i j = M v.1 v.2 j i :=
    Filter.Eventually.of_forall (fun v => hMsym v.1 v.2)
  have hZero : ∀ k : SpatialIndex, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) =>
        (fun _ : Fin q → ℂ => (0 : VectorField)) v.1 v.2 k) (q0, (0 : Point)) := by
    intro k
    exact analyticAt_const
  have hSigma0 : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => Sigma v.1 v.2 i j) (q0, (0 : Point)) :=
    (joint_tracefree_seed M S (fun _ => (0 : VectorField)) (q0, (0 : Point))
      hM hS hZero hdet hs0).1
  obtain ⟨rho, hrho, U, hU, hX, hphi, _hEquation, _hInitial, _hRecovery,
      hConstraints, hPlane⟩ :=
    exists_actual_unit_profile_constraints q M Sigma q0 Lambda0 hMsym hM hdet h00 hSigma0
  have hSnear : ∀ᶠ v : CoefficientBase (Fin q → ℂ) in 𝓝 (q0, (0 : Point)),
      ∀ i j, AnalyticAt ℂ
        (fun w : CoefficientBase (Fin q → ℂ) => S w.1 w.2 i j) v :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hS i j).eventually_analyticAt))
  obtain ⟨epsilon, hepsilon, hBallS⟩ := Metric.mem_nhds_iff.mp hSnear
  let r : ℝ := min (rho / 2) epsilon
  have hr : 0 < r := lt_min (half_pos hrho) hepsilon
  have hrrho : r < rho := (min_le_left (rho / 2) epsilon).trans_lt (half_lt_self hrho)
  have hSub : Metric.ball (q0, (0 : Point)) r ⊆ Metric.ball (q0, (0 : Point)) rho := by
    intro v hv
    rw [Metric.mem_ball] at hv ⊢
    exact hv.trans hrrho
  have hSubS : Metric.ball (q0, (0 : Point)) r ⊆ Metric.ball (q0, (0 : Point)) epsilon := by
    intro v hv
    rw [Metric.mem_ball] at hv ⊢
    exact hv.trans_le (min_le_right (rho / 2) epsilon)
  refine ⟨r, hr, U, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact hU v (hSub hv)
  · intro v hv
    exact hX v (hSub hv)
  · intro v hv
    exact hphi v (hSub hv)
  · intro v hv
    obtain ⟨hm, hSigma, hd, h00v, hp, hVector, hScalar⟩ := hConstraints v (hSub hv)
    have hs : ∀ᶠ w : CoefficientBase (Fin q → ℂ) in 𝓝 v,
        ∀ i j, M w.1 w.2 i j = M w.1 w.2 j i :=
      Filter.Eventually.of_forall (fun w => hMsym w.1 w.2)
    have hx (k : SpatialIndex) : AnalyticAt ℂ
        (fun w : CoefficientBase (Fin q → ℂ) => recoveredX U w.1 w.2 k) v :=
      joint_vector_entry (hX v (hSub hv)) k
    have ht := joint_tracefree_seed M S (recoveredX U) v
      hm (hBallS (hSubS hv)) hx hd hs
    have hTrace := ht.2.1
    have hTraceNear := ht.2.2.2
    have hmFixed (i j : SpatialIndex) : AnalyticAt ℂ (fun y => M v.1 y i j) v.2 :=
      (hm i j).comp (f := fun y : Point => (v.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hSigmaFixed (i j : SpatialIndex) : AnalyticAt ℂ
        (fun y => Sigma v.1 y i j) v.2 :=
      (hSigma i j).comp (f := fun y : Point => (v.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hxFixed (k : SpatialIndex) : AnalyticAt ℂ
        (fun y => recoveredX U v.1 y k) v.2 :=
      (hx k).comp (f := fun y : Point => (v.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hpFixed : AnalyticAt ℂ (recoveredPhi U v.1) v.2 :=
      (hphi v (hSub hv)).comp (f := fun y : Point => (v.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hsFixed : ∀ᶠ y in 𝓝 v.2, ∀ i j, M v.1 y i j = M v.1 y j i :=
      Filter.Eventually.of_forall (fun y => hMsym v.1 y)
    have hSigmaSym : ∀ i j, Sigma v.1 v.2 i j = Sigma v.1 v.2 j i :=
      (tracefreePart_trace_and_symmetry (M v.1) (S v.1) v.2 hd (hMsym v.1 v.2)).2
        (hSsym v.1 v.2)
    have hScalarData := actual_conformal_scalar_constraint_data (M v.1) (Sigma v.1)
      (recoveredX U v.1) (recoveredPhi U v.1) Lambda0 v.2
      hmFixed hpFixed hd hp hsFixed
    have hMomentumData := actual_conformal_momentum_constraint_data (M v.1) (Sigma v.1)
      (recoveredX U v.1) (recoveredPhi U v.1) v.2
      hmFixed hSigmaFixed hxFixed hpFixed hd hp hsFixed hSigmaSym hTraceNear
    refine ⟨?_, ?_, hd, h00v, hp, hVector, hScalar, ?_, ?_, hMomentumData.1, ?_⟩
    · intro i j
      exact ((hphi v (hSub hv)).fun_pow 4).fun_mul (hm i j)
    · intro i j
      exact (((hphi v (hSub hv)).fun_pow 2).fun_inv (pow_ne_zero 2 hp)).fun_mul
        ((hSigma i j).fun_add (joint_killing_analytic M (recoveredX U) v hm hx hd i j))
    · have hTraceSigma : ∑ i : SpatialIndex, ∑ j : SpatialIndex,
          (M v.1 v.2)⁻¹ i j *
            (Sigma v.1 v.2 i j + conformalKilling (M v.1) (recoveredX U v.1) v.2 i j) = 0 :=
        hTrace
      have hTau := hScalarData.1
      rw [hTraceSigma, mul_zero] at hTau
      exact hTau
    · exact ((hScalarData.2.2.2 hTrace).2).mpr hScalar
    · apply hMomentumData.2.2
      intro i
      exact congrFun hVector i
  · intro v hv hz
    exact hPlane v (hSub hv) hz

end ProjectiveTwistorEinsteinGerms.ActualConformalConstraintExistence


namespace ProjectiveTwistorEinsteinGerms.ActualConformalJointLambdaConstraintExistence

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualConstraintFirstOrderSystem ActualConstraintFirstOrderIntegrability
open ActualConstraintAnalyticExistence ActualConstraintJointLambdaSolution
open ActualConstraintPaperInitialProfile ActualConformalConstraintData ActualConformalTracefreeSeed
open scoped BigOperators Topology
open Filter

/-- Actual gamma/K constraints on one joint (q,Lambda,Point) ball, retaining
the SAME native V and SAME X/phi. Only original M/S seed germs, symmetries,
and seed determinant/ordinary-inverse00 units are inputs. -/
theorem exists_actual_joint_lambda_conformal_constraint_data (q : Nat)
    (M S : (Fin q → ℂ) → SpatialField) (q0 : Fin q → ℂ) (Lambda0 : ℂ)
    (hM : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => M v.1 v.2 i j) (q0, 0))
    (hS : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => S v.1 v.2 i j) (q0, 0))
    (hMsym : ∀ p x i j, M p x i j = M p x j i)
    (hSsym : ∀ p x i j, S p x i j = S p x j i)
    (hdet : (M q0 (0 : Point)).det ≠ 0)
    (h00 : (M q0 (0 : Point))⁻¹ 0 0 ≠ 0) :
    let Sigma : (Fin q → ℂ) → SpatialField := fun p => tracefreePart (M p) (S p)
    ∃ r : ℝ, 0 < r ∧ ∃ V : Fin 16 → NativePoint q → ℂ,
      let U := jointState q q0 Lambda0 V
      let X := recoveredX U
      let phi := recoveredPhi U
      let gamma : ((Fin q → ℂ) × ℂ) → SpatialField := fun p y i j =>
        phi p y ^ 4 * M p.1 y i j
      let K : ((Fin q → ℂ) × ℂ) → SpatialField := fun p y i j =>
        (phi p y ^ 2)⁻¹ * (Sigma p.1 y i j + conformalKilling (M p.1) (X p) y i j)
      let tau : ((Fin q → ℂ) × ℂ) → Point → ℂ := fun p y =>
        ∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma p y)⁻¹ i j * K p y i j
      AnalyticOnNhd ℂ U (Metric.ball ((q0, Lambda0), (0 : Point)) r) ∧
      AnalyticOnNhd ℂ (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => X w.1 w.2)
        (Metric.ball ((q0, Lambda0), (0 : Point)) r) ∧
      AnalyticOnNhd ℂ (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => phi w.1 w.2)
        (Metric.ball ((q0, Lambda0), (0 : Point)) r) ∧
      (∀ w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) r,
        U w = ActualConstraintFirstOrderSystem.actualState (lowerValue U w.1) w.2) ∧
      (∀ w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) r,
        (∀ i j, AnalyticAt ℂ
          (fun v : CoefficientBase ((Fin q → ℂ) × ℂ) => gamma v.1 v.2 i j) w) ∧
        (∀ i j, AnalyticAt ℂ
          (fun v : CoefficientBase ((Fin q → ℂ) × ℂ) => K v.1 v.2 i j) w) ∧
        (M w.1.1 w.2).det ≠ 0 ∧ (M w.1.1 w.2)⁻¹ 0 0 ≠ 0 ∧ phi w.1 w.2 ≠ 0 ∧
        raisedDivL (M w.1.1) (X w.1) w.2 = -raisedDivTensor (M w.1.1) (Sigma w.1.1) w.2 ∧
        scalarConstraint (M w.1.1) (Sigma w.1.1) (X w.1) (phi w.1) w.1.2 w.2 = 0 ∧
        tau w.1 w.2 = 0 ∧
        spatialScalar (gamma w.1) w.2 + tau w.1 w.2 ^ 2 -
          bilinearSquare (gamma w.1) w.2 (K w.1 w.2) - 2 * w.1.2 = 0 ∧
        (∀ a : SpatialIndex, spatialPartial a (tau w.1) w.2 = 0) ∧
        ∀ i : SpatialIndex, raisedDivTensor (gamma w.1) (K w.1) w.2 i -
          (∑ a : SpatialIndex, (gamma w.1 w.2)⁻¹ i a * spatialPartial a (tau w.1) w.2) = 0) ∧
      (∀ w ∈ Metric.ball ((q0, Lambda0), (0 : Point)) r, w.2 normalCoordinate = 0 →
        U w = unitState ∧
        (∀ k : SpatialIndex, X w.1 w.2 k = 0) ∧ phi w.1 w.2 = 1 ∧
        (∀ k : SpatialIndex, spatialPartial 0 (fun y => X w.1 y k) w.2 = 0) ∧
        spatialPartial 0 (phi w.1) w.2 = 0) := by
  let Sigma : (Fin q → ℂ) → SpatialField := fun p => tracefreePart (M p) (S p)
  have hs0 : ∀ᶠ v : CoefficientBase (Fin q → ℂ) in 𝓝 (q0, (0 : Point)),
      ∀ i j, M v.1 v.2 i j = M v.1 v.2 j i :=
    Filter.Eventually.of_forall (fun v => hMsym v.1 v.2)
  have hZero : ∀ k : SpatialIndex, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) =>
        (fun _ : Fin q → ℂ => (0 : VectorField)) v.1 v.2 k) (q0, (0 : Point)) := by
    intro k
    exact analyticAt_const
  have hSigma0 : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Fin q → ℂ) => Sigma v.1 v.2 i j) (q0, (0 : Point)) :=
    (joint_tracefree_seed M S (fun _ => (0 : VectorField)) (q0, (0 : Point))
      hM hS hZero hdet hs0).1
  obtain ⟨rho, hrho, V, hU, hX, hphi, hRecovery, hConstraints, hPlane⟩ :=
    exists_joint_lambda_unit_constraints q M Sigma q0 Lambda0 hMsym hM hdet h00 hSigma0
  let U := jointState q q0 Lambda0 V
  let Mext : ((Fin q → ℂ) × ℂ) → SpatialField := fun p => M p.1
  let Sext : ((Fin q → ℂ) × ℂ) → SpatialField := fun p => S p.1
  let L : CoefficientBase ((Fin q → ℂ) × ℂ) →L[ℂ] CoefficientBase (Fin q → ℂ) :=
    ((ContinuousLinearMap.fst ℂ (Fin q → ℂ) ℂ).comp
      (ContinuousLinearMap.fst ℂ ((Fin q → ℂ) × ℂ) Point)).prod
        (ContinuousLinearMap.snd ℂ ((Fin q → ℂ) × ℂ) Point)
  have hSext0 (i j : SpatialIndex) : AnalyticAt ℂ
      (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => Sext w.1 w.2 i j)
      ((q0, Lambda0), (0 : Point)) := by
    have ha := AnalyticAt.comp
      (g := fun v : CoefficientBase (Fin q → ℂ) => S v.1 v.2 i j)
      (f := L) (hS i j) (L.analyticAt ((q0, Lambda0), (0 : Point)))
    have he : (fun w : CoefficientBase ((Fin q → ℂ) × ℂ) => Sext w.1 w.2 i j) =
        (fun v : CoefficientBase (Fin q → ℂ) => S v.1 v.2 i j) ∘ L := by
      funext w
      rfl
    rw [he]
    exact ha
  have hSnear : ∀ᶠ w : CoefficientBase ((Fin q → ℂ) × ℂ) in
      𝓝 ((q0, Lambda0), (0 : Point)), ∀ i j, AnalyticAt ℂ
        (fun v : CoefficientBase ((Fin q → ℂ) × ℂ) => Sext v.1 v.2 i j) w :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hSext0 i j).eventually_analyticAt))
  obtain ⟨epsilon, hepsilon, hBallS⟩ := Metric.mem_nhds_iff.mp hSnear
  let r : ℝ := min (rho / 2) epsilon
  have hr : 0 < r := lt_min (half_pos hrho) hepsilon
  have hrrho : r < rho := (min_le_left (rho / 2) epsilon).trans_lt (half_lt_self hrho)
  have hSub : Metric.ball ((q0, Lambda0), (0 : Point)) r ⊆
      Metric.ball ((q0, Lambda0), (0 : Point)) rho := by
    intro w hw
    rw [Metric.mem_ball] at hw ⊢
    exact hw.trans hrrho
  have hSubS : Metric.ball ((q0, Lambda0), (0 : Point)) r ⊆
      Metric.ball ((q0, Lambda0), (0 : Point)) epsilon := by
    intro w hw
    rw [Metric.mem_ball] at hw ⊢
    exact hw.trans_le (min_le_right (rho / 2) epsilon)
  refine ⟨r, hr, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact hU w (hSub hw)
  · intro w hw
    exact hX w (hSub hw)
  · intro w hw
    exact hphi w (hSub hw)
  · intro w hw
    exact hRecovery w (hSub hw)
  · intro w hw
    obtain ⟨hm, hSigma, hd, h00w, hp, hVector, hScalar⟩ := hConstraints w (hSub hw)
    have hs : ∀ᶠ v : CoefficientBase ((Fin q → ℂ) × ℂ) in 𝓝 w,
        ∀ i j, Mext v.1 v.2 i j = Mext v.1 v.2 j i :=
      Filter.Eventually.of_forall (fun v => hMsym v.1.1 v.2)
    have hx (k : SpatialIndex) : AnalyticAt ℂ
        (fun v : CoefficientBase ((Fin q → ℂ) × ℂ) => recoveredX U v.1 v.2 k) w :=
      ActualConformalConstraintExistence.joint_vector_entry (hX w (hSub hw)) k
    have ht := joint_tracefree_seed Mext Sext (recoveredX U) w
      hm (hBallS (hSubS hw)) hx hd hs
    have hTrace := ht.2.1
    have hTraceNear := ht.2.2.2
    have hmFixed (i j : SpatialIndex) : AnalyticAt ℂ (fun y => M w.1.1 y i j) w.2 :=
      (hm i j).comp (f := fun y : Point => (w.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hSigmaFixed (i j : SpatialIndex) : AnalyticAt ℂ
        (fun y => Sigma w.1.1 y i j) w.2 :=
      (hSigma i j).comp (f := fun y : Point => (w.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hxFixed (k : SpatialIndex) : AnalyticAt ℂ
        (fun y => recoveredX U w.1 y k) w.2 :=
      (hx k).comp (f := fun y : Point => (w.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hpFixed : AnalyticAt ℂ (recoveredPhi U w.1) w.2 :=
      (hphi w (hSub hw)).comp (f := fun y : Point => (w.1, y))
        (analyticAt_const.prod analyticAt_id)
    have hsFixed : ∀ᶠ y in 𝓝 w.2, ∀ i j, M w.1.1 y i j = M w.1.1 y j i :=
      Filter.Eventually.of_forall (fun y => hMsym w.1.1 y)
    have hSigmaSym : ∀ i j, Sigma w.1.1 w.2 i j = Sigma w.1.1 w.2 j i :=
      (tracefreePart_trace_and_symmetry (M w.1.1) (S w.1.1) w.2 hd (hMsym w.1.1 w.2)).2
        (hSsym w.1.1 w.2)
    have hScalarData := actual_conformal_scalar_constraint_data (M w.1.1) (Sigma w.1.1)
      (recoveredX U w.1) (recoveredPhi U w.1) w.1.2 w.2
      hmFixed hpFixed hd hp hsFixed
    have hMomentumData := actual_conformal_momentum_constraint_data (M w.1.1) (Sigma w.1.1)
      (recoveredX U w.1) (recoveredPhi U w.1) w.2
      hmFixed hSigmaFixed hxFixed hpFixed hd hp hsFixed hSigmaSym hTraceNear
    refine ⟨?_, ?_, hd, h00w, hp, hVector, hScalar, ?_, ?_, hMomentumData.1, ?_⟩
    · intro i j
      exact ((hphi w (hSub hw)).fun_pow 4).fun_mul (hm i j)
    · intro i j
      exact (((hphi w (hSub hw)).fun_pow 2).fun_inv (pow_ne_zero 2 hp)).fun_mul
        ((hSigma i j).fun_add (ActualConformalConstraintExistence.joint_killing_analytic
          Mext (recoveredX U) w hm hx hd i j))
    · have hTraceSigma : ∑ i : SpatialIndex, ∑ j : SpatialIndex,
          (M w.1.1 w.2)⁻¹ i j *
            (Sigma w.1.1 w.2 i j + conformalKilling (M w.1.1) (recoveredX U w.1) w.2 i j) = 0 :=
        hTrace
      have hTau := hScalarData.1
      rw [hTraceSigma, mul_zero] at hTau
      exact hTau
    · exact ((hScalarData.2.2.2 hTrace).2).mpr hScalar
    · apply hMomentumData.2.2
      intro i
      exact congrFun hVector i
  · intro w hw hn
    exact hPlane w (hSub hw) hn

end ProjectiveTwistorEinsteinGerms.ActualConformalJointLambdaConstraintExistence


namespace ProjectiveTwistorEinsteinGerms.ActualFiniteWaveConstraintData

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualConstraintFirstOrderSystem ActualConstraintFirstOrderIntegrability
open ActualConstraintAnalyticExistence ActualConstraintJointLambdaSolution
open ActualConstraintPaperInitialProfile ActualConformalTracefreeSeed
open ActualConformalJointLambdaConstraintExistence
open scoped BigOperators Topology

abbrev parameterCount (N : Nat) := Fintype.card (ActualTTConstraintSeed.Mode N)
abbrev FiniteParameters (N : Nat) := Fin (parameterCount N) → ℂ

def modeEquiv (N : Nat) : Fin (parameterCount N) ≃ ActualTTConstraintSeed.Mode N :=
  (Fintype.equivFin (ActualTTConstraintSeed.Mode N)).symm

/-- A permutation of the ORIGINAL finite Pi norms, with an explicit inverse. -/
def amplitudeIsometry (N : Nat) :
    FiniteParameters N ≃ₗᵢ[ℂ] ActualTTConstraintSeed.Parameters N where
  toFun c nu := c ((modeEquiv N).symm nu)
  invFun c j := c (modeEquiv N j)
  left_inv c := by
    funext j
    exact congrArg c ((modeEquiv N).symm_apply_apply j)
  right_inv c := by
    funext nu
    exact congrArg c ((modeEquiv N).apply_symm_apply nu)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' c := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr
      intro nu
      exact norm_le_pi_norm c ((modeEquiv N).symm nu)
    · apply (pi_norm_le_iff_of_nonneg
        (norm_nonneg (fun nu => c ((modeEquiv N).symm nu)))).mpr
      intro j
      have h := norm_le_pi_norm (fun nu => c ((modeEquiv N).symm nu)) (modeEquiv N j)
      simpa only [Equiv.symm_apply_apply] using h

def Mbar (N : Nat) (c : FiniteParameters N) : GaussianCoordinateResidual.SpatialField :=
  ActualTTConstraintSeed.barGamma N (amplitudeIsometry N c)

def rawS (N : Nat) (c : FiniteParameters N) : GaussianCoordinateResidual.SpatialField :=
  ActualTTConstraintSeed.rawB N (amplitudeIsometry N c)

def selectedSigma (N : Nat) (c : FiniteParameters N) : GaussianCoordinateResidual.SpatialField :=
  ActualTTConstraintSeed.Sigma N (amplitudeIsometry N c)

/-- The original selected REAL coordinate vector, embedded without choosing
new complex paired waves or conjugating the variable amplitudes. -/
def realCoordinates (N : Nat) (c : SelectedLorentzPrefix.Parameters N) : FiniteParameters N :=
  fun j => (c (modeEquiv N j) : ℂ)

theorem amplitude_of_real (N : Nat) (c : SelectedLorentzPrefix.Parameters N) :
    amplitudeIsometry N (realCoordinates N c) = fun nu => (c nu : ℂ) := by
  funext nu
  change (c (modeEquiv N ((modeEquiv N).symm nu)) : ℂ) = (c nu : ℂ)
  rw [(modeEquiv N).apply_symm_apply]

theorem realCoordinates_norm (N : Nat) (c : SelectedLorentzPrefix.Parameters N) :
    ‖realCoordinates N c‖ = ‖c‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr
    intro j
    simpa only [realCoordinates, Complex.norm_real] using
      norm_le_pi_norm c (modeEquiv N j)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (realCoordinates N c))).mpr
    intro nu
    have h := norm_le_pi_norm (realCoordinates N c) ((modeEquiv N).symm nu)
    simpa only [realCoordinates, Equiv.apply_symm_apply, Complex.norm_real] using h

/-- Literal finite sums of the existing actual selected A/B basis. -/
theorem literal_selected_data (N : Nat) (c : FiniteParameters N) (x : Point)
    (i j : SpatialIndex) :
    Mbar N c x i j = (1 : SpatialMatrix) i j +
      (∑ nu : ActualTTConstraintSeed.Mode N,
        (amplitudeIsometry N c nu * ActualTTConstraintSeed.A N nu x i j)) ∧
    rawS N c x i j = (∑ nu : ActualTTConstraintSeed.Mode N,
      (amplitudeIsometry N c nu * ActualTTConstraintSeed.B N nu x i j)) := by
  exact ⟨rfl, rfl⟩

/-- This also identifies the opposite-signature auxiliary signs on every
original real amplitude, not just a generic abstract TT family. -/
theorem real_selected_data (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (x : Point) (i j : SpatialIndex) :
    Mbar N (realCoordinates N c) x i j = (1 : SpatialMatrix) i j -
      (∑ nu : ActualTTConstraintSeed.Mode N,
        ((c nu : ℂ) * ActualTTConstraintSeed.physicalA N nu x i j)) ∧
    rawS N (realCoordinates N c) x i j =
      -(∑ nu : ActualTTConstraintSeed.Mode N,
        ((c nu : ℂ) * ActualTTConstraintSeed.physicalB N nu x i j)) := by
  constructor
  · simp only [Mbar, amplitude_of_real, ActualTTConstraintSeed.barGamma,
      ActualTTConstraintSeed.aVariation, ActualTTConstraintSeed.A,
      mul_neg, Finset.sum_neg_distrib]
    ring
  · simp only [rawS, amplitude_of_real, ActualTTConstraintSeed.rawB,
      ActualTTConstraintSeed.bVariation, ActualTTConstraintSeed.B,
      mul_neg, Finset.sum_neg_distrib]

/-- All generic existence inputs are derived from the actual selected data. -/
theorem selected_input_data (N : Nat) :
    (∀ u : ActualConstraintJets.CoefficientBase (FiniteParameters N), ∀ i j,
      AnalyticAt ℂ (fun v : ActualConstraintJets.CoefficientBase (FiniteParameters N) =>
        Mbar N v.1 v.2 i j) u) ∧
    (∀ u : ActualConstraintJets.CoefficientBase (FiniteParameters N), ∀ i j,
      AnalyticAt ℂ (fun v : ActualConstraintJets.CoefficientBase (FiniteParameters N) =>
        rawS N v.1 v.2 i j) u) ∧
    (∀ c x i j, Mbar N c x i j = Mbar N c x j i) ∧
    (∀ c x i j, rawS N c x i j = rawS N c x j i) ∧
    (∀ x, Mbar N 0 x = (1 : SpatialMatrix)) ∧
    (∀ x, rawS N 0 x = (0 : SpatialMatrix)) ∧
    (Mbar N 0 (0 : Point)).det ≠ 0 ∧ (Mbar N 0 (0 : Point))⁻¹ 0 0 ≠ 0 := by
  have hLift (u : ActualConstraintJets.CoefficientBase (FiniteParameters N)) :
      AnalyticAt ℂ (fun v : ActualConstraintJets.CoefficientBase (FiniteParameters N) =>
        (amplitudeIsometry N v.1, v.2)) u :=
    (((amplitudeIsometry N).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt u.1).comp
      (f := fun v : FiniteParameters N × Point => v.1)
        analyticAt_fst).prod analyticAt_snd
  have hM0 (x : Point) : Mbar N 0 x = (1 : SpatialMatrix) := by
    change ActualTTConstraintSeed.barGamma N (amplitudeIsometry N 0) x = 1
    rw [map_zero]
    exact ActualTTConstraintSeed.barGamma_zero N x
  have hS0 (x : Point) : rawS N 0 x = (0 : SpatialMatrix) := by
    change ActualTTConstraintSeed.rawB N (amplitudeIsometry N 0) x = 0
    rw [map_zero]
    exact ActualTTConstraintSeed.rawB_zero N x
  refine ⟨?_, ?_, ?_, ?_, hM0, hS0, ?_, ?_⟩
  · intro u i j
    exact (ActualTTConstraintSeed.analyticAt_barGamma N
      (amplitudeIsometry N u.1, u.2) i j).comp
      (g := fun w : ActualTTConstraintSeed.Parameters N × Point =>
        ActualTTConstraintSeed.barGamma N w.1 w.2 i j)
      (f := fun v : FiniteParameters N × Point => (amplitudeIsometry N v.1, v.2))
      (hLift u)
  · intro u i j
    exact (ActualTTConstraintSeed.analyticAt_rawB N
      (amplitudeIsometry N u.1, u.2) i j).comp
      (g := fun w : ActualTTConstraintSeed.Parameters N × Point =>
        ActualTTConstraintSeed.rawB N w.1 w.2 i j)
      (f := fun v : FiniteParameters N × Point => (amplitudeIsometry N v.1, v.2))
      (hLift u)
  · intro c x i j
    exact ActualTTConstraintSeed.barGamma_symmetric N (amplitudeIsometry N c) x i j
  · intro c x i j
    unfold rawS ActualTTConstraintSeed.rawB ActualTTConstraintSeed.bVariation
    apply Finset.sum_congr rfl
    intro nu _
    rw [ActualTTConstraintSeed.B_symmetric N nu x i j]
  · rw [hM0]
    simp
  · rw [hM0]
    simp

/-- The generic literal tracefree projection is exactly the already defined
actual TT seed Sigma, with the SAME ordinary inverse. -/
theorem tracefreePart_eq_selectedSigma (N : Nat) (c : FiniteParameters N) :
    tracefreePart (Mbar N c) (rawS N c) = selectedSigma N c := by
  funext x i j
  change ActualTTConstraintSeed.rawB N (amplitudeIsometry N c) x i j -
      (1 / 3 : ℂ) * ActualTTConstraintSeed.inverseTrace N (amplitudeIsometry N c) x *
        ActualTTConstraintSeed.barGamma N (amplitudeIsometry N c) x i j =
    ActualTTConstraintSeed.rawB N (amplitudeIsometry N c) x i j -
      ActualTTConstraintSeed.barGamma N (amplitudeIsometry N c) x i j *
        ActualTTConstraintSeed.inverseTrace N (amplitudeIsometry N c) x / 3
  ring

/-- A concrete selected-wave application, without analytic-family, TT,
seed-unit or solution witnesses as hypotheses. This is AUXILIARY constraint
initial data; physical signature negation/Gaussian evolution remain separate. -/
theorem exists_selected_joint_lambda_constraint_data (N : Nat) (Lambda0 : ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Fin 16 → NativePoint (parameterCount N) → ℂ,
      let U := jointState (parameterCount N) (0 : FiniteParameters N) Lambda0 V
      let X := recoveredX U
      let phi := recoveredPhi U
      let gamma : (FiniteParameters N × ℂ) → GaussianCoordinateResidual.SpatialField :=
        fun p y i j => phi p y ^ 4 * Mbar N p.1 y i j
      let K : (FiniteParameters N × ℂ) → GaussianCoordinateResidual.SpatialField :=
        fun p y i j => (phi p y ^ 2)⁻¹ *
          (selectedSigma N p.1 y i j + conformalKilling (Mbar N p.1) (X p) y i j)
      let tau : (FiniteParameters N × ℂ) → Point → ℂ := fun p y =>
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, ((gamma p y)⁻¹ i j * K p y i j))
      AnalyticOnNhd ℂ U (Metric.ball (((0 : FiniteParameters N), Lambda0), (0 : Point)) r) ∧
      AnalyticOnNhd ℂ (fun w : ActualConstraintJets.CoefficientBase (FiniteParameters N × ℂ) =>
        X w.1 w.2) (Metric.ball (((0 : FiniteParameters N), Lambda0), (0 : Point)) r) ∧
      AnalyticOnNhd ℂ (fun w : ActualConstraintJets.CoefficientBase (FiniteParameters N × ℂ) =>
        phi w.1 w.2) (Metric.ball (((0 : FiniteParameters N), Lambda0), (0 : Point)) r) ∧
      (∀ w ∈ Metric.ball (((0 : FiniteParameters N), Lambda0), (0 : Point)) r,
        U w = ActualConstraintFirstOrderSystem.actualState (lowerValue U w.1) w.2) ∧
      (∀ w ∈ Metric.ball (((0 : FiniteParameters N), Lambda0), (0 : Point)) r,
        (∀ i j, AnalyticAt ℂ
          (fun v : ActualConstraintJets.CoefficientBase (FiniteParameters N × ℂ) =>
            gamma v.1 v.2 i j) w) ∧
        (∀ i j, AnalyticAt ℂ
          (fun v : ActualConstraintJets.CoefficientBase (FiniteParameters N × ℂ) =>
            K v.1 v.2 i j) w) ∧
        (Mbar N w.1.1 w.2).det ≠ 0 ∧ (Mbar N w.1.1 w.2)⁻¹ 0 0 ≠ 0 ∧
        phi w.1 w.2 ≠ 0 ∧
        raisedDivL (Mbar N w.1.1) (X w.1) w.2 =
          -raisedDivTensor (Mbar N w.1.1) (selectedSigma N w.1.1) w.2 ∧
        scalarConstraint (Mbar N w.1.1) (selectedSigma N w.1.1) (X w.1)
          (phi w.1) w.1.2 w.2 = 0 ∧ tau w.1 w.2 = 0 ∧
        spatialScalar (gamma w.1) w.2 + tau w.1 w.2 ^ 2 -
          bilinearSquare (gamma w.1) w.2 (K w.1 w.2) - 2 * w.1.2 = 0 ∧
        (∀ a : SpatialIndex, spatialPartial a (tau w.1) w.2 = 0) ∧
        ∀ i : SpatialIndex, raisedDivTensor (gamma w.1) (K w.1) w.2 i -
          (∑ a : SpatialIndex, (gamma w.1 w.2)⁻¹ i a * spatialPartial a (tau w.1) w.2) = 0) ∧
      (∀ w ∈ Metric.ball (((0 : FiniteParameters N), Lambda0), (0 : Point)) r,
        w.2 normalCoordinate = 0 → U w = unitState ∧
        (∀ k : SpatialIndex, X w.1 w.2 k = 0) ∧ phi w.1 w.2 = 1 ∧
        (∀ k : SpatialIndex, spatialPartial 0 (fun y => X w.1 y k) w.2 = 0) ∧
        spatialPartial 0 (phi w.1) w.2 = 0) := by
  obtain ⟨hM, hS, hMsym, hSsym, _hM0, _hS0, hdet, h00⟩ := selected_input_data N
  have h := exists_actual_joint_lambda_conformal_constraint_data (parameterCount N)
    (Mbar N) (rawS N) (0 : FiniteParameters N) Lambda0
    (hM (0, (0 : Point))) (hS (0, (0 : Point))) hMsym hSsym hdet h00
  simpa only [tracefreePart_eq_selectedSigma] using h

end ProjectiveTwistorEinsteinGerms.ActualFiniteWaveConstraintData


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianAnalyticEvolution

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintJets ActualGaussianFirstOrderSystem
open ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open ActualConstraintPrincipal ActualScalarConstraintNormal
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Explicit actual-matrix properties of the SAME U,not an existence field. -/
def EvolutionFamily (q : Nat) (Lambda0 : ℂ) (G0 K0 : Parameter q → SpatialField)
    (U : CoefficientBase (Parameter q) → State) (r : ℝ) : Prop :=
  AnalyticOnNhd ℂ U (Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r) ∧
  AnalyticOnNhd ℂ (fun v : CoefficientBase (Parameter q) => recoveredGamma U v.1 v.2)
    (Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r) ∧
  AnalyticOnNhd ℂ (fun v : CoefficientBase (Parameter q) => recoveredK U v.1 v.2)
    (Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r) ∧
  (∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
    (recoveredGamma U v.1 v.2).det ≠ 0 ∧
    U v = actualState (recoveredGamma U v.1) (recoveredK U v.1) v.2 ∧
    recoveredK U v.1 v.2 = extrinsic (recoveredGamma U v.1) v.2 ∧
    (∀ i j, chartPartial 0 (fun y => recoveredGamma U v.1 y i j) v.2 =
      2 * recoveredK U v.1 v.2 i j) ∧
    ∀ i j, chartPartial 0 (fun y => recoveredK U v.1 y i j) v.2 =
      -spatialRic (recoveredGamma U v.1) v.2 i j -
        (∑ a : SpatialIndex, ∑ b : SpatialIndex,
          (recoveredGamma U v.1 v.2)⁻¹ a b * recoveredK U v.1 v.2 a b) * recoveredK U v.1 v.2 i j +
        2 * (∑ a : SpatialIndex, ∑ b : SpatialIndex,
          recoveredK U v.1 v.2 i a * (recoveredGamma U v.1 v.2)⁻¹ a b * recoveredK U v.1 v.2 b j) +
        v.1.2 * recoveredGamma U v.1 v.2 i j) ∧
  (∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
    v.2 (chartIndex 0) = 0 →
      recoveredGamma U v.1 v.2 = G0 v.1 v.2 ∧ recoveredK U v.1 v.2 = K0 v.1 v.2)

private theorem evolution_mono (q : Nat) (Lambda0 : ℂ) (G0 K0 : Parameter q → SpatialField)
    (U : CoefficientBase (Parameter q) → State) {r s : ℝ} (hs : s ≤ r)
    (h : EvolutionFamily q Lambda0 G0 K0 U r) : EvolutionFamily q Lambda0 G0 K0 U s := by
  obtain ⟨hU, hG, hK, hAt, hInitial⟩ := h
  have hSub := Metric.ball_subset_ball hs (x := (((0 : Fin q → ℂ), Lambda0), (0 : Point)))
  exact ⟨fun v hv => hU v (hSub hv), fun v hv => hG v (hSub hv),
    fun v hv => hK v (hSub hv), fun v hv => hAt v (hSub hv),
    fun v hv => hInitial v (hSub hv)⟩

private theorem point_equation (q : Nat) (U : CoefficientBase (Parameter q) → State)
    (v : CoefficientBase (Parameter q)) (hU : AnalyticAt ℂ U v) (he : StateEquation q U v) :
    ActualGaussianFirstOrderSystem.Equation v.1.2 (fun y => U (v.1, y)) v.2 := by
  have h : HasFDerivAt (fun y : Point => U (v.1, y))
      ((fderiv ℂ U v).comp (ContinuousLinearMap.inr ℂ (Parameter q) Point)) v.2 :=
    hU.differentiableAt.hasFDerivAt.comp v.2
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) v.1 v.2)
  have hd (a : Fin 4) : fderiv ℂ (fun y => U (v.1, y)) v.2 (direction a) =
      fderiv ℂ U v (0, direction a) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      congrArg (fun L => L (direction a)) h.fderiv
  change fderiv ℂ (fun y => U (v.1, y)) v.2 (direction 0) =
    rhs v.1.2 (U v) (fun a => fderiv ℂ (fun y => U (v.1, y)) v.2 (direction a.succ))
  simp_rw [hd]
  exact he

private theorem partial_congr {f g : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] g) (a : Fin 4) : chartPartial a f x = chartPartial a g x := by
  have ht : Filter.Tendsto (shift x (chartIndex a)) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using
      ((continuous_shift x (chartIndex a)).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

/-- One actual initialized family,one holonomicity recovery,and a genuine
common positive original-Pi ball. No compatibility,curl,domain or normal-
form witness is added. q0=0;Lambda remains a joint complex parameter. -/
theorem exists_actual_analytic_matrix_evolution (q : Nat) (Lambda0 : ℂ)
    (G0 K0 : Parameter q → SpatialField)
    (hG : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => G0 v.1 v.2 i j) ((0, Lambda0), 0))
    (hK : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => K0 v.1 v.2 i j) ((0, Lambda0), 0))
    (hdet : (G0 ((0 : Fin q → ℂ), Lambda0) (0 : Point)).det ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Fin 45 → NativePoint q → ℂ,
      EvolutionFamily q Lambda0 G0 K0 (actualFamily q Lambda0 V) r := by
  obtain ⟨rho, hrho, V, hUOld, hInitialOld, hEquationOld⟩ :=
    exists_actual_initialized_gaussian q Lambda0 G0 K0 hG hK hdet
  let U := actualFamily q Lambda0 V
  let c : CoefficientBase (Parameter q) := (((0 : Fin q → ℂ), Lambda0), (0 : Point))
  have hCenter : recoveredGamma U c.1 c.2 = G0 c.1 c.2 :=
    congrArg (fun T : State => T (.inl (0 : Fin 2)))
      (hInitialOld c (Metric.mem_ball_self hrho) (by rfl))
  have hGCenter (i j : SpatialIndex) : AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => recoveredGamma U v.1 v.2 i j) c := by
    exact ((entry (.inl (0 : Fin 2)) i j).analyticAt (U c)).comp (f := U)
      (hUOld c (Metric.mem_ball_self hrho))
  have hD0 : (recoveredGamma U c.1 c.2).det ≠ 0 := by rw [hCenter]; exact hdet
  have hDNear : ∀ᶠ v : CoefficientBase (Parameter q) in 𝓝 c,
      (recoveredGamma U v.1 v.2).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det
      (fun v : CoefficientBase (Parameter q) => recoveredGamma U v.1 v.2) hGCenter).continuousAt.eventually_ne hD0
  have hGNear := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
    (fun j => (hG i j).eventually_analyticAt))
  have hKNear := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
    (fun j => (hK i j).eventually_analyticAt))
  have hNear : ∀ᶠ v : CoefficientBase (Parameter q) in 𝓝 c,
      v ∈ Metric.ball c rho ∧
      (∀ i j, AnalyticAt ℂ (fun w : CoefficientBase (Parameter q) => G0 w.1 w.2 i j) v) ∧
      (∀ i j, AnalyticAt ℂ (fun w : CoefficientBase (Parameter q) => K0 w.1 w.2 i j) v) ∧
      (recoveredGamma U v.1 v.2).det ≠ 0 := by
    filter_upwards [Metric.ball_mem_nhds c hrho, hGNear, hKNear, hDNear] with v hv hg hk hd
    exact ⟨hv, hg, hk, hd⟩
  obtain ⟨epsilon, hepsilon, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let r := min (rho / 2) epsilon
  have hr : 0 < r := lt_min (half_pos hrho) hepsilon
  have hData (v : CoefficientBase (Parameter q)) (hv : v ∈ Metric.ball c r) :=
    hBall (Metric.ball_subset_ball (min_le_right (rho / 2) epsilon) hv)
  have hU : AnalyticOnNhd ℂ U (Metric.ball c r) := fun v hv => hUOld v (hData v hv).1
  have hg : ∀ i j, AnalyticOnNhd ℂ
      (fun v : CoefficientBase (Parameter q) => G0 v.1 v.2 i j) (Metric.ball c r) :=
    fun i j v hv => (hData v hv).2.1 i j
  have hk : ∀ i j, AnalyticOnNhd ℂ
      (fun v : CoefficientBase (Parameter q) => K0 v.1 v.2 i j) (Metric.ball c r) :=
    fun i j v hv => (hData v hv).2.2.1 i j
  have he : ∀ v ∈ Metric.ball c r,
      ActualGaussianFirstOrderSystem.Equation v.1.2 (fun y => U (v.1, y)) v.2 :=
    fun v hv => point_equation q U v (hU v hv) (hEquationOld v (hData v hv).1)
  have hi : ∀ v ∈ Metric.ball c r, v.2 (chartIndex 0) = 0 →
      U v = actualState (G0 v.1) (K0 v.1) v.2 :=
    fun v hv hn => hInitialOld v (hData v hv).1 hn
  obtain ⟨hGAn, hKAn, hRecovery, hPlane⟩ :=
    recover_holonomic_state_and_actual_extrinsic (fun p : Parameter q => p.2) U G0 K0
      ((0 : Fin q → ℂ), Lambda0) (0 : Point) r hr (by rfl) hU hg hk he hi
  refine ⟨r, hr, V, hU, hGAn, hKAn, ?_, hPlane⟩
  intro v hv
  obtain ⟨hRec, hExtrinsic, hEvolve⟩ := hRecovery v hv
  have hd := (hData v hv).2.2.2
  refine ⟨hd, hRec, hExtrinsic, ?_, ?_⟩
  · intro i j
    have h := congrArg (fun A : SpatialMatrix => A i j) hExtrinsic
    change recoveredK U v.1 v.2 i j =
      (1 / 2 : ℂ) * chartPartial 0 (fun y => recoveredGamma U v.1 y i j) v.2 at h
    linear_combination -2 * h
  · intro i j
    have hFixed : ∀ᶠ y in 𝓝 v.2, (v.1, y) ∈ Metric.ball c r :=
      ((show AnalyticAt ℂ (fun y : Point => (v.1, y)) v.2 from
        analyticAt_const.prod analyticAt_id).continuousAt.tendsto).eventually (Metric.isOpen_ball.mem_nhds hv)
    have hPartial : chartPartial 0 (fun y => recoveredK U v.1 y i j) v.2 =
        chartPartial 0 (fun y => extrinsic (recoveredGamma U v.1) y i j) v.2 :=
      partial_congr (hFixed.mono (fun y hy => congrArg
        (fun A : SpatialMatrix => A i j) (hRecovery (v.1, y) hy).2.1)) 0
    have h := hEvolve hd i j
    rw [← hPartial, ← hExtrinsic] at h
    have hTrace : tau (recoveredGamma U v.1) v.2 =
        ∑ a : SpatialIndex, ∑ b : SpatialIndex,
          (recoveredGamma U v.1 v.2)⁻¹ a b * recoveredK U v.1 v.2 a b := by
      rw [tau_eq_covariant_trace, ← hExtrinsic]
    have hSquare : secondFundamentalSquare (recoveredGamma U v.1) v.2 i j =
        ∑ a : SpatialIndex, ∑ b : SpatialIndex,
          recoveredK U v.1 v.2 i a * (recoveredGamma U v.1 v.2)⁻¹ a b * recoveredK U v.1 v.2 b j := by
      simp only [secondFundamentalSquare, ← hExtrinsic]
    rw [hTrace, hSquare] at h
    exact h

/-- Full independent-data constraints,using the SAME actual matrices. -/
def SpatialConstraints (G K : SpatialField) (Lambda : ℂ) (x : Point) : Prop :=
  let T : Point → ℂ := fun y => ∑ i : SpatialIndex, ∑ j : SpatialIndex, (G y)⁻¹ i j * K y i j
  T x = 0 ∧
  spatialScalar G x + T x ^ 2 - bilinearSquare G x (K x) - 2 * Lambda = 0 ∧
  ∀ i : SpatialIndex, raisedDivTensor G K x i -
    (∑ a : SpatialIndex, (G x)⁻¹ i a * spatialPartial a T x) = 0

/-- A literal N/Lambda0-only selected-wave caller. The B15 initial family
is selected once,and the Gaussian initialized family is selected once.
Both domains are retained by a common min-radius. No symmetry/Einstein
conclusion is inferred from this unsymmetrized matrix-flow existence. -/
theorem exists_selected_analytic_matrix_evolution (N : Nat) (Lambda0 : ℂ) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      let UC := ActualConstraintJointLambdaSolution.jointState
        (ActualFiniteWaveConstraintData.parameterCount N) 0 Lambda0 VC
      let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
      let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
      let G0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
        fun p y i j => phi p y ^ 4 * ActualFiniteWaveConstraintData.Mbar N p.1 y i j
      let K0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
        fun p y i j => (phi p y ^ 2)⁻¹ *
          (ActualFiniteWaveConstraintData.selectedSigma N p.1 y i j +
            conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y i j)
      EvolutionFamily (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 G0 K0
        (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 VG) r ∧
      ∀ v ∈ Metric.ball
          (((0 : ActualFiniteWaveConstraintData.FiniteParameters N), Lambda0), (0 : Point)) r,
        SpatialConstraints (G0 v.1) (K0 v.1) v.1.2 v.2 := by
  obtain ⟨rB, hrB, VC, _hUC, _hX, _hPhi, _hRec, hData, hPlane⟩ :=
    ActualFiniteWaveConstraintData.exists_selected_joint_lambda_constraint_data N Lambda0
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 Lambda0 VC
  let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
  let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
  let G0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
    fun p y i j => phi p y ^ 4 * ActualFiniteWaveConstraintData.Mbar N p.1 y i j
  let K0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
    fun p y i j => (phi p y ^ 2)⁻¹ *
      (ActualFiniteWaveConstraintData.selectedSigma N p.1 y i j +
        conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y i j)
  let c : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) := ((0, Lambda0), 0)
  have hc : c ∈ Metric.ball c rB := Metric.mem_ball_self hrB
  have hPhi0 : phi c.1 c.2 = 1 := (hPlane c hc (by rfl)).2.2.1
  obtain ⟨_hM, _hS, _hsM, _hsS, hM0, _hS0, _hdM, _h00⟩ :=
    ActualFiniteWaveConstraintData.selected_input_data N
  have hG0 : G0 c.1 c.2 = (1 : SpatialMatrix) := by
    ext i j
    change phi c.1 c.2 ^ 4 * ActualFiniteWaveConstraintData.Mbar N 0 0 i j = _
    rw [hPhi0, one_pow, one_mul, hM0]
  have hd : (G0 c.1 c.2).det ≠ 0 := by rw [hG0]; simp
  obtain ⟨rG, hrG, VG, hFlow⟩ := exists_actual_analytic_matrix_evolution
    (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 G0 K0
    (hData c hc).1 (hData c hc).2.1 hd
  let r := min rG rB
  refine ⟨rB, hrB, VC, r, lt_min hrG hrB, min_le_right rG rB, VG, ?_, ?_⟩
  · exact evolution_mono _ Lambda0 G0 K0 _ (min_le_left rG rB) hFlow
  · intro v hv
    have hvB := Metric.ball_subset_ball (min_le_right rG rB) hv
    obtain ⟨_hg, _hk, _hd, _hn, _hp, _hv, _hs, ht, hC3, _hDt, hMom⟩ := hData v hvB
    exact ⟨ht, hC3, hMom⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianAnalyticEvolution


namespace ProjectiveTwistorEinsteinGerms.ActualSpatialRicciSymmetry

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConformalScalarCurvature DirectionalDerivatives
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private def P (gamma : SpatialField) (i : SpatialIndex) : SpatialField :=
  fun y a b => spatialPartial i (fun z => gamma z a b) y

private def T (gamma : SpatialField) (i : SpatialIndex) (y : Point) : ℂ :=
  ∑ a : SpatialIndex, spatialConnection gamma y a i a

private def F (gamma : SpatialField) (i : SpatialIndex) (y : Point) : ℂ :=
  (1 / 2 : ℂ) * (∑ a : SpatialIndex, ∑ b : SpatialIndex, (gamma y)⁻¹ a b * P gamma i y a b)

private def contraction (G H J : SpatialMatrix) : ℂ :=
  ∑ a : SpatialIndex, ∑ b : SpatialIndex, ∑ r : SpatialIndex, ∑ s : SpatialIndex,
    (G a r * H r s * G s b) * J a b

private theorem inverse_sym (M : SpatialMatrix) (hs : ∀ a b, M a b = M b a)
    (a b : SpatialIndex) : M⁻¹ a b = M⁻¹ b a := by
  have ht : M.transpose = M := by ext i j; exact hs j i
  have hi : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht]
  exact congrArg (fun A : SpatialMatrix => A b a) hi

private theorem torsion (gamma : SpatialField) (x : Point)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (i j k : SpatialIndex) :
    spatialConnection gamma x i j k = spatialConnection gamma x j i k := by
  change ActualConstraintPrincipal.connection3 gamma x i j k =
    ActualConstraintPrincipal.connection3 gamma x j i k
  exact ActualConformalScalarCurvatureComplete.connection_torsion gamma x hs i j k

private theorem partial_directional {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : SpatialIndex) :
    spatialPartial a f x = directional (Pi.single (chartIndex a.succ) 1) f x := by
  have he (t : ℂ) : x + t • Pi.single (chartIndex a.succ) (1 : ℂ) =
      shift x (chartIndex a.succ) t := by
    ext b
    by_cases h : b = chartIndex a.succ
    · subst b; simp [shift]
    · simp [shift, h]
  simpa only [he, spatialPartial, chartPartial, coordPartial] using!
    line_deriv_eq_directional hf (Pi.single (chartIndex a.succ) 1)

private theorem mixed {f : Point → ℂ} {x : Point} (hf : AnalyticAt ℂ f x)
    (i j : SpatialIndex) :
    spatialPartial j (spatialPartial i f) x = spatialPartial i (spatialPartial j f) x := by
  have hi : spatialPartial i f =ᶠ[𝓝 x]
      directional (Pi.single (chartIndex i.succ) 1) f :=
    hf.eventually_analyticAt.mono (fun _ hy => partial_directional hy i)
  have hj : spatialPartial j f =ᶠ[𝓝 x]
      directional (Pi.single (chartIndex j.succ) 1) f :=
    hf.eventually_analyticAt.mono (fun _ hy => partial_directional hy j)
  rw [partial_directional (analytic_partial hf i) j,
    partial_directional (analytic_partial hf j) i]
  unfold directional
  rw [hi.fderiv_eq (𝕜 := ℂ), hj.fderiv_eq (𝕜 := ℂ)]
  exact directional_commute hf _ _

private theorem trace_connection (gamma : SpatialField) (x : Point)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) (i : SpatialIndex) :
    T gamma i x = F gamma i x := by
  have hs0 (a b : SpatialIndex) : gamma x a b = gamma x b a :=
    Filter.EventuallyEq.eq_of_nhds (hs.mono (fun _ h => h a b))
  have hG (a b : SpatialIndex) : (gamma x)⁻¹ a b = (gamma x)⁻¹ b a :=
    inverse_sym (gamma x) hs0 a b
  have hP (r a b : SpatialIndex) : P gamma r x a b = P gamma r x b a :=
    partial_congr (hs.mono (fun _ h => h a b)) r
  have hCancel : (∑ a : SpatialIndex, ∑ l : SpatialIndex,
      (gamma x)⁻¹ a l * P gamma a x i l) =
      ∑ a : SpatialIndex, ∑ l : SpatialIndex,
        (gamma x)⁻¹ a l * P gamma l x a i := by
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro l _
    rw [hG l a, hP a l i]
  have he (a l : SpatialIndex) :
      (gamma x)⁻¹ a l * ((P gamma a x i l + P gamma i x a l - P gamma l x a i) / 2) =
        (1 / 2 : ℂ) * ((gamma x)⁻¹ a l * P gamma a x i l +
          (gamma x)⁻¹ a l * P gamma i x a l - (gamma x)⁻¹ a l * P gamma l x a i) := by ring
  change (∑ a : SpatialIndex, spatialConnection gamma x a i a) = _
  simp_rw [spatialConnection_formula]
  change (∑ a : SpatialIndex, ∑ l : SpatialIndex,
    (gamma x)⁻¹ a l * ((P gamma a x i l + P gamma i x a l - P gamma l x a i) / 2)) = _
  simp_rw [he]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hCancel]
  unfold F
  ring

private theorem contraction_trace (G H J : SpatialMatrix)
    (hJ : ∀ a b, J a b = J b a) :
    contraction G H J = Matrix.trace ((G * H) * (G * J)) := by
  calc
    _ = ∑ a : SpatialIndex, ∑ b : SpatialIndex, ∑ s : SpatialIndex, ∑ r : SpatialIndex,
        (G a r * H r s * G s b) * J b a := by
      unfold contraction
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      simp only [hJ a b]
    _ = Matrix.trace (((G * H) * G) * J) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    _ = _ := by rw [Matrix.mul_assoc]

private theorem contraction_comm (G H J : SpatialMatrix)
    (hH : ∀ a b, H a b = H b a) (hJ : ∀ a b, J a b = J b a) :
    contraction G H J = contraction G J H := by
  rw [contraction_trace G H J hJ, contraction_trace G J H hH]
  exact Matrix.trace_mul_comm (G * H) (G * J)

private theorem derivative_F (gamma : SpatialField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => gamma y a b) x)
    (hd : (gamma x).det ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, ∀ a b, gamma y a b = gamma y b a) (i j : SpatialIndex) :
    spatialPartial j (F gamma i) x = (1 / 2 : ℂ) *
      (-contraction ((gamma x)⁻¹) (P gamma j x) (P gamma i x) +
        ∑ a : SpatialIndex, ∑ b : SpatialIndex,
          (gamma x)⁻¹ a b * spatialPartial j (fun y => P gamma i y a b) x) := by
  have hi (a b : SpatialIndex) : AnalyticAt ℂ (fun y => (gamma y)⁻¹ a b) x :=
    AnalyticMatrixInverse.analyticAt_inverse_component gamma hg hd a b
  have hp (a b : SpatialIndex) : AnalyticAt ℂ (fun y => P gamma i y a b) x :=
    analytic_partial (hg a b) i
  have hInv (a b : SpatialIndex) : spatialPartial j (fun y => (gamma y)⁻¹ a b) x =
      -(∑ r : SpatialIndex, ∑ s : SpatialIndex,
        (gamma x)⁻¹ a r * P gamma j x r s * (gamma x)⁻¹ s b) :=
    (actual_conformal_scalar_curvature_reduction gamma (fun _ => 1) x hg
      analyticAt_const hd one_ne_zero hs).1 j a b
  have hOuter (a : SpatialIndex) : AnalyticAt ℂ
      (fun y => ∑ b : SpatialIndex, (gamma y)⁻¹ a b * P gamma i y a b) x := by
    apply Finset.analyticAt_fun_sum
    intro b _
    exact (hi a b).fun_mul (hp a b)
  have hInner (a : SpatialIndex) : spatialPartial j
      (fun y => ∑ b : SpatialIndex, (gamma y)⁻¹ a b * P gamma i y a b) x =
      ∑ b : SpatialIndex, spatialPartial j
        (fun y => (gamma y)⁻¹ a b * P gamma i y a b) x :=
    partial_sum (fun b => (hi a b).fun_mul (hp a b)) j
  have hProduct (a b : SpatialIndex) : spatialPartial j
      (fun y => (gamma y)⁻¹ a b * P gamma i y a b) x =
      spatialPartial j (fun y => (gamma y)⁻¹ a b) x * P gamma i x a b +
        (gamma x)⁻¹ a b * spatialPartial j (fun y => P gamma i y a b) x :=
    partial_mul (hi a b) (hp a b) j
  unfold F
  rw [show spatialPartial j
    (fun y => (1 / 2 : ℂ) * (∑ a : SpatialIndex, ∑ b : SpatialIndex,
      (gamma y)⁻¹ a b * P gamma i y a b)) x = (1 / 2 : ℂ) * spatialPartial j
        (fun y => ∑ a : SpatialIndex, ∑ b : SpatialIndex,
          (gamma y)⁻¹ a b * P gamma i y a b) x from
    WaveMetricGeometry.coordPartial_const_mul (1 / 2 : ℂ)
      (fun y : Point => ∑ a : SpatialIndex, ∑ b : SpatialIndex,
        (gamma y)⁻¹ a b * P gamma i y a b) x (chartIndex j.succ)]
  rw [partial_sum hOuter j]
  simp_rw [hInner, hProduct, hInv]
  simp only [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rfl

private theorem ricci_antisym (gamma : SpatialField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => gamma y a b) x) (hd : (gamma x).det ≠ 0)
    (hTor : ∀ a b c, spatialConnection gamma x a b c = spatialConnection gamma x b a c)
    (hTorNear : ∀ᶠ y in 𝓝 x, ∀ a b c,
      spatialConnection gamma y a b c = spatialConnection gamma y b a c)
    (i j : SpatialIndex) :
    spatialRic gamma x i j - spatialRic gamma x j i =
      spatialPartial j (T gamma i) x - spatialPartial i (T gamma j) x := by
  let A := fun b c => ∑ a : SpatialIndex,
    spatialPartial a (fun y => spatialConnection gamma y b c a) x
  let D := fun b c => ∑ a : SpatialIndex,
    spatialPartial b (fun y => spatialConnection gamma y a c a) x
  let B := fun b c => ∑ a : SpatialIndex, ∑ n : SpatialIndex,
    spatialConnection gamma x a n a * spatialConnection gamma x b c n
  let C := fun b c => ∑ a : SpatialIndex, ∑ n : SpatialIndex,
    spatialConnection gamma x b n a * spatialConnection gamma x a c n
  have he (b c : SpatialIndex) : spatialRic gamma x b c = A b c - D b c + B b c - C b c := by
    unfold spatialRic spatialRaisedCurvature
    dsimp only [A, D, B, C, spatialPartial]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hA : A i j = A j i := by
    apply Finset.sum_congr rfl
    intro a _
    exact partial_congr (hTorNear.mono (fun _ hy => hy i j a)) a
  have hB : B i j = B j i := by
    dsimp only [B]
    simp only [hTor i j]
  have hC : C i j = C j i := by
    dsimp only [C]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro n _
    rw [hTor j a n, hTor n i a]
    ring
  have hD (b c : SpatialIndex) : spatialPartial b (T gamma c) x = D b c := by
    exact partial_sum (fun a => analyticAt_spatialConnection gamma hg hd a c a) b
  rw [he i j, he j i, hA, hB, hC, hD j i, hD i j]
  ring

/-- The SAME actual spatial Ricci is symmetric under precisely local
analyticity,ordinary determinant unit,and nearby actual metric symmetry.
No curl,compatibility,curvature symmetry or Einstein witness is an input. -/
theorem spatialRic_symmetric_at (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i) :
    ∀ i j, spatialRic gamma x i j = spatialRic gamma x j i := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hsym
  have hsAt (y : Point) (hy : y ∈ Metric.ball x r) :
      ∀ᶠ z in 𝓝 y, ∀ a b, gamma z a b = gamma z b a := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact hBall hz
  have hTorNear : ∀ᶠ y in 𝓝 x, ∀ a b c,
      spatialConnection gamma y a b c = spatialConnection gamma y b a c := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact torsion gamma y (hsAt y hy)
  have hTraceNear (i : SpatialIndex) : T gamma i =ᶠ[𝓝 x] F gamma i := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact trace_connection gamma y (hsAt y hy) i
  have hP (i a b : SpatialIndex) : P gamma i x a b = P gamma i x b a :=
    partial_congr (hsym.mono (fun _ h => h a b)) i
  have hMixed (i j : SpatialIndex) :
      (∑ a : SpatialIndex, ∑ b : SpatialIndex,
        (gamma x)⁻¹ a b * spatialPartial j (fun y => P gamma i y a b) x) =
      ∑ a : SpatialIndex, ∑ b : SpatialIndex,
        (gamma x)⁻¹ a b * spatialPartial i (fun y => P gamma j y a b) x := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun z : ℂ => (gamma x)⁻¹ a b * z) (mixed (hgamma a b) i j)
  have hCurl (i j : SpatialIndex) : spatialPartial j (T gamma i) x = spatialPartial i (T gamma j) x := by
    rw [partial_congr (hTraceNear i) j, partial_congr (hTraceNear j) i,
      derivative_F gamma x hgamma hdet hsym i j,
      derivative_F gamma x hgamma hdet hsym j i,
      contraction_comm ((gamma x)⁻¹) (P gamma j x) (P gamma i x) (hP j) (hP i), hMixed i j]
  intro i j
  apply sub_eq_zero.mp
  rw [ricci_antisym gamma x hgamma hdet (torsion gamma x hsym) hTorNear i j, hCurl i j, sub_self]

end ProjectiveTwistorEinsteinGerms.ActualSpatialRicciSymmetry


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianDeprojection

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualGaussianFirstOrderSystem ActualGaussianSymmetricRHS
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem state_sym (gamma K : SpatialField) (x : Point)
    (hg : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hk : ∀ᶠ y in 𝓝 x, ∀ i j, K y i j = K y j i) :
    SymmetricRows (actualState gamma K x) := by
  intro r i j
  cases r with
  | inl b =>
    fin_cases b
    · exact Filter.EventuallyEq.eq_of_nhds (hg.mono (fun _ h => h i j))
    · exact Filter.EventuallyEq.eq_of_nhds (hk.mono (fun _ h => h i j))
  | inr a => exact ActualConstraintPrincipal.partial_congr (hg.mono (fun _ h => h i j)) a

private theorem state_sym_near (gamma K : SpatialField) (x : Point)
    (hg : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hk : ∀ᶠ y in 𝓝 x, ∀ i j, K y i j = K y j i) :
    ∀ᶠ y in 𝓝 x, SymmetricRows (actualState gamma K y) := by
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hg.and hk)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hs : ∀ᶠ z in 𝓝 y,
      (∀ i j, gamma z i j = gamma z j i) ∧ (∀ i j, K z i j = K z j i) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact hBall hz
  exact state_sym gamma K y (hs.mono (fun _ h => h.1)) (hs.mono (fun _ h => h.2))

private theorem square_symmetric (gamma K : SpatialField) (x : Point)
    (hg : ∀ i j, gamma x i j = gamma x j i) (hk : ∀ i j, K x i j = K x j i)
    (i j : SpatialIndex) :
    squareK (actualState gamma K x) i j = squareK (actualState gamma K x) j i := by
  have hgt : (gamma x).transpose = gamma x := by ext a b; exact hg b a
  have hkt : (K x).transpose = K x := by ext a b; exact hk b a
  have hit : ((gamma x)⁻¹).transpose = (gamma x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hgt]
  have hS : ((K x * (gamma x)⁻¹) * K x).transpose = (K x * (gamma x)⁻¹) * K x := by
    simp only [Matrix.transpose_mul, hkt, hit, Matrix.mul_assoc]
  have he (a b : SpatialIndex) : squareK (actualState gamma K x) a b =
      ((K x * (gamma x)⁻¹) * K x) a b := by
    change (∑ k : SpatialIndex, ∑ l : SpatialIndex,
      K x a k * (gamma x)⁻¹ k l * K x l b) = ((K x * (gamma x)⁻¹) * K x) a b
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [he i j, he j i]
  exact congrArg (fun A : SpatialMatrix => A j i) hS

/-- The projector disappears on the literal holonomic state and its actual
gradient. In particular,the Ricci-containing K row is recovered through
the SAME actual spatialRic theorem,not an independent-jet symmetry claim. -/
theorem actual_rhs_deprojection (gamma K : SpatialField) (Lambda : ℂ) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hK : ∀ i j, AnalyticAt ℂ (fun y => K y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hgs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hks : ∀ᶠ y in 𝓝 x, ∀ i j, K y i j = K y j i) :
    projectedRhs Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x) =
      rhs Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x) := by
  have hs := state_sym gamma K x hgs hks
  have hg0 (i j : SpatialIndex) : gamma x i j = gamma x j i :=
    Filter.EventuallyEq.eq_of_nhds (hgs.mono (fun _ h => h i j))
  have hk0 (i j : SpatialIndex) : K x i j = K x j i :=
    Filter.EventuallyEq.eq_of_nhds (hks.mono (fun _ h => h i j))
  have hAn := analyticAt_actualState gamma K x hgamma hK
  let U : ℂ × Point → State := fun v => actualState gamma K v.2
  have hJoint : AnalyticAt ℂ U ((0 : ℂ), x) := by
    change AnalyticAt ℂ ((actualState gamma K) ∘ (fun v : ℂ × Point => v.2))
      ((0 : ℂ), x)
    exact hAn.comp (analyticAt_snd : AnalyticAt ℂ (fun v : ℂ × Point => v.2) ((0 : ℂ), x))
  have hw : ∀ a, SymmetricRows (actualGradient (actualState gamma K) x a) :=
    ActualGaussianProjectedSymmetry.gradient_rows_symmetric U (0 : ℂ) x hJoint
      (state_sym_near gamma K x hgs hks)
  have hr := rhs_components Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x)
  have hRic (i j : SpatialIndex) := ricciJet_actual gamma K x hgamma hK hdet i j
  have hRicSym := ActualSpatialRicciSymmetry.spatialRic_symmetric_at gamma x hgamma hdet hgs
  have hSquare := square_symmetric gamma K x hg0 hk0
  have hRaw : SymmetricRows (rhs Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x)) := by
    intro r i j
    cases r with
    | inl b =>
      fin_cases b
      · exact (hr.1 i j).trans
          ((congrArg (fun z : ℂ => 2 * z) (hs (.inl 1) i j)).trans (hr.1 j i).symm)
      · refine (hr.2.1 i j).trans (Eq.trans ?_ (hr.2.1 j i).symm)
        rw [hRic i j, hRic j i]
        change -spatialRic gamma x i j - traceK (actualState gamma K x) * K x i j +
          2 * squareK (actualState gamma K x) i j + Lambda * gamma x i j =
            -spatialRic gamma x j i - traceK (actualState gamma K x) * K x j i +
              2 * squareK (actualState gamma K x) j i + Lambda * gamma x j i
        rw [hRicSym i j, hk0 i j, hSquare i j, hg0 i j]
    | inr a =>
      rw [hr.2.2 a i j, hr.2.2 a j i, hw a (.inl (1 : Fin 2)) i j]
  have hFixed : symmetrizer (actualState gamma K x) = actualState gamma K x :=
    (symmetrizer_properties _).2.2.mpr hs
  have hGradFixed : gradientSymmetrizer (actualGradient (actualState gamma K) x) =
      actualGradient (actualState gamma K) x := by
    funext a
    exact (symmetrizer_properties _).2.2.mpr (hw a)
  rw [projectedRhs_eq, hFixed, hGradFixed]
  exact (symmetrizer_properties _).2.2.mpr hRaw

/-- Both actual point Equations coincide on the same analytic holonomic
gamma/K. This is not an existence or Einstein-family theorem. -/
theorem projected_equation_iff (gamma K : SpatialField) (Lambda : ℂ) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hK : ∀ i j, AnalyticAt ℂ (fun y => K y i j) x)
    (hdet : (gamma x).det ≠ 0)
    (hgs : ∀ᶠ y in 𝓝 x, ∀ i j, gamma y i j = gamma y j i)
    (hks : ∀ᶠ y in 𝓝 x, ∀ i j, K y i j = K y j i) :
    (fderiv ℂ (actualState gamma K) x (direction 0) =
      projectedRhs Lambda (actualState gamma K x) (actualGradient (actualState gamma K) x)) ↔
      ActualGaussianFirstOrderSystem.Equation Lambda (actualState gamma K) x := by
  rw [actual_rhs_deprojection gamma K Lambda x hgamma hK hdet hgs hks]
  rfl

end ProjectiveTwistorEinsteinGerms.ActualGaussianDeprojection


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSymmetricEvolution

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintJets ActualGaussianFirstOrderSystem
open ActualGaussianFiniteCKAdapter ActualGaussianSymmetricRHS ActualGaussianProjectedCKExistence
open ActualGaussianHolonomicity ActualGaussianFirstRowsRecovery ActualGaussianProjectedSymmetry
open ActualGaussianAnalyticEvolution ActualGaussianDeprojection
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem projected_point_equation (q : Nat) (U : CoefficientBase (Parameter q) → State)
    (v : CoefficientBase (Parameter q)) (hU : AnalyticAt ℂ U v)
    (he : ProjectedStateEquation q U v) :
    ProjectedEquation (fun p : Parameter q => p.2) U v := by
  have h : HasFDerivAt (fun y : Point => U (v.1, y))
      ((fderiv ℂ U v).comp (ContinuousLinearMap.inr ℂ (Parameter q) Point)) v.2 :=
    hU.differentiableAt.hasFDerivAt.comp v.2
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) v.1 v.2)
  have hd (a : Fin 4) : fderiv ℂ (fun y => U (v.1, y)) v.2 (direction a) =
      fderiv ℂ U v (0, direction a) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      congrArg (fun L => L (direction a)) h.fderiv
  change fderiv ℂ (fun y => U (v.1, y)) v.2 (direction 0) =
    projectedRhs v.1.2 (U v) (fun a => fderiv ℂ (fun y => U (v.1, y)) v.2 (direction a.succ))
  simp_rw [hd]
  exact he

private theorem fixed_parameter_near {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {c : P × Point} {v : P × Point} {r : ℝ} (hv : v ∈ Metric.ball c r) :
    ∀ᶠ y in 𝓝 v.2, (v.1, y) ∈ Metric.ball c r :=
  (show AnalyticAt ℂ (fun y : Point => (v.1, y)) v.2 from
    analyticAt_const.prod analyticAt_id).continuousAt.tendsto.eventually
      (Metric.isOpen_ball.mem_nhds hv)

private theorem entry_fixed {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (U : P × Point → State) (v : P × Point) (hU : AnalyticAt ℂ U v)
    (row : Row) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => U (v.1, y) row i j) v.2 :=
  (((entry row i j).analyticAt (U v)).comp (f := U) hU).comp
    (f := fun y : Point => (v.1, y)) (analyticAt_const.prod analyticAt_id)

private theorem partial_congr {f g : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] g) (a : Fin 4) : chartPartial a f x = chartPartial a g x := by
  have ht : Filter.Tendsto (shift x (chartIndex a)) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using
      ((continuous_shift x (chartIndex a)).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

/-- A concrete SAME-V symmetric actual evolution on one positive original
Pi ball. Projected CK is called once. Initial symmetry is only joint-near,
and compatibility,holonomicity,domain and solution witnesses are derived.
No spatial Einstein/global-symmetry theorem is smuggled into this type. -/
theorem exists_actual_symmetric_evolution (q : Nat) (Lambda0 : ℂ)
    (G0 K0 : Parameter q → SpatialField)
    (hG : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => G0 v.1 v.2 i j) ((0, Lambda0), 0))
    (hK : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => K0 v.1 v.2 i j) ((0, Lambda0), 0))
    (hdet : (G0 ((0 : Fin q → ℂ), Lambda0) (0 : Point)).det ≠ 0)
    (hSym : ∀ᶠ v : CoefficientBase (Parameter q) in 𝓝 (((0 : Fin q → ℂ), Lambda0), (0 : Point)),
      (∀ i j, G0 v.1 v.2 i j = G0 v.1 v.2 j i) ∧ (∀ i j, K0 v.1 v.2 i j = K0 v.1 v.2 j i)) :
    ∃ r : ℝ, 0 < r ∧ ∃ V : Fin 45 → NativePoint q → ℂ,
      EvolutionFamily q Lambda0 G0 K0 (actualFamily q Lambda0 V) r ∧
      (∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
        SymmetricRows (actualFamily q Lambda0 V v)) ∧
      ∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r, ∀ i j,
        coordinateRicci (recoveredGamma (actualFamily q Lambda0 V) v.1) v.2 i.succ j.succ =
          v.1.2 * recoveredGamma (actualFamily q Lambda0 V) v.1 v.2 i j := by
  obtain ⟨rho, hrho, V, hUOld, hInitialOld, hProjectedOld⟩ :=
    exists_actual_projected_gaussian q Lambda0 G0 K0 hG hK hdet hSym
  let U := actualFamily q Lambda0 V
  let c : CoefficientBase (Parameter q) := (((0 : Fin q → ℂ), Lambda0), (0 : Point))
  have hCenter : recoveredGamma U c.1 c.2 = G0 c.1 c.2 :=
    congrArg (fun T : State => T (.inl (0 : Fin 2)))
      (hInitialOld c (Metric.mem_ball_self hrho) (by rfl))
  have hGCenter (i j : SpatialIndex) : AnalyticAt ℂ
      (fun v : CoefficientBase (Parameter q) => recoveredGamma U v.1 v.2 i j) c :=
    ((entry (.inl (0 : Fin 2)) i j).analyticAt (U c)).comp (f := U)
      (hUOld c (Metric.mem_ball_self hrho))
  have hd0 : (recoveredGamma U c.1 c.2).det ≠ 0 := by rw [hCenter]; exact hdet
  have hDetNear : ∀ᶠ v : CoefficientBase (Parameter q) in 𝓝 c,
      (recoveredGamma U v.1 v.2).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det
      (fun v : CoefficientBase (Parameter q) => recoveredGamma U v.1 v.2) hGCenter).continuousAt.eventually_ne hd0
  have hGNear := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
    (fun j => (hG i j).eventually_analyticAt))
  have hKNear := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
    (fun j => (hK i j).eventually_analyticAt))
  obtain ⟨s, hs, hSymBall⟩ := Metric.mem_nhds_iff.mp hSym
  have hNear : ∀ᶠ v : CoefficientBase (Parameter q) in 𝓝 c,
      v ∈ Metric.ball c rho ∧ v ∈ Metric.ball c s ∧
      (∀ i j, AnalyticAt ℂ (fun w : CoefficientBase (Parameter q) => G0 w.1 w.2 i j) v) ∧
      (∀ i j, AnalyticAt ℂ (fun w : CoefficientBase (Parameter q) => K0 w.1 w.2 i j) v) ∧
      (recoveredGamma U v.1 v.2).det ≠ 0 := by
    filter_upwards [Metric.ball_mem_nhds c hrho, Metric.ball_mem_nhds c hs,
      hGNear, hKNear, hDetNear] with v hv hsym hg hk hd
    exact ⟨hv, hsym, hg, hk, hd⟩
  obtain ⟨epsilon, hepsilon, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let r := min (rho / 2) epsilon
  have hr : 0 < r := lt_min (half_pos hrho) hepsilon
  have hData (v : CoefficientBase (Parameter q)) (hv : v ∈ Metric.ball c r) :=
    hBall (Metric.ball_subset_ball (min_le_right (rho / 2) epsilon) hv)
  have hU : AnalyticOnNhd ℂ U (Metric.ball c r) := fun v hv => hUOld v (hData v hv).1
  have hg : ∀ i j, AnalyticOnNhd ℂ
      (fun v : CoefficientBase (Parameter q) => G0 v.1 v.2 i j) (Metric.ball c r) :=
    fun i j v hv => (hData v hv).2.2.1 i j
  have hk : ∀ i j, AnalyticOnNhd ℂ
      (fun v : CoefficientBase (Parameter q) => K0 v.1 v.2 i j) (Metric.ball c r) :=
    fun i j v hv => (hData v hv).2.2.2.1 i j
  have hi : ∀ v ∈ Metric.ball c r, v.2 (chartIndex 0) = 0 →
      U v = actualState (G0 v.1) (K0 v.1) v.2 :=
    fun v hv hn => hInitialOld v (hData v hv).1 hn
  have hInitialSym : ∀ v ∈ Metric.ball c r, v.2 (chartIndex 0) = 0 → SymmetricRows (U v) := by
    intro v hv hn
    have hGerm : ∀ᶠ w in 𝓝 v,
        (∀ i j, G0 w.1 w.2 i j = G0 w.1 w.2 j i) ∧
        (∀ i j, K0 w.1 w.2 i j = K0 w.1 w.2 j i) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hData v hv).2.1] with w hw
      exact hSymBall hw
    rw [hi v hv hn]
    exact profile_symmetric_of_germ q G0 K0 v hGerm
  have hProjected : ∀ v ∈ Metric.ball c r, ProjectedEquation (fun p : Parameter q => p.2) U v :=
    fun v hv => projected_point_equation q U v (hU v hv) (hProjectedOld v (hData v hv).1)
  have hRowsSym := row_symmetry_on_ball (fun p : Parameter q => p.2) U
    ((0 : Fin q → ℂ), Lambda0) (0 : Point) r hr (by rfl) hU hProjected hInitialSym
  have hRows := time_rows_on_ball (fun p : Parameter q => p.2) U
    ((0 : Fin q → ℂ), Lambda0) (0 : Point) r hU hProjected hRowsSym
  obtain ⟨hGAn, hKAn, hFirstRec, hFirstPlane⟩ := recover_from_time_rows U G0 K0
    ((0 : Fin q → ℂ), Lambda0) (0 : Point) r hr (by rfl) hU hg hk hRows hi
  have hOriginal : ∀ v ∈ Metric.ball c r,
      ActualGaussianFirstOrderSystem.Equation v.1.2 (fun y => U (v.1, y)) v.2 := by
    intro v hv
    have hFixed := fixed_parameter_near hv
    have hState : (fun y => U (v.1, y)) =ᶠ[𝓝 v.2]
        actualState (recoveredGamma U v.1) (recoveredK U v.1) :=
      hFixed.mono (fun y hy => (hFirstRec (v.1, y) hy).1)
    have hD := hState.fderiv_eq (𝕜 := ℂ)
    have hgs : ∀ᶠ y in 𝓝 v.2, ∀ i j, recoveredGamma U v.1 y i j = recoveredGamma U v.1 y j i :=
      hFixed.mono (fun y hy => hRowsSym (v.1, y) hy (.inl (0 : Fin 2)))
    have hks : ∀ᶠ y in 𝓝 v.2, ∀ i j, recoveredK U v.1 y i j = recoveredK U v.1 y j i :=
      hFixed.mono (fun y hy => hRowsSym (v.1, y) hy (.inl (1 : Fin 2)))
    have hp := hProjected v hv
    unfold ProjectedEquation actualGradient at hp
    rw [hD] at hp
    change (fderiv ℂ (actualState (recoveredGamma U v.1) (recoveredK U v.1)) v.2) (direction 0) =
      projectedRhs v.1.2 (U v) (fun a =>
        (fderiv ℂ (actualState (recoveredGamma U v.1) (recoveredK U v.1)) v.2) (direction a.succ)) at hp
    rw [(hFirstRec v hv).1] at hp
    have ho := (projected_equation_iff (recoveredGamma U v.1) (recoveredK U v.1)
      v.1.2 v.2 (entry_fixed U v (hU v hv) (.inl (0 : Fin 2)))
      (entry_fixed U v (hU v hv) (.inl (1 : Fin 2))) (hData v hv).2.2.2.2 hgs hks).mp hp
    unfold ActualGaussianFirstOrderSystem.Equation actualGradient at ho ⊢
    change (fderiv ℂ (fun y => U (v.1, y)) v.2) (direction 0) =
      rhs v.1.2 (U v) (fun a => (fderiv ℂ (fun y => U (v.1, y)) v.2) (direction a.succ))
    rw [hD, (hFirstRec v hv).1]
    exact ho
  -- The full unprojected recovery is used only AFTER first/P holonomicity and deprojection.
  obtain ⟨_hGFull, _hKFull, hFull, _hPlaneFull⟩ :=
    recover_holonomic_state_and_actual_extrinsic (fun p : Parameter q => p.2) U G0 K0
      ((0 : Fin q → ℂ), Lambda0) (0 : Point) r hr (by rfl) hU hg hk hOriginal hi
  have hSpatial : ∀ v ∈ Metric.ball c r, ∀ i j,
      coordinateRicci (recoveredGamma U v.1) v.2 i.succ j.succ =
        v.1.2 * recoveredGamma U v.1 v.2 i j := by
    intro v hv
    apply ActualGaussianLocalSpatialEinstein.spatial_einstein_of_actual_extrinsic_evolution
      (recoveredGamma U v.1) v.1.2 v.2
      (entry_fixed U v (hU v hv) (.inl (0 : Fin 2))) (hData v hv).2.2.2.2
      ((fixed_parameter_near hv).mono (fun y hy => hRowsSym (v.1, y) hy (.inl (0 : Fin 2))))
    exact (hFull v hv).2.2 (hData v hv).2.2.2.2
  refine ⟨r, hr, V, ?_, hRowsSym, hSpatial⟩
  refine ⟨hU, hGAn, hKAn, ?_, hFirstPlane⟩
  intro v hv
  obtain ⟨hRec, hExtrinsic, hEvolution⟩ := hFull v hv
  have hd := (hData v hv).2.2.2.2
  refine ⟨hd, hRec, hExtrinsic, (hRows v hv).1, ?_⟩
  intro i j
  have hPartial : chartPartial 0 (fun y => recoveredK U v.1 y i j) v.2 =
      chartPartial 0 (fun y => extrinsic (recoveredGamma U v.1) y i j) v.2 :=
    partial_congr ((fixed_parameter_near hv).mono (fun y hy => congrArg
      (fun A : SpatialMatrix => A i j) (hFirstRec (v.1, y) hy).2)) 0
  have he := hEvolution hd i j
  rw [← hPartial, ← hExtrinsic] at he
  have hTrace : tau (recoveredGamma U v.1) v.2 =
      ∑ a : SpatialIndex, ∑ b : SpatialIndex,
        (recoveredGamma U v.1 v.2)⁻¹ a b * recoveredK U v.1 v.2 a b := by
    rw [tau_eq_covariant_trace, ← hExtrinsic]
  have hSquare : secondFundamentalSquare (recoveredGamma U v.1) v.2 i j =
      ∑ a : SpatialIndex, ∑ b : SpatialIndex,
        recoveredK U v.1 v.2 i a * (recoveredGamma U v.1 v.2)⁻¹ a b * recoveredK U v.1 v.2 b j := by
    simp only [secondFundamentalSquare, ← hExtrinsic]
  rw [hTrace, hSquare] at he
  exact he

end ProjectiveTwistorEinsteinGerms.ActualGaussianSymmetricEvolution


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedSymmetricEvolution

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConstraintJets
open ActualScalarConstraintNormal ActualGaussianFirstOrderSystem
open ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open ActualGaussianAnalyticEvolution ActualGaussianSymmetricRHS
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Recover the WHOLE time-zero 45-state, including the actual spatial
partials, from the holonomic evolution and its gamma/K initial plane.
The plane is differentiated only in spatial directions that preserve it. -/
private theorem full_profile_on_plane (q : Nat) (Lambda0 : ℂ)
    (G0 K0 : Parameter q → SpatialField) (U : CoefficientBase (Parameter q) → State)
    (r : ℝ) (hFlow : EvolutionFamily q Lambda0 G0 K0 U r) :
    ∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
      v.2 (chartIndex 0) = 0 → U v = actualState (G0 v.1) (K0 v.1) v.2 := by
  intro v hv hn
  have hPlane := hFlow.2.2.2.2 v hv hn
  have hP (a : SpatialIndex) (i j : SpatialIndex) :
      spatialFirst (recoveredGamma U v.1) v.2 a.succ i j =
        spatialFirst (G0 v.1) v.2 a.succ i j := by
    have hFixed : ∀ᶠ y in 𝓝 v.2,
        (v.1, y) ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r :=
      (show AnalyticAt ℂ (fun y : Point => (v.1, y)) v.2 from
        analyticAt_const.prod analyticAt_id).continuousAt.tendsto.eventually
          (Metric.isOpen_ball.mem_nhds hv)
    have hLine : Tendsto (shift v.2 (chartIndex a.succ))
        (𝓝 (0 : ℂ)) (𝓝 v.2) := by
      simpa only [shift_zero] using
        ((continuous_shift v.2 (chartIndex a.succ)).continuousAt (x := (0 : ℂ))).tendsto
    have hne : chartIndex (0 : Fin 4) ≠ chartIndex a.succ := by
      intro he
      exact Fin.succ_ne_zero a (chartIndex.injective he).symm
    have he : (fun z : ℂ => recoveredGamma U v.1 (shift v.2 (chartIndex a.succ) z) i j)
        =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ => G0 v.1 (shift v.2 (chartIndex a.succ) z) i j) := by
      filter_upwards [hLine.eventually hFixed] with z hz
      have hTime : shift v.2 (chartIndex a.succ) z (chartIndex 0) = 0 := by
        simpa [shift, hne] using hn
      exact congrArg (fun M : SpatialMatrix => M i j)
        (hFlow.2.2.2.2 (v.1, shift v.2 (chartIndex a.succ) z) hz hTime).1
    change deriv (fun z : ℂ => recoveredGamma U v.1 (shift v.2 (chartIndex a.succ) z) i j) 0 =
      deriv (fun z : ℂ => G0 v.1 (shift v.2 (chartIndex a.succ) z) i j) 0
    exact he.deriv_eq
  refine (hFlow.2.2.2.1 v hv).2.1.trans ?_
  funext row i j
  rcases row with k | a
  · fin_cases k
    · change recoveredGamma U v.1 v.2 i j = G0 v.1 v.2 i j
      exact congrArg (fun M : SpatialMatrix => M i j) hPlane.1
    · change recoveredK U v.1 v.2 i j = K0 v.1 v.2 i j
      exact congrArg (fun M : SpatialMatrix => M i j) hPlane.2
  · exact hP a i j

/-- N/Lambda0 are the ONLY inputs. Literal selected auxiliary TT data,
actual constraint correction, and one new symmetric projected Gaussian
solution are retained together. This is spatial Einstein evolution plus
full INITIAL constraints; constraint propagation/full Einstein are separate. -/
theorem exists_selected_symmetric_gaussian_evolution (N : Nat) (Lambda0 : ℂ) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      let UC := ActualConstraintJointLambdaSolution.jointState
        (ActualFiniteWaveConstraintData.parameterCount N) 0 Lambda0 VC
      let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
      let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
      let G0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
        fun p y i j => phi p y ^ 4 * ActualFiniteWaveConstraintData.Mbar N p.1 y i j
      let K0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
        fun p y i j => (phi p y ^ 2)⁻¹ *
          (ActualFiniteWaveConstraintData.selectedSigma N p.1 y i j +
            conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y i j)
      let UG := actualFamily (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 VG
      let center : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) :=
        (((0 : ActualFiniteWaveConstraintData.FiniteParameters N), Lambda0), (0 : Point))
      AnalyticOnNhd ℂ UC (Metric.ball center r) ∧
      AnalyticOnNhd ℂ (fun w : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) =>
        X w.1 w.2) (Metric.ball center r) ∧
      AnalyticOnNhd ℂ (fun w : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) =>
        phi w.1 w.2) (Metric.ball center r) ∧
      EvolutionFamily (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 G0 K0 UG r ∧
      (∀ v ∈ Metric.ball center r,
        SpatialConstraints (G0 v.1) (K0 v.1) v.1.2 v.2 ∧
        raisedDivL (ActualFiniteWaveConstraintData.Mbar N v.1.1) (X v.1) v.2 =
          -raisedDivTensor (ActualFiniteWaveConstraintData.Mbar N v.1.1)
            (ActualFiniteWaveConstraintData.selectedSigma N v.1.1) v.2 ∧
        scalarConstraint (ActualFiniteWaveConstraintData.Mbar N v.1.1)
          (ActualFiniteWaveConstraintData.selectedSigma N v.1.1) (X v.1) (phi v.1) v.1.2 v.2 = 0 ∧
        phi v.1 v.2 ≠ 0) ∧
      (∀ v ∈ Metric.ball center r, SymmetricRows (UG v)) ∧
      (∀ v ∈ Metric.ball center r, ∀ i j,
        coordinateRicci (recoveredGamma UG v.1) v.2 i.succ j.succ =
          v.1.2 * recoveredGamma UG v.1 v.2 i j) ∧
      (∀ v ∈ Metric.ball center r, v.2 (chartIndex 0) = 0 →
        UG v = actualState (G0 v.1) (K0 v.1) v.2) ∧
      (∀ v ∈ Metric.ball center r, v.2 normalCoordinate = 0 →
        UC v = ActualConstraintPaperInitialProfile.unitState ∧
        (∀ k : SpatialIndex, X v.1 v.2 k = 0) ∧ phi v.1 v.2 = 1 ∧
        (∀ k : SpatialIndex, spatialPartial 0 (fun y => X v.1 y k) v.2 = 0) ∧
        spatialPartial 0 (phi v.1) v.2 = 0) := by
  obtain ⟨rB, hrB, VC, hUC, hX, hPhi, _hConstraintRecovery, hData, hPlane⟩ :=
    ActualFiniteWaveConstraintData.exists_selected_joint_lambda_constraint_data N Lambda0
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 Lambda0 VC
  let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
  let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
  let G0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
    fun p y i j => phi p y ^ 4 * ActualFiniteWaveConstraintData.Mbar N p.1 y i j
  let K0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
    fun p y i j => (phi p y ^ 2)⁻¹ *
      (ActualFiniteWaveConstraintData.selectedSigma N p.1 y i j +
        conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y i j)
  let c : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) :=
    (((0 : ActualFiniteWaveConstraintData.FiniteParameters N), Lambda0), (0 : Point))
  have hc : c ∈ Metric.ball c rB := Metric.mem_ball_self hrB
  obtain ⟨_hM, _hS, hMsym, hSsym, hM0, _hS0, _hdetM, _h00⟩ :=
    ActualFiniteWaveConstraintData.selected_input_data N
  have hSigma (p : ActualFiniteWaveConstraintData.FiniteParameters N) (y : Point)
      (i j : SpatialIndex) :
      ActualFiniteWaveConstraintData.selectedSigma N p y i j =
        ActualFiniteWaveConstraintData.selectedSigma N p y j i := by
    rw [← ActualFiniteWaveConstraintData.tracefreePart_eq_selectedSigma N p]
    unfold ActualConformalTracefreeSeed.tracefreePart
    rw [hSsym p y i j, hMsym p y i j]
  have hL (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) (y : Point)
      (i j : SpatialIndex) :
      conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y i j =
        conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y j i := by
    unfold conformalKilling
    rw [hMsym p.1 y i j]
    ring
  have hSym : ∀ᶠ v : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N))
      in 𝓝 c,
      (∀ i j, G0 v.1 v.2 i j = G0 v.1 v.2 j i) ∧
      (∀ i j, K0 v.1 v.2 i j = K0 v.1 v.2 j i) := by
    filter_upwards [] with v
    constructor
    · intro i j
      change phi v.1 v.2 ^ 4 * ActualFiniteWaveConstraintData.Mbar N v.1.1 v.2 i j =
        phi v.1 v.2 ^ 4 * ActualFiniteWaveConstraintData.Mbar N v.1.1 v.2 j i
      rw [hMsym v.1.1 v.2 i j]
    · intro i j
      change (phi v.1 v.2 ^ 2)⁻¹ *
          (ActualFiniteWaveConstraintData.selectedSigma N v.1.1 v.2 i j +
            conformalKilling (ActualFiniteWaveConstraintData.Mbar N v.1.1) (X v.1) v.2 i j) =
        (phi v.1 v.2 ^ 2)⁻¹ *
          (ActualFiniteWaveConstraintData.selectedSigma N v.1.1 v.2 j i +
            conformalKilling (ActualFiniteWaveConstraintData.Mbar N v.1.1) (X v.1) v.2 j i)
      rw [hSigma v.1.1 v.2 i j, hL v.1 v.2 i j]
  have hPhi0 : phi c.1 c.2 = 1 := (hPlane c hc (by rfl)).2.2.1
  have hG0 : G0 c.1 c.2 = (1 : SpatialMatrix) := by
    ext i j
    change phi c.1 c.2 ^ 4 * ActualFiniteWaveConstraintData.Mbar N 0 0 i j = _
    rw [hPhi0, one_pow, one_mul, hM0]
  have hd : (G0 c.1 c.2).det ≠ 0 := by rw [hG0]; simp
  obtain ⟨rG, hrG, VG, hFlow, hRows, hSpatial⟩ :=
    ActualGaussianSymmetricEvolution.exists_actual_symmetric_evolution
      (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 G0 K0
      (hData c hc).1 (hData c hc).2.1 hd hSym
  let r := min rG rB
  have hSubG : Metric.ball c r ⊆ Metric.ball c rG :=
    Metric.ball_subset_ball (min_le_left rG rB)
  have hSubB : Metric.ball c r ⊆ Metric.ball c rB :=
    Metric.ball_subset_ball (min_le_right rG rB)
  have hSmall : EvolutionFamily (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 G0 K0
      (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 VG) r := by
    obtain ⟨hU, hG, hK, hAt, hInitial⟩ := hFlow
    exact ⟨fun v hv => hU v (hSubG hv), fun v hv => hG v (hSubG hv),
      fun v hv => hK v (hSubG hv), fun v hv => hAt v (hSubG hv),
      fun v hv => hInitial v (hSubG hv)⟩
  refine ⟨rB, hrB, VC, r, lt_min hrG hrB, min_le_right rG rB, VG,
    ?_, ?_, ?_, hSmall, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v hv => hUC v (hSubB hv)
  · exact fun v hv => hX v (hSubB hv)
  · exact fun v hv => hPhi v (hSubB hv)
  · intro v hv
    obtain ⟨_hg, _hk, _hd, _hn, hp, hVector, hScalar, ht, hC3, _hDt, hMomentum⟩ :=
      hData v (hSubB hv)
    exact ⟨⟨ht, hC3, hMomentum⟩, hVector, hScalar, hp⟩
  · exact fun v hv => hRows v (hSubG hv)
  · exact fun v hv => hSpatial v (hSubG hv)
  · exact full_profile_on_plane (ActualFiniteWaveConstraintData.parameterCount N)
      Lambda0 G0 K0 _ r hSmall
  · exact fun v hv hn => hPlane v (hSubB hv) hn

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedSymmetricEvolution


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedInitialResiduals

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConstraintJets
open ActualScalarConstraintNormal ActualGaussianFirstOrderSystem
open ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open ActualGaussianAnalyticEvolution ActualGaussianSymmetricRHS
open ActualGaussianInitialPlaneConstraints
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

def InitialResidualsOnPlane (q : Nat) (Lambda0 : ℂ)
    (U : CoefficientBase (Parameter q) → State) (r : ℝ) : Prop :=
  ∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
    v.2 (chartIndex 0) = 0 →
      hamiltonian (recoveredGamma U v.1) v.1.2 v.2 = 0 ∧
        ∀ i, momentum (recoveredGamma U v.1) v.2 i = 0

/-- Given the SAME symmetric actual evolution and SAME actual initial full
constraints,derive BOTH initial residuals on the WHOLE original time0 plane. -/
theorem initial_residuals_of_same_evolution (q : Nat) (Lambda0 : ℂ)
    (G0 K0 : Parameter q → SpatialField) (U : CoefficientBase (Parameter q) → State) (r : ℝ)
    (hFlow : EvolutionFamily q Lambda0 G0 K0 U r)
    (hConstraints : ∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
      SpatialConstraints (G0 v.1) (K0 v.1) v.1.2 v.2)
    (hRows : ∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
      SymmetricRows (U v))
    (hSpatial : ∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
      ∀ i j, coordinateRicci (recoveredGamma U v.1) v.2 i.succ j.succ =
        v.1.2 * recoveredGamma U v.1 v.2 i j) :
    InitialResidualsOnPlane q Lambda0 U r := by
  intro v hv ht
  have hFixed := ActualGaussianSymmetricEvolution.fixed_parameter_near hv
  have hSym : ∀ᶠ y in 𝓝 v.2, ∀ i j,
      recoveredGamma U v.1 y i j = recoveredGamma U v.1 y j i := by
    filter_upwards [hFixed] with y hy
    exact hRows (v.1,y) hy (.inl (0 : Fin 2))
  have hProfile : ∀ᶠ y in 𝓝 v.2, y (chartIndex 0) = 0 →
      recoveredGamma U v.1 y = G0 v.1 y ∧
        extrinsic (recoveredGamma U v.1) y = K0 v.1 y := by
    filter_upwards [hFixed] with y hy
    intro hy0
    have hp := hFlow.2.2.2.2 (v.1,y) hy hy0
    have hK := (hFlow.2.2.2.1 (v.1,y) hy).2.2.1
    exact ⟨hp.1,hK.symm.trans hp.2⟩
  have hM : raisedMomentum (G0 v.1) (K0 v.1) v.2 = 0 := by
    funext i
    exact (hConstraints v hv).2.2 i
  exact ActualGaussianCodazzi.initial_residuals_zero
    (recoveredGamma U v.1) (G0 v.1) (K0 v.1) v.1.2 v.2 ht
    (ActualGaussianSymmetricEvolution.entry_fixed U v (hFlow.1 v hv) (.inl (0 : Fin 2)))
    (hFlow.2.2.2.1 v hv).1 hSym hProfile (hSpatial v hv)
    (hConstraints v hv).2.1 hM

/-- N/Lambda0-only existence,retaining every conclusion of the selected
symmetric caller plus actual whole-time0 H/M zero on the SAME ball. -/
theorem exists_selected_initially_constrained_symmetric_evolution (N : Nat) (Lambda0 : ℂ) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      let UC := ActualConstraintJointLambdaSolution.jointState
        (ActualFiniteWaveConstraintData.parameterCount N) 0 Lambda0 VC
      let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
      let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
      let G0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
        fun p y i j => phi p y ^ 4 * ActualFiniteWaveConstraintData.Mbar N p.1 y i j
      let K0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
        fun p y i j => (phi p y ^ 2)⁻¹ *
          (ActualFiniteWaveConstraintData.selectedSigma N p.1 y i j +
            conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y i j)
      let UG := actualFamily (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 VG
      let center : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) :=
        (((0 : ActualFiniteWaveConstraintData.FiniteParameters N), Lambda0), (0 : Point))
      AnalyticOnNhd ℂ UC (Metric.ball center r) ∧
      AnalyticOnNhd ℂ (fun w : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) =>
        X w.1 w.2) (Metric.ball center r) ∧
      AnalyticOnNhd ℂ (fun w : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) =>
        phi w.1 w.2) (Metric.ball center r) ∧
      EvolutionFamily (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 G0 K0 UG r ∧
      (∀ v ∈ Metric.ball center r,
        SpatialConstraints (G0 v.1) (K0 v.1) v.1.2 v.2 ∧
        raisedDivL (ActualFiniteWaveConstraintData.Mbar N v.1.1) (X v.1) v.2 =
          -raisedDivTensor (ActualFiniteWaveConstraintData.Mbar N v.1.1)
            (ActualFiniteWaveConstraintData.selectedSigma N v.1.1) v.2 ∧
        scalarConstraint (ActualFiniteWaveConstraintData.Mbar N v.1.1)
          (ActualFiniteWaveConstraintData.selectedSigma N v.1.1) (X v.1) (phi v.1) v.1.2 v.2 = 0 ∧
        phi v.1 v.2 ≠ 0) ∧
      (∀ v ∈ Metric.ball center r, SymmetricRows (UG v)) ∧
      (∀ v ∈ Metric.ball center r, ∀ i j,
        coordinateRicci (recoveredGamma UG v.1) v.2 i.succ j.succ =
          v.1.2 * recoveredGamma UG v.1 v.2 i j) ∧
      (∀ v ∈ Metric.ball center r, v.2 (chartIndex 0) = 0 →
        UG v = actualState (G0 v.1) (K0 v.1) v.2) ∧
      (∀ v ∈ Metric.ball center r, v.2 normalCoordinate = 0 →
        UC v = ActualConstraintPaperInitialProfile.unitState ∧
        (∀ k : SpatialIndex, X v.1 v.2 k = 0) ∧ phi v.1 v.2 = 1 ∧
        (∀ k : SpatialIndex, spatialPartial 0 (fun y => X v.1 y k) v.2 = 0) ∧
        spatialPartial 0 (phi v.1) v.2 = 0) ∧
      InitialResidualsOnPlane (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 UG r := by
  obtain ⟨rB,hrB,VC,r,hr,hrBSub,VG,hUC,hX,hPhi,hFlow,hData,hRows,hSpatial,hProfile,hPlane⟩ :=
    ActualGaussianSelectedSymmetricEvolution.exists_selected_symmetric_gaussian_evolution N Lambda0
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 Lambda0 VC
  let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
  let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
  let G0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
    fun p y i j => phi p y ^ 4 * ActualFiniteWaveConstraintData.Mbar N p.1 y i j
  let K0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
    fun p y i j => (phi p y ^ 2)⁻¹ *
      (ActualFiniteWaveConstraintData.selectedSigma N p.1 y i j +
        conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y i j)
  refine ⟨rB,hrB,VC,r,hr,hrBSub,VG,hUC,hX,hPhi,hFlow,hData,hRows,hSpatial,hProfile,hPlane,?_⟩
  exact initial_residuals_of_same_evolution (ActualFiniteWaveConstraintData.parameterCount N)
    Lambda0 G0 K0 _ r hFlow (fun v hv => (hData v hv).1) hRows hSpatial

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedInitialResiduals


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedEinstein

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConstraintJets
open ActualScalarConstraintNormal ActualGaussianFirstOrderSystem
open ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open ActualGaussianAnalyticEvolution ActualGaussianSymmetricRHS
open ActualGaussianInitialPlaneConstraints
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- On the SAME selected evolution ball,actual metric Bianchi supplies
the actual joint H/M propagation equation. No geometric identity is supplied. -/
private theorem propagation_at (q : Nat) (Lambda0 : ℂ)
    (G0 K0 : Parameter q → SpatialField) (U : CoefficientBase (Parameter q) → State)
    (r : ℝ) (hFlow : EvolutionFamily q Lambda0 G0 K0 U r)
    (hRows : ∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
      SymmetricRows (U v))
    (hSpatial : ∀ v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r,
      ∀ i j, coordinateRicci (recoveredGamma U v.1) v.2 i.succ j.succ =
        v.1.2 * recoveredGamma U v.1 v.2 i j)
    (v : CoefficientBase (Parameter q))
    (hv : v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r) :
    ActualGaussianJointPropagation.Propagation q
      (fun w => recoveredGamma U w.1 w.2)
      (ActualGaussianJointPropagation.actualH q
        (fun w => recoveredGamma U w.1 w.2) (fun p => p.2))
      (ActualGaussianJointPropagation.actualM q
        (fun w => recoveredGamma U w.1 w.2)) v := by
  have hFixed := ActualGaussianSymmetricEvolution.fixed_parameter_near hv
  have hSym : ∀ᶠ y in 𝓝 v.2, ∀ i j,
      recoveredGamma U v.1 y i j = recoveredGamma U v.1 y j i := by
    filter_upwards [hFixed] with y hy
    exact hRows (v.1, y) hy (.inl (0 : Fin 2))
  have hSpatialNear : ∀ᶠ y in 𝓝 v.2, ∀ i j,
      coordinateRicci (recoveredGamma U v.1) y i.succ j.succ =
        v.1.2 * recoveredGamma U v.1 y i j := by
    filter_upwards [hFixed] with y hy
    exact hSpatial (v.1, y) hy
  have hG : ∀ i j, AnalyticAt ℂ (fun y => recoveredGamma U v.1 y i j) v.2 :=
    ActualGaussianSymmetricEvolution.entry_fixed U v (hFlow.1 v hv) (.inl (0 : Fin 2))
  have hdet := (hFlow.2.2.2.1 v hv).1
  have hDiv (b : Fin 4) :
      ActualGaussianPropagationEquation.actualEinsteinDivergence
        (recoveredGamma U v.1) v.1.2 v.2 b = 0 := by
    simpa only [ActualGaussianPropagationEquation.actualEinsteinDivergence,
      ActualGaussianPropagationEquation.covariantDivergence,
      ActualGaussianBianchiContractions.actualEinsteinDivergence] using
      ActualGaussianBianchiContractions.actual_einstein_divergence_zero
        (recoveredGamma U v.1) v.1.2 v.2 hG hdet hSym b
  have h := ActualGaussianPropagationEquation.actual_propagation_of_contracted_bianchi
    (recoveredGamma U v.1) v.1.2 v.2 hG hdet hSym hSpatialNear hDiv
  simpa only [ActualGaussianJointPropagation.Propagation,
    ActualGaussianJointPropagation.actualH, ActualGaussianJointPropagation.actualM,
    ActualGaussianPropagationEquation.spatialCovectorDivergence] using h

/-- N/Lambda0-only SAME-VC/VG joint complex Einstein family. All conclusions
of the selected initially constrained symmetric evolution are retained on
one smaller positive original-Pi ball,with H/M zero and ALL original-Index
actual Einstein components added. No reality/signature or physical marking. -/
theorem exists_selected_joint_actual_einstein (N : Nat) (Lambda0 : ℂ) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      let UC := ActualConstraintJointLambdaSolution.jointState
        (ActualFiniteWaveConstraintData.parameterCount N) 0 Lambda0 VC
      let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
      let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
      let G0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
        fun p y i j => phi p y ^ 4 * ActualFiniteWaveConstraintData.Mbar N p.1 y i j
      let K0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
        fun p y i j => (phi p y ^ 2)⁻¹ *
          (ActualFiniteWaveConstraintData.selectedSigma N p.1 y i j +
            conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y i j)
      let UG := actualFamily (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 VG
      let center : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) :=
        (((0 : ActualFiniteWaveConstraintData.FiniteParameters N), Lambda0), (0 : Point))
      AnalyticOnNhd ℂ UC (Metric.ball center r) ∧
      AnalyticOnNhd ℂ (fun w : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) =>
        X w.1 w.2) (Metric.ball center r) ∧
      AnalyticOnNhd ℂ (fun w : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) =>
        phi w.1 w.2) (Metric.ball center r) ∧
      EvolutionFamily (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 G0 K0 UG r ∧
      (∀ v ∈ Metric.ball center r,
        SpatialConstraints (G0 v.1) (K0 v.1) v.1.2 v.2 ∧
        raisedDivL (ActualFiniteWaveConstraintData.Mbar N v.1.1) (X v.1) v.2 =
          -raisedDivTensor (ActualFiniteWaveConstraintData.Mbar N v.1.1)
            (ActualFiniteWaveConstraintData.selectedSigma N v.1.1) v.2 ∧
        scalarConstraint (ActualFiniteWaveConstraintData.Mbar N v.1.1)
          (ActualFiniteWaveConstraintData.selectedSigma N v.1.1) (X v.1) (phi v.1) v.1.2 v.2 = 0 ∧
        phi v.1 v.2 ≠ 0) ∧
      (∀ v ∈ Metric.ball center r, SymmetricRows (UG v)) ∧
      (∀ v ∈ Metric.ball center r, ∀ i j,
        coordinateRicci (recoveredGamma UG v.1) v.2 i.succ j.succ =
          v.1.2 * recoveredGamma UG v.1 v.2 i j) ∧
      (∀ v ∈ Metric.ball center r, v.2 (chartIndex 0) = 0 →
        UG v = actualState (G0 v.1) (K0 v.1) v.2) ∧
      (∀ v ∈ Metric.ball center r, v.2 normalCoordinate = 0 →
        UC v = ActualConstraintPaperInitialProfile.unitState ∧
        (∀ k : SpatialIndex, X v.1 v.2 k = 0) ∧ phi v.1 v.2 = 1 ∧
        (∀ k : SpatialIndex, spatialPartial 0 (fun y => X v.1 y k) v.2 = 0) ∧
        spatialPartial 0 (phi v.1) v.2 = 0) ∧
      ActualGaussianSelectedInitialResiduals.InitialResidualsOnPlane
        (ActualFiniteWaveConstraintData.parameterCount N) Lambda0 UG r ∧
      (∀ v ∈ Metric.ball center r,
        hamiltonian (recoveredGamma UG v.1) v.1.2 v.2 = 0 ∧
          ∀ i, momentum (recoveredGamma UG v.1) v.2 i = 0) ∧
      (∀ v ∈ Metric.ball center r, ∀ a b : Index,
        WaveMetricGeometry.ricci
          (GaussianCoordinateResidual.metric (recoveredGamma UG v.1))
          (inverse (recoveredGamma UG v.1)) v.2 a b =
          v.1.2 * GaussianCoordinateResidual.metric (recoveredGamma UG v.1) v.2 a b) := by
  obtain ⟨rB, hrB, VC, rS, hrS, hrSB, VG,
      hUC, hX, hPhi, hFlow, hData, hRows, hSpatial, hProfile, hPlane, hInitial⟩ :=
    ActualGaussianSelectedInitialResiduals.exists_selected_initially_constrained_symmetric_evolution
      N Lambda0
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let p0 : Parameter q := ((0 : Fin q → ℂ), Lambda0)
  let center : CoefficientBase (Parameter q) := (p0, (0 : Point))
  let UC := ActualConstraintJointLambdaSolution.jointState q 0 Lambda0 VC
  let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
  let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
  let G0 : Parameter q → SpatialField :=
    fun p y i j => phi p y ^ 4 * ActualFiniteWaveConstraintData.Mbar N p.1 y i j
  let K0 : Parameter q → SpatialField :=
    fun p y i j => (phi p y ^ 2)⁻¹ *
      (ActualFiniteWaveConstraintData.selectedSigma N p.1 y i j +
        conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y i j)
  let UG := actualFamily q Lambda0 VG
  let gamma : CoefficientBase (Parameter q) → SpatialMatrix :=
    fun w => recoveredGamma UG w.1 w.2
  have hcS : center ∈ Metric.ball center rS := Metric.mem_ball_self hrS
  have hNear : ∀ᶠ v in 𝓝 center, v ∈ Metric.ball center rS :=
    Metric.isOpen_ball.mem_nhds hcS
  have hg (i j : SpatialIndex) : AnalyticAt ℂ (fun v => gamma v i j) center := by
    have hAn :=
      ((entry (.inl (0 : Fin 2)) i j).analyticAt (UG center)).comp
        (f := UG) (hFlow.1 center hcS)
    apply hAn.congr
    filter_upwards [] with v
    exact entry_apply (.inl (0 : Fin 2)) i j (UG v)
  have hd : (gamma center).det ≠ 0 := (hFlow.2.2.2.1 center hcS).1
  have hPlaneJ : ∀ᶠ v in 𝓝 center, v.2 (chartIndex 0) = 0 →
      ActualGaussianJointPropagation.actualH q gamma (fun p => p.2) v = 0 ∧
        ∀ i, ActualGaussianJointPropagation.actualM q gamma v i = 0 := by
    filter_upwards [hNear] with v hv
    intro ht
    simpa only [ActualGaussianJointPropagation.actualH,
      ActualGaussianJointPropagation.actualM, gamma] using hInitial v hv ht
  have hPropJ : ∀ᶠ v in 𝓝 center,
      ActualGaussianJointPropagation.Propagation q gamma
        (ActualGaussianJointPropagation.actualH q gamma (fun p => p.2))
        (ActualGaussianJointPropagation.actualM q gamma) v := by
    filter_upwards [hNear] with v hv
    exact propagation_at q Lambda0 G0 K0 UG rS hFlow hRows hSpatial v hv
  obtain ⟨_hResidualGerm, rJ, hrJ, hJM⟩ :=
    ActualGaussianJointPropagation.actual_residual_zero_on_joint_ball q p0 gamma
      (fun p => p.2) hg hd analyticAt_snd hPlaneJ hPropJ
  let r : ℝ := min rS rJ
  have hr : 0 < r := lt_min hrS hrJ
  have hSubS : Metric.ball center r ⊆ Metric.ball center rS :=
    Metric.ball_subset_ball (min_le_left rS rJ)
  have hSubJ : Metric.ball center r ⊆ Metric.ball center rJ :=
    Metric.ball_subset_ball (min_le_right rS rJ)
  have hHM : ∀ v ∈ Metric.ball center r,
      hamiltonian (recoveredGamma UG v.1) v.1.2 v.2 = 0 ∧
        ∀ i, momentum (recoveredGamma UG v.1) v.2 i = 0 := by
    intro v hv
    simpa only [ActualGaussianJointPropagation.actualH,
      ActualGaussianJointPropagation.actualM, gamma] using hJM v (hSubJ hv)
  refine ⟨rB, hrB, VC, r, hr, le_trans (min_le_left rS rJ) hrSB, VG,
    (fun v hv => hUC v (hSubS hv)), (fun v hv => hX v (hSubS hv)),
    (fun v hv => hPhi v (hSubS hv)),
    ActualGaussianAnalyticEvolution.evolution_mono q Lambda0 G0 K0 UG
      (min_le_left rS rJ) hFlow,
    (fun v hv => hData v (hSubS hv)), (fun v hv => hRows v (hSubS hv)),
    (fun v hv => hSpatial v (hSubS hv)), (fun v hv => hProfile v (hSubS hv)),
    (fun v hv => hPlane v (hSubS hv)), (fun v hv => hInitial v (hSubS hv)), hHM, ?_⟩
  intro v hv
  have hvS := hSubS hv
  have hFixed := ActualGaussianSymmetricEvolution.fixed_parameter_near hvS
  have hSym : ∀ᶠ y in 𝓝 v.2, ∀ i j,
      recoveredGamma UG v.1 y i j = recoveredGamma UG v.1 y j i := by
    filter_upwards [hFixed] with y hy
    exact hRows (v.1, y) hy (.inl (0 : Fin 2))
  exact ActualGaussianEinsteinFromResiduals.einstein_of_residuals
    (recoveredGamma UG v.1) v.1.2 v.2
    (ActualGaussianSymmetricEvolution.entry_fixed UG v (hFlow.1 v hvS) (.inl (0 : Fin 2)))
    (hFlow.2.2.2.1 v hvS).1 hSym (hSpatial v hvS) (hHM v hv).1 (hHM v hv).2

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedEinstein


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianZeroAmplitudeBackground

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open CKMajorizedSeriesAnalyticReconstruction
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

abbrev Native (p d : Nat) := Fin (1 + p + d) → ℂ
abbrev Source (p d m : Nat) := (Option (Fin p ⊕ Fin d) ⊕ Fin m) → ℂ

/-- Retain normal/tangential coordinates,and set EVERY old parameter to zero. -/
def zeroParameterPointCLM (p d : Nat) : Native 0 d →L[ℂ] Native p d :=
  ContinuousLinearMap.pi (fun j => match jointIndexEquiv p d j with
    | none => ContinuousLinearMap.proj ((jointIndexEquiv 0 d).symm none)
    | some (.inl _) => 0
    | some (.inr a) => ContinuousLinearMap.proj ((jointIndexEquiv 0 d).symm (some (.inr a))))

/-- Same source-state values;only the old parameter coordinates are erased. -/
def zeroParameterSourceCLM (p d m : Nat) : Source 0 d m →L[ℂ] Source p d m :=
  ContinuousLinearMap.pi (fun j => match j with
    | .inl none => ContinuousLinearMap.proj (.inl none)
    | .inl (some (.inl _)) => 0
    | .inl (some (.inr a)) => ContinuousLinearMap.proj (.inl (some (.inr a)))
    | .inr i => ContinuousLinearMap.proj (.inr i))

private theorem normal_direction (p d : Nat) :
    zeroParameterPointCLM p d
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex 0 d) (1 : ℂ)) =
      Pi.single (ActualQuasilinearInitialProfile.normalIndex p d) (1 : ℂ) := by
  classical
  funext j
  obtain ⟨c, rfl⟩ := (jointIndexEquiv p d).symm.surjective j
  cases c with
  | none => simp [zeroParameterPointCLM, ActualQuasilinearInitialProfile.normalIndex]
  | some c =>
    cases c with
    | inl k => simp [zeroParameterPointCLM, ActualQuasilinearInitialProfile.normalIndex,
        (jointIndexEquiv p d).symm.injective.eq_iff]
    | inr a => simp [zeroParameterPointCLM, ActualQuasilinearInitialProfile.normalIndex,
        (jointIndexEquiv p d).symm.injective.eq_iff,
        (jointIndexEquiv 0 d).symm.injective.eq_iff]

private theorem tangent_direction (p d : Nat) (a : Fin d) :
    zeroParameterPointCLM p d
      (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 d a) (1 : ℂ)) =
      Pi.single (ActualQuasilinearInitialProfile.tangentIndex p d a) (1 : ℂ) := by
  classical
  funext j
  obtain ⟨c, rfl⟩ := (jointIndexEquiv p d).symm.surjective j
  cases c with
  | none => simp [zeroParameterPointCLM, ActualQuasilinearInitialProfile.tangentIndex,
      (jointIndexEquiv 0 d).symm.injective.eq_iff]
  | some c =>
    cases c with
    | inl k => simp [zeroParameterPointCLM, ActualQuasilinearInitialProfile.tangentIndex,
        (jointIndexEquiv p d).symm.injective.eq_iff]
    | inr b => simp [zeroParameterPointCLM, ActualQuasilinearInitialProfile.tangentIndex, Pi.single_apply,
        (jointIndexEquiv p d).symm.injective.eq_iff,
        (jointIndexEquiv 0 d).symm.injective.eq_iff]

/-- No change to the original Pi maximum norm,including p=0/d=0. -/
theorem zero_parameter_point_norm (p d : Nat) (x : Native 0 d) :
    ‖zeroParameterPointCLM p d x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    obtain ⟨c, rfl⟩ := (jointIndexEquiv p d).symm.surjective j
    cases c with
    | none => simpa only [zeroParameterPointCLM, ContinuousLinearMap.coe_pi',
        ContinuousLinearMap.proj_apply, Equiv.apply_symm_apply] using
          norm_le_pi_norm x ((jointIndexEquiv 0 d).symm none)
    | some c =>
      cases c with
      | inl k => simp [zeroParameterPointCLM]
      | inr a => simpa only [zeroParameterPointCLM, ContinuousLinearMap.coe_pi',
          ContinuousLinearMap.proj_apply, Equiv.apply_symm_apply] using
            norm_le_pi_norm x ((jointIndexEquiv 0 d).symm (some (.inr a)))
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (zeroParameterPointCLM p d x))).mpr
    intro j
    obtain ⟨c, rfl⟩ := (jointIndexEquiv 0 d).symm.surjective j
    cases c with
    | none => simpa only [zeroParameterPointCLM, ContinuousLinearMap.coe_pi',
        ContinuousLinearMap.proj_apply, Equiv.apply_symm_apply] using
          norm_le_pi_norm (zeroParameterPointCLM p d x) ((jointIndexEquiv p d).symm none)
    | some c =>
      cases c with
      | inl z => exact Fin.elim0 z
      | inr a => simpa only [zeroParameterPointCLM, ContinuousLinearMap.coe_pi',
          ContinuousLinearMap.proj_apply, Equiv.apply_symm_apply] using
            norm_le_pi_norm (zeroParameterPointCLM p d x) ((jointIndexEquiv p d).symm (some (.inr a)))

private theorem source_tuple (p d m : Nat) (U : Fin m → Native p d → ℂ) (x : Native 0 d) :
    zeroParameterSourceCLM p d m
      (CKActualQuasilinearPDEGerm.sourceTuple 0 d m (fun i y => U i (zeroParameterPointCLM p d y)) x) =
      CKActualQuasilinearPDEGerm.sourceTuple p d m U (zeroParameterPointCLM p d x) := by
  funext j
  cases j with
  | inr i => rfl
  | inl c =>
    cases c with
    | none => simp [zeroParameterSourceCLM, zeroParameterPointCLM,
        CKActualQuasilinearPDEGerm.sourceTuple]
    | some c =>
      cases c with
      | inl k => simp [zeroParameterSourceCLM, zeroParameterPointCLM,
          CKActualQuasilinearPDEGerm.sourceTuple]
      | inr a => simp [zeroParameterSourceCLM, zeroParameterPointCLM,
          CKActualQuasilinearPDEGerm.sourceTuple]

private theorem restricted_derivatives {p d : Nat} {f : Native p d → ℂ} {x : Native 0 d}
    (hf : AnalyticAt ℂ f (zeroParameterPointCLM p d x)) :
    fderiv ℂ (fun y => f (zeroParameterPointCLM p d y)) x
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex 0 d) (1 : ℂ)) =
        fderiv ℂ f (zeroParameterPointCLM p d x)
          (Pi.single (ActualQuasilinearInitialProfile.normalIndex p d) (1 : ℂ)) ∧
    ∀ a : Fin d, fderiv ℂ (fun y => f (zeroParameterPointCLM p d y)) x
      (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 d a) (1 : ℂ)) =
        fderiv ℂ f (zeroParameterPointCLM p d x)
          (Pi.single (ActualQuasilinearInitialProfile.tangentIndex p d a) (1 : ℂ)) := by
  have he : HasFDerivAt (fun y => f (zeroParameterPointCLM p d y))
      ((fderiv ℂ f (zeroParameterPointCLM p d x)).comp (zeroParameterPointCLM p d)) x :=
    hf.differentiableAt.hasFDerivAt.comp x ((zeroParameterPointCLM p d).hasFDerivAt (x := x))
  constructor
  · rw [he.fderiv, ContinuousLinearMap.comp_apply, normal_direction]
  · intro a
    rw [he.fderiv, ContinuousLinearMap.comp_apply, tangent_direction]

/-- Same-family restriction to zero parameters. The source coefficients,
ordinary derivatives,initial row and actual PDE are all transported inside.
There is NO supplied source/derivative/canonicality/compatibility witness. -/
theorem restrict_zero_parameters (p d m : Nat)
    (F0 : Fin m → Source p d m → ℂ) (A : Fin m → Fin m → Fin d → Source p d m → ℂ)
    (hF : ∀ i, AnalyticAt ℂ (F0 i) 0) (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (U : Fin m → Native p d → ℂ) (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hPlane : ∀ i, ∀ᶠ x in 𝓝 (0 : Native p d),
      x (ActualQuasilinearInitialProfile.normalIndex p d) = 0 → U i x = 0)
    (hEquation : ∀ᶠ x in 𝓝 (0 : Native p d), ActualQuasilinearInitialProfile.Equation p d m F0 A U x) :
    (∀ i, AnalyticAt ℂ (fun s => F0 i (zeroParameterSourceCLM p d m s)) 0) ∧
    (∀ i j a, AnalyticAt ℂ (fun s => A i j a (zeroParameterSourceCLM p d m s)) 0) ∧
    (∀ i, AnalyticAt ℂ (fun x => U i (zeroParameterPointCLM p d x)) 0) ∧
    (∀ i, ∀ᶠ x in 𝓝 (0 : Native 0 d),
      x (ActualQuasilinearInitialProfile.normalIndex 0 d) = 0 → U i (zeroParameterPointCLM p d x) = 0) ∧
    ∀ᶠ x in 𝓝 (0 : Native 0 d), ActualQuasilinearInitialProfile.Equation 0 d m
      (fun i s => F0 i (zeroParameterSourceCLM p d m s))
      (fun i j a s => A i j a (zeroParameterSourceCLM p d m s))
      (fun i y => U i (zeroParameterPointCLM p d y)) x := by
  have hL : Tendsto (zeroParameterPointCLM p d) (𝓝 (0 : Native 0 d)) (𝓝 (0 : Native p d)) := by
    simpa only [map_zero] using (zeroParameterPointCLM p d).continuous.tendsto 0
  have hRF (i : Fin m) : AnalyticAt ℂ (fun s => F0 i (zeroParameterSourceCLM p d m s)) 0 := by
    have hf : AnalyticAt ℂ (F0 i) (zeroParameterSourceCLM p d m 0) := by rw [map_zero]; exact hF i
    exact hf.comp (f := zeroParameterSourceCLM p d m) ((zeroParameterSourceCLM p d m).analyticAt 0)
  have hRA (i j : Fin m) (a : Fin d) :
      AnalyticAt ℂ (fun s => A i j a (zeroParameterSourceCLM p d m s)) 0 := by
    have hf : AnalyticAt ℂ (A i j a) (zeroParameterSourceCLM p d m 0) := by rw [map_zero]; exact hA i j a
    exact hf.comp (f := zeroParameterSourceCLM p d m) ((zeroParameterSourceCLM p d m).analyticAt 0)
  have hRU (i : Fin m) : AnalyticAt ℂ (fun x => U i (zeroParameterPointCLM p d x)) 0 := by
    have hf : AnalyticAt ℂ (U i) (zeroParameterPointCLM p d 0) := by rw [map_zero]; exact hU i
    exact hf.comp (f := zeroParameterPointCLM p d) ((zeroParameterPointCLM p d).analyticAt 0)
  have hRP (i : Fin m) : ∀ᶠ x in 𝓝 (0 : Native 0 d),
      x (ActualQuasilinearInitialProfile.normalIndex 0 d) = 0 → U i (zeroParameterPointCLM p d x) = 0 := by
    filter_upwards [hL.eventually (hPlane i)] with x hx
    intro hn
    apply hx
    simpa only [zeroParameterPointCLM, ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply,
      ActualQuasilinearInitialProfile.normalIndex, Equiv.apply_symm_apply] using hn
  refine ⟨hRF, hRA, hRU, hRP, ?_⟩
  have hNear : ∀ᶠ y in 𝓝 (0 : Native p d), ∀ i, AnalyticAt ℂ (U i) y :=
    Filter.eventually_all.mpr (fun i => (hU i).eventually_analyticAt)
  filter_upwards [hL.eventually hEquation, hL.eventually hNear] with x he ha
  intro i
  have hTang (j : Fin m) (a : Fin d) := (restricted_derivatives (ha j)).2 a
  change fderiv ℂ (fun y => U i (zeroParameterPointCLM p d y)) x
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex 0 d) (1 : ℂ)) =
    F0 i (zeroParameterSourceCLM p d m
      (CKActualQuasilinearPDEGerm.sourceTuple 0 d m (fun j y => U j (zeroParameterPointCLM p d y)) x)) +
      ∑ j : Fin m, ∑ a : Fin d,
        A i j a (zeroParameterSourceCLM p d m
          (CKActualQuasilinearPDEGerm.sourceTuple 0 d m (fun k y => U k (zeroParameterPointCLM p d y)) x)) *
          fderiv ℂ (fun y => U j (zeroParameterPointCLM p d y)) x
            (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 d a) (1 : ℂ))
  simp_rw [source_tuple]
  rw [(restricted_derivatives (ha i)).1]
  simp_rw [hTang]
  exact he i

/-- Ordinary reduced-PDE competitor uniqueness after restriction. W is a
specified competitor with its usual PDE/data hypotheses,not a selected
solution witness. This theorem is NOT the selected Minkowski conclusion. -/
theorem zero_parameter_slice_unique (p d m : Nat)
    (F0 : Fin m → Source p d m → ℂ) (A : Fin m → Fin m → Fin d → Source p d m → ℂ)
    (hF : ∀ i, AnalyticAt ℂ (F0 i) 0) (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (U : Fin m → Native p d → ℂ) (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hPlane : ∀ i, ∀ᶠ x in 𝓝 (0 : Native p d),
      x (ActualQuasilinearInitialProfile.normalIndex p d) = 0 → U i x = 0)
    (hEquation : ∀ᶠ x in 𝓝 (0 : Native p d), ActualQuasilinearInitialProfile.Equation p d m F0 A U x)
    (W : Fin m → Native 0 d → ℂ) (hW : ∀ i, AnalyticAt ℂ (W i) 0)
    (hPlaneW : ∀ i, ∀ᶠ x in 𝓝 (0 : Native 0 d),
      x (ActualQuasilinearInitialProfile.normalIndex 0 d) = 0 → W i x = 0)
    (hEquationW : ∀ᶠ x in 𝓝 (0 : Native 0 d), ActualQuasilinearInitialProfile.Equation 0 d m
      (fun i s => F0 i (zeroParameterSourceCLM p d m s))
      (fun i j a s => A i j a (zeroParameterSourceCLM p d m s)) W x) :
    (fun x : Native 0 d => fun i => U i (zeroParameterPointCLM p d x)) =ᶠ[𝓝 0]
      (fun x => fun i => W i x) := by
  obtain ⟨hRF, hRA, hRU, hRP, hRE⟩ := restrict_zero_parameters p d m F0 A hF hA U hU hPlane hEquation
  exact CKActualQuasilinearPDEGerm.actual_analytic_germ_unique 0 d m
    (fun i s => F0 i (zeroParameterSourceCLM p d m s))
    (fun i j a s => A i j a (zeroParameterSourceCLM p d m s)) hRF hRA
    (fun i x => U i (zeroParameterPointCLM p d x)) W hRU hW hRP hPlaneW
    (fun i => hRE.mono (fun _ hx => hx i)) (fun i => hEquationW.mono (fun _ hx => hx i))

/-- Literal selected auxiliary seeds at ZERO complex amplitudes. -/
theorem selected_seed_zero (N : Nat) :
    (∀ x : Point, ActualFiniteWaveConstraintData.Mbar N 0 x = (1 : SpatialMatrix)) ∧
    (∀ x : Point, ActualFiniteWaveConstraintData.rawS N 0 x = (0 : SpatialMatrix)) ∧
    ∀ x : Point, ActualFiniteWaveConstraintData.selectedSigma N 0 x = (0 : SpatialMatrix) := by
  obtain ⟨_hM, _hS, _hMs, _hSs, hM0, hS0, _hd, _h00⟩ :=
    ActualFiniteWaveConstraintData.selected_input_data N
  refine ⟨hM0, hS0, ?_⟩
  intro x
  change ActualTTConstraintSeed.Sigma N (ActualFiniteWaveConstraintData.amplitudeIsometry N 0) x = 0
  rw [map_zero, ActualTTConstraintSeed.Sigma_zero]

def flatGamma : SpatialField := fun _ => 1
def flatK : SpatialField := fun _ => 0

private theorem flat_connection (x : Point) (i j k : SpatialIndex) :
    spatialConnection flatGamma x i j k = 0 := by
  rw [spatialConnection_formula]
  simp [spatialLowerConnection, spatialFirst, flatGamma, chartPartial, coordPartial]

private theorem flat_spatialRic (x : Point) (i j : SpatialIndex) : spatialRic flatGamma x i j = 0 := by
  simp [spatialRic, spatialRaisedCurvature, flat_connection, chartPartial, coordPartial]

/-- The Lambda/4 obstruction is literal:the flat correction is NOT a
competitor on a source neighbourhood in which Lambda is still variable. -/
theorem flat_scalar_residual (Lambda : ℂ) (x : Point) :
    scalarConstraint flatGamma flatK (fun _ => 0) (fun _ => 1) Lambda x = (1 / 4 : ℂ) * Lambda := by
  have hL (y : Point) (i j : SpatialIndex) : conformalKilling flatGamma (fun _ => 0) y i j = 0 := by
    simp [conformalKilling, covariantLower, lowerField, divergenceUpper,
      spatialPartial, chartPartial, coordPartial]
  simp [scalarConstraint, spatialLaplacian, spatialScalar, flat_spatialRic,
    actualQ, bilinearSquare, hL, flatK, spatialPartial, chartPartial, coordPartial]

/-- An ACTUAL constant competitor for the original constraints,ONLY Lambda=0. -/
theorem flat_original_constraints (x : Point) :
    raisedDivL flatGamma (fun _ => 0) x = -raisedDivTensor flatGamma flatK x ∧
      scalarConstraint flatGamma flatK (fun _ => 0) (fun _ => 1) 0 x = 0 := by
  have hL (y : Point) (i j : SpatialIndex) : conformalKilling flatGamma (fun _ => 0) y i j = 0 := by
    simp [conformalKilling, covariantLower, lowerField, divergenceUpper,
      spatialPartial, chartPartial, coordPartial]
  constructor
  · funext i
    simp [raisedDivL, raisedDivTensor, covariantTwo, hL, flatK,
      spatialPartial, chartPartial, coordPartial]
  · simpa only [mul_zero] using flat_scalar_residual 0 x

/-- The actual sixteen-state lift of X=0,phi=1 solves the original normal
equation. No independent jets/compatibility/RHS witness has been substituted. -/
theorem flat_constraint_normal_form (x : Point) :
    ActualConstraintFirstOrderSystem.actualNormal
      (ActualConstraintFirstOrderSystem.value (fun _ => 0) (fun _ => 1)) x =
      ActualConstraintFirstOrderSystem.rhs flatGamma flatK 0 x
        (ActualConstraintFirstOrderSystem.actualState
          (ActualConstraintFirstOrderSystem.value (fun _ => 0) (fun _ => 1)) x,
        ActualConstraintFirstOrderSystem.actualTangent
          (ActualConstraintFirstOrderSystem.value (fun _ => 0) (fun _ => 1)) x) := by
  apply (ActualConstraintFirstOrderSystem.actual_constraints_iff_first_order
    flatGamma flatK (fun _ => 0) (fun _ => 1) 0 x
    (by intro y i j; simp [flatGamma, Matrix.one_apply, eq_comm])
    (fun _ _ => analyticAt_const) (by simp [flatGamma]) (by simp [flatGamma])
    (fun _ => analyticAt_const) analyticAt_const one_ne_zero (fun _ _ => analyticAt_const)).mp
  exact flat_original_constraints x

/-- The SAME actual constant gamma=I,K=0 solves all45 Gaussian rows at Lambda=0.
This competitor equation ALONE is deliberately not called background uniqueness. -/
theorem flat_gaussian_equation (x : Point) :
    ActualGaussianFirstOrderSystem.Equation 0
      (ActualGaussianFirstOrderSystem.actualState flatGamma flatK) x := by
  apply (ActualGaussianFirstOrderSystem.actual_equation_iff flatGamma flatK 0 x
    (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const) (by simp [flatGamma])).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp [flatGamma, flatK, chartPartial, coordPartial]
  · intro i j
    have hRow (y : Point) : ActualGaussianFirstOrderSystem.actualState flatGamma flatK y
        (.inl (1 : Fin 2)) = (0 : SpatialMatrix) := rfl
    simp only [ActualGaussianFirstOrderSystem.squareK, hRow]
    simp [flatK, flat_spatialRic,
      ActualGaussianFirstOrderSystem.actualState, chartPartial, coordPartial]
  · intro a i j
    simp [spatialFirst, flatGamma, flatK, chartPartial, coordPartial]

end ProjectiveTwistorEinsteinGerms.ActualGaussianZeroAmplitudeBackground


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedZeroAmplitudeConstraint

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualConstraintFirstOrderSystem ActualConstraintFiniteCKAdapter
open ActualConstraintPaperInitialProfile
open CKMajorizedSeriesAnalyticReconstruction
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private abbrev Z := Fin 0 → ℂ
private abbrev SPoint := Fin (1 + 0 + 2) → ℂ
private abbrev SSource := (Option (Fin 0 ⊕ Fin 2) ⊕ Fin 16) → ℂ
private abbrev ASource := (CKBase Z × ℂ) × FiniteState

private def baseCLM : SPoint →L[ℂ] CKBase Z :=
  ((0 : SPoint →L[ℂ] Z).prod (0 : SPoint →L[ℂ] ℂ)).prod
    ((ContinuousLinearMap.proj (ActualQuasilinearInitialProfile.normalIndex 0 2)).prod
      (ContinuousLinearMap.pi (fun a : Fin 2 => ContinuousLinearMap.proj
        (ActualQuasilinearInitialProfile.tangentIndex 0 2 a))))

private def pointCLM : SPoint →L[ℂ] Point :=
  ckPointCLM.comp ((0 : SPoint →L[ℂ] ℂ).prod
    ((ContinuousLinearMap.proj (ActualQuasilinearInitialProfile.normalIndex 0 2)).prod
      (ContinuousLinearMap.pi (fun a : Fin 2 => ContinuousLinearMap.proj
        (ActualQuasilinearInitialProfile.tangentIndex 0 2 a)))))

private def spatialInverseCLM : SpatialPoint →L[ℂ] SPoint :=
  ContinuousLinearMap.pi (fun j => match jointIndexEquiv 0 2 j with
    | none => ContinuousLinearMap.proj (0 : SpatialIndex)
    | some (.inl k) => Fin.elim0 k
    | some (.inr a) => ContinuousLinearMap.proj a.succ)

private theorem point_coordinates (x : SPoint) :
    pointCLM x (chartIndex 0) = 0 ∧
      pointCLM x normalCoordinate = x (ActualQuasilinearInitialProfile.normalIndex 0 2) ∧
      ∀ a : Fin 2, pointCLM x (chartIndex a.succ.succ) =
        x (ActualQuasilinearInitialProfile.tangentIndex 0 2 a) := by
  exact ckPoint_coordinates 0 _ _

private theorem point_spatial_inverse (s : SpatialPoint) :
    pointCLM (spatialInverseCLM s) = slicePoint 0 s := by
  funext b
  obtain ⟨a,rfl⟩ := chartIndex.surjective b
  refine Fin.cases ?_ (fun a => ?_) a
  · rw [slicePoint_time]
    exact (point_coordinates (spatialInverseCLM s)).1
  · refine Fin.cases ?_ (fun a => ?_) a
    · rw [slicePoint_spatial]
      change pointCLM (spatialInverseCLM s) normalCoordinate = s 0
      rw [(point_coordinates (spatialInverseCLM s)).2.1]
      simp [spatialInverseCLM, ActualQuasilinearInitialProfile.normalIndex]
    · rw [slicePoint_spatial, (point_coordinates (spatialInverseCLM s)).2.2 a]
      simp [spatialInverseCLM, ActualQuasilinearInitialProfile.tangentIndex]

private theorem base_directions :
    baseCLM (Pi.single (ActualQuasilinearInitialProfile.normalIndex 0 2) (1 : ℂ)) =
      (normalDirection : CKBase Z) ∧
    ∀ a : Fin 2,
      baseCLM (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 2 a) (1 : ℂ)) =
        (tangentDirection a : CKBase Z) := by
  classical
  constructor
  · apply Prod.ext
    · apply Prod.ext <;> simp [baseCLM, normalDirection]
    · apply Prod.ext
      · simp [baseCLM, normalDirection]
      · funext a
        simp [baseCLM, normalDirection, ActualQuasilinearInitialProfile.normalIndex,
          ActualQuasilinearInitialProfile.tangentIndex,
          (jointIndexEquiv 0 2).symm.injective.eq_iff]
  · intro a
    apply Prod.ext
    · apply Prod.ext <;> simp [baseCLM, tangentDirection]
    · apply Prod.ext
      · simp [baseCLM, tangentDirection, ActualQuasilinearInitialProfile.normalIndex,
          ActualQuasilinearInitialProfile.tangentIndex,
          (jointIndexEquiv 0 2).symm.injective.eq_iff]
      · funext b
        simp [baseCLM, tangentDirection, ActualQuasilinearInitialProfile.tangentIndex,
          (jointIndexEquiv 0 2).symm.injective.eq_iff, Pi.single_apply]

private def sourceNativeCLM : SSource →L[ℂ] SPoint :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj
    (Sum.inl (jointIndexEquiv 0 2 j)))

private def sourceCLM : SSource →L[ℂ] ASource :=
  ((baseCLM.comp sourceNativeCLM).prod (0 : SSource →L[ℂ] ℂ)).prod
    (ContinuousLinearMap.pi (fun i : Fin 16 => ContinuousLinearMap.proj (Sum.inr i)))

private def zeroProfile : ProfileBase Z → State := fun _ => 0
private def flatGamma : Z → SpatialField := fun _ => ActualGaussianZeroAmplitudeBackground.flatGamma
private def flatSigma : Z → SpatialField := fun _ => ActualGaussianZeroAmplitudeBackground.flatK
private def unitFinite : FiniteState := stateIsometry unitState
private def initial (i : Fin 16) (_ : SPoint) : ℂ := unitFinite i
private def sourceCenter : ASource := (((0 : CKBase Z), (0 : ℂ)), unitFinite)

private def F0 (i : Fin 16) (s : SSource) : ℂ :=
  ActualConstraintGradientLinearData.sourceF0 flatGamma flatSigma zeroProfile (sourceCLM s) i
private def A (i j : Fin 16) (a : Fin 2) (s : SSource) : ℂ :=
  ActualConstraintGradientLinearData.sourceA flatGamma (sourceCLM s) i j a

private theorem source_tuple (U : Fin 16 → SPoint → ℂ) (x : SPoint) :
    sourceCLM (CKActualQuasilinearPDEGerm.sourceTuple 0 2 16 U x) =
      ((baseCLM x, 0), fun i => U i x) := by
  have hN : sourceNativeCLM (CKActualQuasilinearPDEGerm.sourceTuple 0 2 16 U x) = x := by
    funext j
    simp [sourceNativeCLM, CKActualQuasilinearPDEGerm.sourceTuple]
  apply Prod.ext
  · apply Prod.ext
    · simpa only [sourceCLM, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply] using congrArg baseCLM hN
    · simp [sourceCLM]
  · funext i
    simp [sourceCLM, CKActualQuasilinearPDEGerm.sourceTuple]

private theorem source_center :
    sourceCLM (CKActualQuasilinearPDEGerm.sourceTuple 0 2 16
      (ActualQuasilinearInitialProfile.extension 0 2 16 initial) 0) = sourceCenter := by
  rw [source_tuple]
  simp only [map_zero, ActualQuasilinearInitialProfile.extension, initial, sourceCenter]

private theorem actual_data :
    (∀ (w : ASource) (D : FiniteTangent) (i : Fin 16),
      finiteShiftedRhs flatGamma flatSigma w.1.2 zeroProfile w.1.1 (w.2, D) i =
        ActualConstraintGradientLinearData.sourceF0 flatGamma flatSigma zeroProfile w i +
          ∑ j : Fin 16, ∑ a : Fin 2,
            (ActualConstraintGradientLinearData.sourceA flatGamma w i j a * D a j)) ∧
    AnalyticAt ℂ
      (ActualConstraintGradientLinearData.sourceF0 flatGamma flatSigma zeroProfile) sourceCenter ∧
    ∀ i j a, AnalyticAt ℂ
      (fun w : ASource => ActualConstraintGradientLinearData.sourceA flatGamma w i j a) sourceCenter := by
  apply ActualConstraintGradientLinearData.actual_gradient_linear_data
    flatGamma flatSigma zeroProfile sourceCenter analyticAt_const
    (by intro p y i j; simp [flatGamma, ActualGaussianZeroAmplitudeBackground.flatGamma,
      Matrix.one_apply, eq_comm])
    (fun _ _ => analyticAt_const)
    (by simp [flatGamma, ActualGaussianZeroAmplitudeBackground.flatGamma])
    (by simp [flatGamma, ActualGaussianZeroAmplitudeBackground.flatGamma])
    (fun _ _ => analyticAt_const)
  have hDecode : decodeStateCLM unitFinite = unitState := stateIsometry.symm_apply_apply unitState
  change ((0 : State) + decodeStateCLM unitFinite) none (.inr ()) ≠ 0
  rw [hDecode, zero_add]
  exact one_ne_zero

private theorem analytic_coefficients :
    (∀ i, AnalyticAt ℂ (F0 i) (CKActualQuasilinearPDEGerm.sourceTuple 0 2 16
      (ActualQuasilinearInitialProfile.extension 0 2 16 initial) 0)) ∧
    ∀ i j a, AnalyticAt ℂ (A i j a) (CKActualQuasilinearPDEGerm.sourceTuple 0 2 16
      (ActualQuasilinearInitialProfile.extension 0 2 16 initial) 0) := by
  have hd := actual_data
  constructor
  · intro i
    let L : FiniteState →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
    have h := (L.analyticAt _).comp
      (f := ActualConstraintGradientLinearData.sourceF0 flatGamma flatSigma zeroProfile) hd.2.1
    have hc : AnalyticAt ℂ (fun s : SSource =>
        ActualConstraintGradientLinearData.sourceF0 flatGamma flatSigma zeroProfile (sourceCLM s) i)
        (CKActualQuasilinearPDEGerm.sourceTuple 0 2 16
          (ActualQuasilinearInitialProfile.extension 0 2 16 initial) 0) := by
      apply (show AnalyticAt ℂ
        (fun w : ASource => ActualConstraintGradientLinearData.sourceF0 flatGamma flatSigma zeroProfile w i)
        (sourceCLM (CKActualQuasilinearPDEGerm.sourceTuple 0 2 16
          (ActualQuasilinearInitialProfile.extension 0 2 16 initial) 0)) from by
            rw [source_center]
            simpa only [L, ContinuousLinearMap.proj_apply, Function.comp_def] using h).comp
      exact sourceCLM.analyticAt _
    exact hc
  · intro i j a
    apply (show AnalyticAt ℂ
      (fun w : ASource => ActualConstraintGradientLinearData.sourceA flatGamma w i j a)
      (sourceCLM (CKActualQuasilinearPDEGerm.sourceTuple 0 2 16
        (ActualQuasilinearInitialProfile.extension 0 2 16 initial) 0)) from by
          rw [source_center]
          exact hd.2.2 i j a).comp
    exact sourceCLM.analyticAt _

private theorem actual_state_analytic (X : VectorField) (phi : Point → ℂ) (y : Point)
    (hX : ∀ k, AnalyticAt ℂ (fun z => X z k) y) (hp : AnalyticAt ℂ phi y) :
    AnalyticAt ℂ (fun z => actualState (value X phi) z) y := by
  apply AnalyticAt.pi
  intro row
  apply AnalyticAt.pi
  intro c
  cases row with
  | none => cases c with
    | inl k => exact hX k
    | inr u => exact hp
  | some a => cases c with
    | inl k => exact analytic_partial (hX k) a
    | inr u => exact analytic_partial hp a

private def stateField (X : VectorField) (phi : Point → ℂ) : CKBase Z → State :=
  chartPullback (fun w : CoefficientBase Z => actualState (value X phi) w.2)

private def finiteField (X : VectorField) (phi : Point → ℂ) : CKBase Z → FiniteState :=
  fun v => stateIsometry (stateField X phi v)

private def nativeField (X : VectorField) (phi : Point → ℂ)
    (i : Fin 16) (x : SPoint) : ℂ := finiteField X phi (baseCLM x) i

private theorem field_analytic (X : VectorField) (phi : Point → ℂ) (v : CKBase Z)
    (hX : ∀ k, AnalyticAt ℂ (fun z => X z k) (ckPoint v.1.2 v.2.1 v.2.2))
    (hp : AnalyticAt ℂ phi (ckPoint v.1.2 v.2.1 v.2.2)) :
    AnalyticAt ℂ (stateField X phi) v ∧ AnalyticAt ℂ (finiteField X phi) v := by
  have hW : AnalyticAt ℂ
      (fun w : CoefficientBase Z => actualState (value X phi) w.2)
      (chartCoefficientCLM v) := by
    have hAct : AnalyticAt ℂ (fun y : Point => actualState (value X phi) y)
        (chartCoefficientCLM v).2 := actual_state_analytic X phi _ hX hp
    have hSnd : AnalyticAt ℂ (fun w : CoefficientBase Z => w.2)
        (chartCoefficientCLM v) := analyticAt_snd
    exact hAct.comp (f := fun w : CoefficientBase Z => w.2) hSnd
  have hS : AnalyticAt ℂ (stateField X phi) v :=
    hW.comp (chartCoefficientCLM.analyticAt v)
  exact ⟨hS, (stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
    (f := stateField X phi) hS⟩

private theorem native_derivatives (F : CKBase Z → FiniteState) (x : SPoint)
    (hF : AnalyticAt ℂ F (baseCLM x)) (i : Fin 16) :
    fderiv ℂ (fun z => F (baseCLM z) i) x
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex 0 2) (1 : ℂ)) =
        normalDerivative F (baseCLM x) i ∧
    ∀ a : Fin 2, fderiv ℂ (fun z => F (baseCLM z) i) x
      (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 2 a) (1 : ℂ)) =
        tangentDerivative F (baseCLM x) a i := by
  let L : FiniteState →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
  have he : HasFDerivAt (fun z => F (baseCLM z) i)
      (L.comp ((fderiv ℂ F (baseCLM x)).comp baseCLM)) x :=
    L.hasFDerivAt.comp x
      (hF.differentiableAt.hasFDerivAt.comp x (baseCLM.hasFDerivAt (x := x)))
  constructor
  · rw [he.fderiv]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      base_directions.1, normalDerivative]
  · intro a
    rw [he.fderiv]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      base_directions.2 a, tangentDerivative]

private theorem native_equation (X : VectorField) (phi : Point → ℂ) (x : SPoint)
    (hX : ∀ k, AnalyticAt ℂ (fun z => X z k) (pointCLM x))
    (hp : AnalyticAt ℂ phi (pointCLM x))
    (hEq : actualNormal (value X phi) (pointCLM x) =
      rhs (flatGamma 0) (flatSigma 0) 0 (pointCLM x)
        (actualState (value X phi) (pointCLM x), actualTangent (value X phi) (pointCLM x))) :
    ActualQuasilinearInitialProfile.Equation 0 2 16 F0 A (nativeField X phi) x := by
  let v : CKBase Z := baseCLM x
  let W : CoefficientBase Z → State := fun w => actualState (value X phi) w.2
  have hW : AnalyticAt ℂ W (chartCoefficientCLM v) := by
    have hAct : AnalyticAt ℂ (fun y : Point => actualState (value X phi) y)
        (chartCoefficientCLM v).2 := actual_state_analytic X phi (pointCLM x) hX hp
    have hSnd : AnalyticAt ℂ (fun w : CoefficientBase Z => w.2)
        (chartCoefficientCLM v) := analyticAt_snd
    exact hAct.comp (f := fun w : CoefficientBase Z => w.2) hSnd
  have hPoint : PointEquation flatGamma flatSigma 0 W (chartCoefficientCLM v) := hEq
  have hChart := (point_equation_iff_chart flatGamma flatSigma 0 W v hW).mp hPoint
  obtain ⟨hS, hF⟩ := field_analytic X phi v hX hp
  have hShift : stateShift zeroProfile (stateField X phi) = stateField X phi := by
    funext w
    simp [stateShift, extendProfile, zeroProfile]
  have hFinite := (equation_iff_finite_shifted flatGamma flatSigma 0 zeroProfile
    (stateField X phi) v analyticAt_const hS).mp (by rw [hShift]; exact hChart)
  have hTang (j : Fin 16) (a : Fin 2) :
      fderiv ℂ (nativeField X phi j) x
        (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 2 a) (1 : ℂ)) =
          tangentDerivative (finiteField X phi) v a j :=
    (native_derivatives (finiteField X phi) x hF j).2 a
  intro i
  have hNormal : fderiv ℂ (nativeField X phi i) x
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex 0 2) (1 : ℂ)) =
        normalDerivative (finiteField X phi) v i :=
    (native_derivatives (finiteField X phi) x hF i).1
  rw [hNormal]
  simp_rw [hTang]
  have h : normalDerivative (finiteField X phi) v i =
      finiteShiftedRhs flatGamma flatSigma 0 zeroProfile v
        (finiteField X phi v, tangentDerivative (finiteField X phi) v) i := congrFun hFinite i
  have hLiteral : finiteShiftedRhs flatGamma flatSigma 0 zeroProfile v
      (finiteField X phi v, tangentDerivative (finiteField X phi) v) i =
      ActualConstraintGradientLinearData.sourceF0 flatGamma flatSigma zeroProfile
        ((v, 0), finiteField X phi v) i +
      ∑ j : Fin 16, ∑ a : Fin 2,
        ActualConstraintGradientLinearData.sourceA flatGamma
          ((v, 0), finiteField X phi v) i j a * tangentDerivative (finiteField X phi) v a j :=
    actual_data.1 ((v, (0 : ℂ)), finiteField X phi v) (tangentDerivative (finiteField X phi) v) i
  rw [hLiteral] at h
  simpa only [F0, A, source_tuple, v, nativeField] using h

private theorem flat_actual_state (x : Point) :
    actualState (value (fun _ => 0) (fun _ => 1)) x = unitState := by
  funext row c
  cases row <;> cases c <;>
    simp [actualState, value, unitState, ActualConstraintGradientLinearData.unitProfile,
      spatialPartial, chartPartial, coordPartial]

private theorem native_flat : nativeField (fun _ => 0) (fun _ => 1) = initial := by
  funext i x
  change stateIsometry (actualState (value (fun _ => 0) (fun _ => 1)) (pointCLM x)) i = _
  rw [flat_actual_state]
  rfl

private theorem flat_equation : ∀ᶠ x in 𝓝 (0 : SPoint),
    ActualQuasilinearInitialProfile.Equation 0 2 16 F0 A initial x := by
  apply Filter.Eventually.of_forall
  intro x
  rw [← native_flat]
  exact native_equation (fun _ => 0) (fun _ => 1) x
    (fun _ => analyticAt_const) analyticAt_const
    (ActualGaussianZeroAmplitudeBackground.flat_constraint_normal_form (pointCLM x))

private theorem tangent_partial_of_plane {f : Point → ℂ} {c : ℂ} {y : Point}
    (h : ∀ᶠ z in 𝓝 y, z normalCoordinate = 0 → f z = c)
    (hy : y normalCoordinate = 0) (a : Fin 2) : spatialPartial a.succ f y = 0 := by
  have hn : chartIndex a.succ.succ ≠ normalCoordinate := by
    intro he
    have hh : a.succ.succ = (0 : SpatialIndex).succ := chartIndex.injective he
    exact Fin.succ_ne_zero a (Fin.succ_inj.mp hh)
  have ht : Tendsto (shift y (chartIndex a.succ.succ)) (𝓝 (0 : ℂ)) (𝓝 y) := by
    simpa only [shift_zero] using
      ((continuous_shift y (chartIndex a.succ.succ)).continuousAt (x := (0 : ℂ))).tendsto
  have he : (fun t : ℂ => f (shift y (chartIndex a.succ.succ) t)) =ᶠ[𝓝 0] (fun _ => c) := by
    filter_upwards [ht.eventually h] with t hh
    apply hh
    simpa only [shift, ite_eq_right (Ne.symm hn), add_zero] using hy
  exact he.deriv_eq.trans (deriv_const 0 c)

/-- SAME actual X/phi,not free sixteen rows. All units and actual first-order
PDE/initial compatibility are derived;only original constraints and their
whole y1-plane Cauchy values are used. The conclusion is TIME0 spatial germ. -/
theorem zero_slice_of_actual_constraints (X : VectorField) (phi : Point → ℂ)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) (0 : Point))
    (hp : AnalyticAt ℂ phi (0 : Point))
    (hConstraints : ∀ᶠ y in 𝓝 (0 : Point),
      raisedDivL ActualGaussianZeroAmplitudeBackground.flatGamma X y =
        -raisedDivTensor ActualGaussianZeroAmplitudeBackground.flatGamma
          ActualGaussianZeroAmplitudeBackground.flatK y ∧
      scalarConstraint ActualGaussianZeroAmplitudeBackground.flatGamma
        ActualGaussianZeroAmplitudeBackground.flatK X phi 0 y = 0)
    (hPlane : ∀ᶠ y in 𝓝 (0 : Point), y normalCoordinate = 0 →
      (∀ k, X y k = 0) ∧ phi y = 1 ∧
        (∀ k, spatialPartial 0 (fun z => X z k) y = 0) ∧ spatialPartial 0 phi y = 0) :
    (fun s : SpatialPoint => (X (slicePoint 0 s), phi (slicePoint 0 s))) =ᶠ[𝓝 0]
      (fun _ => ((0 : SpatialVector), (1 : ℂ))) := by
  have hphi0 : phi 0 = 1 := (hPlane.self_of_nhds (by simp)).2.1
  have hpUnit : ∀ᶠ y in 𝓝 (0 : Point), phi y ≠ 0 :=
    hp.continuousAt.eventually_ne (by rw [hphi0]; exact one_ne_zero)
  have hANear : ∀ᶠ y in 𝓝 (0 : Point),
      (∀ k, AnalyticAt ℂ (fun z => X z k) y) ∧ AnalyticAt ℂ phi y :=
    (Filter.eventually_all.mpr (fun k => (hX k).eventually_analyticAt)).and hp.eventually_analyticAt
  have hT : Tendsto pointCLM (𝓝 (0 : SPoint)) (𝓝 (0 : Point)) := by
    simpa only [map_zero] using pointCLM.continuous.tendsto 0
  have hLift (i : Fin 16) : AnalyticAt ℂ (nativeField X phi i) 0 := by
    have hOrigin : ckPoint (0 : ℂ) 0 (0 : TangentPoint) = (0 : Point) := by
      change ckPointCLM 0 = 0
      exact map_zero ckPointCLM
    have hX' : ∀ k, AnalyticAt ℂ (fun z => X z k)
        (ckPoint (0 : ℂ) 0 (0 : TangentPoint)) := by
      intro k
      rw [hOrigin]
      exact hX k
    have hp' : AnalyticAt ℂ phi (ckPoint (0 : ℂ) 0 (0 : TangentPoint)) := by
      rw [hOrigin]
      exact hp
    have hF : AnalyticAt ℂ (finiteField X phi) (baseCLM (0 : SPoint)) := by
      rw [map_zero]
      exact (field_analytic X phi 0 hX' hp').2
    let L : FiniteState →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
    exact ((L.analyticAt _).comp (f := finiteField X phi) hF).comp
      (f := baseCLM) (baseCLM.analyticAt 0)
  have hInitial (i : Fin 16) : ∀ᶠ x in 𝓝 (0 : SPoint),
      x (ActualQuasilinearInitialProfile.normalIndex 0 2) = 0 →
        nativeField X phi i x = initial i x := by
    filter_upwards [hT.eventually hPlane, hT.eventually hPlane.eventually_nhds] with x hv hNear
    intro hx
    have hy : pointCLM x normalCoordinate = 0 := (point_coordinates x).2.1.trans hx
    have hV := hv hy
    have hState : actualState (value X phi) (pointCLM x) = unitState := by
      funext row c
      cases row with
      | none => cases c with
        | inl k => exact hV.1 k
        | inr u => exact hV.2.1
      | some a =>
        refine Fin.cases ?_ (fun b => ?_) a
        · cases c with
          | inl k => exact hV.2.2.1 k
          | inr u => exact hV.2.2.2
        · cases c with
          | inl k =>
            exact tangent_partial_of_plane (hNear.mono (fun z hz hn => (hz hn).1 k)) hy b
          | inr u =>
            exact tangent_partial_of_plane (hNear.mono (fun z hz hn => (hz hn).2.1)) hy b
    change stateIsometry (actualState (value X phi) (pointCLM x)) i = _
    rw [hState]
    rfl
  have hEquation : ∀ᶠ x in 𝓝 (0 : SPoint),
      ActualQuasilinearInitialProfile.Equation 0 2 16 F0 A (nativeField X phi) x := by
    filter_upwards [hT.eventually hConstraints, hT.eventually hANear, hT.eventually hpUnit]
      with x hC hA hUnit
    apply native_equation X phi x hA.1 hA.2
    apply (actual_constraints_iff_first_order
      ActualGaussianZeroAmplitudeBackground.flatGamma ActualGaussianZeroAmplitudeBackground.flatK
      X phi 0 (pointCLM x)
      (by intro y i j; simp [ActualGaussianZeroAmplitudeBackground.flatGamma, Matrix.one_apply, eq_comm])
      (fun _ _ => analyticAt_const)
      (by simp [ActualGaussianZeroAmplitudeBackground.flatGamma])
      (by simp [ActualGaussianZeroAmplitudeBackground.flatGamma])
      hA.1 hA.2 hUnit (fun _ _ => analyticAt_const)).mp
    exact hC
  have hEq := ActualQuasilinearInitialProfileUniqueness.initialized_analytic_germ_unique
    0 2 16 initial F0 A (fun _ => analyticAt_const)
    analytic_coefficients.1 analytic_coefficients.2 (nativeField X phi) initial hLift
    (fun _ => analyticAt_const) hInitial
    (fun _ => Filter.Eventually.of_forall (fun _ _ => rfl)) hEquation flat_equation
  have hI : Tendsto spatialInverseCLM (𝓝 (0 : SpatialPoint)) (𝓝 (0 : SPoint)) := by
    simpa only [map_zero] using spatialInverseCLM.continuous.tendsto 0
  filter_upwards [hI.eventually hEq] with s hs
  have hState : actualState (value X phi) (slicePoint 0 s) = unitState := by
    apply stateIsometry.injective
    calc
      _ = (fun i => nativeField X phi i (spatialInverseCLM s)) := by
        funext i
        change stateIsometry (actualState (value X phi) (slicePoint 0 s)) i =
          stateIsometry (actualState (value X phi) (pointCLM (spatialInverseCLM s))) i
        rw [point_spatial_inverse]
      _ = _ := hs
  apply Prod.ext
  · funext k
    exact congrArg (fun U : State => U none (.inl k)) hState
  · exact congrArg (fun U : State => U none (.inr ())) hState

/-- The existing209 caller's COMPLETE contract at Lambda0=0,as a computed
proposition. It does not introduce any new solution/PDE/compatibility field. -/
def SelectedContract (N : Nat) (_rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) : Prop :=
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 0 VC
  let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
  let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
  let G0 : ActualGaussianFiniteCKAdapter.Parameter
      (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
    fun p y i j => phi p y ^ 4 * ActualFiniteWaveConstraintData.Mbar N p.1 y i j
  let K0 : ActualGaussianFiniteCKAdapter.Parameter
      (ActualFiniteWaveConstraintData.parameterCount N) → SpatialField :=
    fun p y i j => (phi p y ^ 2)⁻¹ *
      (ActualFiniteWaveConstraintData.selectedSigma N p.1 y i j +
        conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1) (X p) y i j)
  let UG := ActualGaussianFiniteCKAdapter.actualFamily
    (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
  let center : CoefficientBase (ActualGaussianFiniteCKAdapter.Parameter
      (ActualFiniteWaveConstraintData.parameterCount N)) :=
    (((0 : ActualFiniteWaveConstraintData.FiniteParameters N), 0), (0 : Point))
  AnalyticOnNhd ℂ UC (Metric.ball center r) ∧
  AnalyticOnNhd ℂ (fun w : CoefficientBase (ActualGaussianFiniteCKAdapter.Parameter
      (ActualFiniteWaveConstraintData.parameterCount N)) => X w.1 w.2) (Metric.ball center r) ∧
  AnalyticOnNhd ℂ (fun w : CoefficientBase (ActualGaussianFiniteCKAdapter.Parameter
      (ActualFiniteWaveConstraintData.parameterCount N)) => phi w.1 w.2) (Metric.ball center r) ∧
  ActualGaussianAnalyticEvolution.EvolutionFamily
    (ActualFiniteWaveConstraintData.parameterCount N) 0 G0 K0 UG r ∧
  (∀ v ∈ Metric.ball center r,
    ActualGaussianAnalyticEvolution.SpatialConstraints (G0 v.1) (K0 v.1) v.1.2 v.2 ∧
    raisedDivL (ActualFiniteWaveConstraintData.Mbar N v.1.1) (X v.1) v.2 =
      -raisedDivTensor (ActualFiniteWaveConstraintData.Mbar N v.1.1)
        (ActualFiniteWaveConstraintData.selectedSigma N v.1.1) v.2 ∧
    scalarConstraint (ActualFiniteWaveConstraintData.Mbar N v.1.1)
      (ActualFiniteWaveConstraintData.selectedSigma N v.1.1) (X v.1) (phi v.1) v.1.2 v.2 = 0 ∧
    phi v.1 v.2 ≠ 0) ∧
  (∀ v ∈ Metric.ball center r, ActualGaussianSymmetricRHS.SymmetricRows (UG v)) ∧
  (∀ v ∈ Metric.ball center r, ∀ i j,
    coordinateRicci (ActualGaussianHolonomicity.recoveredGamma UG v.1) v.2 i.succ j.succ =
      v.1.2 * ActualGaussianHolonomicity.recoveredGamma UG v.1 v.2 i j) ∧
  (∀ v ∈ Metric.ball center r, v.2 (chartIndex 0) = 0 →
    UG v = ActualGaussianFirstOrderSystem.actualState (G0 v.1) (K0 v.1) v.2) ∧
  (∀ v ∈ Metric.ball center r, v.2 normalCoordinate = 0 →
    UC v = unitState ∧ (∀ k, X v.1 v.2 k = 0) ∧ phi v.1 v.2 = 1 ∧
      (∀ k, spatialPartial 0 (fun y => X v.1 y k) v.2 = 0) ∧ spatialPartial 0 (phi v.1) v.2 = 0)

/-- Only amplitude=0,Lambda=0,Gaussian time0. A positive original spatial
Pi ball is chosen inside the SAME original joint ball;no wholePoint flatness. -/
def ConstraintZeroSlice (N : Nat)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ) : Prop :=
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 0 VC
  let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
  let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
  let p0 : ActualGaussianFiniteCKAdapter.Parameter
    (ActualFiniteWaveConstraintData.parameterCount N) := (0, 0)
  ((fun s : SpatialPoint => (X p0 (slicePoint 0 s), phi p0 (slicePoint 0 s))) =ᶠ[𝓝 0]
    (fun _ => ((0 : SpatialVector), (1 : ℂ)))) ∧
  ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ r ∧
    ∀ s ∈ Metric.ball (0 : SpatialPoint) epsilon,
      (p0, slicePoint 0 s) ∈ Metric.ball (p0, (0 : Point)) r ∧
      X p0 (slicePoint 0 s) = 0 ∧ phi p0 (slicePoint 0 s) = 1

/-- Apply to ANY same chosen VC/VG carrying the existing209 contract. This
is the attachment API for a later caller that has already chosen its family. -/
theorem zero_slice_of_same_selected_contract (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r) (hContract : SelectedContract N rB VC r VG) :
    ConstraintZeroSlice N VC r := by
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 0 VC
  let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
  let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
  let p0 : ActualGaussianFiniteCKAdapter.Parameter
    (ActualFiniteWaveConstraintData.parameterCount N) := (0, 0)
  obtain ⟨_hUC, hX, hPhi, _hFlow, hData, _hRows, _hSpatial, _hGPlane, hCPlane⟩ := hContract
  have hCenter : (p0, (0 : Point)) ∈ Metric.ball (p0, (0 : Point)) r := Metric.mem_ball_self hr
  have hT : Tendsto (fun y : Point => (p0, y)) (𝓝 (0 : Point)) (𝓝 (p0, (0 : Point))) :=
    (show AnalyticAt ℂ (fun y : Point => (p0, y)) 0 from
      analyticAt_const.prod analyticAt_id).continuousAt.tendsto
  have hNear : ∀ᶠ y in 𝓝 (0 : Point), (p0, y) ∈ Metric.ball (p0, (0 : Point)) r :=
    hT.eventually (Metric.ball_mem_nhds (p0, (0 : Point)) hr)
  have hX0 : ∀ k, AnalyticAt ℂ (fun y => X p0 y k) (0 : Point) := by
    have h := (hX (p0, (0 : Point)) hCenter).comp
      (f := fun y : Point => (p0, y)) (analyticAt_const.prod analyticAt_id)
    intro k
    let L : SpatialVector →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) k
    exact (L.analyticAt _).comp (f := fun y : Point => X p0 y) h
  have hp0 : AnalyticAt ℂ (phi p0) (0 : Point) :=
    (hPhi (p0, (0 : Point)) hCenter).comp
      (f := fun y : Point => (p0, y)) (analyticAt_const.prod analyticAt_id)
  obtain ⟨hM, _hRawS, hSigma⟩ := ActualGaussianZeroAmplitudeBackground.selected_seed_zero N
  have hMfun : ActualFiniteWaveConstraintData.Mbar N 0 =
      ActualGaussianZeroAmplitudeBackground.flatGamma := funext hM
  have hSfun : ActualFiniteWaveConstraintData.selectedSigma N 0 =
      ActualGaussianZeroAmplitudeBackground.flatK := funext hSigma
  have hC : ∀ᶠ y in 𝓝 (0 : Point),
      raisedDivL ActualGaussianZeroAmplitudeBackground.flatGamma (X p0) y =
        -raisedDivTensor ActualGaussianZeroAmplitudeBackground.flatGamma
          ActualGaussianZeroAmplitudeBackground.flatK y ∧
      scalarConstraint ActualGaussianZeroAmplitudeBackground.flatGamma
        ActualGaussianZeroAmplitudeBackground.flatK (X p0) (phi p0) 0 y = 0 := by
    filter_upwards [hNear] with y hy
    have hd := hData (p0, y) hy
    simpa only [p0, hMfun, hSfun] using And.intro hd.2.1 hd.2.2.1
  have hP : ∀ᶠ y in 𝓝 (0 : Point), y normalCoordinate = 0 →
      (∀ k, X p0 y k = 0) ∧ phi p0 y = 1 ∧
        (∀ k, spatialPartial 0 (fun z => X p0 z k) y = 0) ∧ spatialPartial 0 (phi p0) y = 0 := by
    filter_upwards [hNear] with y hy
    intro hn
    exact (hCPlane (p0, y) hy hn).2
  have hFlat := zero_slice_of_actual_constraints (X p0) (phi p0) hX0 hp0 hC hP
  have hSliced : Tendsto (fun s : SpatialPoint => (p0, slicePoint 0 s))
      (𝓝 (0 : SpatialPoint)) (𝓝 (p0, (0 : Point))) := by
    have ha : AnalyticAt ℂ (fun s : SpatialPoint => (p0, slicePoint 0 s)) 0 :=
      analyticAt_const.prod
        ((gaussianPointCLM.analyticAt ((0 : ℂ), (0 : SpatialPoint))).comp
          (f := fun s : SpatialPoint => ((0 : ℂ), s)) (analyticAt_const.prod analyticAt_id))
    have hOrigin : slicePoint 0 (0 : SpatialPoint) = (0 : Point) := by
      change gaussianPointCLM 0 = 0
      exact map_zero gaussianPointCLM
    simpa only [hOrigin] using ha.continuousAt.tendsto
  have hDomain : ∀ᶠ s in 𝓝 (0 : SpatialPoint),
      (p0, slicePoint 0 s) ∈ Metric.ball (p0, (0 : Point)) r :=
    hSliced.eventually (Metric.ball_mem_nhds (p0, (0 : Point)) hr)
  obtain ⟨e, he, hBall⟩ := Metric.mem_nhds_iff.mp (hFlat.and hDomain)
  refine ⟨hFlat, min e r, lt_min he hr, min_le_right e r, ?_⟩
  intro s hs
  obtain ⟨hEq, hD⟩ := hBall (Metric.ball_subset_ball (min_le_left e r) hs)
  exact ⟨hD, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩

/-- N-only SAME-family caller. The old209 existence theorem is called ONCE.
All its outputs remain together,plus the derived actual constraint slice. -/
theorem exists_selected_symmetric_evolution_with_zero_constraint_slice (N : Nat) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      SelectedContract N rB VC r VG ∧ ConstraintZeroSlice N VC r := by
  obtain ⟨rB, hrB, VC, r, hr, hrrB, VG, h⟩ :=
    ActualGaussianSelectedSymmetricEvolution.exists_selected_symmetric_gaussian_evolution N 0
  have hContract : SelectedContract N rB VC r VG := h
  exact ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract,
    zero_slice_of_same_selected_contract N rB VC r VG hr hContract⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedZeroAmplitudeConstraint


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedZeroAmplitudeFlow

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConstraintJets
open ActualScalarConstraintNormal ActualGaussianFirstOrderSystem
open ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open ActualGaussianAnalyticEvolution ActualGaussianSymmetricRHS
open ActualGaussianInitialPlaneConstraints DirectionalDerivatives
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem chart_directional {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Fin 4) :
    chartPartial a f x = directional (direction a) f x := by
  have he (z : ℂ) : x + z • direction a = shift x (chartIndex a) z := by
    funext b
    by_cases hb : b = chartIndex a
    · subst b; simp [direction, shift]
    · simp [direction, shift, hb]
  simpa only [he, chartPartial, coordPartial] using!
    line_deriv_eq_directional hf (direction a)

private theorem chart_congr {f g : Point → ℂ} {x : Point}
    (h : f =ᶠ[𝓝 x] g) (a : Fin 4) : chartPartial a f x = chartPartial a g x := by
  have ht : Tendsto (shift x (chartIndex a)) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using
      ((continuous_shift x (chartIndex a)).continuousAt (x := (0 : ℂ))).tendsto
  exact (h.comp_tendsto ht).deriv_eq

private theorem chart_commute {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a b : Fin 4) :
    chartPartial a (chartPartial b f) x = chartPartial b (chartPartial a f) x := by
  have ha : chartPartial a f =ᶠ[𝓝 x] directional (direction a) f :=
    hf.eventually_analyticAt.mono (fun _ hy => chart_directional hy a)
  have hb : chartPartial b f =ᶠ[𝓝 x] directional (direction b) f :=
    hf.eventually_analyticAt.mono (fun _ hy => chart_directional hy b)
  rw [chart_directional (analyticAt_chartPartial hf b) a,
    chart_directional (analyticAt_chartPartial hf a) b]
  unfold directional
  rw [hb.fderiv_eq (𝕜 := ℂ), ha.fderiv_eq (𝕜 := ℂ)]
  exact directional_commute hf _ _

/-- Recover ALL original45 rows from the SAME holonomic evolution. Pdot is
derived from mixed actual derivatives and the NEAR gamma time equation. -/
theorem evolution_original_equation (q : Nat) (Lambda0 : ℂ)
    (G0 K0 : Parameter q → SpatialField) (U : CoefficientBase (Parameter q) → State)
    (r : ℝ) (hFlow : EvolutionFamily q Lambda0 G0 K0 U r)
    (v : CoefficientBase (Parameter q))
    (hv : v ∈ Metric.ball (((0 : Fin q → ℂ), Lambda0), (0 : Point)) r) :
    ActualGaussianFirstOrderSystem.Equation v.1.2 (fun y => U (v.1, y)) v.2 := by
  let g := recoveredGamma U v.1
  let K := recoveredK U v.1
  have hFixed := ActualGaussianSymmetricEvolution.fixed_parameter_near hv
  have hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) v.2 :=
    ActualGaussianSymmetricEvolution.entry_fixed U v (hFlow.1 v hv) (.inl (0 : Fin 2))
  have hk : ∀ i j, AnalyticAt ℂ (fun y => K y i j) v.2 :=
    ActualGaussianSymmetricEvolution.entry_fixed U v (hFlow.1 v hv) (.inl (1 : Fin 2))
  have hAt := hFlow.2.2.2.1 v hv
  have hState : (fun y => U (v.1, y)) =ᶠ[𝓝 v.2] actualState g K := by
    filter_upwards [hFixed] with y hy
    exact (hFlow.2.2.2.1 (v.1, y) hy).2.1
  have hP (a i j : SpatialIndex) :
      chartPartial 0 (fun y => spatialFirst g y a.succ i j) v.2 =
        2 * chartPartial a.succ (fun y => K y i j) v.2 := by
    have hTime : (fun y => chartPartial 0 (fun z => g z i j) y) =ᶠ[𝓝 v.2]
        (fun y => 2 * K y i j) := by
      filter_upwards [hFixed] with y hy
      exact (hFlow.2.2.2.1 (v.1, y) hy).2.2.2.1 i j
    change chartPartial 0 (chartPartial a.succ (fun y => g y i j)) v.2 = _
    rw [chart_commute (hg i j) 0 a.succ, chart_congr hTime a.succ]
    exact WaveMetricGeometry.coordPartial_const_mul 2 _ v.2 (chartIndex a.succ)
  have hLift : ActualGaussianFirstOrderSystem.Equation v.1.2 (actualState g K) v.2 := by
    apply (actual_equation_iff g K v.1.2 v.2 hg hk hAt.1).mpr
    refine ⟨hAt.2.2.2.1, ?_, hP⟩
    intro i j
    have hG : actualState g K v.2 (.inl (0 : Fin 2)) = g v.2 := rfl
    have hK : actualState g K v.2 (.inl (1 : Fin 2)) = K v.2 := rfl
    simpa only [traceK, squareK, hG, hK] using
      hAt.2.2.2.2 i j
  change fderiv ℂ (fun y => U (v.1, y)) v.2 (direction 0) =
    ActualGaussianFirstOrderSystem.rhs v.1.2 (U v)
      (fun a => fderiv ℂ (fun y => U (v.1, y)) v.2 (direction a.succ))
  rw [hState.fderiv_eq (𝕜 := ℂ), hState.eq_of_nhds]
  exact hLift

/-- A derivative ALONG the time0 spatial slice. FullPoint germ equality is
not claimed. The slicePoint_spatial_shift identity supplies the actual line. -/
private theorem slice_partial_const {f : Point → ℂ} {s : SpatialPoint} {c : ℂ}
    (h : (fun z => f (slicePoint 0 z)) =ᶠ[𝓝 s] (fun _ => c)) (a : SpatialIndex) :
    spatialPartial a f (slicePoint 0 s) = 0 := by
  let L : ℂ → SpatialPoint := fun t j => s j + if j = a then t else 0
  have hL : Tendsto L (𝓝 (0 : ℂ)) (𝓝 s) := by
    have hCont : Continuous L := by
      apply continuous_pi
      intro j
      by_cases hj : j = a
      · have hc : Continuous (fun t : ℂ => s j + t) := continuous_const.add continuous_id
        simpa only [L, hj, ite_true] using hc
      · have hc : Continuous (fun _t : ℂ => s j) := continuous_const
        simpa only [L, ite_eq_right hj, add_zero] using hc
    have hz : L 0 = s := by funext j; simp [L]
    simpa only [hz] using (hCont.continuousAt (x := (0 : ℂ))).tendsto
  have hLine := h.comp_tendsto hL
  have he : (fun t : ℂ => f (shift (slicePoint 0 s) (chartIndex a.succ) t)) =ᶠ[𝓝 0]
      (fun _ => c) := by
    filter_upwards [hLine] with t ht
    change f (slicePoint 0 (L t)) = c at ht
    simpa only [L, slicePoint_spatial_shift] using ht
  exact he.deriv_eq.trans (deriv_const 0 c)

/-- Actual initial matrices and actual45 initial state,ONLY on the whole
Gaussian-time0 spatial germ at amplitude=Lambda=0. No wholePoint flatness. -/
def InitialFlatSlice (N : Nat)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) : Prop :=
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 0 VC
  let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
  let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
  let p0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N) := (0, 0)
  let G0 : SpatialField := fun y i j => phi p0 y ^ 4 * ActualFiniteWaveConstraintData.Mbar N 0 y i j
  let K0 : SpatialField := fun y i j => (phi p0 y ^ 2)⁻¹ *
    (ActualFiniteWaveConstraintData.selectedSigma N 0 y i j +
      conformalKilling (ActualFiniteWaveConstraintData.Mbar N 0) (X p0) y i j)
  let UG := actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
  ((fun s : SpatialPoint => (G0 (slicePoint 0 s), K0 (slicePoint 0 s))) =ᶠ[𝓝 0]
    (fun _ => ((1 : SpatialMatrix), (0 : SpatialMatrix)))) ∧
  ((fun s : SpatialPoint => UG (p0, slicePoint 0 s)) =ᶠ[𝓝 0]
    (fun s => actualState ActualGaussianZeroAmplitudeBackground.flatGamma
      ActualGaussianZeroAmplitudeBackground.flatK (slicePoint 0 s)))

private theorem attach_initial_flat (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    ActualGaussianSelectedZeroAmplitudeConstraint.ConstraintZeroSlice N VC r ∧
      InitialFlatSlice N VC VG := by
  have hZero := ActualGaussianSelectedZeroAmplitudeConstraint.zero_slice_of_same_selected_contract
    N rB VC r VG hr hContract
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let UC := ActualConstraintJointLambdaSolution.jointState q 0 0 VC
  let X := ActualConstraintFirstOrderIntegrability.recoveredX UC
  let phi := ActualConstraintFirstOrderIntegrability.recoveredPhi UC
  let p0 : Parameter q := (0, 0)
  let G0 : SpatialField := fun y i j => phi p0 y ^ 4 * ActualFiniteWaveConstraintData.Mbar N 0 y i j
  let K0 : SpatialField := fun y i j => (phi p0 y ^ 2)⁻¹ *
    (ActualFiniteWaveConstraintData.selectedSigma N 0 y i j +
      conformalKilling (ActualFiniteWaveConstraintData.Mbar N 0) (X p0) y i j)
  let UG := actualFamily q 0 VG
  obtain ⟨hUC, hX, hPhi, hFlow, hData, hRows, hSpatial, hProfile, hPlane⟩ := hContract
  have hXP : (fun s : SpatialPoint => (X p0 (slicePoint 0 s), phi p0 (slicePoint 0 s))) =ᶠ[𝓝 0]
      (fun _ => ((0 : SpatialVector), (1 : ℂ))) := hZero.1
  obtain ⟨hM, _hRaw, hSigma⟩ := ActualGaussianZeroAmplitudeBackground.selected_seed_zero N
  have hMatrices : (fun s : SpatialPoint => (G0 (slicePoint 0 s), K0 (slicePoint 0 s))) =ᶠ[𝓝 0]
      (fun _ => ((1 : SpatialMatrix), (0 : SpatialMatrix))) := by
    filter_upwards [hXP, hXP.eventuallyEq_nhds] with s hs hNear
    have hXs : X p0 (slicePoint 0 s) = 0 := congrArg Prod.fst hs
    have hps : phi p0 (slicePoint 0 s) = 1 := congrArg Prod.snd hs
    have hDX (a k : SpatialIndex) : spatialPartial a (fun y => X p0 y k) (slicePoint 0 s) = 0 :=
      slice_partial_const (hNear.mono (fun z hz => congrFun (congrArg Prod.fst hz) k)) a
    have hLower (a j : SpatialIndex) : spatialPartial a
        (fun y => lowerField (ActualFiniteWaveConstraintData.Mbar N 0) (X p0) y j)
          (slicePoint 0 s) = 0 := by
      apply slice_partial_const
        (f := fun y => lowerField (ActualFiniteWaveConstraintData.Mbar N 0) (X p0) y j)
        (c := (0 : ℂ)) (s := s) (a := a)
      filter_upwards [hNear] with z hz
      have hXz : X p0 (slicePoint 0 z) = (0 : SpatialVector) := congrArg Prod.fst hz
      simp only [lowerField, hXz, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hLowerValue (j : SpatialIndex) :
        lowerField (ActualFiniteWaveConstraintData.Mbar N 0) (X p0) (slicePoint 0 s) j = 0 := by
      simp only [lowerField, hXs, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hCov (i j : SpatialIndex) :
        covariantLower (ActualFiniteWaveConstraintData.Mbar N 0)
          (lowerField (ActualFiniteWaveConstraintData.Mbar N 0) (X p0)) (slicePoint 0 s) i j = 0 := by
      change spatialPartial i
          (fun y => lowerField (ActualFiniteWaveConstraintData.Mbar N 0) (X p0) y j)
          (slicePoint 0 s) -
        (∑ k, connection3 (ActualFiniteWaveConstraintData.Mbar N 0) (slicePoint 0 s) i j k *
          lowerField (ActualFiniteWaveConstraintData.Mbar N 0) (X p0) (slicePoint 0 s) k) = 0
      simp only [hLower, hLowerValue, mul_zero, Finset.sum_const_zero, sub_zero]
    have hL (i j : SpatialIndex) :
        conformalKilling (ActualFiniteWaveConstraintData.Mbar N 0) (X p0) (slicePoint 0 s) i j = 0 := by
      simp [conformalKilling, hCov, divergenceUpper, hDX, hXs]
    apply Prod.ext
    · funext i j
      simp only [G0, hps, one_pow, one_mul, hM]
    · funext i j
      simp only [K0, hps, one_pow, inv_one, hSigma, Matrix.zero_apply, hL, add_zero, mul_zero]
  have hDomain : ∀ᶠ s in 𝓝 (0 : SpatialPoint),
      (p0, slicePoint 0 s) ∈ Metric.ball (p0, (0 : Point)) r := by
    obtain ⟨e, he, _her, hBall⟩ := hZero.2
    filter_upwards [Metric.ball_mem_nhds (0 : SpatialPoint) he] with s hs
    exact (hBall s hs).1
  refine ⟨hZero, hMatrices, ?_⟩
  filter_upwards [hMatrices, hMatrices.eventuallyEq_nhds, hDomain] with s hs hNear hDom
  rw [hProfile (p0, slicePoint 0 s) hDom (slicePoint_time 0 s)]
  funext row i j
  cases row with
  | inl b =>
    refine Fin.cases ?_ (fun _ => ?_) b
    · exact congrFun (congrFun (congrArg Prod.fst hs) i) j
    · exact congrFun (congrFun (congrArg Prod.snd hs) i) j
  | inr a =>
    have hd := slice_partial_const (f := fun y => G0 y i j)
      (c := (1 : SpatialMatrix) i j) (s := s)
      (hNear.mono (fun z hz => congrFun (congrFun (congrArg Prod.fst hz) i) j)) a
    simpa only [actualState, spatialFirst, spatialPartial,
      ActualGaussianZeroAmplitudeBackground.flatGamma, chartPartial, coordPartial,
      deriv_const] using hd

/-- N-only SAME selected Einstein family at Lambda0=0,with derived original
45-row PDE and actual initial spatial flat germ attached. This is explicitly
NOT the final wholePoint Minkowski-background uniqueness theorem. -/
theorem exists_same_selected_einstein_with_initial_flat_slice (N : Nat) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG ∧
      ActualGaussianSelectedZeroAmplitudeConstraint.ConstraintZeroSlice N VC r ∧
      InitialFlatSlice N VC VG ∧
      (let UG := actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
       let c : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) := ((0, 0), 0)
       (∀ v ∈ Metric.ball c r,
         ActualGaussianFirstOrderSystem.Equation v.1.2 (fun y => UG (v.1, y)) v.2) ∧
       ActualGaussianSelectedInitialResiduals.InitialResidualsOnPlane
         (ActualFiniteWaveConstraintData.parameterCount N) 0 UG r ∧
       (∀ v ∈ Metric.ball c r,
         hamiltonian (recoveredGamma UG v.1) v.1.2 v.2 = 0 ∧
           ∀ i, momentum (recoveredGamma UG v.1) v.2 i = 0) ∧
       ∀ v ∈ Metric.ball c r, ∀ a b : Index,
         WaveMetricGeometry.ricci
           (GaussianCoordinateResidual.metric (recoveredGamma UG v.1))
           (inverse (recoveredGamma UG v.1)) v.2 a b =
           v.1.2 * GaussianCoordinateResidual.metric (recoveredGamma UG v.1) v.2 a b) := by
  obtain ⟨rB, hrB, VC, r, hr, hrrB, VG,
      hUC, hX, hPhi, hFlow, hData, hRows, hSpatial, hProfile, hPlane, hInitial, hHM, hEinstein⟩ :=
    ActualGaussianSelectedEinstein.exists_selected_joint_actual_einstein N 0
  have hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG :=
    ⟨hUC, hX, hPhi, hFlow, hData, hRows, hSpatial, hProfile, hPlane⟩
  obtain ⟨hZero, hFlat⟩ := attach_initial_flat N rB VC r VG hr hContract
  refine ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, hZero, hFlat, ?_, hInitial, hHM, hEinstein⟩
  intro v hv
  exact evolution_original_equation _ 0 _ _ _ r hFlow v hv

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedZeroAmplitudeFlow


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianFlatInitializedUniqueness

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open GaussianSpatialEvolution ActualConstraintPrincipal ActualConstraintJets
open ActualScalarConstraintNormal ActualGaussianFirstOrderSystem
open ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open ActualGaussianAnalyticEvolution ActualGaussianSymmetricRHS
open ActualGaussianInitialPlaneConstraints CKMajorizedSeriesAnalyticReconstruction
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private abbrev Native := Fin (1 + 0 + 3) → ℂ
private abbrev FlatSource := ActualQuasilinearInitialProfile.Source 0 3 45

private def pointCLM : Native →L[ℂ] Point :=
  ContinuousLinearMap.pi (fun b : Index => Fin.cases
    (ContinuousLinearMap.proj (ActualQuasilinearInitialProfile.normalIndex 0 3))
    (fun a : SpatialIndex => ContinuousLinearMap.proj
      (ActualQuasilinearInitialProfile.tangentIndex 0 3 a)) (chartIndex.symm b))

private def pointInverseCLM : Point →L[ℂ] Native :=
  ContinuousLinearMap.pi (fun j => match jointIndexEquiv 0 3 j with
    | none => ContinuousLinearMap.proj (chartIndex 0)
    | some (.inl z) => Fin.elim0 z
    | some (.inr a) => ContinuousLinearMap.proj (chartIndex a.succ))

private theorem point_time (x : Native) :
    pointCLM x (chartIndex 0) = x (ActualQuasilinearInitialProfile.normalIndex 0 3) := by
  simp [pointCLM]

private theorem point_spatial (x : Native) (a : SpatialIndex) :
    pointCLM x (chartIndex a.succ) = x (ActualQuasilinearInitialProfile.tangentIndex 0 3 a) := by
  simp [pointCLM]

private theorem point_inverse_point (x : Native) : pointInverseCLM (pointCLM x) = x := by
  funext j
  obtain ⟨b, rfl⟩ := (jointIndexEquiv 0 3).symm.surjective j
  cases b with
  | none => simp [pointInverseCLM, point_time, ActualQuasilinearInitialProfile.normalIndex]
  | some b =>
    cases b with
    | inl z => exact Fin.elim0 z
    | inr a => simp [pointInverseCLM, point_spatial, ActualQuasilinearInitialProfile.tangentIndex]

private theorem point_point_inverse (x : Point) : pointCLM (pointInverseCLM x) = x := by
  funext b
  obtain ⟨a, rfl⟩ := chartIndex.surjective b
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [point_time, pointInverseCLM, ActualQuasilinearInitialProfile.normalIndex]
  · simp [point_spatial, pointInverseCLM, ActualQuasilinearInitialProfile.tangentIndex]

private theorem point_normal :
    pointCLM (Pi.single (ActualQuasilinearInitialProfile.normalIndex 0 3) (1 : ℂ)) = direction 0 := by
  classical
  funext b
  obtain ⟨a, rfl⟩ := chartIndex.surjective b
  refine Fin.cases ?_ (fun a => ?_) a <;>
    simp [point_time, point_spatial, direction,
      ActualQuasilinearInitialProfile.normalIndex, ActualQuasilinearInitialProfile.tangentIndex,
      (jointIndexEquiv 0 3).symm.injective.eq_iff, chartIndex.injective.eq_iff]

private theorem point_tangent (a : SpatialIndex) :
    pointCLM (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 3 a) (1 : ℂ)) =
      direction a.succ := by
  classical
  funext b
  obtain ⟨c, rfl⟩ := chartIndex.surjective b
  refine Fin.cases ?_ (fun c => ?_) c <;>
    simp [point_time, point_spatial, direction, Pi.single_apply,
      ActualQuasilinearInitialProfile.normalIndex, ActualQuasilinearInitialProfile.tangentIndex,
      (jointIndexEquiv 0 3).symm.injective.eq_iff, chartIndex.injective.eq_iff]

private def sourceLift : FlatSource →L[ℂ] ActualGaussianFiniteCKAdapter.Source 0 :=
  ActualGaussianZeroAmplitudeBackground.zeroParameterSourceCLM 1 3 45

private def F0 (i : Fin 45) (s : FlatSource) : ℂ := nativeF0 0 0 i (sourceLift s)
private def A (i j : Fin 45) (a : SpatialIndex) (s : FlatSource) : ℂ :=
  nativeA 0 i j a (sourceLift s)

private def nativeField (U : Point → State) (i : Fin 45) (x : Native) : ℂ :=
  stateIsometry (U (pointCLM x)) i

private theorem source_lambda (s : FlatSource) : sourceLambdaCLM 0 (sourceLift s) = 0 := by
  simp [sourceLambdaCLM, sourceLift,
    ActualGaussianZeroAmplitudeBackground.zeroParameterSourceCLM]

private theorem source_state (U : Point → State) (x : Native) :
    sourceStateCLM 0 (sourceLift
      (CKActualQuasilinearPDEGerm.sourceTuple 0 3 45 (nativeField U) x)) = U (pointCLM x) := by
  change stateIsometry.symm (stateIsometry (U (pointCLM x))) = U (pointCLM x)
  exact stateIsometry.symm_apply_apply _

private def flatState : State := actualState
  ActualGaussianZeroAmplitudeBackground.flatGamma ActualGaussianZeroAmplitudeBackground.flatK 0

private theorem flat_state_all (x : Point) :
    actualState ActualGaussianZeroAmplitudeBackground.flatGamma
      ActualGaussianZeroAmplitudeBackground.flatK x = flatState := by
  funext row i j
  cases row with
  | inl b => rfl
  | inr a => simp [flatState, actualState, spatialFirst,
      ActualGaussianZeroAmplitudeBackground.flatGamma, chartPartial, coordPartial]

private def b (i : Fin 45) (_x : Native) : ℂ := stateIsometry flatState i

private def sourceCenter : FlatSource := CKActualQuasilinearPDEGerm.sourceTuple 0 3 45
  (ActualQuasilinearInitialProfile.extension 0 3 45 b) 0

private theorem source_center_state : sourceStateCLM 0 (sourceLift sourceCenter) = flatState := by
  change stateIsometry.symm (stateIsometry flatState) = flatState
  exact stateIsometry.symm_apply_apply _

private theorem coefficients_analytic :
    (∀ i, AnalyticAt ℂ (F0 i) sourceCenter) ∧
      ∀ i j a, AnalyticAt ℂ (A i j a) sourceCenter := by
  have hd : ((sourceStateCLM 0 (sourceLift sourceCenter)) (.inl (0 : Fin 2))).det ≠ 0 := by
    rw [source_center_state]
    change (1 : SpatialMatrix).det ≠ 0
    simp
  obtain ⟨hF, hA⟩ := analyticAt_native_coefficients 0 0 (sourceLift sourceCenter) hd
  exact ⟨fun i => (hF i).comp (f := sourceLift) (sourceLift.analyticAt sourceCenter),
    fun i j a => (hA i j a).comp (f := sourceLift) (sourceLift.analyticAt sourceCenter)⟩

private theorem native_analytic (U : Point → State) (hU : AnalyticAt ℂ U 0) (i : Fin 45) :
    AnalyticAt ℂ (nativeField U i) 0 := by
  let E : State →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap
  have hAt : AnalyticAt ℂ U (pointCLM 0) := by simpa only [map_zero] using hU
  have h := ((E.analyticAt _).comp (f := U) hAt).comp
    (f := pointCLM) (pointCLM.analyticAt 0)
  simpa only [nativeField, E, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply] using! h

private theorem native_derivative (U : Point → State) (x : Native)
    (hU : AnalyticAt ℂ U (pointCLM x)) (i : Fin 45) (e : Native) :
    fderiv ℂ (nativeField U i) x e =
      stateIsometry (fderiv ℂ U (pointCLM x) (pointCLM e)) i := by
  let E : State →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap
  have hc : HasFDerivAt (fun y => U (pointCLM y))
      ((fderiv ℂ U (pointCLM x)).comp pointCLM) x :=
    hU.differentiableAt.hasFDerivAt.comp x pointCLM.hasFDerivAt
  have h : HasFDerivAt (nativeField U i)
      (E.comp ((fderiv ℂ U (pointCLM x)).comp pointCLM)) x := by
    simpa only [nativeField, E, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply] using! E.hasFDerivAt.comp x hc
  calc
    fderiv ℂ (nativeField U i) x e =
        (E.comp ((fderiv ℂ U (pointCLM x)).comp pointCLM)) e :=
      congrArg (fun D : Native →L[ℂ] ℂ => D e) h.fderiv
    _ = stateIsometry (fderiv ℂ U (pointCLM x) (pointCLM e)) i := rfl

private theorem native_equation (U : Point → State) (x : Native)
    (hU : AnalyticAt ℂ U (pointCLM x))
    (hEq : ActualGaussianFirstOrderSystem.Equation 0 U (pointCLM x)) :
    ActualQuasilinearInitialProfile.Equation 0 3 45 F0 A (nativeField U) x := by
  let W : FiniteGradient := fun a j => fderiv ℂ (nativeField U j) x
    (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 3 a) (1 : ℂ))
  have hW : decodeGradientCLM W = actualGradient U (pointCLM x) := by
    funext a
    apply stateIsometry.injective
    funext j
    change stateIsometry (stateIsometry.symm (W a)) j =
      stateIsometry (actualGradient U (pointCLM x) a) j
    rw [stateIsometry.apply_symm_apply]
    change fderiv ℂ (nativeField U j) x
      (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 3 a) (1 : ℂ)) = _
    rw [native_derivative U x hU, point_tangent]
    rfl
  have hR (i : Fin 45) :
      stateIsometry (ActualGaussianFirstOrderSystem.rhs 0 (U (pointCLM x))
        (actualGradient U (pointCLM x))) i =
      F0 i (CKActualQuasilinearPDEGerm.sourceTuple 0 3 45 (nativeField U) x) +
        ∑ j : Fin 45, ∑ a : SpatialIndex,
          A i j a (CKActualQuasilinearPDEGerm.sourceTuple 0 3 45 (nativeField U) x) * W a j := by
    rw [ActualGaussianFirstOrderSystem.rhs, map_add]
    change stateIsometry (rhs0 0 (U (pointCLM x))) i +
      stateIsometry (highestCLM (U (pointCLM x)) (actualGradient U (pointCLM x))) i = _
    rw [← hW, highest_columns]
    simp only [F0, A, nativeF0, nativeA, source_state, source_lambda, zero_add]
  change fderiv ℂ U (pointCLM x) (direction 0) =
    ActualGaussianFirstOrderSystem.rhs 0 (U (pointCLM x)) (actualGradient U (pointCLM x)) at hEq
  intro i
  change fderiv ℂ (nativeField U i) x
    (Pi.single (ActualQuasilinearInitialProfile.normalIndex 0 3) (1 : ℂ)) = _
  rw [native_derivative U x hU, point_normal, hEq, hR]

/-- Actual flat45 initial data determine the SAME analytic actual Gaussian
state as a wholePoint germ. The nonzero flat source center is constructed
inside; no coefficient/derivative identity or wholePoint flatness is supplied. -/
theorem flat_initial_actual_germ_unique (U : Point → State)
    (hU : AnalyticAt ℂ U 0)
    (hPlane : ∀ᶠ x in 𝓝 (0 : Point), x (chartIndex 0) = 0 →
      U x = actualState ActualGaussianZeroAmplitudeBackground.flatGamma
        ActualGaussianZeroAmplitudeBackground.flatK x)
    (hEquation : ∀ᶠ x in 𝓝 (0 : Point), ActualGaussianFirstOrderSystem.Equation 0 U x) :
    U =ᶠ[𝓝 0] actualState ActualGaussianZeroAmplitudeBackground.flatGamma
      ActualGaussianZeroAmplitudeBackground.flatK := by
  have hT : Tendsto pointCLM (𝓝 (0 : Native)) (𝓝 (0 : Point)) := by
    simpa only [map_zero] using pointCLM.continuous.tendsto 0
  have hInitial (i : Fin 45) : ∀ᶠ x in 𝓝 (0 : Native),
      x (ActualQuasilinearInitialProfile.normalIndex 0 3) = 0 → nativeField U i x = b i x := by
    filter_upwards [hT.eventually hPlane] with x hx
    intro hn
    have he := hx ((point_time x).trans hn)
    have h := congrArg (fun S : State => stateIsometry S i) he
    simpa only [nativeField, b, flat_state_all] using h
  have hNativeEq : ∀ᶠ x in 𝓝 (0 : Native),
      ActualQuasilinearInitialProfile.Equation 0 3 45 F0 A (nativeField U) x := by
    filter_upwards [hT.eventually hEquation, hT.eventually hU.eventually_analyticAt]
      with x he ha
    exact native_equation U x ha he
  have hFlatFun : actualState ActualGaussianZeroAmplitudeBackground.flatGamma
      ActualGaussianZeroAmplitudeBackground.flatK = (fun _ : Point => flatState) :=
    funext flat_state_all
  have hFlatEq : ∀ᶠ x in 𝓝 (0 : Native),
      ActualQuasilinearInitialProfile.Equation 0 3 45 F0 A b x := by
    apply Filter.Eventually.of_forall
    intro x
    have he := ActualGaussianZeroAmplitudeBackground.flat_gaussian_equation (pointCLM x)
    rw [hFlatFun] at he
    have hFields : nativeField (fun _ : Point => flatState) = b := by funext i y; rfl
    simpa only [hFields] using
      native_equation (fun _ : Point => flatState) x analyticAt_const he
  have hUnique := ActualQuasilinearInitialProfileUniqueness.initialized_analytic_germ_unique
    0 3 45 b F0 A (fun _ => analyticAt_const)
    coefficients_analytic.1 coefficients_analytic.2 (nativeField U) b
    (native_analytic U hU) (fun _ => analyticAt_const) hInitial
    (fun _ => Filter.Eventually.of_forall (fun _ _ => rfl)) hNativeEq hFlatEq
  have hI : Tendsto pointInverseCLM (𝓝 (0 : Point)) (𝓝 (0 : Native)) := by
    simpa only [map_zero] using pointInverseCLM.continuous.tendsto 0
  filter_upwards [hUnique.comp_tendsto hI] with x hx
  apply stateIsometry.injective
  funext i
  simpa only [Function.comp_apply, nativeField, b, point_point_inverse, flat_state_all] using congrFun hx i

private def spatialCLM : Point →L[ℂ] SpatialPoint :=
  ContinuousLinearMap.pi (fun a => ContinuousLinearMap.proj (chartIndex a.succ))

private theorem slice_spatial_inverse (x : Point) (hx : x (chartIndex 0) = 0) :
    slicePoint 0 (spatialCLM x) = x := by
  funext b
  obtain ⟨a, rfl⟩ := chartIndex.surjective b
  refine Fin.cases ?_ (fun a => ?_) a
  · exact (slicePoint_time 0 _).trans hx.symm
  · simp [slicePoint_spatial, spatialCLM]

/-- The SAME VG is flat on a wholePoint germ and a positive original Pi
ball,at amplitude=Lambda=0 ONLY. Metric and ordinary inverse are explicit. -/
def WholePointFlatBackground (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (r : ℝ) : Prop :=
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let p0 : Parameter q := (0, 0)
  let UG := actualFamily q 0 VG
  ((fun x : Point => UG (p0, x)) =ᶠ[𝓝 0]
    actualState ActualGaussianZeroAmplitudeBackground.flatGamma
      ActualGaussianZeroAmplitudeBackground.flatK) ∧
  ∃ e : ℝ, 0 < e ∧ e ≤ r ∧ ∀ x ∈ Metric.ball (0 : Point) e,
    (p0, x) ∈ Metric.ball (p0, (0 : Point)) r ∧
    UG (p0, x) = actualState ActualGaussianZeroAmplitudeBackground.flatGamma
      ActualGaussianZeroAmplitudeBackground.flatK x ∧
    recoveredGamma UG p0 x = (1 : SpatialMatrix) ∧ recoveredK UG p0 x = 0 ∧
    GaussianCoordinateResidual.metric (recoveredGamma UG p0) x =
      GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma x ∧
    inverse (recoveredGamma UG p0) x = inverse ActualGaussianZeroAmplitudeBackground.flatGamma x

/-- Attach wholePoint background to ANY SAME selected VC/VG with the
already-derived initial slice. No new solution is selected. The PDE is
recovered from EvolutionFamily,not supplied as an independent witness. -/
theorem whole_point_flat_of_same_selected_contract (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (hFlat : ActualGaussianSelectedZeroAmplitudeFlow.InitialFlatSlice N VC VG) :
    WholePointFlatBackground N VG r := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let p0 : Parameter q := (0, 0)
  let UG := actualFamily q 0 VG
  have hc : (p0, (0 : Point)) ∈ Metric.ball (p0, (0 : Point)) r := Metric.mem_ball_self hr
  obtain ⟨_hUC, _hX, _hPhi, hFlow, _hData, _hRows, _hSpatial, _hProfile, _hPlane⟩ := hContract
  have hFixed : ∀ᶠ y in 𝓝 (0 : Point), (p0, y) ∈ Metric.ball (p0, (0 : Point)) r :=
    ActualGaussianSymmetricEvolution.fixed_parameter_near hc
  have hU : AnalyticAt ℂ (fun x : Point => UG (p0, x)) 0 :=
    (hFlow.1 (p0, (0 : Point)) hc).comp
      (f := fun x : Point => (p0, x)) (analyticAt_const.prod analyticAt_id)
  have hEquation : ∀ᶠ x in 𝓝 (0 : Point),
      ActualGaussianFirstOrderSystem.Equation 0 (fun y => UG (p0, y)) x := by
    filter_upwards [hFixed] with x hx
    exact ActualGaussianSelectedZeroAmplitudeFlow.evolution_original_equation
      q 0 _ _ UG r hFlow (p0, x) hx
  have hSpatial : (fun s : SpatialPoint => UG (p0, slicePoint 0 s)) =ᶠ[𝓝 0]
      (fun s => actualState ActualGaussianZeroAmplitudeBackground.flatGamma
        ActualGaussianZeroAmplitudeBackground.flatK (slicePoint 0 s)) := hFlat.2
  have hS : Tendsto spatialCLM (𝓝 (0 : Point)) (𝓝 (0 : SpatialPoint)) := by
    simpa only [map_zero] using spatialCLM.continuous.tendsto 0
  have hPlane : ∀ᶠ x in 𝓝 (0 : Point), x (chartIndex 0) = 0 →
      UG (p0, x) = actualState ActualGaussianZeroAmplitudeBackground.flatGamma
        ActualGaussianZeroAmplitudeBackground.flatK x := by
    filter_upwards [hSpatial.comp_tendsto hS] with x hx
    intro ht
    simpa only [Function.comp_apply, slice_spatial_inverse x ht] using hx
  have hWhole := flat_initial_actual_germ_unique (fun x => UG (p0, x)) hU hPlane hEquation
  obtain ⟨e, he, hBall⟩ := Metric.mem_nhds_iff.mp (hWhole.and hFixed)
  refine ⟨hWhole, min e r, lt_min he hr, min_le_right e r, ?_⟩
  intro x hx
  obtain ⟨hState, hDomain⟩ := hBall (Metric.ball_subset_ball (min_le_left e r) hx)
  have hG : recoveredGamma UG p0 x = (1 : SpatialMatrix) :=
    congrArg (fun S : State => S (.inl (0 : Fin 2))) hState
  have hK : recoveredK UG p0 x = (0 : SpatialMatrix) :=
    congrArg (fun S : State => S (.inl (1 : Fin 2))) hState
  refine ⟨hDomain, hState, hG, hK, ?_, ?_⟩
  · funext a b
    exact congrArg (fun M : SpatialMatrix => blockMetric M (chartIndex.symm a) (chartIndex.symm b)) hG
  · funext a b
    exact congrArg (fun M : SpatialMatrix => blockMetric M⁻¹ (chartIndex.symm a) (chartIndex.symm b)) hG

/-- N-only SAME VC/VG joint Einstein family together with its wholePoint
zero-amplitude/Lambda0=0 auxiliary Minkowski background. All previous
selected conclusions remain in the same conjunction;one existence choice. -/
theorem exists_same_selected_einstein_with_flat_background (N : Nat) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG ∧
      ActualGaussianSelectedZeroAmplitudeConstraint.ConstraintZeroSlice N VC r ∧
      ActualGaussianSelectedZeroAmplitudeFlow.InitialFlatSlice N VC VG ∧
      (let UG := actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
       let c : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) := ((0, 0), 0)
       (∀ v ∈ Metric.ball c r,
         ActualGaussianFirstOrderSystem.Equation v.1.2 (fun y => UG (v.1, y)) v.2) ∧
       ActualGaussianSelectedInitialResiduals.InitialResidualsOnPlane
         (ActualFiniteWaveConstraintData.parameterCount N) 0 UG r ∧
       (∀ v ∈ Metric.ball c r,
         hamiltonian (recoveredGamma UG v.1) v.1.2 v.2 = 0 ∧
           ∀ i, momentum (recoveredGamma UG v.1) v.2 i = 0) ∧
       ∀ v ∈ Metric.ball c r, ∀ a b : Index,
         WaveMetricGeometry.ricci
           (GaussianCoordinateResidual.metric (recoveredGamma UG v.1))
           (inverse (recoveredGamma UG v.1)) v.2 a b =
           v.1.2 * GaussianCoordinateResidual.metric (recoveredGamma UG v.1) v.2 a b) ∧
      WholePointFlatBackground N VG r := by
  obtain ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, hZero, hInitial, hRest⟩ :=
    ActualGaussianSelectedZeroAmplitudeFlow.exists_same_selected_einstein_with_initial_flat_slice N
  exact ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, hZero, hInitial, hRest,
    whole_point_flat_of_same_selected_contract N rB VC r VG hr hContract hInitial⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianFlatInitializedUniqueness


namespace ProjectiveTwistorEinsteinGerms.ActualTTSeedConstraintForcing

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualTTConstraintSeed TTScalarCurvatureVariation
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem partial_sum {I : Type*} [Fintype I] {F : I → Point → ℂ} {x : Point}
    (hF : ∀ k, AnalyticAt ℂ (F k) x) (a : SpatialIndex) :
    spatialPartial a (fun y => ∑ k, F k y) x = ∑ k, spatialPartial a (F k) x := by
  have hd (k : I) : HasDerivAt (fun t : ℂ => F k (shift x (chartIndex a.succ) t))
      (spatialPartial a (F k) x) 0 := by
    have ha : AnalyticAt ℂ (F k) (shift x (chartIndex a.succ) 0) := by
      simpa only [shift_zero] using hF k
    exact (ha.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex a.succ))).differentiableAt.hasDerivAt
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hd k)).deriv

private theorem bVariation_divergence (N : ℕ) (w : Parameters N) (x : Point) (j : SpatialIndex) :
    (∑ i : SpatialIndex, spatialPartial i (fun y => bVariation N w y i j) x) = 0 := by
  have hi (i : SpatialIndex) : spatialPartial i (fun y => bVariation N w y i j) x =
      ∑ nu, w nu * spatialPartial i (fun y => B N nu y i j) x := by
    unfold bVariation
    rw [partial_sum (fun nu => analyticAt_const.fun_mul (analyticAt_B N nu x i j)) i]
    apply Finset.sum_congr rfl
    intro nu _
    exact WaveMetricGeometry.coordPartial_const_mul (w nu) (fun y : Point => B N nu y i j)
      x (chartIndex i.succ)
  simp_rw [hi]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ActualTTConstraintSeed.B_complex_divergence,
    mul_zero, Finset.sum_const_zero]

private theorem sigma_line_analytic (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : ℂ × Point => Sigma N (amplitudeLine N w v.1) v.2 i j) (0, x) := by
  have hLine : AnalyticAt ℂ
      (fun v : ℂ × Point => (amplitudeLine N w v.1, v.2)) (0, x) := by
    apply AnalyticAt.prod
    · apply AnalyticAt.pi
      intro nu
      change AnalyticAt ℂ (fun v : ℂ × Point => v.1 * w nu) (0, x)
      have hFst : AnalyticAt ℂ (fun v : ℂ × Point => v.1) (0, x) := analyticAt_fst
      have hConst : AnalyticAt ℂ (fun _v : ℂ × Point => w nu) (0, x) := analyticAt_const
      exact hFst.fun_mul hConst
    · exact analyticAt_snd
  have hd : (barGamma N (amplitudeLine N w 0) x).det ≠ 0 := by
    rw [amplitudeLine_zero, barGamma_zero]
    simp
  exact (analyticAt_Sigma N (amplitudeLine N w 0, x) hd i j).comp
    (f := fun v : ℂ × Point => (amplitudeLine N w v.1, v.2)) hLine

private theorem sigma_partial_hasDerivAt (N : ℕ) (w : Parameters N) (x : Point)
    (a i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => spatialPartial a (fun y => Sigma N (amplitudeLine N w s) y i j) x)
      (spatialPartial a (fun y => bVariation N w y i j) x) 0 := by
  have ha := (analyticAt_joint_spatialPartial (sigma_line_analytic N w x i j) a).comp
    (f := fun s : ℂ => (s, x)) (analyticAt_id.prod analyticAt_const)
  have h : HasDerivAt
      (fun s : ℂ => spatialPartial a (fun y => Sigma N (amplitudeLine N w s) y i j) x)
      (spatialPartial a (fun y => deriv (fun s : ℂ => Sigma N (amplitudeLine N w s) y i j) 0) x) 0 := by
    apply ha.differentiableAt.hasDerivAt.congr_deriv
    exact JointPartials.deriv_orderedPartial [chartIndex a.succ] (sigma_line_analytic N w x i j)
  have he : (fun y => deriv (fun s : ℂ => Sigma N (amplitudeLine N w s) y i j) 0) =
      (fun y => bVariation N w y i j) := by
    funext y
    exact (Sigma_hasDerivAt_line N w y i j).deriv
  rw [he] at h
  exact h

private theorem covariant_sigma_hasDerivAt (N : ℕ) (w : Parameters N) (x : Point)
    (b c a : SpatialIndex) :
    HasDerivAt (fun s : ℂ => covariantTwo (barGamma N (amplitudeLine N w s))
      (Sigma N (amplitudeLine N w s)) x b c a)
      (spatialPartial b (fun y => bVariation N w y c a) x) 0 := by
  have hC (i j k : SpatialIndex) : HasDerivAt
      (fun s : ℂ => connection3 (barGamma N (amplitudeLine N w s)) x i j k)
      (linearLower (aVariation N w) x i j k) 0 :=
    connection_hasDerivAt_line N w x i j k
  have hS0 (i j : SpatialIndex) : Sigma N (amplitudeLine N w 0) x i j = 0 := by
    rw [amplitudeLine_zero, Sigma_zero]
    rfl
  have hC0 (i j k : SpatialIndex) : connection3 (barGamma N (amplitudeLine N w 0)) x i j k = 0 :=
    connection_line_zero N w x i j k
  have h := ((sigma_partial_hasDerivAt N w x b c a).fun_sub
    (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      (hC b c k).fun_mul (Sigma_hasDerivAt_line N w x k a)))).fun_sub
    (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      (hC b a k).fun_mul (Sigma_hasDerivAt_line N w x c k)))
  change HasDerivAt (fun s : ℂ =>
    spatialPartial b (fun y => Sigma N (amplitudeLine N w s) y c a) x -
      (∑ k, connection3 (barGamma N (amplitudeLine N w s)) x b c k *
        Sigma N (amplitudeLine N w s) x k a) -
      (∑ k, connection3 (barGamma N (amplitudeLine N w s)) x b a k *
        Sigma N (amplitudeLine N w s) x c k)) _ 0
  apply h.congr_deriv
  simp only [hS0, hC0, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]

private theorem covariant_sigma_zero (N : ℕ) (w : Parameters N) (x : Point)
    (b c a : SpatialIndex) :
    covariantTwo (barGamma N (amplitudeLine N w 0))
      (Sigma N (amplitudeLine N w 0)) x b c a = 0 := by
  simp only [amplitudeLine_zero]
  simp [covariantTwo, Sigma_zero, spatialPartial, chartPartial, coordPartial]

private theorem raised_divergence_hasDerivAt_zero (N : ℕ) (w : Parameters N)
    (x : Point) (i : SpatialIndex) :
    HasDerivAt (fun s : ℂ => raisedDivTensor (barGamma N (amplitudeLine N w s))
      (Sigma N (amplitudeLine N w s)) x i) 0 0 := by
  have hI (a b : SpatialIndex) := (analyticAt_line_inverse N w x a b).differentiableAt.hasDerivAt
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
        ((hI i a).fun_mul (hI b c)).fun_mul (covariant_sigma_hasDerivAt N w x b c a))))
  change HasDerivAt (fun s : ℂ => ∑ a, ∑ b, ∑ c,
    (barGamma N (amplitudeLine N w s) x)⁻¹ i a *
      (barGamma N (amplitudeLine N w s) x)⁻¹ b c *
        covariantTwo (barGamma N (amplitudeLine N w s))
          (Sigma N (amplitudeLine N w s)) x b c a) 0 0
  apply h.congr_deriv
  simp only [covariant_sigma_zero, mul_zero, zero_add]
  simpa [amplitudeLine_zero, barGamma_zero, Matrix.one_apply, ite_mul, mul_ite] using
    bVariation_divergence N w x i

private theorem killing_zero (gamma : SpatialField) (x : Point) (i j : SpatialIndex) :
    conformalKilling gamma (fun _ => 0) x i j = 0 := by
  simp [conformalKilling, covariantLower, lowerField, divergenceUpper,
    spatialPartial, chartPartial, coordPartial]

private theorem raised_zero_profile (gamma : SpatialField) (x : Point) (i : SpatialIndex) :
    raisedDivL gamma (fun _ => 0) x i = 0 := by
  simp [raisedDivL, covariantTwo, killing_zero, spatialPartial, chartPartial, coordPartial]

private theorem bilinear_square_hasDerivAt_zero (N : ℕ) (w : Parameters N) (x : Point) :
    HasDerivAt (fun s : ℂ => bilinearSquare (barGamma N (amplitudeLine N w s)) x
      (Sigma N (amplitudeLine N w s) x)) 0 0 := by
  have hI (i j : SpatialIndex) := (analyticAt_line_inverse N w x i j).differentiableAt.hasDerivAt
  have hS0 (i j : SpatialIndex) : Sigma N (amplitudeLine N w 0) x i j = 0 := by
    rw [amplitudeLine_zero, Sigma_zero]
    rfl
  have hTerm (i j k l : SpatialIndex) : HasDerivAt (fun s : ℂ =>
      (barGamma N (amplitudeLine N w s) x)⁻¹ i k *
        (barGamma N (amplitudeLine N w s) x)⁻¹ j l *
          Sigma N (amplitudeLine N w s) x i j * Sigma N (amplitudeLine N w s) x k l) 0 0 := by
    simpa only [hS0, mul_zero, zero_mul, add_zero] using!
      ((((hI i k).fun_mul (hI j l)).fun_mul
        (Sigma_hasDerivAt_line N w x i j)).fun_mul (Sigma_hasDerivAt_line N w x k l))
  simpa only [bilinearSquare, Finset.sum_const_zero] using!
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
          HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hTerm i j k l))))

private theorem scalar_zero_profile (gamma : SpatialField) (S : Point → SpatialMatrix) (x : Point) :
    scalarConstraint gamma S (fun _ => 0) (fun _ => 1) 0 x =
      -(1 / 8 : ℂ) * spatialScalar gamma x + (1 / 8 : ℂ) * bilinearSquare gamma x (S x) := by
  have hLap : spatialLaplacian gamma (fun _ => 1) x = 0 := by
    simp [spatialLaplacian, spatialPartial, chartPartial, coordPartial]
  simp only [scalarConstraint, hLap, actualQ, killing_zero, add_zero, one_pow,
    inv_one, mul_one]
  ring

private theorem scalar_forcing_hasDerivAt_zero (N : ℕ) (w : Parameters N) (x : Point) :
    HasDerivAt (fun s : ℂ => scalarConstraint (barGamma N (amplitudeLine N w s))
      (Sigma N (amplitudeLine N w s)) (fun _ => 0) (fun _ => 1) 0 x) 0 0 := by
  simp_rw [scalar_zero_profile]
  simpa only [mul_zero, add_zero] using!
    (((scalar_hasDerivAt_line_zero N w x).const_mul (-(1 / 8 : ℂ))).fun_add
      ((bilinear_square_hasDerivAt_zero N w x).const_mul (1 / 8 : ℂ)))

/-- SAME literal finite selected seed forcing at X=0,phi=1,Lambda=0.
The actual sixteen-state/gradient are computed,and the original raised
divergence/scalar residuals have ZERO amplitude derivative for every N/w/x.
No TT/linearization/derivative witness and no correction solution is input.
This does NOT conclude deltaX=0,deltaPhi=0 or sourceF0 derivative yet. -/
theorem selected_actual_seed_forcing_zero (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) :
    ActualConstraintFirstOrderSystem.actualState
      (ActualConstraintFirstOrderSystem.value (fun _ => 0) (fun _ => 1)) x =
        ActualConstraintPaperInitialProfile.unitState ∧
    ActualConstraintFirstOrderSystem.actualTangent
      (ActualConstraintFirstOrderSystem.value (fun _ => 0) (fun _ => 1)) x = 0 ∧
    (∀ i : SpatialIndex, HasDerivAt (fun s : ℂ =>
      raisedDivTensor (ActualFiniteWaveConstraintData.Mbar N (s • w))
        (ActualFiniteWaveConstraintData.selectedSigma N (s • w)) x i) 0 0) ∧
    (∀ i : SpatialIndex, HasDerivAt (fun s : ℂ =>
      raisedDivL (ActualFiniteWaveConstraintData.Mbar N (s • w)) (fun _ => 0) x i +
        raisedDivTensor (ActualFiniteWaveConstraintData.Mbar N (s • w))
          (ActualFiniteWaveConstraintData.selectedSigma N (s • w)) x i) 0 0) ∧
    HasDerivAt (fun s : ℂ => scalarConstraint
      (ActualFiniteWaveConstraintData.Mbar N (s • w))
      (ActualFiniteWaveConstraintData.selectedSigma N (s • w))
      (fun _ => 0) (fun _ => 1) 0 x) 0 0 := by
  have hLine (s : ℂ) : ActualFiniteWaveConstraintData.amplitudeIsometry N (s • w) =
      amplitudeLine N (ActualFiniteWaveConstraintData.amplitudeIsometry N w) s := by
    rw [map_smul]
    rfl
  have hDiv (i : SpatialIndex) : HasDerivAt (fun s : ℂ =>
      raisedDivTensor (ActualFiniteWaveConstraintData.Mbar N (s • w))
        (ActualFiniteWaveConstraintData.selectedSigma N (s • w)) x i) 0 0 := by
    simpa only [ActualFiniteWaveConstraintData.Mbar, ActualFiniteWaveConstraintData.selectedSigma,
      hLine] using raised_divergence_hasDerivAt_zero N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i
  refine ⟨?_, ?_, hDiv, ?_, ?_⟩
  · funext row c
    cases row with
    | none => cases c <;> rfl
    | some a => cases c <;>
        simp [ActualConstraintFirstOrderSystem.actualState, ActualConstraintFirstOrderSystem.value,
          ActualConstraintPaperInitialProfile.unitState, ActualConstraintGradientLinearData.unitProfile,
          spatialPartial, chartPartial, coordPartial]
  · funext i row c
    cases row <;> cases c <;>
      simp [ActualConstraintFirstOrderSystem.actualTangent, ActualConstraintFirstOrderSystem.actualState,
        ActualConstraintFirstOrderSystem.value, spatialPartial, chartPartial, coordPartial]
  · intro i
    simpa only [raised_zero_profile, zero_add] using hDiv i
  · simpa only [ActualFiniteWaveConstraintData.Mbar, ActualFiniteWaveConstraintData.selectedSigma,
      hLine] using scalar_forcing_hasDerivAt_zero N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x

end ProjectiveTwistorEinsteinGerms.ActualTTSeedConstraintForcing


namespace ProjectiveTwistorEinsteinGerms.ActualTTSeedSourceForcing

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualConstraintFirstOrderSystem ActualConstraintFiniteCKAdapter
open ActualConstraintFirstOrderIntegrability ActualConstraintGradientLinearData
open scoped BigOperators Topology Matrix.Norms.Elementwise

private theorem unit_second_coordinate (a b : SpatialIndex) (c : Component) :
    secondCoordinate a b c (ActualConstraintPaperInitialProfile.unitState, 0) = 0 := by
  revert b
  refine Fin.cases ?_ (fun _ => ?_) a
  · intro b
    refine Fin.cases ?_ (fun _ => ?_) b <;> rfl
  · intro b
    rfl

private theorem unit_vector_jet :
    vectorJet (ActualConstraintPaperInitialProfile.unitState, 0) = (0 : VectorJet) := by
  funext alpha k
  change jetCoordinate alpha.1 (.inl k) (ActualConstraintPaperInitialProfile.unitState, 0) = 0
  unfold jetCoordinate
  split <;> first | rfl | exact unit_second_coordinate _ _ _

private theorem zero_normal_zero : zeroNormal (0 : VectorJet) = (0 : FullVectorJet) := by
  funext alpha k
  by_cases h : alpha = normal2 <;> simp [zeroNormal, insertNormal, h]

private theorem remainder_zero (gamma : SpatialField) (x : Point) :
    Remainder gamma x (0 : VectorJet) = 0 := by
  rw [Remainder, zero_normal_zero]
  funext i
  simp [ActualConstraintJets.OpJet, ActualConstraintJets.partialLJet, ActualConstraintJets.LJet]

private theorem unit_phi_first (a : SpatialIndex) :
    fullPhiJetCLM (ActualConstraintPaperInitialProfile.unitState, 0) (firstSlot a) = 0 := by
  change jetCoordinate (firstSlot a) (.inr ()) (ActualConstraintPaperInitialProfile.unitState, 0) = 0
  simp only [jetCoordinate, derivativeWord_first]
  rfl

private theorem unit_phi_second (a b : SpatialIndex) :
    fullPhiJetCLM (ActualConstraintPaperInitialProfile.unitState, 0) (secondSlot a b) = 0 := by
  change jetCoordinate (secondSlot a b) (.inr ()) (ActualConstraintPaperInitialProfile.unitState, 0) = 0
  simp only [jetCoordinate, derivativeWord_second]
  exact unit_second_coordinate _ _ _

private theorem unit_phi_normal_first (a : SpatialIndex) :
    zeroScalarNormal (phiJet (ActualConstraintPaperInitialProfile.unitState, 0)) (firstSlot a) = 0 := by
  have hn : firstSlot a ≠ normal2 := by fin_cases a <;> decide
  simpa only [zeroScalarNormal, insertScalarNormal, hn, dite_false, phiJet, restrictScalarJet] using
    unit_phi_first a

private theorem unit_phi_normal_second (a b : SpatialIndex) :
    zeroScalarNormal (phiJet (ActualConstraintPaperInitialProfile.unitState, 0)) (secondSlot a b) = 0 := by
  by_cases hn : secondSlot a b = normal2
  · simp [zeroScalarNormal, insertScalarNormal, hn]
  · simpa only [zeroScalarNormal, insertScalarNormal, hn, dite_false, phiJet, restrictScalarJet] using
      unit_phi_second a b

private theorem unit_scalar_tangential (gamma : SpatialField) (x : Point) :
    scalarTangential gamma x (phiJet (ActualConstraintPaperInitialProfile.unitState, 0)) = 0 := by
  simp [scalarTangential, LaplacianJet, unit_phi_normal_first, unit_phi_normal_second]

private theorem unit_Q (gamma : SpatialField) (S : Point → SpatialMatrix) (x : Point) :
    QJet gamma S x (vectorJet (ActualConstraintPaperInitialProfile.unitState, 0)) =
      bilinearSquare gamma x (S x) := by
  rw [unit_vector_jet]
  change bilinearSquare gamma x (ActualScalarConstraintNormal.tensorJet gamma S x 0) =
    bilinearSquare gamma x (S x)
  apply congrArg (fun M : SpatialMatrix => bilinearSquare gamma x M)
  funext i j
  simp [ActualScalarConstraintNormal.tensorJet, zero_normal_zero, ActualConstraintJets.LJet]

private theorem scalar_unit_residual (gamma : SpatialField) (S : Point → SpatialMatrix) (x : Point) :
    scalarConstraint gamma S (fun _ => 0) (fun _ => 1) 0 x =
      scalarPotential (spatialScalar gamma x) (bilinearSquare gamma x (S x)) 0 1 := by
  have hL (y : Point) (i j : SpatialIndex) : conformalKilling gamma (fun _ => 0) y i j = 0 := by
    simp [conformalKilling, covariantLower, lowerField, divergenceUpper,
      spatialPartial, chartPartial, coordPartial]
  have hLap : spatialLaplacian gamma (fun _ => 1) x = 0 := by
    simp [spatialLaplacian, spatialPartial, chartPartial, coordPartial]
  simp only [scalarConstraint, hLap, actualQ, hL, add_zero, scalarPotential]
  ring

/-- The ACTUAL unit16 normal RHS,including its sign and inverse normal
coefficients. Values/tangent rows are zero. No PDE/unit/derivative witness. -/
theorem unit_rhs_resolved (gamma : SpatialField) (S : Point → SpatialMatrix) (x : Point) :
    (∀ c : Component, rhs gamma S 0 x (ActualConstraintPaperInitialProfile.unitState, 0) none c = 0) ∧
    (∀ (a : Fin 2) (c : Component), rhs gamma S 0 x
      (ActualConstraintPaperInitialProfile.unitState, 0) (some a.succ) c = 0) ∧
    (∀ i : SpatialIndex, rhs gamma S 0 x
      (ActualConstraintPaperInitialProfile.unitState, 0) (some 0) (.inl i) =
      -∑ k : SpatialIndex, vectorNormalInverse ((gamma x)⁻¹) i k * raisedDivTensor gamma S x k) ∧
    rhs gamma S 0 x (ActualConstraintPaperInitialProfile.unitState, 0) (some 0) (.inr ()) =
      -((gamma x)⁻¹ 0 0)⁻¹ * scalarConstraint gamma S (fun _ => 0) (fun _ => 1) 0 x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    rfl
  · intro a c
    rfl
  · intro i
    change vectorConstraintRhs gamma S x
      (vectorJet (ActualConstraintPaperInitialProfile.unitState, 0)) i = _
    rw [unit_vector_jet]
    simp only [vectorConstraintRhs, vectorNormalJetRhs, remainder_zero, sub_zero,
      Matrix.mulVec, dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  · change scalarConstraintRhs gamma S 0 x
      (vectorJet (ActualConstraintPaperInitialProfile.unitState, 0))
      (phiJet (ActualConstraintPaperInitialProfile.unitState, 0)) = _
    have hv : scalarValue (phiJet (ActualConstraintPaperInitialProfile.unitState, 0)) = 1 := by
      rw [phi_value]
      rfl
    simp only [scalarConstraintRhs, unit_scalar_tangential, unit_Q, hv, scalarNormalRhs,
      zero_add, scalar_unit_residual]

private theorem amplitude_line (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) (s : ℂ) :
    ActualFiniteWaveConstraintData.amplitudeIsometry N (s • w) =
      ActualTTConstraintSeed.amplitudeLine N (ActualFiniteWaveConstraintData.amplitudeIsometry N w) s := by
  rw [map_smul]
  rfl

private theorem selected_inverse_analytic (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun s : ℂ => (ActualFiniteWaveConstraintData.Mbar N (s • w) x)⁻¹ i j) 0 := by
  simpa only [ActualFiniteWaveConstraintData.Mbar, amplitude_line] using
    TTScalarCurvatureVariation.analyticAt_line_inverse N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j

private theorem seed_residual_zero (N : Nat) (x : Point) :
    (∀ i : SpatialIndex, raisedDivTensor (ActualFiniteWaveConstraintData.Mbar N 0)
      (ActualFiniteWaveConstraintData.selectedSigma N 0) x i = 0) ∧
    scalarConstraint (ActualFiniteWaveConstraintData.Mbar N 0)
      (ActualFiniteWaveConstraintData.selectedSigma N 0) (fun _ => 0) (fun _ => 1) 0 x = 0 := by
  have hS : ActualFiniteWaveConstraintData.selectedSigma N 0 = (fun _ : Point => (0 : SpatialMatrix)) := by
    funext y
    simp only [ActualFiniteWaveConstraintData.selectedSigma, map_zero, ActualTTConstraintSeed.Sigma_zero]
  have hRic (i j : SpatialIndex) : spatialRic (ActualFiniteWaveConstraintData.Mbar N 0) x i j = 0 := by
    simpa only [ActualFiniteWaveConstraintData.Mbar, map_zero, ActualTTConstraintSeed.amplitudeLine_zero] using
      TTScalarCurvatureVariation.ric_line_zero N (0 : ActualTTConstraintSeed.Parameters N) x i j
  have hR : spatialScalar (ActualFiniteWaveConstraintData.Mbar N 0) x = 0 := by
    simp only [spatialScalar, hRic, mul_zero, Finset.sum_const_zero]
  constructor
  · intro i
    simp [hS, raisedDivTensor, covariantTwo, spatialPartial, chartPartial, coordPartial]
  · rw [scalar_unit_residual]
    simp [hR, hS, scalarPotential, bilinearSquare]

private theorem selected_rhs_hasDerivAt_zero (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point)
    (row : StateRow) (c : Component) :
    HasDerivAt (fun s : ℂ => rhs (ActualFiniteWaveConstraintData.Mbar N (s • w))
      (ActualFiniteWaveConstraintData.selectedSigma N (s • w)) 0 x
      (ActualConstraintPaperInitialProfile.unitState, 0) row c) 0 0 := by
  obtain ⟨_hState, _hGradient, hDiv, _hRawVector, hScalar⟩ :=
    ActualTTSeedConstraintForcing.selected_actual_seed_forcing_zero N w x
  have hI := selected_inverse_analytic N w x
  have h00 : (ActualFiniteWaveConstraintData.Mbar N ((0 : ℂ) • w) x)⁻¹ 0 0 ≠ 0 := by
    simp [ActualFiniteWaveConstraintData.Mbar, ActualTTConstraintSeed.barGamma_zero]
  have hDiv0 (i : SpatialIndex) : raisedDivTensor
      (ActualFiniteWaveConstraintData.Mbar N ((0 : ℂ) • w))
      (ActualFiniteWaveConstraintData.selectedSigma N ((0 : ℂ) • w)) x i = 0 := by
    simpa only [zero_smul] using (seed_residual_zero N x).1 i
  have hScalar0 : scalarConstraint (ActualFiniteWaveConstraintData.Mbar N ((0 : ℂ) • w))
      (ActualFiniteWaveConstraintData.selectedSigma N ((0 : ℂ) • w))
      (fun _ => 0) (fun _ => 1) 0 x = 0 := by
    simpa only [zero_smul] using (seed_residual_zero N x).2
  cases row with
  | none =>
    have he (s : ℂ) := (unit_rhs_resolved (ActualFiniteWaveConstraintData.Mbar N (s • w))
      (ActualFiniteWaveConstraintData.selectedSigma N (s • w)) x).1 c
    simpa only [he] using (hasDerivAt_const (0 : ℂ) (0 : ℂ))
  | some a =>
    revert c
    refine Fin.cases ?_ (fun a => ?_) a
    · intro c
      cases c with
      | inl i =>
        have hK (j : SpatialIndex) :=
          (analyticAt_vectorNormalInverse hI h00 i j).differentiableAt.hasDerivAt
        have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hK j).fun_mul (hDiv j))
        have hz : HasDerivAt (fun s : ℂ => -∑ j : SpatialIndex,
            vectorNormalInverse ((ActualFiniteWaveConstraintData.Mbar N (s • w) x)⁻¹) i j *
              raisedDivTensor (ActualFiniteWaveConstraintData.Mbar N (s • w))
                (ActualFiniteWaveConstraintData.selectedSigma N (s • w)) x j) 0 0 := by
          simpa only [hDiv0, mul_zero, add_zero, Finset.sum_const_zero, neg_zero] using! h.neg
        have he (s : ℂ) := (unit_rhs_resolved (ActualFiniteWaveConstraintData.Mbar N (s • w))
          (ActualFiniteWaveConstraintData.selectedSigma N (s • w)) x).2.2.1 i
        simpa only [he] using hz
      | inr u =>
        cases u
        have hK := ((hI 0 0).fun_inv h00).differentiableAt.hasDerivAt
        have h := hK.neg.fun_mul hScalar
        have hz : HasDerivAt (fun s : ℂ =>
            -((ActualFiniteWaveConstraintData.Mbar N (s • w) x)⁻¹ 0 0)⁻¹ *
              scalarConstraint (ActualFiniteWaveConstraintData.Mbar N (s • w))
                (ActualFiniteWaveConstraintData.selectedSigma N (s • w))
                (fun _ => 0) (fun _ => 1) 0 x) 0 0 := by
          simpa only [hScalar0, mul_zero, zero_mul, add_zero] using! h
        have he (s : ℂ) := (unit_rhs_resolved (ActualFiniteWaveConstraintData.Mbar N (s • w))
          (ActualFiniteWaveConstraintData.selectedSigma N (s • w)) x).2.2.2
        simpa only [he] using hz
    · intro c
      have he (s : ℂ) := (unit_rhs_resolved (ActualFiniteWaveConstraintData.Mbar N (s • w))
        (ActualFiniteWaveConstraintData.selectedSigma N (s • w)) x).2.1 a c
      simpa only [he] using (hasDerivAt_const (0 : ℂ) (0 : ℂ))

private theorem decode_unit_payload :
    decodePayloadCLM (stateIsometry ActualConstraintPaperInitialProfile.unitState, 0) =
      (ActualConstraintPaperInitialProfile.unitState, 0) := by
  apply Prod.ext
  · change stateIsometry.symm (stateIsometry ActualConstraintPaperInitialProfile.unitState) = _
    exact stateIsometry.symm_apply_apply _
  · change decodeTangentCLM 0 = 0
    exact map_zero decodeTangentCLM

private theorem tangent_const {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : F) (v : CKBase P) :
    ActualConstraintFiniteCKAdapter.tangentDerivative (fun _ : CKBase P => c) v = 0 := by
  funext i
  change fderiv ℂ (fun _ : CKBase P => c) v
    (ActualConstraintFiniteCKAdapter.tangentDirection i) = 0
  simp only [fderiv_const_apply, zero_apply]

private theorem source_zero_profile {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (gamma : P → SpatialField) (S : P → Point → SpatialMatrix) (v : CKBase P) :
    sourceF0 gamma S (fun _ => 0)
      ((v, (0 : ℂ)), stateIsometry ActualConstraintPaperInitialProfile.unitState) =
      stateIsometry (rhs (gamma v.1.1) (S v.1.1) 0 (ckPoint v.1.2 v.2.1 v.2.2)
        (ActualConstraintPaperInitialProfile.unitState, 0)) := by
  have he : ActualConstraintFiniteCKAdapter.extendProfile
      (fun _ : ProfileBase P => (0 : State)) = (fun _ : CKBase P => (0 : State)) := rfl
  unfold sourceF0 finiteShiftedRhs shiftedRhs
  rw [decode_unit_payload, he, tangent_const]
  simp

private theorem source_unit_profile {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (gamma : P → SpatialField) (S : P → Point → SpatialMatrix) (v : CKBase P) :
    sourceF0 gamma S (unitProfile P) ((v, (0 : ℂ)), 0) =
      stateIsometry (rhs (gamma v.1.1) (S v.1.1) 0 (ckPoint v.1.2 v.2.1 v.2.2)
        (ActualConstraintPaperInitialProfile.unitState, 0)) := by
  have he : extendProfile (unitProfile P) =
      (fun _ : CKBase P => ActualConstraintPaperInitialProfile.unitState) := by
    funext w
    rfl
  unfold sourceF0 finiteShiftedRhs shiftedRhs
  change stateIsometry (rhs _ _ _ _
    (extendProfile (unitProfile P) v + (decodePayloadCLM 0).1,
      tangentDerivative (extendProfile (unitProfile P)) v + (decodePayloadCLM 0).2)) = _
  rw [map_zero, he]
  simp [tangent_const]

/-- The SAME actual sourceF0 has ZERO amplitude derivative at unit16/zero
gradient/Lambda=0. Both zero-profile+unit-input and unit-profile+zero-correction
are literal computed inputs. Gaussian t and spatial z/y remain fixed data.
No source/operator/derivative identity or correction solution is assumed. -/
theorem selected_sourceF0_forcing_zero (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (t z : ℂ) (y : TangentPoint) :
    (∀ i : Fin 16, HasDerivAt (fun s : ℂ =>
      sourceF0 (ActualFiniteWaveConstraintData.Mbar N) (ActualFiniteWaveConstraintData.selectedSigma N)
        (fun _ => 0) ((((s • w, t), (z, y)), (0 : ℂ)),
          stateIsometry ActualConstraintPaperInitialProfile.unitState) i) 0 0) ∧
    (∀ i : Fin 16, HasDerivAt (fun s : ℂ =>
      sourceF0 (ActualFiniteWaveConstraintData.Mbar N) (ActualFiniteWaveConstraintData.selectedSigma N)
        (unitProfile (ActualFiniteWaveConstraintData.FiniteParameters N))
        ((((s • w, t), (z, y)), (0 : ℂ)), (0 : FiniteState)) i) 0 0) ∧
    (∀ (row : StateRow) (c : Component), HasDerivAt (fun s : ℂ =>
      rhs (ActualFiniteWaveConstraintData.Mbar N (s • w))
        (ActualFiniteWaveConstraintData.selectedSigma N (s • w)) 0 (ckPoint t z y)
        (ActualConstraintPaperInitialProfile.unitState, 0) row c) 0 0) := by
  have hRows := selected_rhs_hasDerivAt_zero N w (ckPoint t z y)
  refine ⟨?_, ?_, hRows⟩
  · intro i
    obtain ⟨⟨row, c⟩, rfl⟩ := indexEquiv.surjective i
    simpa only [source_zero_profile, stateIsometry_apply_index] using hRows row c
  · intro i
    obtain ⟨⟨row, c⟩, rfl⟩ := indexEquiv.surjective i
    simpa only [source_unit_profile, stateIsometry_apply_index] using hRows row c

end ProjectiveTwistorEinsteinGerms.ActualTTSeedSourceForcing


namespace ProjectiveTwistorEinsteinGerms.CKParameterFirstVariation16

open CKMajorizedSeriesAnalyticReconstruction CKActualQuasilinearPDEGerm
open ActualQuasilinearInitialProfile DirectionalDerivatives
open scoped BigOperators Topology
open Filter

abbrev FullPoint := ActualQuasilinearInitialProfile.Point 1 2
abbrev SmallPoint := ActualQuasilinearInitialProfile.Point 0 2
abbrev FullSource := ActualQuasilinearInitialProfile.Source 1 2 16
abbrev SmallSource := ActualQuasilinearInitialProfile.Source 0 2 16

def parameterDirection : FullPoint :=
  Pi.single ((jointIndexEquiv 1 2).symm (some (.inl (0 : Fin 1)))) (1 : ℂ)

def embed : SmallPoint →L[ℂ] FullPoint :=
  ContinuousLinearMap.pi (fun j => match jointIndexEquiv 1 2 j with
    | none => ContinuousLinearMap.proj (normalIndex 0 2)
    | some (.inl _) => 0
    | some (.inr a) => ContinuousLinearMap.proj (tangentIndex 0 2 a))

/-- Original source with amplitude=0 and correction state=0. -/
def baseSourceCLM : SmallPoint →L[ℂ] FullSource :=
  ContinuousLinearMap.pi (fun k => match k with
    | .inl none => ContinuousLinearMap.proj (normalIndex 0 2)
    | .inl (some (.inl _)) => 0
    | .inl (some (.inr a)) => ContinuousLinearMap.proj (tangentIndex 0 2 a)
    | .inr _ => 0)

def variation (U : Fin 16 → FullPoint → ℂ) (i : Fin 16) (y : SmallPoint) : ℂ :=
  directional parameterDirection (U i) (embed y)

def linearizedF0 (F0 : Fin 16 → FullSource → ℂ) (i : Fin 16) (s : SmallSource) : ℂ :=
  ∑ j : Fin 16, fderiv ℂ (F0 i)
    (baseSourceCLM (domainProjection 0 2 16 s)) (Pi.single (.inr j) (1 : ℂ)) * s (.inr j)

def linearizedA
    (A : Fin 16 → Fin 16 → Fin 2 → FullSource → ℂ)
    (i j : Fin 16) (a : Fin 2) (s : SmallSource) : ℂ :=
  A i j a (baseSourceCLM (domainProjection 0 2 16 s))

private theorem embed_normal (y : SmallPoint) :
    embed y (normalIndex 1 2) = y (normalIndex 0 2) := by
  simp [embed, normalIndex]

private theorem embed_normal_direction :
    embed (Pi.single (normalIndex 0 2) (1 : ℂ)) =
      Pi.single (normalIndex 1 2) (1 : ℂ) := by
  classical
  funext k
  obtain ⟨c, rfl⟩ := (jointIndexEquiv 1 2).symm.surjective k
  cases c with
  | none => simp [embed, normalIndex]
  | some c => cases c with
    | inl b => simp [embed, normalIndex, (jointIndexEquiv 1 2).symm.injective.eq_iff]
    | inr a => simp [embed, normalIndex, tangentIndex,
        (jointIndexEquiv 0 2).symm.injective.eq_iff,
        (jointIndexEquiv 1 2).symm.injective.eq_iff]

private theorem embed_tangent_direction (a : Fin 2) :
    embed (Pi.single (tangentIndex 0 2 a) (1 : ℂ)) =
      Pi.single (tangentIndex 1 2 a) (1 : ℂ) := by
  classical
  funext k
  obtain ⟨c, rfl⟩ := (jointIndexEquiv 1 2).symm.surjective k
  cases c with
  | none => simp [embed, normalIndex, tangentIndex,
      (jointIndexEquiv 0 2).symm.injective.eq_iff]
  | some c => cases c with
    | inl b => simp [embed, tangentIndex, (jointIndexEquiv 1 2).symm.injective.eq_iff]
    | inr b => simp [embed, tangentIndex, Pi.single_apply,
        (jointIndexEquiv 0 2).symm.injective.eq_iff,
        (jointIndexEquiv 1 2).symm.injective.eq_iff]

private theorem parameter_normal_zero : parameterDirection (normalIndex 1 2) = 0 := by
  simp [parameterDirection, normalIndex, (jointIndexEquiv 1 2).symm.injective.eq_iff]

private theorem source_background (U : Fin 16 → FullPoint → ℂ) (y : SmallPoint)
    (hU0 : ∀ i, U i (embed y) = 0) :
    sourceTuple 1 2 16 U (embed y) = baseSourceCLM y := by
  funext k
  cases k with
  | inl c => cases c with
    | none => simp [sourceTuple, embed, baseSourceCLM, normalIndex]
    | some c => cases c with
      | inl b => simp [sourceTuple, embed, baseSourceCLM]
      | inr a => simp [sourceTuple, embed, baseSourceCLM, tangentIndex]
  | inr i => exact hU0 i

private theorem domainProjection_tuple (V : Fin 16 → SmallPoint → ℂ) (y : SmallPoint) :
    domainProjection 0 2 16 (sourceTuple 0 2 16 V y) = y := by
  funext k
  simp [domainProjection, sourceTuple]

private def line (y : SmallPoint) (t : ℂ) : FullPoint := embed y + t • parameterDirection

private theorem line_zero (y : SmallPoint) : line y 0 = embed y := by
  simp only [line, zero_smul, add_zero]

private theorem line_derivative (y : SmallPoint) : HasDerivAt (line y) parameterDirection 0 :=
  hasDerivAt_affine_line (embed y) parameterDirection

private def sourceLineVector (v : Fin 16 → ℂ) : FullSource
  | .inl none => 0
  | .inl (some (.inl _)) => 1
  | .inl (some (.inr _)) => 0
  | .inr i => v i

private theorem parameter_source_component (v : Fin 16 → ℂ)
    (c : Option (Fin 1 ⊕ Fin 2)) :
    parameterDirection ((jointIndexEquiv 1 2).symm c) = sourceLineVector v (.inl c) := by
  classical
  cases c with
  | none => simp [parameterDirection, sourceLineVector,
      (jointIndexEquiv 1 2).symm.injective.eq_iff]
  | some c => cases c with
    | inl b =>
      have hb : b = (0 : Fin 1) := Subsingleton.elim _ _
      subst b
      simp [parameterDirection, sourceLineVector]
    | inr a => simp [parameterDirection, sourceLineVector,
        (jointIndexEquiv 1 2).symm.injective.eq_iff]

private theorem sourceLineVector_eq (v : Fin 16 → ℂ) :
    sourceLineVector v =
      Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ) +
        ∑ j : Fin 16, v j • Pi.single (.inr j) (1 : ℂ) := by
  classical
  funext k
  cases k with
  | inl c => cases c with
    | none => simp [sourceLineVector]
    | some c => cases c with
      | inl b =>
        have hb : b = (0 : Fin 1) := Subsingleton.elim _ _
        subst b
        simp [sourceLineVector]
      | inr a => simp [sourceLineVector]
  | inr i => simp [sourceLineVector, Pi.single_apply, smul_eq_mul, eq_comm]

private theorem source_line_derivative (U : Fin 16 → FullPoint → ℂ) (y : SmallPoint)
    (hU : ∀ i, AnalyticAt ℂ (U i) (embed y)) :
    HasDerivAt (fun t : ℂ => sourceTuple 1 2 16 U (line y t))
      (sourceLineVector (fun i => variation U i y)) 0 := by
  apply hasFDerivAt_pi'.mpr
  intro k
  change HasDerivAt (fun t : ℂ => sourceTuple 1 2 16 U (line y t) k)
    (sourceLineVector (fun i => variation U i y) k) 0
  cases k with
  | inl c =>
    have h := (ContinuousLinearMap.proj ((jointIndexEquiv 1 2).symm c) :
        FullPoint →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 0 (line_derivative y)
    have he := parameter_source_component (fun i => variation U i y) c
    simpa only [Function.comp_def, sourceTuple, ContinuousLinearMap.proj_apply, he] using h
  | inr i =>
    have h := (hU i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line_derivative y) (line_zero y).symm
    simpa only [Function.comp_def, sourceTuple, sourceLineVector, variation, directional] using h

private theorem variation_derivative (U : Fin 16 → FullPoint → ℂ) (y : SmallPoint)
    (i : Fin 16) (hU : AnalyticAt ℂ (U i) (embed y)) (e : SmallPoint) :
    fderiv ℂ (variation U i) y e =
      directional (embed e) (directional parameterDirection (U i)) (embed y) := by
  have h := (analyticAt_directional hU parameterDirection).differentiableAt.hasFDerivAt.comp
    y embed.hasFDerivAt
  exact congrArg (fun D : SmallPoint →L[ℂ] ℂ => D e) h.fderiv

private theorem mixed_line_derivative (U : Fin 16 → FullPoint → ℂ) (y : SmallPoint)
    (i : Fin 16) (hU : AnalyticAt ℂ (U i) (embed y)) (e : SmallPoint) :
    HasDerivAt (fun t : ℂ => directional (embed e) (U i) (line y t))
      (fderiv ℂ (variation U i) y e) 0 := by
  have h := (analyticAt_directional hU (embed e)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_derivative y) (line_zero y).symm
  apply h.congr_deriv
  change directional parameterDirection (directional (embed e) (U i)) (embed y) = _
  rw [directional_commute hU parameterDirection (embed e)]
  exact (variation_derivative U y i hU e).symm

private theorem background_direction_zero (f : FullPoint → ℂ) (y : SmallPoint)
    (hf : AnalyticAt ℂ f (embed y))
    (h0 : (fun z : SmallPoint => f (embed z)) =ᶠ[𝓝 y] (fun _ => (0 : ℂ)))
    (e : SmallPoint) : directional (embed e) f (embed y) = 0 := by
  have hc : HasFDerivAt (fun z : SmallPoint => f (embed z))
      ((fderiv ℂ f (embed y)).comp embed) y :=
    hf.differentiableAt.hasFDerivAt.comp y (embed.hasFDerivAt (x := y))
  have he := congrArg (fun D : SmallPoint →L[ℂ] ℂ => D e) (h0.fderiv_eq (𝕜 := ℂ))
  rw [hc.fderiv, fderiv_const_apply] at he
  change directional (embed e) f (embed y) = 0 at he
  exact he

private theorem linearized_coefficients_analytic
    (F0 : Fin 16 → FullSource → ℂ)
    (A : Fin 16 → Fin 16 → Fin 2 → FullSource → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0) (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0) :
    (∀ i, AnalyticAt ℂ (linearizedF0 F0 i) 0) ∧
      ∀ i j a, AnalyticAt ℂ (linearizedA A i j a) 0 := by
  let Q : SmallSource →L[ℂ] FullSource := baseSourceCLM.comp (domainProjection 0 2 16)
  constructor
  · intro i
    apply Finset.analyticAt_fun_sum Finset.univ
    intro j _
    have hD : AnalyticAt ℂ
        (directional (Pi.single (.inr j) (1 : ℂ)) (F0 i)) (Q 0) := by
      simpa only [map_zero] using analyticAt_directional (hF0 i) (Pi.single (.inr j) (1 : ℂ))
    have hProj : AnalyticAt ℂ (fun s : SmallSource => s (.inr j)) 0 := by
      apply ((ContinuousLinearMap.proj (R := ℂ) (.inr j) : SmallSource →L[ℂ] ℂ).analyticAt 0).congr
      filter_upwards [] with s
      exact ContinuousLinearMap.proj_apply _ s
    exact (hD.comp (f := Q) (Q.analyticAt 0)).fun_mul hProj
  · intro i j a
    have h : AnalyticAt ℂ (A i j a) (Q 0) := by simpa only [map_zero] using hA i j a
    exact h.comp (f := Q) (Q.analyticAt 0)

private theorem point_linearized_equation
    (F0 : Fin 16 → FullSource → ℂ)
    (A : Fin 16 → Fin 16 → Fin 2 → FullSource → ℂ)
    (U : Fin 16 → FullPoint → ℂ) (y : SmallPoint)
    (hU : ∀ i, AnalyticAt ℂ (U i) (embed y))
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) (baseSourceCLM y))
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) (baseSourceCLM y))
    (hBackground : ∀ᶠ z in 𝓝 y, ∀ i, U i (embed z) = 0)
    (hEquation : ∀ᶠ x in 𝓝 (embed y), Equation 1 2 16 F0 A U x)
    (hForce : ∀ i, fderiv ℂ (F0 i) (baseSourceCLM y)
      (Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ)) = 0) :
    Equation 0 2 16 (linearizedF0 F0) (linearizedA A) (variation U) y := by
  have hB : ∀ i, U i (embed y) = 0 := hBackground.self_of_nhds
  have hS := source_background U y hB
  have hSL : baseSourceCLM y = sourceTuple 1 2 16 U (line y 0) := by
    simpa only [line_zero] using hS.symm
  have hSrc := source_line_derivative U y hU
  have hProj := domainProjection_tuple (variation U) y
  have hF (i : Fin 16) : HasDerivAt
      (fun t : ℂ => F0 i (sourceTuple 1 2 16 U (line y t)))
      (linearizedF0 F0 i (sourceTuple 0 2 16 (variation U) y)) 0 := by
    have h := (hF0 i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hSrc hSL
    apply h.congr_deriv
    rw [sourceLineVector_eq, map_add, map_sum]
    simp only [map_smul, smul_eq_mul, hForce i, zero_add, linearizedF0, hProj,
      sourceTuple]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hTerm (i j : Fin 16) (a : Fin 2) : HasDerivAt
      (fun t : ℂ => A i j a (sourceTuple 1 2 16 U (line y t)) *
        directional (Pi.single (tangentIndex 1 2 a) (1 : ℂ)) (U j) (line y t))
      (linearizedA A i j a (sourceTuple 0 2 16 (variation U) y) *
        fderiv ℂ (variation U j) y (Pi.single (tangentIndex 0 2 a) (1 : ℂ))) 0 := by
    have hAl := (hA i j a).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hSrc hSL
    have hT := mixed_line_derivative U y j (hU j)
      (Pi.single (tangentIndex 0 2 a) (1 : ℂ))
    rw [embed_tangent_direction] at hT
    have h0 := background_direction_zero (U j) y (hU j)
      (hBackground.mono (fun z hz => hz j)) (Pi.single (tangentIndex 0 2 a) (1 : ℂ))
    rw [embed_tangent_direction] at h0
    simpa only [Function.comp_def, line_zero, hS, h0, mul_zero, zero_add,
      linearizedA, hProj] using hAl.fun_mul hT
  have hLt : Tendsto (line y) (𝓝 (0 : ℂ)) (𝓝 (embed y)) := by
    simpa only [line_zero] using (line_derivative y).continuousAt.tendsto
  intro i
  have hN := mixed_line_derivative U y i (hU i)
    (Pi.single (normalIndex 0 2) (1 : ℂ))
  rw [embed_normal_direction] at hN
  have hR := (hF i).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hTerm i j a)))
  have he : (fun t : ℂ => directional (Pi.single (normalIndex 1 2) (1 : ℂ)) (U i) (line y t))
      =ᶠ[𝓝 0] (fun t : ℂ => F0 i (sourceTuple 1 2 16 U (line y t)) +
        ∑ j : Fin 16, ∑ a : Fin 2,
          A i j a (sourceTuple 1 2 16 U (line y t)) *
            directional (Pi.single (tangentIndex 1 2 a) (1 : ℂ)) (U j) (line y t)) := by
    filter_upwards [hLt.eventually hEquation] with t ht
    exact ht i
  exact hN.unique (hR.congr_of_eventuallyEq he)

private theorem variation_plane_zero
    (U : Fin 16 → FullPoint → ℂ) (y : SmallPoint)
    (hU : ∀ i, AnalyticAt ℂ (U i) (embed y))
    (hPlane : ∀ᶠ x in 𝓝 (embed y), x (normalIndex 1 2) = 0 → ∀ i, U i x = 0)
    (hy : y (normalIndex 0 2) = 0) (i : Fin 16) : variation U i y = 0 := by
  have hLt : Tendsto (line y) (𝓝 (0 : ℂ)) (𝓝 (embed y)) := by
    simpa only [line_zero] using (line_derivative y).continuousAt.tendsto
  have hz : (fun t : ℂ => U i (line y t)) =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
    filter_upwards [hLt.eventually hPlane] with t ht
    apply ht ?_ i
    simpa only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, parameter_normal_zero,
      mul_zero, add_zero, embed_normal] using hy
  have h := (hU i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_derivative y) (line_zero y).symm
  have he : deriv (fun t : ℂ => U i (line y t)) 0 = 0 :=
    hz.deriv_eq.trans (deriv_const 0 (0 : ℂ))
  exact h.deriv.symm.trans he

/-- Actual amplitude differentiation produces the computed homogeneous
linear system and its zero analytic variation. The explicit forcing
condition is ONLY the parameter derivative of the SAME F0 at zero state.
No linearized PDE/derivative/uniqueness witness is assumed. -/
theorem variation_equation_and_zero
    (F0 : Fin 16 → FullSource → ℂ)
    (A : Fin 16 → Fin 16 → Fin 2 → FullSource → ℂ)
    (U : Fin 16 → FullPoint → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hBackground : ∀ᶠ y in 𝓝 (0 : SmallPoint), ∀ i, U i (embed y) = 0)
    (hPlane : ∀ᶠ x in 𝓝 (0 : FullPoint), x (normalIndex 1 2) = 0 → ∀ i, U i x = 0)
    (hEquation : ∀ᶠ x in 𝓝 (0 : FullPoint), Equation 1 2 16 F0 A U x)
    (hForce : ∀ᶠ y in 𝓝 (0 : SmallPoint), ∀ i,
      fderiv ℂ (F0 i) (baseSourceCLM y)
        (Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ)) = 0) :
    (∀ i, AnalyticAt ℂ (variation U i) 0) ∧
    (∀ᶠ y in 𝓝 (0 : SmallPoint),
      Equation 0 2 16 (linearizedF0 F0) (linearizedA A) (variation U) y) ∧
    (fun y : SmallPoint => fun i => variation U i y) =ᶠ[𝓝 0] (fun _ => (0 : Fin 16 → ℂ)) := by
  classical
  have hE : Tendsto embed (𝓝 (0 : SmallPoint)) (𝓝 (0 : FullPoint)) := by
    simpa only [map_zero] using embed.continuous.tendsto 0
  have hQ : Tendsto baseSourceCLM (𝓝 (0 : SmallPoint)) (𝓝 (0 : FullSource)) := by
    simpa only [map_zero] using baseSourceCLM.continuous.tendsto 0
  have hUN : ∀ᶠ y in 𝓝 (0 : SmallPoint), ∀ i, AnalyticAt ℂ (U i) (embed y) :=
    Filter.eventually_all.mpr (fun i => hE.eventually (hU i).eventually_analyticAt)
  have hFN : ∀ᶠ y in 𝓝 (0 : SmallPoint), ∀ i, AnalyticAt ℂ (F0 i) (baseSourceCLM y) :=
    Filter.eventually_all.mpr (fun i => hQ.eventually (hF0 i).eventually_analyticAt)
  have hAN : ∀ᶠ y in 𝓝 (0 : SmallPoint), ∀ i j a,
      AnalyticAt ℂ (A i j a) (baseSourceCLM y) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j =>
      Filter.eventually_all.mpr (fun a => hQ.eventually (hA i j a).eventually_analyticAt)))
  have hV (i : Fin 16) : AnalyticAt ℂ (variation U i) 0 := by
    have h : AnalyticAt ℂ (directional parameterDirection (U i)) (embed 0) := by
      simpa only [map_zero] using analyticAt_directional (hU i) parameterDirection
    exact h.comp (f := embed) (embed.analyticAt 0)
  have hVEq : ∀ᶠ y in 𝓝 (0 : SmallPoint),
      Equation 0 2 16 (linearizedF0 F0) (linearizedA A) (variation U) y := by
    filter_upwards [hUN, hFN, hAN, hBackground.eventually_nhds,
      hE.eventually hEquation.eventually_nhds, hForce] with y hu hf ha hb he hforce
    exact point_linearized_equation F0 A U y hu hf ha hb he hforce
  have hVP (i : Fin 16) : ∀ᶠ y in 𝓝 (0 : SmallPoint),
      y (normalIndex 0 2) = 0 → variation U i y = 0 := by
    filter_upwards [hUN, hE.eventually hPlane.eventually_nhds] with y hu hp
    intro hy
    exact variation_plane_zero U y hu hp hy i
  have hZeroEq : ∀ y : SmallPoint,
      Equation 0 2 16 (linearizedF0 F0) (linearizedA A) (fun _ _ => 0) y := by
    intro y i
    change fderiv ℂ (fun _ : SmallPoint => (0 : ℂ)) y
        (Pi.single (normalIndex 0 2) (1 : ℂ)) =
      linearizedF0 F0 i (sourceTuple 0 2 16 (fun _ _ => 0) y) +
      ∑ j : Fin 16, ∑ a : Fin 2,
        linearizedA A i j a (sourceTuple 0 2 16 (fun _ _ => 0) y) *
          fderiv ℂ (fun _ : SmallPoint => (0 : ℂ)) y
            (Pi.single (tangentIndex 0 2 a) (1 : ℂ))
    simp [linearizedF0, sourceTuple]
  obtain ⟨hLF, hLA⟩ := linearized_coefficients_analytic F0 A hF0 hA
  have hUnique := CKActualQuasilinearPDEGerm.actual_analytic_germ_unique
    0 2 16 (linearizedF0 F0) (linearizedA A) hLF hLA
    (variation U) (fun _ _ => 0) hV (fun _ => analyticAt_const)
    hVP (fun _ => Filter.Eventually.of_forall (fun _ _ => rfl))
    (fun i => hVEq.mono (fun _ hy => hy i))
    (fun i => Filter.Eventually.of_forall (fun y => hZeroEq y i))
  exact ⟨hV, hVEq, hUnique⟩

end ProjectiveTwistorEinsteinGerms.CKParameterFirstVariation16


namespace ProjectiveTwistorEinsteinGerms.ActualSelectedConstraintAmplitudeVariation

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualConstraintFirstOrderSystem ActualConstraintFiniteCKAdapter
open ActualConstraintFirstOrderIntegrability ActualConstraintGradientLinearData
open ActualConstraintPaperInitialProfile CKMajorizedSeriesAnalyticReconstruction DirectionalDerivatives
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private abbrev FPoint := CKParameterFirstVariation16.FullPoint
private abbrev SPoint := CKParameterFirstVariation16.SmallPoint
private abbrev FSource := CKParameterFirstVariation16.FullSource
private abbrev ASource := (CKBase ℂ × ℂ) × FiniteState
private abbrev Param (N : Nat) := ActualFiniteWaveConstraintData.FiniteParameters N × ℂ

private def paramIndex : Fin (1 + 1 + 2) := (jointIndexEquiv 1 2).symm (some (.inl (0 : Fin 1)))
private def sourceDirection : FSource := Pi.single (.inl (some (.inl (0 : Fin 1)))) 1

private def baseCLM : FPoint →L[ℂ] CKBase ℂ :=
  ((ContinuousLinearMap.proj paramIndex).prod (0 : FPoint →L[ℂ] ℂ)).prod
    ((ContinuousLinearMap.proj (ActualQuasilinearInitialProfile.normalIndex 1 2)).prod
      (ContinuousLinearMap.pi (fun a : Fin 2 => ContinuousLinearMap.proj
        (ActualQuasilinearInitialProfile.tangentIndex 1 2 a))))

private def coefficientCLM : FPoint →L[ℂ] CoefficientBase ℂ := chartCoefficientCLM.comp baseCLM
private def pointCLM : FPoint →L[ℂ] Point := (ContinuousLinearMap.snd ℂ ℂ Point).comp coefficientCLM

private theorem coefficient_apply (x : FPoint) : coefficientCLM x = (x paramIndex, pointCLM x) := rfl

private def amplitudeCLM (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    ℂ →L[ℂ] ActualFiniteWaveConstraintData.FiniteParameters N :=
  ContinuousLinearMap.pi (fun j => w j • ContinuousLinearMap.id ℂ ℂ)

private theorem amplitude_apply (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) (s : ℂ) :
    amplitudeCLM N w s = s • w := by
  funext j
  simp [amplitudeCLM, smul_eq_mul, mul_comm]

private def selectedCLM (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    CoefficientBase ℂ →L[ℂ] CoefficientBase (Param N) :=
  (((amplitudeCLM N w).comp (ContinuousLinearMap.fst ℂ ℂ Point)).prod
    (0 : CoefficientBase ℂ →L[ℂ] ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ Point)

private theorem selected_apply (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (v : CoefficientBase ℂ) : selectedCLM N w v = ((v.1 • w, 0), v.2) := by
  change ((amplitudeCLM N w v.1, (0 : ℂ)), v.2) = _
  rw [amplitude_apply]

private def gammaLine (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) : ℂ → SpatialField :=
  fun a => ActualFiniteWaveConstraintData.Mbar N (a • w)
private def sigmaLine (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) : ℂ → SpatialField :=
  fun a => ActualFiniteWaveConstraintData.selectedSigma N (a • w)

private def sourceNativeCLM : FSource →L[ℂ] FPoint := ContinuousLinearMap.pi
  (fun j => ContinuousLinearMap.proj (.inl (jointIndexEquiv 1 2 j)))
private def sourceCLM : FSource →L[ℂ] ASource :=
  ((baseCLM.comp sourceNativeCLM).prod (0 : FSource →L[ℂ] ℂ)).prod
    (ContinuousLinearMap.pi (fun i : Fin 16 => ContinuousLinearMap.proj (.inr i)))
private def F0 (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (i : Fin 16) (s : FSource) : ℂ :=
  sourceF0 (gammaLine N w) (sigmaLine N w) (unitProfile ℂ) (sourceCLM s) i
private def A (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (i j : Fin 16) (a : Fin 2) (s : FSource) : ℂ := sourceA (gammaLine N w) (sourceCLM s) i j a

private theorem gamma_analytic (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (x : Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase ℂ => gammaLine N w v.1 v.2 i j) (0, x) := by
  simpa only [gammaLine, ActualFiniteWaveConstraintData.Mbar, ActualTTSeedSourceForcing.amplitude_line] using
    TTScalarCurvatureVariation.analyticAt_line_metric N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w) (0, x) i j

private theorem sigma_analytic (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (x : Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase ℂ => sigmaLine N w v.1 v.2 i j) (0, x) := by
  simpa only [sigmaLine, ActualFiniteWaveConstraintData.selectedSigma,
    ActualTTSeedSourceForcing.amplitude_line] using
    ActualTTSeedConstraintForcing.sigma_line_analytic N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j

private theorem gamma_symmetric (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (a : ℂ) (x : Point) (i j : SpatialIndex) : gammaLine N w a x i j = gammaLine N w a x j i :=
  ActualTTConstraintSeed.barGamma_symmetric N
    (ActualFiniteWaveConstraintData.amplitudeIsometry N (a • w)) x i j

private theorem actual_data (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    (∀ (s : ASource) (D : FiniteTangent) (i : Fin 16),
      finiteShiftedRhs (gammaLine N w) (sigmaLine N w) s.1.2 (unitProfile ℂ) s.1.1 (s.2, D) i =
        sourceF0 (gammaLine N w) (sigmaLine N w) (unitProfile ℂ) s i +
          ∑ j : Fin 16, ∑ a : Fin 2, sourceA (gammaLine N w) s i j a * D a j) ∧
    AnalyticAt ℂ (sourceF0 (gammaLine N w) (sigmaLine N w) (unitProfile ℂ)) (0 : ASource) ∧
    ∀ i j a, AnalyticAt ℂ (fun s : ASource => sourceA (gammaLine N w) s i j a) 0 := by
  have hc : chartCoefficientCLM (0 : ASource).1.1 = ((0 : ℂ), (0 : Point)) := by
    change chartCoefficientCLM (0 : CKBase ℂ) = (0 : CoefficientBase ℂ)
    exact map_zero _
  apply actual_gradient_linear_data (gammaLine N w) (sigmaLine N w) (unitProfile ℂ) 0 analyticAt_const
    (gamma_symmetric N w)
  · simpa only [hc] using gamma_analytic N w 0
  · simp [gammaLine, ActualFiniteWaveConstraintData.Mbar, ActualTTConstraintSeed.barGamma_zero]
  · simp [gammaLine, ActualFiniteWaveConstraintData.Mbar, ActualTTConstraintSeed.barGamma_zero]
  · simpa only [hc] using sigma_analytic N w 0
  · exact (unitProfile_analytic_and_phi_unit (P := ℂ) (0 : CKBase ℂ)).2

private theorem coefficients_analytic (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    (∀ i, AnalyticAt ℂ (F0 N w i) 0) ∧ ∀ i j a, AnalyticAt ℂ (A N w i j a) 0 := by
  have hd := actual_data N w
  constructor
  · intro i
    let L : FiniteState →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have h := (L.analyticAt _).comp (f := sourceF0 (gammaLine N w) (sigmaLine N w) (unitProfile ℂ)) hd.2.1
    have he : AnalyticAt ℂ
        (fun s : ASource => sourceF0 (gammaLine N w) (sigmaLine N w) (unitProfile ℂ) s i)
        (sourceCLM 0) := by simpa only [map_zero, L, ContinuousLinearMap.proj_apply] using! h
    exact he.comp (f := sourceCLM) (sourceCLM.analyticAt 0)
  · intro i j a
    have h : AnalyticAt ℂ (fun s : ASource => sourceA (gammaLine N w) s i j a) (sourceCLM 0) := by
      simpa only [map_zero] using hd.2.2 i j a
    exact h.comp (f := sourceCLM) (sourceCLM.analyticAt 0)

private theorem source_tuple (U : Fin 16 → FPoint → ℂ) (x : FPoint) :
    sourceCLM (CKActualQuasilinearPDEGerm.sourceTuple 1 2 16 U x) =
      ((baseCLM x, 0), fun i => U i x) := by
  have hn : sourceNativeCLM (CKActualQuasilinearPDEGerm.sourceTuple 1 2 16 U x) = x := by
    funext j
    simp [sourceNativeCLM, CKActualQuasilinearPDEGerm.sourceTuple]
  apply Prod.ext
  · apply Prod.ext
    · simpa only [sourceCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply] using
        congrArg baseCLM hn
    · simp [sourceCLM]
  · funext i
    simp [sourceCLM, CKActualQuasilinearPDEGerm.sourceTuple]

private theorem base_directions :
    baseCLM (Pi.single (ActualQuasilinearInitialProfile.normalIndex 1 2) (1 : ℂ)) =
      (normalDirection : CKBase ℂ) ∧
    ∀ a : Fin 2, baseCLM (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 1 2 a) (1 : ℂ)) =
      (tangentDirection a : CKBase ℂ) := by
  classical
  constructor
  · ext <;> simp [baseCLM, normalDirection, paramIndex,
      ActualQuasilinearInitialProfile.normalIndex, ActualQuasilinearInitialProfile.tangentIndex,
      (jointIndexEquiv 1 2).symm.injective.eq_iff]
  · intro a
    ext <;> simp [baseCLM, tangentDirection, paramIndex, Pi.single_apply,
      ActualQuasilinearInitialProfile.normalIndex, ActualQuasilinearInitialProfile.tangentIndex,
      (jointIndexEquiv 1 2).symm.injective.eq_iff]

private def corrected (W : CoefficientBase ℂ → State) (v : CKBase ℂ) : State :=
  chartPullback W v - unitState
private def finiteCorrected (W : CoefficientBase ℂ → State) (v : CKBase ℂ) : FiniteState :=
  stateIsometry (corrected W v)
private def native (W : CoefficientBase ℂ → State) (i : Fin 16) (x : FPoint) : ℂ :=
  finiteCorrected W (baseCLM x) i

private theorem corrected_analytic (W : CoefficientBase ℂ → State) (v : CKBase ℂ)
    (hW : AnalyticAt ℂ W (chartCoefficientCLM v)) :
    AnalyticAt ℂ (corrected W) v ∧ AnalyticAt ℂ (finiteCorrected W) v := by
  have hc : AnalyticAt ℂ (corrected W) v :=
    (hW.comp (f := chartCoefficientCLM) (chartCoefficientCLM.analyticAt v)).fun_sub analyticAt_const
  exact ⟨hc, (stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
    (f := corrected W) hc⟩

private theorem native_derivatives (F : CKBase ℂ → FiniteState) (x : FPoint)
    (hF : AnalyticAt ℂ F (baseCLM x)) (i : Fin 16) :
    fderiv ℂ (fun z => F (baseCLM z) i) x
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex 1 2) (1 : ℂ)) =
        ActualConstraintFiniteCKAdapter.normalDerivative F (baseCLM x) i ∧
    ∀ a : Fin 2, fderiv ℂ (fun z => F (baseCLM z) i) x
      (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 1 2 a) (1 : ℂ)) =
        ActualConstraintFiniteCKAdapter.tangentDerivative F (baseCLM x) a i := by
  let L : FiniteState →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have h : HasFDerivAt (fun z => F (baseCLM z) i)
      (L.comp ((fderiv ℂ F (baseCLM x)).comp baseCLM)) x :=
    L.hasFDerivAt.comp x (hF.differentiableAt.hasFDerivAt.comp x baseCLM.hasFDerivAt)
  constructor
  · rw [h.fderiv]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      base_directions.1, ActualConstraintFiniteCKAdapter.normalDerivative]
  · intro a
    rw [h.fderiv]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      base_directions.2 a, ActualConstraintFiniteCKAdapter.tangentDerivative]

private theorem native_equation (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (W : CoefficientBase ℂ → State) (x : FPoint)
    (hW : AnalyticAt ℂ W (coefficientCLM x))
    (he : PointEquation (gammaLine N w) (sigmaLine N w) 0 W (coefficientCLM x)) :
    ActualQuasilinearInitialProfile.Equation 1 2 16 (F0 N w) (A N w) (native W) x := by
  let v := baseCLM x
  have hChart := (point_equation_iff_chart (gammaLine N w) (sigmaLine N w) 0 W v hW).mp he
  have hShift : stateShift (unitProfile ℂ) (corrected W) = chartPullback W := by
    funext v
    change unitState + (chartPullback W v - unitState) = chartPullback W v
    abel
  obtain ⟨hC, hF⟩ := corrected_analytic W v hW
  have hFinite := (equation_iff_finite_shifted (gammaLine N w) (sigmaLine N w) 0
    (unitProfile ℂ) (corrected W) v analyticAt_const hC).mp (by rw [hShift]; exact hChart)
  have ht (j : Fin 16) (a : Fin 2) :
      fderiv ℂ (native W j) x (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 1 2 a) (1 : ℂ)) =
        ActualConstraintFiniteCKAdapter.tangentDerivative (finiteCorrected W) v a j :=
    (native_derivatives (finiteCorrected W) x hF j).2 a
  intro i
  have hn : fderiv ℂ (native W i) x
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex 1 2) (1 : ℂ)) =
        ActualConstraintFiniteCKAdapter.normalDerivative (finiteCorrected W) v i :=
    (native_derivatives (finiteCorrected W) x hF i).1
  rw [hn]
  simp_rw [ht]
  have h : ActualConstraintFiniteCKAdapter.normalDerivative (finiteCorrected W) v i =
      finiteShiftedRhs (gammaLine N w) (sigmaLine N w) 0 (unitProfile ℂ) v
        (finiteCorrected W v, ActualConstraintFiniteCKAdapter.tangentDerivative (finiteCorrected W) v) i :=
    congrFun hFinite i
  have ha := (actual_data N w).1 ((v, 0), finiteCorrected W v)
    (ActualConstraintFiniteCKAdapter.tangentDerivative (finiteCorrected W) v) i
  exact h.trans (by simpa only [F0, A, source_tuple, native, v] using ha)

private theorem forcing_line (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (y : SPoint) (s : ℂ) (i : Fin 16) :
    F0 N w i (CKParameterFirstVariation16.baseSourceCLM y + s • sourceDirection) =
      sourceF0 (ActualFiniteWaveConstraintData.Mbar N) (ActualFiniteWaveConstraintData.selectedSigma N)
        (unitProfile (ActualFiniteWaveConstraintData.FiniteParameters N))
        ((((s • w, 0), (y (ActualQuasilinearInitialProfile.normalIndex 0 2),
          fun a => y (ActualQuasilinearInitialProfile.tangentIndex 0 2 a))), 0), 0) i := by
  have hs : sourceCLM (CKParameterFirstVariation16.baseSourceCLM y + s • sourceDirection) =
      (((((s, 0), (y (ActualQuasilinearInitialProfile.normalIndex 0 2),
        fun a => y (ActualQuasilinearInitialProfile.tangentIndex 0 2 a))), 0), 0) : ASource) := by
    ext <;> simp [sourceCLM, sourceNativeCLM, baseCLM, paramIndex, sourceDirection,
      CKParameterFirstVariation16.baseSourceCLM, ActualQuasilinearInitialProfile.normalIndex,
      ActualQuasilinearInitialProfile.tangentIndex, Pi.single_apply]
  simp only [F0, hs, ActualTTSeedSourceForcing.source_unit_profile, gammaLine, sigmaLine]

private theorem forcing_zero (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    ∀ᶠ y in 𝓝 (0 : SPoint), ∀ i,
      fderiv ℂ (F0 N w i) (CKParameterFirstVariation16.baseSourceCLM y) sourceDirection = 0 := by
  have hT : Tendsto CKParameterFirstVariation16.baseSourceCLM
      (𝓝 (0 : SPoint)) (𝓝 (0 : FSource)) := by
    simpa only [map_zero] using CKParameterFirstVariation16.baseSourceCLM.continuous.tendsto 0
  have hf : ∀ᶠ y in 𝓝 (0 : SPoint), ∀ i, AnalyticAt ℂ (F0 N w i)
      (CKParameterFirstVariation16.baseSourceCLM y) :=
    Filter.eventually_all.mpr (fun i => hT.eventually ((coefficients_analytic N w).1 i).eventually_analyticAt)
  filter_upwards [hf] with y hy
  intro i
  have hZero := (ActualTTSeedSourceForcing.selected_sourceF0_forcing_zero N w 0
    (y (ActualQuasilinearInitialProfile.normalIndex 0 2))
      (fun a => y (ActualQuasilinearInitialProfile.tangentIndex 0 2 a))).2.1 i
  have hZ : HasDerivAt (fun s : ℂ => F0 N w i
      (CKParameterFirstVariation16.baseSourceCLM y + s • sourceDirection)) 0 0 := by
    simpa only [forcing_line] using hZero
  have h := (hy i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_affine_line (CKParameterFirstVariation16.baseSourceCLM y) sourceDirection) (by simp)
  exact h.unique hZ

private theorem lift_analytic {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (X : P → VectorField) (phi : P → Point → ℂ) (v : CoefficientBase P)
    (hX : ∀ k, AnalyticAt ℂ (fun u : CoefficientBase P => X u.1 u.2 k) v)
    (hp : AnalyticAt ℂ (fun u : CoefficientBase P => phi u.1 u.2) v) :
    AnalyticAt ℂ (fun u : CoefficientBase P => actualState (value (X u.1) (phi u.1)) u.2) v := by
  apply AnalyticAt.pi
  intro row
  apply AnalyticAt.pi
  intro c
  cases row with
  | none => cases c with
    | inl k => exact hX k
    | inr u => exact hp
  | some a => cases c with
    | inl k => exact analyticAt_joint_spatialPartial (hX k) a
    | inr u => exact analyticAt_joint_spatialPartial hp a

private def stateField (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (X : Param N → VectorField) (phi : Param N → Point → ℂ) (v : CoefficientBase ℂ) : State :=
  actualState (value (X (v.1 • w, 0)) (phi (v.1 • w, 0))) v.2

private theorem lift_unit_of_slice (X : VectorField) (phi : Point → ℂ)
    (h : (fun s : SpatialPoint => (X (slicePoint 0 s), phi (slicePoint 0 s))) =ᶠ[𝓝 0]
      (fun _ => ((0 : SpatialVector), (1 : ℂ)))) :
    (fun s : SpatialPoint => actualState (value X phi) (slicePoint 0 s)) =ᶠ[𝓝 0] (fun _ => unitState) := by
  filter_upwards [h, h.eventuallyEq_nhds] with s hs hn
  funext row c
  cases row with
  | none => cases c with
    | inl k => exact congrFun (congrArg Prod.fst hs) k
    | inr u => exact congrArg Prod.snd hs
  | some a => cases c with
    | inl k =>
      exact ActualGaussianSelectedZeroAmplitudeFlow.slice_partial_const
        (hn.mono (fun z hz => congrFun (congrArg Prod.fst hz) k)) a
    | inr u =>
      exact ActualGaussianSelectedZeroAmplitudeFlow.slice_partial_const
        (hn.mono (fun z hz => congrArg Prod.snd hz)) a

private theorem lift_unit_on_plane (X : VectorField) (phi : Point → ℂ) (x : Point)
    (hx : x normalCoordinate = 0)
    (h : ∀ᶠ y in 𝓝 x, y normalCoordinate = 0 →
      (∀ k, X y k = 0) ∧ phi y = 1 ∧
      (∀ k, spatialPartial 0 (fun z => X z k) y = 0) ∧ spatialPartial 0 phi y = 0) :
    actualState (value X phi) x = unitState := by
  have hp := h.self_of_nhds hx
  funext row c
  cases row with
  | none => cases c with
    | inl k => exact hp.1 k
    | inr u => exact hp.2.1
  | some a =>
    revert c
    refine Fin.cases ?_ (fun b => ?_) a
    · intro c
      cases c with
      | inl k => exact hp.2.2.1 k
      | inr u => exact hp.2.2.2
    · intro c
      cases c with
      | inl k =>
        exact ActualGaussianSelectedZeroAmplitudeConstraint.tangent_partial_of_plane
          (h.mono (fun y hy hn => (hy hn).1 k)) hx b
      | inr u =>
        exact ActualGaussianSelectedZeroAmplitudeConstraint.tangent_partial_of_plane
          (h.mono (fun y hy hn => (hy hn).2.1)) hx b

private theorem point_line (y : SPoint) (s : ℂ) :
    pointCLM (CKParameterFirstVariation16.embed y + s • CKParameterFirstVariation16.parameterDirection) =
      ActualGaussianSelectedZeroAmplitudeConstraint.pointCLM y := by
  funext b
  obtain ⟨a, rfl⟩ := chartIndex.surjective b
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [pointCLM, coefficientCLM, baseCLM, chartCoefficientCLM,
      ActualGaussianSelectedZeroAmplitudeConstraint.pointCLM, ckPointCLM, gaussianPointCLM]
  · refine Fin.cases ?_ (fun b => ?_) a <;>
      simp [pointCLM, coefficientCLM, baseCLM, chartCoefficientCLM, paramIndex,
        CKParameterFirstVariation16.embed, CKParameterFirstVariation16.parameterDirection,
        ActualGaussianSelectedZeroAmplitudeConstraint.pointCLM, ckPointCLM, gaussianPointCLM, spatialChartCLM,
        ActualQuasilinearInitialProfile.normalIndex, ActualQuasilinearInitialProfile.tangentIndex,
        (jointIndexEquiv 1 2).symm.injective.eq_iff]

private theorem parameter_line (y : SPoint) (s : ℂ) :
    (CKParameterFirstVariation16.embed y + s • CKParameterFirstVariation16.parameterDirection) paramIndex = s := by
  simp [paramIndex, CKParameterFirstVariation16.embed, CKParameterFirstVariation16.parameterDirection]

private theorem native_value_line (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (X : Param N → VectorField) (phi : Param N → Point → ℂ) (y : SPoint) (s : ℂ) (c : Component) :
    native (stateField N w X phi) (indexEquiv (none, c))
      (CKParameterFirstVariation16.embed y + s • CKParameterFirstVariation16.parameterDirection) =
      value (X (s • w, 0)) (phi (s • w, 0))
        (ActualGaussianSelectedZeroAmplitudeConstraint.pointCLM y) c - unitState none c := by
  simp only [native, finiteCorrected, stateIsometry_apply_index, corrected, chartPullback,
    Pi.sub_apply, stateField, actualState, baseCLM,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply]
  change value (X (((CKParameterFirstVariation16.embed y + s • CKParameterFirstVariation16.parameterDirection)
      paramIndex) • w, 0))
    (phi (((CKParameterFirstVariation16.embed y + s • CKParameterFirstVariation16.parameterDirection)
      paramIndex) • w, 0))
    (pointCLM (CKParameterFirstVariation16.embed y + s • CKParameterFirstVariation16.parameterDirection)) c -
      unitState none c = _
  rw [point_line, parameter_line]

/-- Attach to ANY SAME selected VC/VG contract. The actual corrected16
lift,source coefficients,PDE,zero background/whole Cauchy plane and actual
forcing column are all constructed. No new solution/linearized PDE witness.
Conclusion is Gaussian-time0 SPATIAL germ,arbitrary complex amplitude w. -/
theorem same_selected_constraint_variation_zero (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    let UC := ActualConstraintJointLambdaSolution.jointState
      (ActualFiniteWaveConstraintData.parameterCount N) 0 0 VC
    let X := recoveredX UC
    let phi := recoveredPhi UC
    (fun y : SpatialPoint =>
      ((fun k : SpatialIndex => deriv (fun s : ℂ => X (s • w, 0) (slicePoint 0 y) k) 0),
        deriv (fun s : ℂ => phi (s • w, 0) (slicePoint 0 y)) 0)) =ᶠ[𝓝 0]
      (fun _ => ((0 : SpatialVector), (0 : ℂ))) := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let UC := ActualConstraintJointLambdaSolution.jointState q 0 0 VC
  let X := recoveredX UC
  let phi := recoveredPhi UC
  let W := stateField N w X phi
  let c : CoefficientBase (Param N) := ((0, 0), 0)
  have hc0 : (0 : CoefficientBase (Param N)) = c := rfl
  have hContract0 := hContract
  obtain ⟨_hUC, hX, hp, _hFlow, hData, _hRows, _hSpatial, _hGProfile, hCPlane⟩ := hContract0
  have hc : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have hX0 (k : SpatialIndex) : AnalyticAt ℂ (fun v : CoefficientBase (Param N) => X v.1 v.2 k) c :=
    ((ContinuousLinearMap.proj k : SpatialVector →L[ℂ] ℂ).analyticAt _).comp
      (f := fun v : CoefficientBase (Param N) => X v.1 v.2) (hX c hc)
  have hLift := lift_analytic X phi c hX0 (hp c hc)
  have hW0 : AnalyticAt ℂ W (0 : CoefficientBase ℂ) := by
    have he : selectedCLM N w (0 : CoefficientBase ℂ) = c := (map_zero _).trans hc0
    have h := hLift.comp_of_eq ((selectedCLM N w).analyticAt (0 : CoefficientBase ℂ)) he
    simpa only [Function.comp_def, W, stateField, selected_apply] using! h
  obtain ⟨hC0, hFState0⟩ := corrected_analytic W (0 : CKBase ℂ) (by simpa only [map_zero] using hW0)
  have hU (i : Fin 16) : AnalyticAt ℂ (native W i) 0 := by
    let L : FiniteState →L[ℂ] ℂ := ContinuousLinearMap.proj i
    have hAt : AnalyticAt ℂ (finiteCorrected W) (baseCLM 0) := by
      simpa only [map_zero] using hFState0
    have h := ((L.analyticAt _).comp (f := finiteCorrected W) hAt).comp
      (f := baseCLM) (baseCLM.analyticAt 0)
    simpa only [native, map_zero, L, ContinuousLinearMap.proj_apply] using! h
  have hNativeT : Tendsto ((selectedCLM N w).comp coefficientCLM)
      (𝓝 (0 : FPoint)) (𝓝 c) := by
    simpa only [map_zero, hc0] using ((selectedCLM N w).comp coefficientCLM).continuous.tendsto 0
  have hDomain : ∀ᶠ x in 𝓝 (0 : FPoint), selectedCLM N w (coefficientCLM x) ∈ Metric.ball c r :=
    hNativeT.eventually (Metric.ball_mem_nhds c hr)
  have hCt : Tendsto coefficientCLM (𝓝 (0 : FPoint)) (𝓝 (0 : CoefficientBase ℂ)) := by
    simpa only [map_zero] using coefficientCLM.continuous.tendsto 0
  have hd0 : (gammaLine N w 0 0).det ≠ 0 := by
    simp [gammaLine, ActualFiniteWaveConstraintData.Mbar, ActualTTConstraintSeed.barGamma_zero]
  have hi0 : (gammaLine N w 0 0)⁻¹ 0 0 ≠ 0 := by
    simp [gammaLine, ActualFiniteWaveConstraintData.Mbar, ActualTTConstraintSeed.barGamma_zero]
  have hUnits := eventually_joint_normal_units (gammaLine N w) (gamma_analytic N w 0) hd0 hi0
  have hPDE : ∀ᶠ x in 𝓝 (0 : FPoint),
      ActualQuasilinearInitialProfile.Equation 1 2 16 (F0 N w) (A N w) (native W) x := by
    filter_upwards [hDomain, hCt.eventually hW0.eventually_analyticAt, hCt.eventually hUnits]
      with x hx hWx hUnit
    let v := coefficientCLM x
    have hSelected : ((v.1 • w, 0), v.2) ∈ Metric.ball c r := by simpa only [selected_apply] using hx
    have hXAt (k : SpatialIndex) : AnalyticAt ℂ (fun y => X (v.1 • w, 0) y k) v.2 :=
      (((ContinuousLinearMap.proj k : SpatialVector →L[ℂ] ℂ).analyticAt _).comp
        (f := fun u : CoefficientBase (Param N) => X u.1 u.2) (hX _ hSelected)).comp
          (f := fun y : Point => ((v.1 • w, 0), y)) (analyticAt_const.prod analyticAt_id)
    have hpAt : AnalyticAt ℂ (phi (v.1 • w, 0)) v.2 :=
      (hp _ hSelected).comp (f := fun y : Point => ((v.1 • w, 0), y)) (analyticAt_const.prod analyticAt_id)
    have hgAt (i j : SpatialIndex) : AnalyticAt ℂ (fun y => gammaLine N w v.1 y i j) v.2 :=
      (ActualTTConstraintSeed.analyticAt_barGamma N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N (v.1 • w), v.2) i j).comp
          (f := fun y : Point => (ActualFiniteWaveConstraintData.amplitudeIsometry N (v.1 • w), y))
          (analyticAt_const.prod analyticAt_id)
    have hsAt (i j : SpatialIndex) : AnalyticAt ℂ (fun y => sigmaLine N w v.1 y i j) v.2 :=
      (ActualTTConstraintSeed.analyticAt_Sigma N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N (v.1 • w), v.2) hUnit.1 i j).comp
          (f := fun y : Point => (ActualFiniteWaveConstraintData.amplitudeIsometry N (v.1 • w), y))
          (analyticAt_const.prod analyticAt_id)
    have hd := hData ((v.1 • w, 0), v.2) hSelected
    have he := (actual_constraints_iff_first_order (gammaLine N w v.1) (sigmaLine N w v.1)
      (X (v.1 • w, 0)) (phi (v.1 • w, 0)) 0 v.2 (gamma_symmetric N w v.1)
      hgAt hUnit.1 hUnit.2 hXAt hpAt hd.2.2.2 hsAt).mp ⟨hd.2.1, hd.2.2.1⟩
    have hPoint : PointEquation (gammaLine N w) (sigmaLine N w) 0 W v := he
    exact native_equation N w W x hWx hPoint
  have hPlane : ∀ᶠ x in 𝓝 (0 : FPoint),
      x (ActualQuasilinearInitialProfile.normalIndex 1 2) = 0 → ∀ i, native W i x = 0 := by
    filter_upwards [hDomain] with x hx
    intro hn i
    let v := coefficientCLM x
    have hSelected : ((v.1 • w, 0), v.2) ∈ Metric.ball c r := by simpa only [selected_apply] using hx
    have hFixed := ActualGaussianSymmetricEvolution.fixed_parameter_near hSelected
    have hNormal : v.2 normalCoordinate = 0 := by
      exact (ckPoint_coordinates 0 (x (ActualQuasilinearInitialProfile.normalIndex 1 2))
        (fun a => x (ActualQuasilinearInitialProfile.tangentIndex 1 2 a))).2.1.trans hn
    have hLocal : ∀ᶠ y in 𝓝 v.2, y normalCoordinate = 0 →
        (∀ k, X (v.1 • w, 0) y k = 0) ∧ phi (v.1 • w, 0) y = 1 ∧
        (∀ k, spatialPartial 0 (fun z => X (v.1 • w, 0) z k) y = 0) ∧
        spatialPartial 0 (phi (v.1 • w, 0)) y = 0 := by
      filter_upwards [hFixed] with y hy
      intro hny
      exact (hCPlane ((v.1 • w, 0), y) hy hny).2
    have hState := lift_unit_on_plane (X (v.1 • w, 0)) (phi (v.1 • w, 0)) v.2 hNormal hLocal
    change stateIsometry (W v - unitState) i = 0
    change actualState (value (X (v.1 • w, 0)) (phi (v.1 • w, 0))) v.2 = unitState at hState
    simp only [W, stateField, hState, sub_self, map_zero, Pi.zero_apply]
  have hZero := ActualGaussianSelectedZeroAmplitudeConstraint.zero_slice_of_same_selected_contract
    N rB VC r VG hr hContract
  have hBG := lift_unit_of_slice (X (0, 0)) (phi (0, 0)) hZero.1
  let smallPoint : SPoint →L[ℂ] SpatialPoint := ActualTTConstraintSeed.gaussianSpatialCLM.comp
    ActualGaussianSelectedZeroAmplitudeConstraint.pointCLM
  have hSmallT : Tendsto smallPoint (𝓝 (0 : SPoint)) (𝓝 (0 : SpatialPoint)) := by
    simpa only [map_zero] using smallPoint.continuous.tendsto 0
  have hBackground : ∀ᶠ y in 𝓝 (0 : SPoint), ∀ i, native W i (CKParameterFirstVariation16.embed y) = 0 := by
    filter_upwards [hBG.comp_tendsto hSmallT] with y hy
    change actualState (value (X (0, 0)) (phi (0, 0))) (slicePoint 0 (smallPoint y)) = unitState at hy
    intro i
    have hpnt : ActualGaussianSelectedZeroAmplitudeConstraint.pointCLM y = slicePoint 0 (smallPoint y) := by
      funext b
      obtain ⟨a, rfl⟩ := chartIndex.surjective b
      refine Fin.cases ?_ (fun a => ?_) a
      · simp [smallPoint, ActualGaussianSelectedZeroAmplitudeConstraint.pointCLM,
          ckPointCLM, gaussianPointCLM, slicePoint]
      · simp [slicePoint_spatial, smallPoint, ActualTTConstraintSeed.gaussianSpatialCLM]
    have hP := point_line y 0
    simp only [zero_smul, add_zero] at hP
    have hAmp : CKParameterFirstVariation16.embed y paramIndex = 0 := by simpa using parameter_line y 0
    change stateIsometry (W (coefficientCLM (CKParameterFirstVariation16.embed y)) - unitState) i = 0
    rw [coefficient_apply]
    simp only [W, stateField, hAmp, zero_smul]
    rw [hP, hpnt, hy, sub_self, map_zero]
    rfl
  obtain ⟨_hVAn, _hLinearPDE, hVarZero⟩ := CKParameterFirstVariation16.variation_equation_and_zero
    (F0 N w) (A N w) (native W) (coefficients_analytic N w).1 (coefficients_analytic N w).2 hU
    hBackground hPlane hPDE (forcing_zero N w)
  have hEmbedT : Tendsto CKParameterFirstVariation16.embed (𝓝 (0 : SPoint)) (𝓝 (0 : FPoint)) := by
    simpa only [map_zero] using CKParameterFirstVariation16.embed.continuous.tendsto 0
  have hUNear : ∀ᶠ y in 𝓝 (0 : SPoint), ∀ i,
      AnalyticAt ℂ (native W i) (CKParameterFirstVariation16.embed y) :=
    Filter.eventually_all.mpr (fun i => hEmbedT.eventually (hU i).eventually_analyticAt)
  have hInverseT : Tendsto ActualGaussianSelectedZeroAmplitudeConstraint.spatialInverseCLM
      (𝓝 (0 : SpatialPoint)) (𝓝 (0 : SPoint)) := by
    simpa only [map_zero] using ActualGaussianSelectedZeroAmplitudeConstraint.spatialInverseCLM.continuous.tendsto 0
  filter_upwards [hVarZero.comp_tendsto hInverseT, hInverseT.eventually hUNear] with y hz ha
  let yy := ActualGaussianSelectedZeroAmplitudeConstraint.spatialInverseCLM y
  have hd (i : Fin 16) : deriv (fun s : ℂ => native W i
      (CKParameterFirstVariation16.embed yy + s • CKParameterFirstVariation16.parameterDirection)) 0 = 0 := by
    have h := line_deriv_eq_directional (ha i) CKParameterFirstVariation16.parameterDirection
    exact h.trans (congrFun hz i)
  apply Prod.ext
  · funext k
    change deriv (fun s : ℂ => X (s • w, 0) (slicePoint 0 y) k) 0 = 0
    have h := hd (indexEquiv (none, .inl k))
    simpa only [W, native_value_line, value, Sum.elim_inl, unitState, unitProfile, sub_zero,
      ActualGaussianSelectedZeroAmplitudeConstraint.point_spatial_inverse, yy] using h
  · change deriv (fun s : ℂ => phi (s • w, 0) (slicePoint 0 y)) 0 = 0
    have h := hd (indexEquiv (none, .inr ()))
    simpa only [W, native_value_line, value, Sum.elim_inr, unitState, unitProfile, deriv_sub_const,
      ActualGaussianSelectedZeroAmplitudeConstraint.point_spatial_inverse, yy] using h

end ProjectiveTwistorEinsteinGerms.ActualSelectedConstraintAmplitudeVariation

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedZeroAmplitudeFlow

/-- Public attachment of the already-proved initial flat slice to the SAME
selected contract. This exposes the existing proof without choosing VC/VG
again or adding a background witness to a caller's assumptions. -/
theorem initial_flat_of_same_selected_contract (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    InitialFlatSlice N VC VG :=
  (attach_initial_flat N rB VC r VG hr hContract).2

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedZeroAmplitudeFlow
