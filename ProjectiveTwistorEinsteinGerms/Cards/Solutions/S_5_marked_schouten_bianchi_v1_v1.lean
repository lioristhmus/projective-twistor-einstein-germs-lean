module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_marked_schouten_bianchi_v1
public import Mathlib.Tactic.NoncommRing

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section

open FixedTangent FormalNormalMetric FormalMetricCurvature
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

private def fcb_dM (a : Index) (A : FormalNormalMetric.Metric R) : FormalNormalMetric.Metric R :=
  Matrix.of fun i j => MvPowerSeries.pderiv a (A i j)

private def fcb_connM (g : FormalNormalMetric.Metric R) (a : Index) :
    FormalNormalMetric.Metric R :=
  Matrix.of fun e c => christoffel g e a c

private def fcb_curvM (g : FormalNormalMetric.Metric R) (a b : Index) :
    FormalNormalMetric.Metric R :=
  Matrix.of fun e c => curvature g a b c e

private def fcb_nablaM (g : FormalNormalMetric.Metric R) (c : Index)
    (T : FormalNormalMetric.Metric R) : FormalNormalMetric.Metric R :=
  fcb_dM c T - (fcb_connM g c)ᵀ * T - T * fcb_connM g c

private def fcb_ricciM (g : FormalNormalMetric.Metric R) : FormalNormalMetric.Metric R :=
  Matrix.of fun a b => ∑ i, curvature g i a b i

private def fcb_curvDeriv (g : FormalNormalMetric.Metric R) (f a b c e : Index) : Series R :=
  MvPowerSeries.pderiv f (curvature g a b c e) +
    (∑ n, christoffel g e f n * curvature g a b c n) -
    (∑ n, curvature g a b n e * christoffel g n f c) -
    (∑ n, christoffel g n f a * curvature g n b c e) -
    (∑ n, christoffel g n f b * curvature g a n c e)

private def fcb_contrM (g : FormalNormalMetric.Metric R) : FormalNormalMetric.Metric R :=
  Matrix.of fun e a => ∑ b, ∑ d, g⁻¹ b d * curvature g a b d e

omit [Algebra ℂ R] in
private theorem fcb_dM_add (a : Index) (A B : FormalNormalMetric.Metric R) :
    fcb_dM a (A + B) = fcb_dM a A + fcb_dM a B := by
  ext i j : 1
  simp only [fcb_dM, Matrix.of_apply, Matrix.add_apply, map_add]

omit [Algebra ℂ R] in
private theorem fcb_dM_sub (a : Index) (A B : FormalNormalMetric.Metric R) :
    fcb_dM a (A - B) = fcb_dM a A - fcb_dM a B := by
  ext i j : 1
  simp only [fcb_dM, Matrix.of_apply, Matrix.sub_apply, map_sub]

omit [Algebra ℂ R] in
private theorem fcb_dM_mul (a : Index) (A B : FormalNormalMetric.Metric R) :
    fcb_dM a (A * B) = fcb_dM a A * B + A * fcb_dM a B := by
  ext i j : 1
  simp only [fcb_dM, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [Algebra ℂ R] in
private theorem fcb_dM_smul (a : Index) (s : Series R) (A : FormalNormalMetric.Metric R) :
    fcb_dM a (s • A) = MvPowerSeries.pderiv a s • A + s • fcb_dM a A := by
  ext i j : 1
  simp only [fcb_dM, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Derivation.leibniz]
  ring

omit [Algebra ℂ R] in
private theorem fcb_dM_transpose (a : Index) (A : FormalNormalMetric.Metric R) :
    fcb_dM a Aᵀ = (fcb_dM a A)ᵀ := by
  ext i j : 1
  rfl

omit [Algebra ℂ R] in
private theorem fcb_dM_one (a : Index) : fcb_dM a (1 : FormalNormalMetric.Metric R) = 0 := by
  ext i j : 1
  simp only [fcb_dM, Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs
  · exact MvPowerSeries.pderiv_one
  · exact map_zero (MvPowerSeries.pderiv a)

omit [Algebra ℂ R] in
private theorem fcb_dM_comm (a b : Index) (A : FormalNormalMetric.Metric R) :
    fcb_dM a (fcb_dM b A) = fcb_dM b (fcb_dM a A) := by
  ext i j : 1
  exact pderiv_commute a b (A i j)

private theorem fcb_lower_conn (g : FormalNormalMetric.Metric R) (hu : IsUnit g.det)
    (i j k : Index) :
    ∑ a, g i a * christoffel g a j k = christoffelLower g i j k := by
  calc
    _ = ∑ b, (∑ a, g i a * g⁻¹ a b) * christoffelLower g b j k := by
      simp only [christoffel, inverse, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ b, (1 : FormalNormalMetric.Metric R) i b * christoffelLower g b j k := by
      apply Finset.sum_congr rfl
      intro b _
      have h := congrArg (fun M : FormalNormalMetric.Metric R => M i b) (Matrix.mul_nonsing_inv g hu)
      change (∑ a, g i a * g⁻¹ a b) = (1 : FormalNormalMetric.Metric R) i b at h
      exact congrArg (fun x : Series R => x * christoffelLower g b j k) h
    _ = _ := by simp [Matrix.one_apply]

private theorem fcb_compat (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (hu : IsUnit g.det) (a : Index) :
    fcb_dM a g = (fcb_connM g a)ᵀ * g + g * fcb_connM g a := by
  ext b c : 1
  simp only [fcb_dM, fcb_connM, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [← lowered_metric_compatibility g hs b a c, ← fcb_lower_conn g hu b a c,
    ← fcb_lower_conn g hu c a b]
  have h1 : ∑ m, g c m * christoffel g m a b = ∑ m, christoffel g m a b * g m c :=
    Finset.sum_congr rfl fun m _ => by rw [hs c m, mul_comm]
  rw [h1]
  ring

omit [Algebra ℂ R] in
private theorem fcb_inv_symm (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (i j : Index) : g⁻¹ i j = g⁻¹ j i := by
  have ht : gᵀ = g := by
    ext i j : 1
    exact hs j i
  have h := congrArg (fun M : FormalNormalMetric.Metric R => M j i) (Matrix.transpose_nonsing_inv g)
  rw [ht] at h
  simpa only [Matrix.transpose_apply] using h

private theorem fcb_dM_inv (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (hu : IsUnit g.det) (a : Index) :
    fcb_dM a g⁻¹ = -(fcb_connM g a * g⁻¹) - g⁻¹ * (fcb_connM g a)ᵀ := by
  have hGI := Matrix.mul_nonsing_inv g hu
  have hIG := Matrix.nonsing_inv_mul g hu
  have h0 : fcb_dM a g * g⁻¹ + g * fcb_dM a g⁻¹ = 0 := by
    rw [← fcb_dM_mul, hGI, fcb_dM_one]
  have h2 : g * fcb_dM a g⁻¹ = -(fcb_dM a g * g⁻¹) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h0)
  have h1 : fcb_dM a g⁻¹ = -(g⁻¹ * fcb_dM a g * g⁻¹) := by
    calc
      fcb_dM a g⁻¹ = g⁻¹ * (g * fcb_dM a g⁻¹) := by rw [← Matrix.mul_assoc, hIG, Matrix.one_mul]
      _ = -(g⁻¹ * fcb_dM a g * g⁻¹) := by rw [h2, mul_neg, Matrix.mul_assoc]
  rw [h1, fcb_compat g hs hu a]
  have e : g⁻¹ * ((fcb_connM g a)ᵀ * g + g * fcb_connM g a) * g⁻¹ =
      g⁻¹ * (fcb_connM g a)ᵀ * (g * g⁻¹) + (g⁻¹ * g) * fcb_connM g a * g⁻¹ := by
    noncomm_ring
  rw [e, hGI, hIG]
  noncomm_ring

private theorem fcb_curvM_eq (g : FormalNormalMetric.Metric R) (a b : Index) :
    fcb_curvM g a b = fcb_dM a (fcb_connM g b) - fcb_dM b (fcb_connM g a) +
      fcb_connM g a * fcb_connM g b - fcb_connM g b * fcb_connM g a := by
  ext e c : 1
  simp only [fcb_curvM, fcb_dM, fcb_connM, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, curvature, Finset.sum_sub_distrib]
  ring

private theorem fcb_ext_bianchi (g : FormalNormalMetric.Metric R) (f a b : Index) :
    (fcb_dM f (fcb_curvM g a b) + fcb_connM g f * fcb_curvM g a b -
      fcb_curvM g a b * fcb_connM g f) +
    (fcb_dM a (fcb_curvM g b f) + fcb_connM g a * fcb_curvM g b f -
      fcb_curvM g b f * fcb_connM g a) +
    (fcb_dM b (fcb_curvM g f a) + fcb_connM g b * fcb_curvM g f a -
      fcb_curvM g f a * fcb_connM g b) = 0 := by
  simp only [fcb_curvM_eq, fcb_dM_add, fcb_dM_sub, fcb_dM_mul]
  rw [fcb_dM_comm a f (fcb_connM g b), fcb_dM_comm b f (fcb_connM g a),
    fcb_dM_comm b a (fcb_connM g f)]
  noncomm_ring

private theorem fcb_diff_bianchi (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (f a b c e : Index) :
    fcb_curvDeriv g f a b c e + fcb_curvDeriv g a b f c e + fcb_curvDeriv g b f a c e = 0 := by
  have h := congrArg (fun M : FormalNormalMetric.Metric R => M e c) (fcb_ext_bianchi g f a b)
  simp only [fcb_dM, fcb_curvM, fcb_connM, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.zero_apply] at h
  have hCancel : ∀ n,
      christoffel g n f a * curvature g n b c e + christoffel g n f b * curvature g a n c e +
      christoffel g n a b * curvature g n f c e + christoffel g n a f * curvature g b n c e +
      christoffel g n b f * curvature g n a c e +
      christoffel g n b a * curvature g f n c e = 0 := by
    intro n
    rw [christoffel_symmetric g hs n a f, christoffel_symmetric g hs n b f,
      christoffel_symmetric g hs n b a, curvature_skew g n b c e, curvature_skew g a n c e,
      curvature_skew g n f c e]
    ring
  have hDir := Fintype.sum_eq_zero _ hCancel
  simp only [Finset.sum_add_distrib] at hDir
  simp only [fcb_curvDeriv]
  linear_combination h - hDir

private theorem fcb_cd_skew (g : FormalNormalMetric.Metric R) (f a b c e : Index) :
    fcb_curvDeriv g f b a c e = -fcb_curvDeriv g f a b c e := by
  have h1 : ∀ n, curvature g n a c e = -curvature g a n c e :=
    fun n => curvature_skew g a n c e
  have h2 : ∀ n, curvature g b n c e = -curvature g n b c e :=
    fun n => curvature_skew g n b c e
  have h3 : ∀ n, curvature g b a n e = -curvature g a b n e :=
    fun n => curvature_skew g a b n e
  have h4 : ∀ n, curvature g b a c n = -curvature g a b c n :=
    fun n => curvature_skew g a b c n
  simp only [fcb_curvDeriv, h1, h2, h3, h4, map_neg, mul_neg, neg_mul, Finset.sum_neg_distrib]
  ring

private theorem fcb_trace_cd (g : FormalNormalMetric.Metric R) (a b d : Index) :
    ∑ c, fcb_curvDeriv g a c b d c = fcb_nablaM g a (fcb_ricciM g) b d := by
  have hX : ∑ c, ∑ n, christoffel g c a n * curvature g c b d n =
      ∑ c, ∑ n, christoffel g n a c * curvature g n b d c := Finset.sum_comm
  have hY : ∑ c, ∑ n, curvature g c b n c * christoffel g n a d =
      ∑ n, (∑ c, curvature g c b n c) * christoffel g n a d := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have hZ : ∑ c, ∑ n, christoffel g n a b * curvature g c n d c =
      ∑ n, christoffel g n a b * ∑ c, curvature g c n d c := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp only [fcb_curvDeriv, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hX, hY, hZ]
  simp only [fcb_nablaM, fcb_dM, fcb_ricciM, fcb_connM, Matrix.sub_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply, map_sum]
  ring

private theorem fcb_once_contracted (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (a b d : Index) :
    ∑ c, fcb_curvDeriv g c a b d c =
      fcb_nablaM g a (fcb_ricciM g) b d - fcb_nablaM g b (fcb_ricciM g) a d := by
  have hSum : ∑ c, (fcb_curvDeriv g a b c d c + fcb_curvDeriv g b c a d c +
      fcb_curvDeriv g c a b d c) = 0 :=
    Fintype.sum_eq_zero _ fun c => fcb_diff_bianchi g hs a b c d c
  have hFirst : ∑ c, fcb_curvDeriv g a b c d c = -fcb_nablaM g a (fcb_ricciM g) b d := by
    rw [← fcb_trace_cd g a b d, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => fcb_cd_skew g a c b d c
  simp only [Finset.sum_add_distrib] at hSum
  rw [hFirst, fcb_trace_cd g b a d] at hSum
  linear_combination hSum

private theorem fcb_eq_zero_of_sub {M : Type*} [AddGroup M] {x X Y : M} (h : X = Y)
    (hx : x = X - Y) : x = 0 := by
  rw [hx, h, sub_self]

private theorem fcb_curvM_skew (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (hu : IsUnit g.det) (a b : Index) :
    (fcb_curvM g a b)ᵀ * g + g * fcb_curvM g a b = 0 := by
  have h2 := fcb_dM_comm a b g
  rw [fcb_compat g hs hu b, fcb_compat g hs hu a] at h2
  simp only [fcb_dM_add, fcb_dM_mul, fcb_dM_transpose] at h2
  rw [fcb_compat g hs hu a, fcb_compat g hs hu b] at h2
  rw [fcb_curvM_eq]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul]
  refine fcb_eq_zero_of_sub h2 ?_
  noncomm_ring

private theorem fcb_zero_of_self_neg {x : Series R} (h : x = -x) : x = 0 := by
  linear_combination half * h - x * half_add (R := R)

private theorem fcb_curv_trace (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (hu : IsUnit g.det) (a b : Index) : Matrix.trace (fcb_curvM g a b) = 0 := by
  have hIG := Matrix.nonsing_inv_mul g hu
  have hIt : (g⁻¹)ᵀ = g⁻¹ := by
    ext i j : 1
    exact fcb_inv_symm g hs j i
  have hGt : gᵀ = g := by
    ext i j : 1
    exact hs j i
  have hS : (g * fcb_curvM g a b)ᵀ = -(g * fcb_curvM g a b) := by
    rw [Matrix.transpose_mul, hGt]
    exact eq_neg_of_add_eq_zero_left (fcb_curvM_skew g hs hu a b)
  have h1 : Matrix.trace (fcb_curvM g a b) = Matrix.trace (g⁻¹ * (g * fcb_curvM g a b)) := by
    rw [← Matrix.mul_assoc, hIG, Matrix.one_mul]
  have h2 : Matrix.trace (g⁻¹ * (g * fcb_curvM g a b)) =
      -Matrix.trace (g⁻¹ * (g * fcb_curvM g a b)) := by
    calc
      Matrix.trace (g⁻¹ * (g * fcb_curvM g a b)) =
          Matrix.trace ((g⁻¹ * (g * fcb_curvM g a b))ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (-(g * fcb_curvM g a b) * g⁻¹) := by rw [Matrix.transpose_mul, hS, hIt]
      _ = -Matrix.trace (g⁻¹ * (g * fcb_curvM g a b)) := by
        rw [neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  rw [h1]
  exact fcb_zero_of_self_neg h2

private theorem fcb_first_bianchi (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (a b c e : Index) :
    curvature g a b c e + curvature g b c a e + curvature g c a b e = 0 := by
  have h1 : ∀ i, christoffel g i c b = christoffel g i b c :=
    fun i => christoffel_symmetric g hs i c b
  have h2 : ∀ i, christoffel g i c a = christoffel g i a c :=
    fun i => christoffel_symmetric g hs i c a
  have h3 : ∀ i, christoffel g i b a = christoffel g i a b :=
    fun i => christoffel_symmetric g hs i b a
  simp only [curvature, h1, h2, h3, Finset.sum_sub_distrib]
  ring

private theorem fcb_ricci_symm (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (hu : IsUnit g.det) (a b : Index) : fcb_ricciM g a b = fcb_ricciM g b a := by
  have h := Fintype.sum_eq_zero _ fun i => fcb_first_bianchi g hs i a b i
  simp only [Finset.sum_add_distrib] at h
  have htr : ∑ i, curvature g a b i i = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, fcb_curvM, Matrix.of_apply] using
      fcb_curv_trace g hs hu a b
  have hsk : ∑ i, curvature g b i a i = -∑ i, curvature g i b a i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => curvature_skew g i b a i
  rw [htr, hsk] at h
  simp only [fcb_ricciM, Matrix.of_apply]
  linear_combination h

omit [Algebra ℂ R] in
private theorem fcb_pair_trace (I T : FormalNormalMetric.Metric R) :
    ∑ b, ∑ d, I b d * T b d = Matrix.trace (I * Tᵀ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

omit [Algebra ℂ R] in
private theorem fcb_pderiv_trace (c : Index) (A : FormalNormalMetric.Metric R) :
    MvPowerSeries.pderiv c (Matrix.trace A) = Matrix.trace (fcb_dM c A) := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, fcb_dM, Matrix.of_apply]

private theorem fcb_contraction_deriv (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (hu : IsUnit g.det) (c : Index) (T : FormalNormalMetric.Metric R) :
    MvPowerSeries.pderiv c (∑ b, ∑ d, g⁻¹ b d * T b d) =
      ∑ b, ∑ d, g⁻¹ b d * fcb_nablaM g c T b d := by
  rw [fcb_pair_trace, fcb_pair_trace, fcb_pderiv_trace, fcb_dM_mul, fcb_dM_inv g hs hu c,
    fcb_dM_transpose]
  have e : (-(fcb_connM g c * g⁻¹) - g⁻¹ * (fcb_connM g c)ᵀ) * Tᵀ + g⁻¹ * (fcb_dM c T)ᵀ =
      g⁻¹ * (fcb_nablaM g c T)ᵀ + (g⁻¹ * Tᵀ * fcb_connM g c - fcb_connM g c * (g⁻¹ * Tᵀ)) := by
    simp only [fcb_nablaM, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
    noncomm_ring
  rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm (g⁻¹ * Tᵀ) (fcb_connM g c),
    sub_self, add_zero]

private theorem fcb_inv_curv_contraction (g : FormalNormalMetric.Metric R)
    (hs : ∀ i j, g i j = g j i) (hu : IsUnit g.det) (a e : Index) :
    ∑ b, ∑ d, g⁻¹ b d * curvature g a b d e = ∑ f, g⁻¹ e f * fcb_ricciM g a f := by
  have hGI := Matrix.mul_nonsing_inv g hu
  have hIG := Matrix.nonsing_inv_mul g hu
  have hM (b : Index) : fcb_curvM g a b * g⁻¹ + g⁻¹ * (fcb_curvM g a b)ᵀ = 0 := by
    have e1 : fcb_curvM g a b * g⁻¹ + g⁻¹ * (fcb_curvM g a b)ᵀ =
        (g⁻¹ * g) * fcb_curvM g a b * g⁻¹ + g⁻¹ * (fcb_curvM g a b)ᵀ * (g * g⁻¹) := by
      rw [hIG, hGI]
      noncomm_ring
    have e2 : (g⁻¹ * g) * fcb_curvM g a b * g⁻¹ + g⁻¹ * (fcb_curvM g a b)ᵀ * (g * g⁻¹) =
        g⁻¹ * ((fcb_curvM g a b)ᵀ * g + g * fcb_curvM g a b) * g⁻¹ := by
      noncomm_ring
    rw [e1, e2, fcb_curvM_skew g hs hu a b, Matrix.mul_zero, Matrix.zero_mul]
  have hEntry (b : Index) :
      ∑ d, g⁻¹ b d * curvature g a b d e + ∑ f, g⁻¹ e f * curvature g a b f b = 0 := by
    have h := congrArg (fun M : FormalNormalMetric.Metric R => M e b) (hM b)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, fcb_curvM,
      Matrix.of_apply, Matrix.zero_apply] at h
    have h1 : ∑ d, curvature g a b d e * g⁻¹ d b = ∑ d, g⁻¹ b d * curvature g a b d e :=
      Finset.sum_congr rfl fun d _ => by rw [fcb_inv_symm g hs d b, mul_comm]
    rw [h1] at h
    exact h
  have hSum := Fintype.sum_eq_zero _ hEntry
  have hSecond : ∑ b, ∑ f, g⁻¹ e f * curvature g a b f b =
      -∑ f, g⁻¹ e f * fcb_ricciM g a f := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.mul_sum, ← mul_neg]
    congr 1
    simp only [fcb_ricciM, Matrix.of_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => curvature_skew g b a f b
  rw [Finset.sum_add_distrib, hSecond] at hSum
  linear_combination hSum

omit [Algebra ℂ R] in
private theorem fcb_weighted_swap (I : FormalNormalMetric.Metric R) (q : Index → Series R)
    (h : Index → Index → Index → Series R) :
    ∑ b, ∑ d, I b d * ∑ n, q n * h n b d = ∑ n, q n * ∑ b, ∑ d, I b d * h n b d := by
  simp only [Finset.mul_sum]
  calc
    _ = ∑ b, ∑ n, ∑ d, I b d * (q n * h n b d) := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = ∑ n, ∑ b, ∑ d, I b d * (q n * h n b d) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro d _
      ring

omit [Algebra ℂ R] in
private theorem fcb_swap3 (I : FormalNormalMetric.Metric R)
    (h : Index → Index → Index → Series R) :
    ∑ b, ∑ d, I b d * ∑ n, h n b d = ∑ n, ∑ b, ∑ d, I b d * h n b d := by
  simp only [Finset.mul_sum]
  calc
    _ = ∑ b, ∑ n, ∑ d, I b d * h n b d := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem fcb_nablaM_symm (g : FormalNormalMetric.Metric R) (c : Index)
    (T : FormalNormalMetric.Metric R) (hT : ∀ i j, T i j = T j i) (x y : Index) :
    fcb_nablaM g c T x y = fcb_nablaM g c T y x := by
  have h1 : ∑ n, christoffel g n c x * T n y = ∑ n, T y n * christoffel g n c x :=
    Finset.sum_congr rfl fun n _ => by rw [hT n y, mul_comm]
  have h2 : ∑ n, T x n * christoffel g n c y = ∑ n, christoffel g n c y * T n x :=
    Finset.sum_congr rfl fun n _ => by rw [hT x n, mul_comm]
  simp only [fcb_nablaM, fcb_dM, fcb_connM, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [h1, h2, hT x y]
  ring

private theorem fcb_twice_cd (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (hu : IsUnit g.det) (c a e : Index) :
    ∑ b, ∑ d, g⁻¹ b d * fcb_curvDeriv g c a b d e =
      ∑ f, g⁻¹ e f * fcb_nablaM g c (fcb_ricciM g) a f := by
  have hQ : fcb_contrM g = g⁻¹ * (fcb_ricciM g)ᵀ := by
    ext e a : 1
    simp only [fcb_contrM, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact fcb_inv_curv_contraction g hs hu a e
  have hPoint (b d : Index) : fcb_curvDeriv g c a b d e =
      fcb_nablaM g c (Matrix.of fun b d => curvature g a b d e) b d +
        (∑ n, christoffel g e c n * curvature g a b d n) -
        ∑ n, christoffel g n c a * curvature g n b d e := by
    simp only [fcb_curvDeriv, fcb_nablaM, fcb_dM, fcb_connM, Matrix.sub_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    ring
  have hw1 : ∑ b, ∑ d, g⁻¹ b d * ∑ n, christoffel g e c n * curvature g a b d n =
      ∑ n, christoffel g e c n * ∑ b, ∑ d, g⁻¹ b d * curvature g a b d n :=
    fcb_weighted_swap _ (fun n => christoffel g e c n) (fun n b d => curvature g a b d n)
  have hw2 : ∑ b, ∑ d, g⁻¹ b d * ∑ n, christoffel g n c a * curvature g n b d e =
      ∑ n, christoffel g n c a * ∑ b, ∑ d, g⁻¹ b d * curvature g n b d e :=
    fcb_weighted_swap _ (fun n => christoffel g n c a) (fun n b d => curvature g n b d e)
  have hcomm : ∑ n, christoffel g n c a * (∑ b, ∑ d, g⁻¹ b d * curvature g n b d e) =
      ∑ n, (∑ b, ∑ d, g⁻¹ b d * curvature g n b d e) * christoffel g n c a :=
    Finset.sum_congr rfl fun n _ => mul_comm _ _
  have hStep : ∑ b, ∑ d, g⁻¹ b d * fcb_curvDeriv g c a b d e =
      (fcb_dM c (fcb_contrM g) + fcb_connM g c * fcb_contrM g -
        fcb_contrM g * fcb_connM g c) e a := by
    simp only [hPoint, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← fcb_contraction_deriv g hs hu c (Matrix.of fun b d => curvature g a b d e), hw1, hw2]
    simp only [fcb_contrM, fcb_dM, fcb_connM, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.mul_apply]
    linear_combination -hcomm
  have hC : fcb_dM c (fcb_contrM g) + fcb_connM g c * fcb_contrM g -
      fcb_contrM g * fcb_connM g c = g⁻¹ * (fcb_nablaM g c (fcb_ricciM g))ᵀ := by
    rw [hQ, fcb_dM_mul, fcb_dM_inv g hs hu c, fcb_dM_transpose]
    simp only [fcb_nablaM, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
    noncomm_ring
  rw [hStep, hC]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

private theorem fcb_contracted_bianchi (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (hu : IsUnit g.det) (a : Index) :
    2 * ∑ b, ∑ d, g⁻¹ b d * fcb_nablaM g b (fcb_ricciM g) d a =
      MvPowerSeries.pderiv a (∑ b, ∑ d, g⁻¹ b d * fcb_ricciM g b d) := by
  have hRs := fcb_ricci_symm g hs hu
  have hLeft : ∑ b, ∑ d, g⁻¹ b d * ∑ c, fcb_curvDeriv g c a b d c =
      ∑ b, ∑ d, g⁻¹ b d * fcb_nablaM g b (fcb_ricciM g) d a := by
    calc
      ∑ b, ∑ d, g⁻¹ b d * ∑ c, fcb_curvDeriv g c a b d c =
          ∑ c, ∑ b, ∑ d, g⁻¹ b d * fcb_curvDeriv g c a b d c := fcb_swap3 _ _
      _ = ∑ c, ∑ f, g⁻¹ c f * fcb_nablaM g c (fcb_ricciM g) a f :=
          Finset.sum_congr rfl fun c _ => fcb_twice_cd g hs hu c a c
      _ = ∑ b, ∑ d, g⁻¹ b d * fcb_nablaM g b (fcb_ricciM g) d a :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun f _ => by
            rw [fcb_nablaM_symm g c (fcb_ricciM g) hRs a f]
  have hScalar := (fcb_contraction_deriv g hs hu a (fcb_ricciM g)).symm
  have hOther : ∑ b, ∑ d, g⁻¹ b d * fcb_nablaM g b (fcb_ricciM g) a d =
      ∑ b, ∑ d, g⁻¹ b d * fcb_nablaM g b (fcb_ricciM g) d a :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by
      rw [fcb_nablaM_symm g b (fcb_ricciM g) hRs a d]
  have hEach : ∀ b d, g⁻¹ b d * ((∑ c, fcb_curvDeriv g c a b d c) -
      fcb_nablaM g a (fcb_ricciM g) b d + fcb_nablaM g b (fcb_ricciM g) a d) = 0 := by
    intro b d
    rw [fcb_once_contracted g hs a b d]
    ring
  have hSum : ∑ b, ∑ d, g⁻¹ b d * ((∑ c, fcb_curvDeriv g c a b d c) -
      fcb_nablaM g a (fcb_ricciM g) b d + fcb_nablaM g b (fcb_ricciM g) a d) = 0 :=
    Fintype.sum_eq_zero _ fun b => Fintype.sum_eq_zero _ fun d => hEach b d
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hSum
  rw [hLeft, hScalar, hOther] at hSum
  linear_combination hSum

private theorem fcb_nablaM_sub (g : FormalNormalMetric.Metric R) (c : Index)
    (A B : FormalNormalMetric.Metric R) :
    fcb_nablaM g c (A - B) = fcb_nablaM g c A - fcb_nablaM g c B := by
  rw [fcb_nablaM, fcb_nablaM, fcb_nablaM, fcb_dM_sub]
  noncomm_ring

private theorem fcb_nablaM_smul (g : FormalNormalMetric.Metric R) (c : Index) (s : Series R)
    (A : FormalNormalMetric.Metric R) :
    fcb_nablaM g c (s • A) = MvPowerSeries.pderiv c s • A + s • fcb_nablaM g c A := by
  rw [fcb_nablaM, fcb_nablaM, fcb_dM_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_sub]
  abel

private theorem fcb_nablaM_metric (g : FormalNormalMetric.Metric R) (hs : ∀ i j, g i j = g j i)
    (hu : IsUnit g.det) (c : Index) : fcb_nablaM g c g = 0 := by
  rw [fcb_nablaM, fcb_compat g hs hu c]
  abel

omit [Algebra ℂ R] in
private theorem fcb_inv_metric_sum (g : FormalNormalMetric.Metric R) (hu : IsUnit g.det)
    (i b : Index) : ∑ j, g⁻¹ i j * g j b = if i = b then 1 else 0 := by
  have h := congrArg (fun M : FormalNormalMetric.Metric R => M i b) (Matrix.nonsing_inv_mul g hu)
  simpa only [Matrix.mul_apply, Matrix.one_apply] using h

omit [Algebra ℂ R] in
private theorem fcb_sum_delta (y : Index → Series R) (b : Index) :
    ∑ i, y i * (if i = b then 1 else 0) = y b := by
  simp

private theorem fcb_covDiv_eq {N : ℕ} (g : MarkedTrial.Metric N)
    (T : Index → Index → MarkedTrial.Field N) (b : Index) :
    MarkedTrial.covDiv g T b = ∑ i, ∑ j, g⁻¹ i j * fcb_nablaM g i (Matrix.of T) j b := by
  simp only [MarkedTrial.covDiv, fcb_nablaM, fcb_dM, fcb_connM, Matrix.sub_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : ∑ k, FormalNormalMetric.christoffel g k i b * T j k =
      ∑ k, T j k * FormalNormalMetric.christoffel g k i b :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h]
  ring

private theorem fcb_sc_arith (N : ℕ) :
    MarkedTrial.sc N (1/2) - 2 * MarkedTrial.sc N (1/2) * MarkedTrial.sc N (1/4) -
      2 * MarkedTrial.sc N (3/4) * MarkedTrial.sc N (1/6) = 0 := by
  have h : ∀ c : ℂ, MarkedTrial.sc N c =
      ((MvPowerSeries.C : Amplitude.JetAlgebra (N+1) →+* MarkedTrial.Field N).comp
        (algebraMap ℂ (Amplitude.JetAlgebra (N+1)))) c := fun _ => rfl
  rw [h, h, h, h, ← map_ofNat ((MvPowerSeries.C : Amplitude.JetAlgebra (N+1) →+*
    MarkedTrial.Field N).comp (algebraMap ℂ (Amplitude.JetAlgebra (N+1)))) 2,
    ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub]
  norm_num

end

open FixedTangent FormalNormalMetric FormalMetricCurvature
open scoped BigOperators Matrix

theorem S_5_marked_schouten_bianchi_v1_v1 : T_5_marked_schouten_bianchi_v1 := by
  intro N g hs hu b
  have hRs := fcb_ricci_symm g hs hu
  have hc (c : ℂ) (i : Index) : MvPowerSeries.pderiv i (MarkedTrial.sc N c) = 0 :=
    MvPowerSeries.pderiv_C
  have hsc (c : ℂ) (i : Index) (f : MarkedTrial.Field N) :
      MvPowerSeries.pderiv i (MarkedTrial.sc N c * f) =
        MarkedTrial.sc N c * MvPowerSeries.pderiv i f := by
    rw [Derivation.leibniz, hc c i, smul_zero, add_zero, smul_eq_mul]
  have hS : MarkedTrial.traceIn g (MarkedTrial.trialRicci g) =
      ∑ i, ∑ j, g⁻¹ i j * fcb_ricciM g i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun x => g⁻¹ i j * x) (hRs j i)
  have hP : Matrix.of (MarkedTrial.trialP g) = MarkedTrial.sc N (1/2) • (fcb_ricciM g -
      (MarkedTrial.sc N (1/4) * MarkedTrial.traceIn g (MarkedTrial.trialRicci g)) • g) := by
    ext i j : 1
    rfl
  have hN (i : Index) : fcb_nablaM g i (Matrix.of (MarkedTrial.trialP g)) =
      MarkedTrial.sc N (1/2) • (fcb_nablaM g i (fcb_ricciM g) -
        MvPowerSeries.pderiv i (MarkedTrial.sc N (1/4) *
          MarkedTrial.traceIn g (MarkedTrial.trialRicci g)) • g) := by
    rw [hP, fcb_nablaM_smul, hc (1/2) i, zero_smul, zero_add, fcb_nablaM_sub, fcb_nablaM_smul,
      fcb_nablaM_metric g hs hu, smul_zero, add_zero]
  have hEntry (i j : Index) : g⁻¹ i j * fcb_nablaM g i (Matrix.of (MarkedTrial.trialP g)) j b =
      MarkedTrial.sc N (1/2) * (g⁻¹ i j * fcb_nablaM g i (fcb_ricciM g) j b) -
        MarkedTrial.sc N (1/2) * MvPowerSeries.pderiv i (MarkedTrial.sc N (1/4) *
          MarkedTrial.traceIn g (MarkedTrial.trialRicci g)) * (g⁻¹ i j * g j b) := by
    rw [hN i]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hRow (i : Index) : ∑ j, g⁻¹ i j * fcb_nablaM g i (Matrix.of (MarkedTrial.trialP g)) j b =
      MarkedTrial.sc N (1/2) * ∑ j, g⁻¹ i j * fcb_nablaM g i (fcb_ricciM g) j b -
        MarkedTrial.sc N (1/2) * MvPowerSeries.pderiv i (MarkedTrial.sc N (1/4) *
          MarkedTrial.traceIn g (MarkedTrial.trialRicci g)) * (if i = b then 1 else 0) := by
    simp_rw [hEntry i]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, fcb_inv_metric_sum g hu i b]
  have hd : ∑ i, MarkedTrial.sc N (1/2) * MvPowerSeries.pderiv i (MarkedTrial.sc N (1/4) *
        MarkedTrial.traceIn g (MarkedTrial.trialRicci g)) * (if i = b then 1 else 0) =
      MarkedTrial.sc N (1/2) * MvPowerSeries.pderiv b (MarkedTrial.sc N (1/4) *
        MarkedTrial.traceIn g (MarkedTrial.trialRicci g)) :=
    fcb_sum_delta _ b
  have hCB := fcb_contracted_bianchi g hs hu b
  rw [← hS] at hCB
  rw [fcb_covDiv_eq]
  simp_rw [hRow]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd, MarkedTrial.trialJ, hsc, hsc]
  linear_combination (MarkedTrial.sc N (1/2) * MarkedTrial.sc N (1/4) +
      MarkedTrial.sc N (3/4) * MarkedTrial.sc N (1/6)) * hCB +
    (∑ i, ∑ j, g⁻¹ i j * fcb_nablaM g i (fcb_ricciM g) j b) * fcb_sc_arith N

end ProjectiveTwistorEinsteinGerms.Cards
