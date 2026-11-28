module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_ray_moore_penrose
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_double_primitive

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section

open FixedTangent MvPolynomial
open scoped Matrix

theorem S_c_1_ray_moore_penrose_v1.c1DirectionSum (k : Index → ℂ) (p : D5Poly) : wRayD k p = ∑ i, k i • pderiv i p := by
  change ((∑ i, k i • pderiv i : Derivation ℂ D5Poly D5Poly) : D5Poly →ₗ[ℂ] D5Poly) p = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem S_c_1_ray_moore_penrose_v1.appendixCNormalizedRayValue (lower : C1HomogeneousPartial) (m : ℕ)
    (k : Index → ℂ) (p : d5Hom (m + 1)) :
    (appendixCNormalizedRayLinear lower m k p).1 = ((m : ℂ) + 1)⁻¹ • wRayD k p.1 := by
  simp only [appendixCNormalizedRayLinear, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul,
    Submodule.coe_sum, S_c_1_ray_moore_penrose_v1.c1DirectionSum]
  rfl

theorem S_c_1_ray_moore_penrose_v1.appendixCNormalizedRaySurjective (twice : T_5_double_primitive) (lower : C1HomogeneousPartial)
    (m : ℕ) (k : Index → ℂ) (a : Index) (ha : k a = 1) :
    Function.Surjective (appendixCNormalizedRayLinear lower m k) := by
  intro b
  let u := wRayI2 a k b.1
  obtain ⟨hu, deriv⟩ := (twice m a k ha).1 b.1 b.2
  change wRayD k (wRayD k u) = b.1 at deriv
  have degree : wRayD k u ∈ d5Hom (m + 1) := by
    rw [S_c_1_ray_moore_penrose_v1.c1DirectionSum]
    apply (d5Hom _).sum_mem
    intro i _
    exact (d5Hom _).smul_mem _ (by simpa [d5PD] using (lower (m + 2) i u hu).1)
  let n : ℂ := (m : ℂ) + 1
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast Nat.succ_ne_zero m
  refine ⟨⟨n • wRayD k u, (d5Hom _).smul_mem _ degree⟩, Subtype.ext ?_⟩
  rw [S_c_1_ray_moore_penrose_v1.appendixCNormalizedRayValue, Derivation.map_smul, deriv, smul_smul, inv_mul_cancel₀ hn, one_smul]

theorem S_c_1_ray_moore_penrose_v1.c1RayMatrixContinuous (lower : C1HomogeneousPartial) (m : ℕ)
    {X : Type*} [TopologicalSpace X] (k : X → Index → ℂ) (hk : ∀ i, Continuous (fun q => k q i)) :
    Continuous (fun q => appendixCNormalizedRayMatrix lower m (k q)) := by
  let M (i : Index) : Matrix (AppendixCSpatialMonomial m) (AppendixCSpatialMonomial (m + 1)) ℂ :=
    Matrix.toEuclideanLin.symm (((appendixCScalarFischer (m + 1)).arrowCongr (appendixCScalarFischer m))
      (appendixCSpatialPartial lower m i))
  let n : ℂ := (m : ℂ) + 1
  have matrix (q : X) : appendixCNormalizedRayMatrix lower m (k q) = n⁻¹ • ∑ i, k q i • M i := by
    simp only [appendixCNormalizedRayMatrix, appendixCNormalizedRayLinear, map_smul, map_sum, n, M]
  simp_rw [matrix]
  have hSum : Continuous (fun q : X => ∑ i : Index, k q i • M i) :=
    continuous_finsetSum Finset.univ fun i _ => (hk i).smul (continuous_const (y := M i))
  exact (continuous_const (y := n⁻¹)).smul hSum

theorem S_c_1_ray_moore_penrose_v1.c1RayGramUnit (twice : T_5_double_primitive) (lower : C1HomogeneousPartial)
    (m : ℕ) (k : Index → ℂ) (a : Index) (ha : k a = 1) :
    let D := appendixCNormalizedRayMatrix lower m k
    IsUnit (D * Dᴴ).det := by
  intro D
  have hD : Function.Surjective D.toEuclideanLin := by
    change Function.Surjective (Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm _))
    rw [LinearEquiv.apply_symm_apply]
    exact (appendixCScalarFischer m).surjective.comp
      ((S_c_1_ray_moore_penrose_v1.appendixCNormalizedRaySurjective twice lower m k a ha).comp (appendixCScalarFischer (m + 1)).symm.surjective)
  have hVec : Function.Surjective D.mulVec := by
    intro y
    obtain ⟨x, hx⟩ := hD (WithLp.toLp 2 y)
    exact ⟨WithLp.ofLp x, congrArg WithLp.ofLp hx⟩
  obtain ⟨S, hS⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hVec
  have reverse : Sᴴ * Dᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hS, Matrix.conjTranspose_one]
  have ker (v : AppendixCSpatialMonomial m → ℂ) (zero : (D * Dᴴ) *ᵥ v = 0) : v = 0 := by
    let w := Dᴴ *ᵥ v
    have starW : star w = star v ᵥ* D := by
      change star (Dᴴ *ᵥ v) = _
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have square : inner ℂ (WithLp.toLp 2 w : EuclideanSpace ℂ _) (WithLp.toLp 2 w) = 0 := by
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm w, starW, ← Matrix.dotProduct_mulVec]
      change star v ⬝ᵥ (D *ᵥ (Dᴴ *ᵥ v)) = 0
      rw [Matrix.mulVec_mulVec, zero, dotProduct_zero]
    have wZero : w = 0 := congrArg WithLp.ofLp ((inner_self_eq_zero (𝕜 := ℂ)).mp square)
    calc
      v = (Sᴴ * Dᴴ) *ᵥ v := by rw [reverse, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, show Dᴴ *ᵥ v = 0 from wZero, Matrix.mulVec_zero]
  have injVec : Function.Injective (D * Dᴴ).mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    apply ker (x - y)
    rw [Matrix.mulVec_sub, h, sub_self]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp injVec)

theorem S_c_1_ray_moore_penrose_v1.appendixCRayMoorePenroseFrameScale (twice : T_5_double_primitive)
    (lower : C1HomogeneousPartial) (m : ℕ) (k : Index → ℂ) (a : Index) (ha : k a = 1)
    (c : ℂ) (hc : c ≠ 0) :
    let D := appendixCNormalizedRayMatrix lower m k
    (c • Dᴴ) * (D * (c • Dᴴ))⁻¹ = Dᴴ * (D * Dᴴ)⁻¹ := by
  intro D
  let _ : Invertible c := invertibleOfNonzero hc
  rw [Matrix.mul_smul, Matrix.inv_smul (D * Dᴴ) c (S_c_1_ray_moore_penrose_v1.c1RayGramUnit twice lower m k a ha), invOf_eq_inv,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem S_c_1_ray_moore_penrose_v1.appendixCRayMoorePenroseRight (twice : T_5_double_primitive) (lower : C1HomogeneousPartial)
    (m : ℕ) (k : Index → ℂ) (a : Index) (ha : k a = 1) (b : d5Hom m) :
    wRayD k (appendixCRayMoorePenrose lower m k b).1 = ((m : ℂ) + 1) • b.1 := by
  let D := appendixCNormalizedRayMatrix lower m k
  let A := appendixCRayMoorePenrose lower m k b
  have dA : appendixCNormalizedRayLinear lower m k A = b := by
    apply (appendixCScalarFischer m).injective
    have matrix : D * (Dᴴ * (D * Dᴴ)⁻¹) = 1 := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (S_c_1_ray_moore_penrose_v1.c1RayGramUnit twice lower m k a ha)]
    have eq := congrArg (fun M : Matrix (AppendixCSpatialMonomial m) (AppendixCSpatialMonomial m) ℂ =>
      M.toEuclideanLin (appendixCScalarFischer m b)) matrix
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      D, A, appendixCNormalizedRayMatrix, appendixCRayMoorePenrose, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.coe_coe] using eq
  have h : (appendixCNormalizedRayLinear lower m k A).1 = b.1 := congrArg Subtype.val dA
  rw [S_c_1_ray_moore_penrose_v1.appendixCNormalizedRayValue] at h
  let n : ℂ := (m : ℂ) + 1
  have hn : n ≠ 0 := by
    dsimp [n]
    exact_mod_cast Nat.succ_ne_zero m
  calc
    wRayD k A.1 = n • (n⁻¹ • wRayD k A.1) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    _ = n • b.1 := congrArg (fun p : D5Poly => n • p) h

theorem S_c_1_ray_moore_penrose_v1.appendixCRayMoorePenroseContinuous (twice : T_5_double_primitive) (lower : C1HomogeneousPartial)
    (m : ℕ) {X : Type*} [TopologicalSpace X] (k : X → Index → ℂ) (a : Index)
    (ka : ∀ q, k q a = 1) (hk : ∀ i, Continuous (fun q => k q i))
    (b : X → d5Hom m) (hb : ∀ e : Index →₀ ℕ, Continuous (fun q => (b q).1.coeff e))
    (e : Index →₀ ℕ) : Continuous (fun q => (appendixCRayMoorePenrose lower m (k q) (b q)).1.coeff e) := by
  classical
  let D := fun q => appendixCNormalizedRayMatrix lower m (k q)
  let G := fun q => D q * (D q)ᴴ
  let A := fun q => appendixCRayMoorePenrose lower m (k q) (b q)
  have d : Continuous D := S_c_1_ray_moore_penrose_v1.c1RayMatrixContinuous lower m k hk
  have g : Continuous G := d.matrix_mul d.matrix_conjTranspose
  have gInv : Continuous (fun q => (G q)⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro q
    apply (continuousAt_matrix_inv (G q) ?_).comp g.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (S_c_1_ray_moore_penrose_v1.c1RayGramUnit twice lower m (k q) a (ka q)).ne_zero
  have v : Continuous (fun q => WithLp.ofLp (appendixCScalarFischer m (b q))) := by
    apply continuous_pi
    intro j
    change Continuous (fun q => appendixCScalarFischer m (b q) j)
    simp only [appendixCScalarFischerValue]
    exact continuous_const.mul (hb j.1)
  have w := (d.matrix_conjTranspose.matrix_mul gInv).matrix_mulVec v
  have coord : Continuous (fun q => WithLp.ofLp (appendixCScalarFischer (m + 1) (A q))) := by
    simpa only [A, appendixCRayMoorePenrose, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, D, G] using w
  by_cases he : e.degree = m + 1
  · let j : AppendixCSpatialMonomial (m + 1) := ⟨e, he⟩
    have value : Continuous (fun q => appendixCScalarFischer (m + 1) (A q) j) :=
      (continuous_apply j).comp coord
    have values : Continuous (fun q => appendixCFischerWeight e * (A q).1.coeff e) := by
      simpa only [appendixCScalarFischerValue] using value
    have rescale : Continuous (fun q : X => (appendixCFischerWeight e)⁻¹ *
        (appendixCFischerWeight e * (A q).1.coeff e)) :=
      (continuous_const (y := (appendixCFischerWeight e)⁻¹)).mul values
    simpa only [← mul_assoc, inv_mul_cancel₀ (appendixCScalarWeightNonzero e), one_mul] using rescale
  · have zero (q : X) : (A q).1.coeff e = 0 :=
      (show (A q).1.IsHomogeneous (m + 1) from (A q).2).coeff_eq_zero he
    change Continuous (fun q => (A q).1.coeff e)
    simp only [zero, continuous_const]

theorem S_c_1_ray_moore_penrose_v1.{u} (twice : T_5_double_primitive) : T_c_1_ray_moore_penrose.{u} := by
  intro lower
  exact ⟨S_c_1_ray_moore_penrose_v1.appendixCRayMoorePenroseRight twice lower, S_c_1_ray_moore_penrose_v1.appendixCRayMoorePenroseContinuous twice lower,
    S_c_1_ray_moore_penrose_v1.appendixCRayMoorePenroseFrameScale twice lower⟩

end

end ProjectiveTwistorEinsteinGerms.Cards
