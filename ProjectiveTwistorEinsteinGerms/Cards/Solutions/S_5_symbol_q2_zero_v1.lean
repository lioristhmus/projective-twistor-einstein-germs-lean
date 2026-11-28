module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_q2_zero

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

theorem S_5_symbol_q2_zero_v1.pderiv_X' (d a : Index) :
    pderiv d (X a : D5Poly) = if a = d then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]

theorem S_5_symbol_q2_zero_v1.pderiv2_XX (c d a b : Index) :
    pderiv c (pderiv d (X a * X b : D5Poly)) =
      (if a = d then 1 else 0) * (if b = c then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) := by
  rw [pderiv_mul, S_5_symbol_q2_zero_v1.pderiv_X', S_5_symbol_q2_zero_v1.pderiv_X', map_add,
    pderiv_mul, pderiv_mul, S_5_symbol_q2_zero_v1.pderiv_X', S_5_symbol_q2_zero_v1.pderiv_X']
  split_ifs <;> simp

theorem S_5_symbol_q2_zero_v1 : T_5_symbol_q2_zero := by
  intro A hA
  have hhom : ∀ a b, (A a b).IsHomogeneous 0 := by
    intro a b
    have h : A ∈ (⨅ a, ⨅ b, (d5Hom 0).comap (d5Ev2 a b)) :=
      (Submodule.mem_inf.mp (Submodule.mem_inf.mp hA).1).1
    exact Submodule.mem_comap.mp (Submodule.mem_iInf _ |>.mp (Submodule.mem_iInf _ |>.mp h a) b)
  have hsym : ∀ a b, A a b = A b a := by
    intro a b
    have h : A ∈ (⨅ a, ⨅ b, LinearMap.ker (d5Ev2 a b - d5Ev2 b a)) :=
      (Submodule.mem_inf.mp (Submodule.mem_inf.mp hA).1).2
    have h' : A a b - A b a = 0 :=
      LinearMap.mem_ker.mp (Submodule.mem_iInf _ |>.mp (Submodule.mem_iInf _ |>.mp h a) b)
    exact sub_eq_zero.mp h'
  have htr : d5Trace A = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hA).2
  have hconst : ∀ a b, A a b = C ((A a b).coeff 0) := fun a b =>
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous Index).mpr (hhom a b))
  let α : Index → Index → ℂ := fun a b => (A a b).coeff 0
  have hαsym : ∀ a b, α a b = α b a := fun a b =>
    congrArg (fun p : D5Poly => p.coeff 0) (hsym a b)
  let f : D5Poly := ∑ a, ∑ b, (α a b / 2) • (X a * X b)
  have hf : f ∈ d5Hom 2 := by
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    refine Submodule.smul_mem _ _ ?_
    exact (isHomogeneous_X ℂ a).mul (isHomogeneous_X ℂ b)
  have hHess : d5Hess f = A := by
    funext c d
    show pderiv c (pderiv d f) = A c d
    simp only [f, map_sum, Derivation.map_smul, S_5_symbol_q2_zero_v1.pderiv2_XX, smul_add,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hαsym d c, ← add_smul, add_halves, smul_eq_C_mul, mul_one]
    exact (hconst c d).symm
  refine Submodule.mem_map.mpr ⟨f, hf, ?_⟩
  show d5TF (d5Hess f) = A
  rw [hHess]
  show A - (1 / 4 : ℂ) • d5EtaMul (d5Trace A) = A
  rw [htr, map_zero, smul_zero, sub_zero]

end ProjectiveTwistorEinsteinGerms.Cards
