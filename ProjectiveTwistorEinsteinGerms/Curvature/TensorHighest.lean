module

public import ProjectiveTwistorEinsteinGerms.Curvature.TensorIdentities

/-!
# Highest compatibility identities on every tangent vector

The following are equalities of actual multilinear maps. In particular the
differential Bianchi cycle exchanges a derivative slot with curvature slots;
it is not merely a separate permutation of the derivative arguments.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent HighestCurvature OrderZeroCurvature Equiv

def curvaturePerm (r : ℕ) (τ : Perm (Fin 4)) : Perm (Slots r) :=
  sumCongr (Equiv.refl (Fin r)) τ

def cycle {r : ℕ} (a b c : Slots r) : Perm (Slots r) := swap a b * swap b c

theorem tensor_derivative_perm {r : ℕ} {J : Jet r} (h : Compatible J)
    (σ : Perm (Fin r)) :
    (tensor J).domDomCongr (sumCongr σ (Equiv.refl (Fin 4))) = tensor J := by
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
  intro q
  simp only [Pi.basisFun_apply, MultilinearMap.domDomCongr_apply]
  rw [tensor_basis, tensor_basis]
  exact congrArg (fun T : Tensor => T (q (Sum.inr 0)) (q (Sum.inr 1))
    (q (Sum.inr 2)) (q (Sum.inr 3))) (h.derivative_perm σ (fun i => q (Sum.inl i)))

theorem tensor_first_swap {r : ℕ} {J : Jet r} (h : Compatible J) :
    (tensor J).domDomCongr (curvaturePerm r (swap 0 1)) = -tensor J := by
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
  intro q
  simp only [Pi.basisFun_apply, MultilinearMap.domDomCongr_apply, _root_.neg_apply]
  rw [tensor_basis, tensor_basis]
  simpa [curvaturePerm, swap_apply_def] using
    (h.algebraic (fun i => q (Sum.inl i))).first_swap
      (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))

theorem tensor_last_swap {r : ℕ} {J : Jet r} (h : Compatible J) :
    (tensor J).domDomCongr (curvaturePerm r (swap 2 3)) = -tensor J := by
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
  intro q
  simp only [Pi.basisFun_apply, MultilinearMap.domDomCongr_apply, _root_.neg_apply]
  rw [tensor_basis, tensor_basis]
  simpa [curvaturePerm, swap_apply_def] using
    (h.algebraic (fun i => q (Sum.inl i))).last_swap
      (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))

theorem tensor_pair_swap {r : ℕ} {J : Jet r} (h : Compatible J) :
    (tensor J).domDomCongr (curvaturePerm r (swap 0 2 * swap 1 3)) = tensor J := by
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
  intro q
  simp only [Pi.basisFun_apply, MultilinearMap.domDomCongr_apply]
  rw [tensor_basis, tensor_basis]
  simpa [curvaturePerm, Perm.mul_apply, swap_apply_def] using
    (h.algebraic (fun i => q (Sum.inl i))).pair_swap
      (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))

theorem tensor_algebraic_bianchi {r : ℕ} {J : Jet r} (h : Compatible J) :
    tensor J + (tensor J).domDomCongr (cycle (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)) +
      (tensor J).domDomCongr (cycle (Sum.inr 0) (Sum.inr 2) (Sum.inr 1)) = 0 := by
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
  intro q
  simp only [Pi.basisFun_apply, add_apply, MultilinearMap.domDomCongr_apply,
    _root_.zero_apply]
  rw [tensor_basis, tensor_basis, tensor_basis]
  simpa [cycle, Perm.mul_apply, swap_apply_def] using
    (h.algebraic (fun i => q (Sum.inl i))).bianchi
      (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))

theorem cycle_derivative_tuple {r : ℕ} (q : Slots r → Index) (i : Fin r)
    (a b : Fin 4) :
    (fun j => q (cycle (Sum.inl i) (Sum.inr a) (Sum.inr b) (Sum.inl j))) =
      Function.update (fun j => q (Sum.inl j)) i (q (Sum.inr a)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [cycle, Perm.mul_apply, swap_apply_def]
  · simp [cycle, Perm.mul_apply, swap_apply_def, Function.update, hj]

theorem tensor_differential_bianchi {r : ℕ} {J : Jet r} (h : Compatible J) (i : Fin r) :
    tensor J + (tensor J).domDomCongr (cycle (Sum.inl i) (Sum.inr 0) (Sum.inr 1)) +
      (tensor J).domDomCongr (cycle (Sum.inl i) (Sum.inr 1) (Sum.inr 0)) = 0 := by
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
  intro q
  simp only [Pi.basisFun_apply, add_apply, MultilinearMap.domDomCongr_apply,
    _root_.zero_apply]
  rw [tensor_basis, tensor_basis, tensor_basis, cycle_derivative_tuple,
    cycle_derivative_tuple]
  have hb := h.bianchi i (fun j => q (Sum.inl j)) (q (Sum.inl i))
    (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))
  simpa [cycle, Perm.mul_apply, swap_apply_def, Function.update_eq_self] using hb

end ProjectiveTwistorEinsteinGerms.TensorCurvature
