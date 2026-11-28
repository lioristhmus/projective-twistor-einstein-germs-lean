module

public import ProjectiveTwistorEinsteinGerms.Curvature.TensorFamily

/-!
# Nonhomogeneous algebraic and Ricci equations on actual covariant tensors

Only the four algebraic curvature identities are imposed here; derivative
symmetry is not imposed on a nonlinear ordered jet. The Ricci target retains
the original numerical Lambda at order zero and vanishes at higher orders.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent Spinor OrderZeroCurvature Equiv

structure NativeAlgebraic {r : ℕ} (f : Form r) : Prop where
  first_swap : f.domDomCongr (curvaturePerm r (swap 0 1)) = -f
  last_swap : f.domDomCongr (curvaturePerm r (swap 2 3)) = -f
  pair_swap : f.domDomCongr (curvaturePerm r (swap 0 2 * swap 1 3)) = f
  bianchi : f + f.domDomCongr (cycle (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)) +
    f.domDomCongr (cycle (Sum.inr 0) (Sum.inr 2) (Sum.inr 1)) = 0

theorem nativeAlgebraic_iff {r : ℕ} (f : Form r) :
    NativeAlgebraic f ↔ ∀ v, IsAlgebraic (components f v) := by
  constructor
  · intro h v
    constructor
    · intro a b c d
      have he := congrArg (fun g : Form r => g (fun s => Pi.single (joint v a b c d s) 1))
        h.first_swap
      simp only [MultilinearMap.domDomCongr_apply, _root_.neg_apply] at he
      rw [basis_components, basis_components] at he
      simpa [curvaturePerm, joint, swap_apply_def] using he
    · intro a b c d
      have he := congrArg (fun g : Form r => g (fun s => Pi.single (joint v a b c d s) 1))
        h.last_swap
      simp only [MultilinearMap.domDomCongr_apply, _root_.neg_apply] at he
      rw [basis_components, basis_components] at he
      simpa [curvaturePerm, joint, swap_apply_def] using he
    · intro a b c d
      have he := congrArg (fun g : Form r => g (fun s => Pi.single (joint v a b c d s) 1))
        h.pair_swap
      simp only [MultilinearMap.domDomCongr_apply] at he
      rw [basis_components, basis_components] at he
      simpa [curvaturePerm, joint, Perm.mul_apply, swap_apply_def] using he
    · intro a b c d
      have he := congrArg (fun g : Form r => g (fun s => Pi.single (joint v a b c d s) 1))
        h.bianchi
      simp only [add_apply, MultilinearMap.domDomCongr_apply, _root_.zero_apply] at he
      rw [basis_components, basis_components, basis_components] at he
      simpa [joint, cycle, Perm.mul_apply, swap_apply_def] using he
  · intro h
    constructor
    · apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
      intro q
      simp only [Pi.basisFun_apply, MultilinearMap.domDomCongr_apply, _root_.neg_apply]
      rw [basis_components, basis_components]
      simpa [curvaturePerm, swap_apply_def] using (h (fun i => q (Sum.inl i))).first_swap
        (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))
    · apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
      intro q
      simp only [Pi.basisFun_apply, MultilinearMap.domDomCongr_apply, _root_.neg_apply]
      rw [basis_components, basis_components]
      simpa [curvaturePerm, swap_apply_def] using (h (fun i => q (Sum.inl i))).last_swap
        (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))
    · apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
      intro q
      simp only [Pi.basisFun_apply, MultilinearMap.domDomCongr_apply]
      rw [basis_components, basis_components]
      simpa [curvaturePerm, Perm.mul_apply, swap_apply_def] using (h (fun i => q (Sum.inl i))).pair_swap
        (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))
    · apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
      intro q
      simp only [Pi.basisFun_apply, add_apply, MultilinearMap.domDomCongr_apply, _root_.zero_apply]
      rw [basis_components, basis_components, basis_components]
      simpa [cycle, Perm.mul_apply, swap_apply_def] using (h (fun i => q (Sum.inl i))).bianchi
        (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))

def ricciTarget (r : ℕ) (Λ : ℂ) :
    MultilinearMap ℂ (fun _ : {s : Slots r // RicciRemaining r s} => Vector) ℂ :=
  coordinateForm ℂ (fun q => if r = 0 then
    Λ * metric (q ⟨Sum.inr 1, by simp [RicciRemaining]⟩)
      (q ⟨Sum.inr 2, by simp [RicciRemaining]⟩) else 0)

theorem ricciTarget_basis (r : ℕ) (Λ : ℂ)
    (q : {s : Slots r // RicciRemaining r s} → Index) :
    ricciTarget r Λ (fun s => Pi.single (q s) 1) = if r = 0 then
      Λ * metric (q ⟨Sum.inr 1, by simp [RicciRemaining]⟩)
        (q ⟨Sum.inr 2, by simp [RicciRemaining]⟩) else 0 :=
  coordinateForm_basis ℂ _ q

theorem ricciTarget_succ (r : ℕ) (Λ : ℂ) : ricciTarget (r + 1) Λ = 0 := by
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
  intro q
  simp only [Pi.basisFun_apply, ricciTarget_basis, Nat.succ_ne_zero, ite_false, _root_.zero_apply]

theorem nativeRicci_iff {r : ℕ} (f : Form r) (Λ : ℂ) :
    ricciContraction f = ricciTarget r Λ ↔
      ∀ v b c, ricci (components f v) b c = if r = 0 then Λ * metric b c else 0 := by
  constructor
  · intro h v b c
    let q : {s : Slots r // RicciRemaining r s} → Index :=
      fun s => joint v (0, 0) b c (0, 0) s.val
    have he := congrArg
      (fun g : MultilinearMap ℂ (fun _ : {s : Slots r // RicciRemaining r s} => Vector) ℂ =>
        g (fun s => Pi.single (q s) 1)) h
    rw [ricciContraction_basis, ricciTarget_basis] at he
    exact he
  · intro h
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
    intro q
    simpa only [Pi.basisFun_apply, ricciContraction_basis, ricciTarget_basis] using h
      (fun i => q ⟨Sum.inl i, by simp [RicciRemaining]⟩)
      (q ⟨Sum.inr 1, by simp [RicciRemaining]⟩)
      (q ⟨Sum.inr 2, by simp [RicciRemaining]⟩)

private theorem tuple_word_predicate (r : ℕ) (F : OrderedCurvature.RawFamily)
    (P : Tensor → Prop) :
    (∀ v : Fin r → Index, P (F (List.ofFn v))) ↔
      ∀ w, w.length = r → P (F w) := by
  constructor
  · intro h w hw
    have he := h (OrderedCurvature.tupleOfWord w hw)
    rwa [OrderedCurvature.ofFn_tupleOfWord] at he
  · intro h v
    exact h (List.ofFn v) (by simp)

theorem familyAlgebraic_iff (F : OrderedCurvature.RawFamily) (r : ℕ) :
    NativeAlgebraic (familyTensor F r) ↔ OrderedCurvature.AlgebraicAt r F := by
  rw [nativeAlgebraic_iff, components_familyTensor]
  exact tuple_word_predicate r F IsAlgebraic

theorem familyRicci_iff (F : OrderedCurvature.RawFamily) (r : ℕ) (Λ : ℂ) :
    ricciContraction (familyTensor F r) = ricciTarget r Λ ↔ OrderedCurvature.RicciAt r Λ F := by
  rw [nativeRicci_iff, components_familyTensor]
  exact tuple_word_predicate r F (fun T => ∀ b c,
    ricci T b c = if r = 0 then Λ * metric b c else 0)

end ProjectiveTwistorEinsteinGerms.TensorCurvature
