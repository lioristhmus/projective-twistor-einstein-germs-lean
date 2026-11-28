module

public import ProjectiveTwistorEinsteinGerms.Curvature.TensorHighest

/-!
# The equation-defined highest kernel on actual tangent vectors

All defining equations below are equalities of multilinear maps, or their
actual inverse-metric contraction. The free-input equivalence is proved from
those equations. A base finite completion is assumed only in the separate
attainability statement, never to define this kernel.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent HighestCurvature OrderZeroCurvature Spinor Equiv

structure NativeCompatible {r : ℕ} (f : Form r) : Prop where
  first_swap : f.domDomCongr (curvaturePerm r (swap 0 1)) = -f
  last_swap : f.domDomCongr (curvaturePerm r (swap 2 3)) = -f
  pair_swap : f.domDomCongr (curvaturePerm r (swap 0 2 * swap 1 3)) = f
  algebraic_bianchi : f + f.domDomCongr (cycle (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)) +
    f.domDomCongr (cycle (Sum.inr 0) (Sum.inr 2) (Sum.inr 1)) = 0
  ricci_zero : ricciContraction f = 0
  derivative_perm : ∀ σ : Perm (Fin r),
    f.domDomCongr (sumCongr σ (Equiv.refl (Fin 4))) = f
  bianchi : ∀ i : Fin r,
    f + f.domDomCongr (cycle (Sum.inl i) (Sum.inr 0) (Sum.inr 1)) +
      f.domDomCongr (cycle (Sum.inl i) (Sum.inr 1) (Sum.inr 0)) = 0

theorem tensor_native {r : ℕ} {J : Jet r} (h : Compatible J) :
    NativeCompatible (tensor J) where
  first_swap := tensor_first_swap h
  last_swap := tensor_last_swap h
  pair_swap := tensor_pair_swap h
  algebraic_bianchi := tensor_algebraic_bianchi h
  ricci_zero := tensor_ricci_zero h
  derivative_perm := tensor_derivative_perm h
  bianchi := tensor_differential_bianchi h

private theorem native_bianchi_basis {r : ℕ} {f : Form r} (h : NativeCompatible f)
    (i : Fin r) (q : Slots r → Index) :
    components f (fun j => q (Sum.inl j)) (q (Sum.inr 0)) (q (Sum.inr 1))
        (q (Sum.inr 2)) (q (Sum.inr 3)) +
      components f (Function.update (fun j => q (Sum.inl j)) i (q (Sum.inr 0)))
        (q (Sum.inr 1)) (q (Sum.inl i)) (q (Sum.inr 2)) (q (Sum.inr 3)) +
      components f (Function.update (fun j => q (Sum.inl j)) i (q (Sum.inr 1)))
        (q (Sum.inl i)) (q (Sum.inr 0)) (q (Sum.inr 2)) (q (Sum.inr 3)) = 0 := by
  have he := congrArg (fun g : Form r => g (fun s => Pi.single (q s) 1)) (h.bianchi i)
  simp only [add_apply, MultilinearMap.domDomCongr_apply, _root_.zero_apply] at he
  rw [basis_components, basis_components, basis_components,
    cycle_derivative_tuple, cycle_derivative_tuple] at he
  simpa [cycle, Perm.mul_apply, swap_apply_def] using he

theorem compatible_of_native {r : ℕ} {f : Form r} (h : NativeCompatible f) :
    Compatible (components f) where
  algebraic v := by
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
        h.algebraic_bianchi
      simp only [add_apply, MultilinearMap.domDomCongr_apply, _root_.zero_apply] at he
      rw [basis_components, basis_components, basis_components] at he
      simpa [joint, cycle, Perm.mul_apply, swap_apply_def] using he
  ricci_zero := (ricciContraction_zero_iff f).mp h.ricci_zero
  derivative_perm σ v := by
    funext a b c d
    have he := congrArg (fun g : Form r => g (fun s => Pi.single (joint v a b c d s) 1))
      (h.derivative_perm σ)
    simp only [MultilinearMap.domDomCongr_apply] at he
    rw [basis_components, basis_components] at he
    exact he
  bianchi i v := by
    intro a b c d e
    have he := native_bianchi_basis h i (joint (Function.update v i a) b c d e)
    change components f (Function.update v i a) b c d e +
      components f (Function.update (Function.update v i a) i b) c
        ((Function.update v i a) i) d e +
      components f (Function.update (Function.update v i a) i c)
        ((Function.update v i a) i) b d e = 0 at he
    simpa only [Function.update_self, Function.update_idem] using he

theorem native_iff_components {r : ℕ} (f : Form r) :
    NativeCompatible f ↔ Compatible (components f) := by
  constructor
  · exact compatible_of_native
  · intro h
    rw [← tensor_components f]
    exact tensor_native h

def nativeSubmodule (r : ℕ) : Submodule ℂ (Form r) where
  carrier := {f | NativeCompatible f}
  zero_mem' := (native_iff_components _).mpr (compatibleSubmodule r).zero_mem
  add_mem' := by
    intro f g hf hg
    apply (native_iff_components _).mpr
    rw [components_add]
    exact (compatibleSubmodule r).add_mem (compatible_of_native hf) (compatible_of_native hg)
  smul_mem' := by
    intro c f hf
    apply (native_iff_components _).mpr
    rw [components_smul]
    exact (compatibleSubmodule r).smul_mem c (compatible_of_native hf)

def nativeCoordinateLinearEquiv (r : ℕ) :
    nativeSubmodule r ≃ₗ[ℂ] compatibleSubmodule r where
  toFun f := ⟨components f.val, compatible_of_native f.property⟩
  invFun J := ⟨tensor J.val, tensor_native J.property⟩
  left_inv f := Subtype.ext (tensor_components f.val)
  right_inv J := Subtype.ext (components_tensor J.val)
  map_add' f g := Subtype.ext (components_add f.val g.val)
  map_smul' c f := Subtype.ext (components_smul c f.val)

def freeNativeLinearEquiv (r : ℕ) :
    (FreePlus ℂ r × FreeMinus ℂ r) ≃ₗ[ℂ] nativeSubmodule r :=
  (kernelLinearEquiv r).trans (nativeCoordinateLinearEquiv r).symm

theorem freeNativeLinearEquiv_apply (r : ℕ) (U : FreePlus ℂ r × FreeMinus ℂ r) :
    (freeNativeLinearEquiv r U).val = tensor (ofInputs U.1 U.2) := rfl

theorem freeNativeLinearEquiv_symm_apply (r : ℕ) (f : nativeSubmodule r) :
    (freeNativeLinearEquiv r).symm f =
      (plusInput (components f.val), minusInput (components f.val)) := by
  exact kernelLinearEquiv_symm_apply r (nativeCoordinateLinearEquiv r f)

theorem attainable_tensor_difference_iff {r : ℕ} {Λ : ℂ}
    {F : OrderedCurvature.RawFamily} (hF : OrderedCurvature.AtOrder r Λ F) (f : Form r) :
    (∃ G : OrderedCurvature.RawFamily, OrderedCurvature.AtOrder r Λ G ∧
      OrderedCurvature.SameBelow r G F ∧ tensor (OrderedCurvature.topDifference r G F) = f) ↔
      NativeCompatible f := by
  constructor
  · rintro ⟨G, hG, hs, hf⟩
    rw [← hf]
    exact tensor_native (OrderedCurvature.topDifference_compatible hG hF hs)
  · intro hf
    obtain ⟨G, hG, hs, ht⟩ :=
      (OrderedCurvature.attainable_difference_iff hF (components f)).mpr (compatible_of_native hf)
    exact ⟨G, hG, hs, by rw [ht, tensor_components]⟩

end ProjectiveTwistorEinsteinGerms.TensorCurvature
