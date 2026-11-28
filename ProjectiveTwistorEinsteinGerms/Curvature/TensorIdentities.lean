module

public import ProjectiveTwistorEinsteinGerms.Curvature.TensorCoordinates

/-!
# Full-vector tensor identities and their fixed-basis tests

Finite linear combinations of actual slot permutations are tested on basis
vectors. The Ricci contraction is an actual multilinear map in the remaining
derivative and two curvature arguments, not a condition defined by its image.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent Spinor HighestCurvature OrderZeroCurvature
open scoped BigOperators

theorem basis_components {r : ℕ} (f : Form r) (q : Slots r → Index) :
    f (fun s => Pi.single (q s) 1) =
      components f (fun i => q (Sum.inl i))
        (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3)) := by
  calc
    _ = tensor (components f) (fun s => Pi.single (q s) 1) := by rw [tensor_components]
    _ = _ := tensor_basis _ q

/-- These include skew symmetries, pair symmetry, cyclic Bianchi, and all
derivative permutations; the permutations act on the actual vector slots. -/
theorem permutation_relation_iff {r : ℕ} {ι : Type*} [Fintype ι]
    (f : Form r) (c : ι → ℂ) (σ : ι → Equiv.Perm (Slots r)) :
    (∑ t, c t • f.domDomCongr (σ t)) = 0 ↔
      ∀ q : Slots r → Index, ∑ t, c t * components f
        (fun i => q (σ t (Sum.inl i)))
        (q (σ t (Sum.inr 0))) (q (σ t (Sum.inr 1)))
        (q (σ t (Sum.inr 2))) (q (σ t (Sum.inr 3))) = 0 := by
  constructor
  · intro h q
    have he := congrArg (fun g : Form r => g (fun s => Pi.single (q s) 1)) h
    simpa only [sum_apply, smul_apply, MultilinearMap.domDomCongr_apply,
      smul_eq_mul, basis_components, zero_apply] using he
  · intro h
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
    intro q
    simpa only [sum_apply, smul_apply, MultilinearMap.domDomCongr_apply,
      Pi.basisFun_apply, smul_eq_mul, basis_components, zero_apply] using h q

def RicciRemaining (r : ℕ) (s : Slots r) : Prop :=
  s ≠ Sum.inr 0 ∧ s ≠ Sum.inr 3

instance ricciRemainingDecidable (r : ℕ) : DecidablePred (RicciRemaining r) := fun s =>
  inferInstanceAs (Decidable (s ≠ Sum.inr 0 ∧ s ≠ Sum.inr 3))

def ricciConstants {r : ℕ} (a d : Index) (s : {s : Slots r // ¬ RicciRemaining r s}) :
    Vector := if s.val = Sum.inr 0 then Pi.single a 1 else Pi.single d 1

def ricciContraction {r : ℕ} (f : Form r) :
    MultilinearMap ℂ (fun _ : {s : Slots r // RicciRemaining r s} => Vector) ℂ :=
  ∑ a, ∑ d, metricInverse a d • f.domDomRestrict (RicciRemaining r) (ricciConstants a d)

theorem ricciContraction_apply {r : ℕ} (f : Form r) (v : Slots r → Vector) :
    ricciContraction f (fun s => v s.val) = ∑ a, ∑ d, metricInverse a d *
      f (Function.update (Function.update v (Sum.inr 0) (Pi.single a 1))
        (Sum.inr 3) (Pi.single d 1)) := by
  have he (a d : Index) :
      (fun s => if h : RicciRemaining r s then v s
        else ricciConstants a d ⟨s, h⟩) =
      Function.update (Function.update v (Sum.inr 0) (Pi.single a 1))
        (Sum.inr 3) (Pi.single d 1) := by
    funext s
    rcases s with i | k
    · simp [RicciRemaining, Function.update]
    · fin_cases k <;> simp [RicciRemaining, ricciConstants, Function.update]
  simp only [ricciContraction, sum_apply, smul_apply, smul_eq_mul,
    MultilinearMap.domDomRestrict_apply, he]

theorem ricciContraction_basis {r : ℕ} (f : Form r)
    (q : {s : Slots r // RicciRemaining r s} → Index) :
    ricciContraction f (fun s => Pi.single (q s) 1) = ricci
      (components f (fun i => q ⟨Sum.inl i, by simp [RicciRemaining]⟩))
      (q ⟨Sum.inr 1, by simp [RicciRemaining]⟩)
      (q ⟨Sum.inr 2, by simp [RicciRemaining]⟩) := by
  have he (a d : Index) :
      (fun s => if h : RicciRemaining r s then Pi.single (q ⟨s, h⟩) 1
        else ricciConstants a d ⟨s, h⟩) =
      (fun s => Pi.single (joint
        (fun i => q ⟨Sum.inl i, by simp [RicciRemaining]⟩) a
        (q ⟨Sum.inr 1, by simp [RicciRemaining]⟩)
        (q ⟨Sum.inr 2, by simp [RicciRemaining]⟩) d s) 1) := by
    funext s
    rcases s with i | k
    · simp [RicciRemaining, joint]
    · fin_cases k <;> simp [RicciRemaining, ricciConstants, joint]
  simp only [ricciContraction, sum_apply, smul_apply, smul_eq_mul,
    MultilinearMap.domDomRestrict_apply, he]
  rfl

theorem ricciContraction_zero_iff {r : ℕ} (f : Form r) :
    ricciContraction f = 0 ↔ ∀ v b c, ricci (components f v) b c = 0 := by
  constructor
  · intro h v b c
    let q : {s : Slots r // RicciRemaining r s} → Index :=
      fun s => joint v (0, 0) b c (0, 0) s.val
    have he := congrArg
      (fun g : MultilinearMap ℂ (fun _ : {s : Slots r // RicciRemaining r s} => Vector) ℂ =>
        g (fun s => Pi.single (q s) 1)) h
    rw [ricciContraction_basis] at he
    exact he
  · intro h
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
    intro q
    simpa only [Pi.basisFun_apply, ricciContraction_basis, zero_apply] using h
      (fun i => q ⟨Sum.inl i, by simp [RicciRemaining]⟩)
      (q ⟨Sum.inr 1, by simp [RicciRemaining]⟩)
      (q ⟨Sum.inr 2, by simp [RicciRemaining]⟩)

theorem tensor_ricci_zero {r : ℕ} {J : Jet r} (h : Compatible J) :
    ricciContraction (tensor J) = 0 := by
  apply (ricciContraction_zero_iff _).mpr
  rw [components_tensor]
  exact h.ricci_zero

end ProjectiveTwistorEinsteinGerms.TensorCurvature
