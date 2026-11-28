module

public import ProjectiveTwistorEinsteinGerms.Curvature.NativeAlgebraic

/-!
# The original innermost differential Bianchi equation on whole vectors

Only the last derivative slot is cycled with the first two curvature slots.
No derivative permutations or all-slot Bianchi conditions are imposed on an
individual nonlinear jet. Such extra symmetries belong to its highest difference.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent OrderZeroCurvature OrderedCurvature Equiv

def differentialCycle {r : ℕ} (f : Form r) (i : Fin r) : Form r :=
  f + f.domDomCongr (cycle (Sum.inl i) (Sum.inr 0) (Sum.inr 1)) +
    f.domDomCongr (cycle (Sum.inl i) (Sum.inr 1) (Sum.inr 0))

private theorem differentialCycle_basis {r : ℕ} (f : Form r) (i : Fin r)
    (q : Slots r → Index) :
    differentialCycle f i (fun s => Pi.single (q s) 1) =
      components f (fun j => q (Sum.inl j)) (q (Sum.inr 0)) (q (Sum.inr 1))
        (q (Sum.inr 2)) (q (Sum.inr 3)) +
      components f (Function.update (fun j => q (Sum.inl j)) i (q (Sum.inr 0)))
        (q (Sum.inr 1)) (q (Sum.inl i)) (q (Sum.inr 2)) (q (Sum.inr 3)) +
      components f (Function.update (fun j => q (Sum.inl j)) i (q (Sum.inr 1)))
        (q (Sum.inl i)) (q (Sum.inr 0)) (q (Sum.inr 2)) (q (Sum.inr 3)) := by
  simp only [differentialCycle, add_apply, MultilinearMap.domDomCongr_apply]
  rw [basis_components, basis_components, basis_components,
    cycle_derivative_tuple, cycle_derivative_tuple]
  simp [cycle, Perm.mul_apply, swap_apply_def]

theorem differentialCycle_zero_iff {r : ℕ} (f : Form r) (i : Fin r) :
    differentialCycle f i = 0 ↔
      ∀ v, DifferentialBianchi (fun a => components f (Function.update v i a)) := by
  constructor
  · intro h v a b c d e
    have he := congrArg (fun g : Form r => g
      (fun s => Pi.single (joint (Function.update v i a) b c d e s) 1)) h
    rw [differentialCycle_basis] at he
    change components f (Function.update v i a) b c d e +
      components f (Function.update (Function.update v i a) i b) c
        ((Function.update v i a) i) d e +
      components f (Function.update (Function.update v i a) i c)
        ((Function.update v i a) i) b d e = 0 at he
    simpa only [Function.update_self, Function.update_idem] using he
  · intro h
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
    intro q
    simp only [Pi.basisFun_apply, differentialCycle_basis, _root_.zero_apply]
    have he := h (fun j => q (Sum.inl j)) (q (Sum.inl i))
      (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))
    simpa only [Function.update_eq_self] using he

def nativeInnermost : (r : ℕ) → Form r → Prop
  | 0, _ => True
  | n + 1, f => differentialCycle f (Fin.last n) = 0

theorem nativeInnermost_of_native {r : ℕ} {f : Form r} (h : NativeCompatible f) :
    nativeInnermost r f := by
  cases r with
  | zero => trivial
  | succ n =>
    change differentialCycle f (Fin.last n) = 0
    unfold differentialCycle
    exact h.bianchi (Fin.last n)

private theorem word_update_last {n : ℕ} (v : Fin (n + 1) → Index) (a : Index) :
    List.ofFn (Function.update v (Fin.last n) a) =
      List.ofFn (fun i : Fin n => v (Fin.castSucc i)) ++ [a] := by
  have hr : (fun i : Fin n => Function.update v (Fin.last n) a (Fin.castSucc i)) =
      (fun i : Fin n => v (Fin.castSucc i)) := by
    funext i
    rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
  rw [List.ofFn_succ', hr, Function.update_self, List.concat_eq_append]

theorem familyInnermost_iff (F : RawFamily) (r : ℕ) :
    nativeInnermost r (familyTensor F r) ↔ InnermostBianchiAt r F := by
  cases r with
  | zero =>
    constructor
    · intro _ pre a b c d e hr
      omega
    · intro _
      trivial
  | succ n =>
    rw [nativeInnermost, differentialCycle_zero_iff]
    simp only [components_familyTensor]
    constructor
    · intro h pre a b c d e hr
      have hn : pre.length = n := by omega
      subst n
      have he (z : Index) : List.ofFn (Fin.snoc pre.get z) = pre ++ [z] := by
        rw [List.ofFn_succ']
        simp only [Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_get, List.concat_eq_append]
      have hb := h (Fin.snoc pre.get (0, 0)) a b c d e
      simp only [Fin.update_snoc_last] at hb
      rwa [he a, he b, he c] at hb
    · intro h v a b c d e
      change F (List.ofFn (Function.update v (Fin.last n) a)) b c d e +
        F (List.ofFn (Function.update v (Fin.last n) b)) c a d e +
        F (List.ofFn (Function.update v (Fin.last n) c)) a b d e = 0
      rw [word_update_last, word_update_last, word_update_last]
      exact h (List.ofFn (fun i : Fin n => v (Fin.castSucc i))) a b c d e (by simp)

end ProjectiveTwistorEinsteinGerms.TensorCurvature
