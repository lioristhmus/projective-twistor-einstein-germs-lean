module

public import ProjectiveTwistorEinsteinGerms.Formal.TangentMetric

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalFiniteCovariantTensor

open scoped BigOperators

variable {σ ι S : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [CommRing S]

/-- Original full-slot component pullback. M(lower,coordinate) is P(coordinate,lower). -/
def transform (M : ι → ι → S) (T : (σ → ι) → S) (v : σ → ι) : S :=
  ∑ w : σ → ι, (∏ s : σ, M (v s) (w s)) * T w

/-- One negative covariant connection insertion for EACH slot position. -/
def connectionAction (Γ : ι → ι → S) (T : (σ → ι) → S) (v : σ → ι) : S :=
  ∑ s : σ, ∑ m : ι, Γ (v s) m * T (Function.update v s m)

def frameDerivative (M dM : ι → ι → S) (T : (σ → ι) → S) (v : σ → ι) : S :=
  ∑ s : σ, ∑ w : σ → ι,
    ((∏ t ∈ Finset.univ.erase s, M (v t) (w t)) * dM (v s) (w s)) * T w

def parallelFrameDerivative (Γ M : ι → ι → S) : ι → ι → S :=
  fun i j => -∑ m : ι, Γ m j * M i m

theorem transform_add (M : ι → ι → S) (T U : (σ → ι) → S) (v : σ → ι) :
    transform M (T + U) v = transform M T v + transform M U v := by
  simp only [transform,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem transform_sub (M : ι → ι → S) (T U : (σ → ι) → S) (v : σ → ι) :
    transform M (T - U) v = transform M T v - transform M U v := by
  simp only [transform,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem transform_const_mul (M : ι → ι → S) (T : (σ → ι) → S) (c : S) (v : σ → ι) :
    transform M (fun w => c * T w) v = c * transform M T v := by
  unfold transform
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem transform_identity [DecidableEq ι] (T : (σ → ι) → S) (v : σ → ι) :
    transform (fun i j => if i = j then (1 : S) else 0) T v = T v := by
  classical
  unfold transform
  rw [Finset.sum_eq_single v]
  · simp only [ite_true,Finset.prod_const_one,one_mul]
  · intro w _ hw
    obtain ⟨s,hs⟩ := Function.ne_iff.mp hw
    have hp : (∏ t : σ, if v t = w t then (1 : S) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right (Ne.symm hs))
    rw [hp,zero_mul]
  · intro hv
    exact False.elim (hv (Finset.mem_univ v))

theorem sum_assignments {τ : Type*} [Fintype τ] [DecidableEq τ]
    (F : ((σ ⊕ τ) → ι) → S) :
    (∑ q : (σ ⊕ τ) → ι, F q) =
      ∑ v : σ → ι, ∑ w : τ → ι, F (Sum.elim v w) := by
  calc
    _ = ∑ q : (σ → ι) × (τ → ι),
        F ((Equiv.sumArrowEquivProdArrow σ τ ι).symm q) :=
      ((Equiv.sumArrowEquivProdArrow σ τ ι).symm.sum_comp F).symm
    _ = _ := Fintype.sum_prod_type _

theorem sum_unit_functions (F : (Unit → ι) → S) :
    (∑ u : Unit → ι, F u) = ∑ a : ι, F (fun _ : Unit => a) := by
  apply Fintype.sum_equiv (Equiv.funUnique Unit ι)
  intro u
  change F u = F (fun _ : Unit => u ())
  apply congrArg F
  funext i
  cases i
  rfl

/-- The new outermost slot is transformed by the SAME matrix, not left in
the old coordinate frame. Existing slots, including derivative slots, remain. -/
theorem transform_prepend (M : ι → ι → S) (T : ((Unit ⊕ σ) → ι) → S)
    (a : ι) (v : σ → ι) :
    transform M T (Sum.elim (fun _ : Unit => a) v) =
      ∑ b : ι, M a b * transform M (fun w => T (Sum.elim (fun _ : Unit => b) w)) v := by
  unfold transform
  rw [sum_assignments,sum_unit_functions]
  simp only [Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.prod_unique]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

omit [Fintype σ] [Fintype ι] in
private theorem restore_update (w : σ → ι) (s : σ) (m : ι) :
    Function.update (Function.update w s m) s (w s) = w := by
  funext t
  by_cases ht : t = s
  · subst t
    simp only [Function.update_self]
  · simp only [Function.update_of_ne ht]

private def slotSwap (s : σ) : ((σ → ι) × ι) ≃ ((σ → ι) × ι) where
  toFun z := (Function.update z.1 s z.2,z.1 s)
  invFun z := (Function.update z.1 s z.2,z.1 s)
  left_inv z := by
    apply Prod.ext
    · exact restore_update z.1 s z.2
    · exact Function.update_self s z.2 z.1
  right_inv z := by
    apply Prod.ext
    · exact restore_update z.1 s z.2
    · exact Function.update_self s z.2 z.1

omit [Fintype ι] in
private theorem erase_product_update (M : ι → ι → S)
    (v w : σ → ι) (s : σ) (m : ι) :
    (∏ t ∈ Finset.univ.erase s, M (v t) (Function.update w s m t)) =
      ∏ t ∈ Finset.univ.erase s, M (v t) (w t) := by
  apply Finset.prod_congr rfl
  intro t ht
  rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]

omit [Fintype ι] in
private theorem product_update (M : ι → ι → S)
    (v w : σ → ι) (s : σ) (m : ι) :
    (∏ t : σ, M (v t) (Function.update w s m t)) =
      M (v s) m * ∏ t ∈ Finset.univ.erase s, M (v t) (w t) := by
  calc
    _ = M (v s) m * ∏ t ∈ Finset.univ.erase s, M (v t) (Function.update w s m t) := by
      simpa only [Function.update_self] using
        (Finset.mul_prod_erase Finset.univ
          (fun t : σ => M (v t) (Function.update w s m t)) (Finset.mem_univ s)).symm
    _ = _ := by rw [erase_product_update]

theorem connection_reindex (Γ M : ι → ι → S) (T : (σ → ι) → S)
    (v : σ → ι) (s : σ) :
    (∑ w : σ → ι, ∑ m : ι,
      ((∏ t ∈ Finset.univ.erase s, M (v t) (w t)) *
        (Γ m (w s) * M (v s) m)) * T w) =
      ∑ w : σ → ι, ∑ m : ι,
        (∏ t : σ, M (v t) (w t)) * (Γ (w s) m * T (Function.update w s m)) := by
  classical
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (slotSwap s)
  intro z
  rcases z with ⟨w,m⟩
  change _ = (∏ t : σ, M (v t) (Function.update w s m t)) *
    (Γ (Function.update w s m s) (w s) * T (Function.update (Function.update w s m) s (w s)))
  rw [Function.update_self,restore_update,product_update]
  ring

theorem parallel_one_slot (Γ M : ι → ι → S) (T : (σ → ι) → S)
    (v : σ → ι) (s : σ) :
    (∑ w : σ → ι, ((∏ t ∈ Finset.univ.erase s, M (v t) (w t)) *
      parallelFrameDerivative Γ M (v s) (w s)) * T w) =
      -(∑ w : σ → ι, (∏ t : σ, M (v t) (w t)) *
        (∑ m : ι, Γ (w s) m * T (Function.update w s m))) := by
  classical
  calc
    _ = -(∑ w : σ → ι, ∑ m : ι,
        ((∏ t ∈ Finset.univ.erase s, M (v t) (w t)) *
          (Γ m (w s) * M (v s) m)) * T w) := by
      simp only [parallelFrameDerivative,mul_neg,neg_mul,Finset.mul_sum,
        Finset.sum_mul,Finset.sum_neg_distrib]
    _ = -(∑ w : σ → ι, ∑ m : ι,
        (∏ t : σ, M (v t) (w t)) * (Γ (w s) m * T (Function.update w s m))) :=
      congrArg Neg.neg (connection_reindex Γ M T v s)
    _ = _ := by simp only [Finset.mul_sum]

/-- Full negative insertion for every existing covariant slot, over every
commutative coefficient ring, retaining repeated index values and empty slots. -/
theorem frameDerivative_parallel (Γ M : ι → ι → S) (T : (σ → ι) → S) (v : σ → ι) :
    frameDerivative M (parallelFrameDerivative Γ M) T v =
      -transform M (connectionAction Γ T) v := by
  classical
  calc
    _ = ∑ s : σ, -(∑ w : σ → ι, (∏ t : σ, M (v t) (w t)) *
        (∑ m : ι, Γ (w s) m * T (Function.update w s m))) := by
      unfold frameDerivative
      apply Finset.sum_congr rfl
      intro s _
      exact parallel_one_slot Γ M T v s
    _ = _ := by
      simp only [Finset.sum_neg_distrib,transform,connectionAction,Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

end ProjectiveTwistorEinsteinGerms.FormalFiniteCovariantTensor
