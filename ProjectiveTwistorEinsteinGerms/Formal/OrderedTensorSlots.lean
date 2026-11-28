module

public import ProjectiveTwistorEinsteinGerms.Formal.FiniteCovariantTensor
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalOrderedTensorSlots

open FormalFiniteCovariantTensor
open scoped BigOperators

/-- Original ordered derivative slots followed by all four curvature slots. -/
abbrev Slots (r : ℕ) := Fin r ⊕ Fin 4

def tail {ι : Type*} {r : ℕ} (v : Slots (r + 1) → ι) : Slots r → ι :=
  Sum.elim (fun i => v (Sum.inl i.succ)) (fun j => v (Sum.inr j))

def cons {ι : Type*} {r : ℕ} (a : ι) (v : Slots r → ι) : Slots (r + 1) → ι :=
  Sum.elim (Fin.cons a (fun i => v (Sum.inl i))) (fun j => v (Sum.inr j))

/-- New head to inl0, old derivative positions to Fin.succ, curvature unchanged. -/
def slotEquiv (r : ℕ) : (Unit ⊕ Slots r) ≃ Slots (r + 1) where
  toFun
    | Sum.inl _ => Sum.inl 0
    | Sum.inr (Sum.inl i) => Sum.inl i.succ
    | Sum.inr (Sum.inr j) => Sum.inr j
  invFun
    | Sum.inl i => Fin.cases (Sum.inl ()) (fun j => Sum.inr (Sum.inl j)) i
    | Sum.inr j => Sum.inr (Sum.inr j)
  left_inv v := by
    rcases v with u | v
    · cases u
      rfl
    · rcases v with i | j <;> rfl
  right_inv v := by
    rcases v with i | j
    · exact Fin.cases rfl (fun _ => rfl) i
    · rfl

theorem cons_head {ι : Type*} {r : ℕ} (a : ι) (v : Slots r → ι) :
    cons a v (Sum.inl 0) = a := rfl

theorem tail_cons {ι : Type*} {r : ℕ} (a : ι) (v : Slots r → ι) :
    tail (cons a v) = v := by
  funext s
  cases s <;> rfl

theorem cons_tail {ι : Type*} {r : ℕ} (v : Slots (r + 1) → ι) :
    cons (v (Sum.inl 0)) (tail v) = v := by
  funext s
  rcases s with i | j
  · exact Fin.cases rfl (fun _ => rfl) i
  · rfl

theorem cons_comp_slotEquiv {ι : Type*} {r : ℕ} (a : ι) (v : Slots r → ι) :
    (fun s => cons a v (slotEquiv r s)) = Sum.elim (fun _ : Unit => a) v := by
  funext s
  rcases s with u | s
  · cases u
    rfl
  · cases s <;> rfl

theorem slotEquiv_tail {ι : Type*} {r : ℕ} (v : Slots (r + 1) → ι) :
    (fun s => v (slotEquiv r (Sum.inr s))) = tail v := by
  funext s
  cases s <;> rfl

theorem cons_sum_elim {ι : Type*} {r : ℕ} (a : ι)
    (v : Fin r → ι) (w : Fin 4 → ι) :
    cons a (Sum.elim v w) = Sum.elim (Fin.cons a v) w := rfl

/-- Original slot-reindexing proof, over every commutative coefficient ring. -/
theorem transform_reindex {σ τ ι S : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    [Fintype ι] [CommRing S]
    (e : σ ≃ τ) (M : ι → ι → S) (T : (σ → ι) → S) (v : τ → ι) :
    transform M (fun w : τ → ι => T (fun s => w (e s))) v =
      transform M T (fun s => v (e s)) := by
  unfold transform
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl ι))
  intro q
  change (∏ t : τ, M (v t) (q t)) * T (fun s => q (e s)) =
    (∏ s : σ, M (v (e s)) (q (e s))) * T (fun s => q (e s))
  exact congrArg (fun z : S => z * T (fun s => q (e s)))
    (e.prod_comp (fun t : τ => M (v t) (q t))).symm

theorem sum_fin_functions_succ {ι S : Type*} [Fintype ι] [CommRing S]
    (r : ℕ) (F : (Fin (r + 1) → ι) → S) :
    (∑ q : Fin (r + 1) → ι, F q) =
      ∑ a : ι, ∑ v : Fin r → ι, F (Fin.cons a v) := by
  calc
    _ = ∑ p : ι × (Fin r → ι), F ((Fin.consEquiv (fun _ : Fin (r + 1) => ι)) p) :=
      ((Fin.consEquiv (fun _ : Fin (r + 1) => ι)).sum_comp F).symm
    _ = _ := Fintype.sum_prod_type _

end ProjectiveTwistorEinsteinGerms.FormalOrderedTensorSlots
