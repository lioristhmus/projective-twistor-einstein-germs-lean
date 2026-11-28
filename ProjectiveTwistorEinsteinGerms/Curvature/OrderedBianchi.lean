module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedDifference

/-!
# Finite source equations imply the full homogeneous highest system

Only the target-order algebraic, Ricci, innermost Bianchi and explicit
commutator equations are used. The two families have the same numerical
Einstein constant and agree below that order. No infinite completion or
existence/normalization field is supplied.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderedCurvature

open FixedTangent OrderZeroCurvature

def AlgebraicAt (r : ℕ) (F : RawFamily) : Prop :=
  ∀ v, v.length = r → IsAlgebraic (F v)

def RicciAt (r : ℕ) (Λ : ℂ) (F : RawFamily) : Prop :=
  ∀ v, v.length = r → ∀ b c, ricci (F v) b c = if r = 0 then Λ * metric b c else 0

def InnermostBianchiAt (r : ℕ) (F : RawFamily) : Prop :=
  ∀ (pre : List Index) (a b c d e : Index), pre.length + 1 = r →
    F (pre ++ [a]) b c d e + F (pre ++ [b]) c a d e + F (pre ++ [c]) a b d e = 0

structure AtOrder (r : ℕ) (Λ : ℂ) (F : RawFamily) : Prop where
  algebraic : AlgebraicAt r F
  ricci : RicciAt r Λ F
  bianchi : InnermostBianchiAt r F
  commutator : CommutatorAt r F

private theorem ofFn_update_last {n : ℕ} (v : Fin (n + 1) → Index) (a : Index) :
    List.ofFn (Function.update v (Fin.last n) a) =
      List.ofFn (fun i : Fin n => v (Fin.castSucc i)) ++ [a] := by
  have hr : (fun i : Fin n => Function.update v (Fin.last n) a (Fin.castSucc i)) =
      (fun i : Fin n => v (Fin.castSucc i)) := by
    funext i
    rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
  rw [List.ofFn_succ', hr, Function.update_self, List.concat_eq_append]

theorem bianchi_at_slot_of_last {n : ℕ} (J : HighestCurvature.Jet (n + 1))
    (hp : ∀ (σ : Equiv.Perm (Fin (n + 1))) v, J (v ∘ σ) = J v)
    (hb : ∀ v, DifferentialBianchi (fun a => J (Function.update v (Fin.last n) a)))
    (i : Fin (n + 1)) (v : Fin (n + 1) → Index) :
    DifferentialBianchi (fun a => J (Function.update v i a)) := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
  have he (a : Index) : J (Function.update v i a) =
      J (Function.update (v ∘ σ) (Fin.last n) a) := by
    have ht := Function.update_comp_eq_of_injective v σ.injective (Fin.last n) a
    have hs : σ (Fin.last n) = i := Equiv.swap_apply_right _ _
    rw [hs] at ht
    exact (hp σ (Function.update v i a)).symm.trans (congrArg J ht)
  intro a b c d e
  change J (Function.update v i a) b c d e + J (Function.update v i b) c a d e +
    J (Function.update v i c) a b d e = 0
  rw [he a, he b, he c]
  exact hb (v ∘ σ) a b c d e

theorem topDifference_bianchi_last {n : ℕ} {F G : RawFamily}
    (hF : InnermostBianchiAt (n + 1) F) (hG : InnermostBianchiAt (n + 1) G)
    (v : Fin (n + 1) → Index) :
    DifferentialBianchi (fun a => topDifference (n + 1) F G
      (Function.update v (Fin.last n) a)) := by
  intro a b c d e
  simp only [topDifference, ofFn_update_last, Pi.sub_apply]
  have hf := hF (List.ofFn (fun i : Fin n => v (Fin.castSucc i))) a b c d e (by simp)
  have hg := hG (List.ofFn (fun i : Fin n => v (Fin.castSucc i))) a b c d e (by simp)
  linear_combination hf - hg

theorem topDifference_bianchi {r : ℕ} {F G : RawFamily}
    (hF : CommutatorAt r F) (hG : CommutatorAt r G)
    (hbF : InnermostBianchiAt r F) (hbG : InnermostBianchiAt r G)
    (hs : SameBelow r F G) :
    ∀ i v, DifferentialBianchi (fun a => topDifference r F G (Function.update v i a)) := by
  cases r with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    intro i v
    exact bianchi_at_slot_of_last (topDifference (n + 1) F G)
      (fun σ v => topDifference_derivative_perm hF hG hs σ v)
      (topDifference_bianchi_last hbF hbG) i v

theorem topDifference_compatible {r : ℕ} {Λ : ℂ} {F G : RawFamily}
    (hF : AtOrder r Λ F) (hG : AtOrder r Λ G) (hs : SameBelow r F G) :
    HighestCurvature.Compatible (topDifference r F G) where
  algebraic v :=
    (hF.algebraic (List.ofFn v) (by simp)).sub (hG.algebraic (List.ofFn v) (by simp))
  ricci_zero v b c := by
    change ricci (F (List.ofFn v) - G (List.ofFn v)) b c = 0
    rw [ricci_sub, hF.ricci (List.ofFn v) (by simp),
      hG.ricci (List.ofFn v) (by simp), sub_self]
  derivative_perm := topDifference_derivative_perm hF.commutator hG.commutator hs
  bianchi := topDifference_bianchi hF.commutator hG.commutator hF.bianchi hG.bianchi hs

theorem existsUnique_free_difference {r : ℕ} {Λ : ℂ} {F G : RawFamily}
    (hF : AtOrder r Λ F) (hG : AtOrder r Λ G) (hs : SameBelow r F G) :
    ∃! U : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r,
      HighestCurvature.ofInputs U.1 U.2 = topDifference r F G := by
  have hd := topDifference_compatible hF hG hs
  refine ⟨(HighestCurvature.plusInput (topDifference r F G),
    HighestCurvature.minusInput (topDifference r F G)),
    HighestCurvature.ofInputs_readouts hd, ?_⟩
  intro U hU
  apply Prod.ext
  · simpa only [HighestCurvature.plusInput_ofInputs] using
      congrArg HighestCurvature.plusInput hU
  · simpa only [HighestCurvature.minusInput_ofInputs] using
      congrArg HighestCurvature.minusInput hU

end ProjectiveTwistorEinsteinGerms.OrderedCurvature
