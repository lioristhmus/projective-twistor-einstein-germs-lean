module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedCommutator
public import Mathlib.Data.List.FinRange

/-!
# Fixed lower jets give all highest derivative-slot permutations

Only the commutator equations at the finite target order are assumed. No
infinite completion or existence statement is added. Adjacent swaps are
obtained from the constructed lower polynomials, then generate list and
finite-tuple permutations.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderedCurvature

open FixedTangent OrderZeroCurvature

def SameBelow (r : ℕ) (F G : RawFamily) : Prop := ∀ v, v.length < r → F v = G v

theorem difference_perm {r : ℕ} {F G : RawFamily}
    (hF : CommutatorAt r F) (hG : CommutatorAt r G) (hs : SameBelow r F G)
    {v w : List Index} (h : v.Perm w) :
    ∀ pre : List Index, pre.length + v.length = r →
      F (pre ++ v) - G (pre ++ v) = F (pre ++ w) - G (pre ++ w) := by
  induction h with
  | nil => intro pre _; rfl
  | cons a h ih =>
    intro pre hlen
    have ht := ih (pre ++ [a]) (by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hlen
      omega)
    simpa only [List.append_assoc, List.singleton_append] using ht
  | swap a b suf =>
    intro pre hlen
    have hlow : SameThrough (suf.length + pre.length) F G := by
      intro z hz
      apply hs z
      simp only [List.length_cons] at hlen
      omega
    have hr : pre.length + suf.length + 2 = r := by
      simp only [List.length_cons] at hlen
      omega
    funext c₀ c₁ c₂ c₃
    exact sub_eq_zero.mp (highest_adjacent_difference hF hG pre suf b a
      ![c₀, c₁, c₂, c₃] hlow hr)
  | trans hab hbc ih₁ ih₂ =>
    intro pre hlen
    exact (ih₁ pre hlen).trans (ih₂ pre (by rw [← hab.length_eq]; exact hlen))

def topDifference (r : ℕ) (F G : RawFamily) : HighestCurvature.Jet r :=
  fun v => F (List.ofFn v) - G (List.ofFn v)

theorem topDifference_derivative_perm {r : ℕ} {F G : RawFamily}
    (hF : CommutatorAt r F) (hG : CommutatorAt r G) (hs : SameBelow r F G)
    (σ : Equiv.Perm (Fin r)) (v : Fin r → Index) :
    topDifference r F G (v ∘ σ) = topDifference r F G v := by
  simpa only [List.nil_append, topDifference] using
    difference_perm hF hG hs (σ.ofFn_comp_perm v) [] (by simp)

end ProjectiveTwistorEinsteinGerms.OrderedCurvature
