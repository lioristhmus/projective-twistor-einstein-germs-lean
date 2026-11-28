module

public import ProjectiveTwistorEinsteinGerms.Curvature.TensorKernel

/-!
# Complete finite prefixes of the original ordered compatibility equations

All orders through N are imposed, with the same numerical Einstein constant.
Prefix congruence and actual top-only perturbation preserve every such order.
No arbitrary lower prefix is assumed to have a completion, and no condition
on raw storage above N is imposed or used.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderedCurvature

open FixedTangent OrderZeroCurvature

theorem atOrder_congr {r : ℕ} {Λ : ℂ} {F G : RawFamily}
    (hs : SameThrough r F G) (hF : AtOrder r Λ F) : AtOrder r Λ G where
  algebraic v hv := by
    rw [← hs v (Nat.le_of_eq hv)]
    exact hF.algebraic v hv
  ricci v hv b c := by
    rw [← hs v (Nat.le_of_eq hv)]
    exact hF.ricci v hv b c
  bianchi pre a b c d e hr := by
    have he (z : Index) : F (pre ++ [z]) = G (pre ++ [z]) := by
      apply hs
      simp only [List.length_append, List.length_singleton]
      omega
    rw [← he a, ← he b, ← he c]
    exact hF.bianchi pre a b c d e hr
  commutator pre suf a b q hr := by
    have he (x y : Index) : F (pre ++ (x :: y :: suf)) = G (pre ++ (x :: y :: suf)) := by
      apply hs
      simp only [List.length_append, List.length_cons]
      omega
    have hl : SameThrough (suf.length + pre.length) F G := by
      intro v hv
      exact hs v (by omega)
    have hc := evaluate_eq_of_bounded (correction_mem_bounded pre suf a b q) hl
    rw [← he a b, ← he b a, ← hc]
    exact hF.commutator pre suf a b q hr

theorem atOrder_iff_of_sameThrough {r : ℕ} {Λ : ℂ} {F G : RawFamily}
    (hs : SameThrough r F G) : AtOrder r Λ F ↔ AtOrder r Λ G :=
  ⟨atOrder_congr hs, atOrder_congr (fun v hv => (hs v hv).symm)⟩

def FiniteCompletion (N : ℕ) (Λ : ℂ) (F : RawFamily) : Prop :=
  ∀ k, k ≤ N → AtOrder k Λ F

theorem finiteCompletion_mono {M N : ℕ} {Λ : ℂ} {F : RawFamily}
    (hF : FiniteCompletion N Λ F) (hMN : M ≤ N) : FiniteCompletion M Λ F :=
  fun k hk => hF k (hk.trans hMN)

theorem finiteCompletion_congr {N : ℕ} {Λ : ℂ} {F G : RawFamily}
    (hs : SameThrough N F G) (hF : FiniteCompletion N Λ F) : FiniteCompletion N Λ G := by
  intro k hk
  exact atOrder_congr (fun v hv => hs v (hv.trans hk)) (hF k hk)

theorem finiteCompletion_iff_of_sameThrough {N : ℕ} {Λ : ℂ} {F G : RawFamily}
    (hs : SameThrough N F G) : FiniteCompletion N Λ F ↔ FiniteCompletion N Λ G :=
  ⟨finiteCompletion_congr hs, finiteCompletion_congr (fun v hv => (hs v hv).symm)⟩

theorem perturb_finiteCompletion {r : ℕ} {Λ : ℂ} {F : RawFamily}
    {J : HighestCurvature.Jet r} (hF : FiniteCompletion r Λ F)
    (hJ : HighestCurvature.Compatible J) : FiniteCompletion r Λ (perturb F J) := by
  intro k hk
  by_cases he : k = r
  · subst k
    exact perturb_AtOrder (hF r (Nat.le_refl r)) hJ
  · have hkr : k < r := by omega
    apply atOrder_congr (F := F) _ (hF k hk)
    intro v hv
    exact (perturb_below F J v (hv.trans_lt hkr)).symm

theorem finite_attainable_difference_iff {r : ℕ} {Λ : ℂ} {F : RawFamily}
    (hF : FiniteCompletion r Λ F) (J : HighestCurvature.Jet r) :
    (∃ G : RawFamily, FiniteCompletion r Λ G ∧ SameBelow r G F ∧ topDifference r G F = J) ↔
      HighestCurvature.Compatible J := by
  constructor
  · rintro ⟨G, hG, hs, hJ⟩
    exact hJ ▸ topDifference_compatible (hG r (Nat.le_refl r)) (hF r (Nat.le_refl r)) hs
  · intro hJ
    exact ⟨perturb F J, perturb_finiteCompletion hF hJ, perturb_below F J,
      topDifference_perturb F J⟩

theorem finite_attainable_tensor_difference_iff {r : ℕ} {Λ : ℂ} {F : RawFamily}
    (hF : FiniteCompletion r Λ F) (f : TensorCurvature.Form r) :
    (∃ G : RawFamily, FiniteCompletion r Λ G ∧ SameBelow r G F ∧
      TensorCurvature.tensor (topDifference r G F) = f) ↔ TensorCurvature.NativeCompatible f := by
  constructor
  · rintro ⟨G, hG, hs, hf⟩
    rw [← hf]
    exact TensorCurvature.tensor_native
      (topDifference_compatible (hG r (Nat.le_refl r)) (hF r (Nat.le_refl r)) hs)
  · intro hf
    obtain ⟨G, hG, hs, ht⟩ :=
      (finite_attainable_difference_iff hF (TensorCurvature.components f)).mpr
        (TensorCurvature.compatible_of_native hf)
    exact ⟨G, hG, hs, by rw [ht, TensorCurvature.tensor_components]⟩

theorem finite_free_inputs_with_readouts {r : ℕ} {Λ : ℂ} {F : RawFamily}
    (hF : FiniteCompletion r Λ F) (U : Spinor.FreePlus ℂ r) (V : Spinor.FreeMinus ℂ r) :
    ∃ G : RawFamily, FiniteCompletion r Λ G ∧ SameBelow r G F ∧
      HighestCurvature.plusInput (topDifference r G F) = U ∧
      HighestCurvature.minusInput (topDifference r G F) = V := by
  obtain ⟨G, hG, hs, ht⟩ :=
    (finite_attainable_difference_iff hF (HighestCurvature.ofInputs U V)).mpr
      (HighestCurvature.ofInputs_compatible U V)
  refine ⟨G, hG, hs, ?_, ?_⟩
  · rw [ht, HighestCurvature.plusInput_ofInputs]
  · rw [ht, HighestCurvature.minusInput_ofInputs]

theorem finite_existsUnique_free_tensor_difference {r : ℕ} {Λ : ℂ} {F G : RawFamily}
    (hF : FiniteCompletion r Λ F) (hG : FiniteCompletion r Λ G) (hs : SameBelow r F G) :
    ∃! U : Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r,
      TensorCurvature.tensor (HighestCurvature.ofInputs U.1 U.2) =
        TensorCurvature.tensor (topDifference r F G) := by
  obtain ⟨U, hU, hu⟩ := existsUnique_free_difference (hF r (Nat.le_refl r))
    (hG r (Nat.le_refl r)) hs
  refine ⟨U, congrArg TensorCurvature.tensor hU, ?_⟩
  intro W hW
  apply hu W
  simpa only [TensorCurvature.components_tensor] using congrArg TensorCurvature.components hW

end ProjectiveTwistorEinsteinGerms.OrderedCurvature
