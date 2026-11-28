module

public import ProjectiveTwistorEinsteinGerms.Curvature.KernelCertificate

/-!
# The converse order-zero Einstein curvature decomposition

Arbitrary algebraic Einstein curvature is recovered from its actual two Weyl
readouts. This closes the order-zero algebraic converse; higher derivative
completion, full spin actions and geometric realization remain separate tasks.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderZeroCurvature

open FixedTangent Spinor

def decodedPlus (C : Tensor) : SymmetricFour ℂ := fourFromRecord ℂ (plusRecord C)
def decodedMinus (C : Tensor) : SymmetricFour ℂ := fourFromRecord ℂ (minusRecord C)

theorem record_decodedPlus (C : Tensor) : record (decodedPlus C) = plusRecord C :=
  record_fourFromRecord ℂ _

theorem record_decodedMinus (C : Tensor) : record (decodedMinus C) = minusRecord C :=
  record_fourFromRecord ℂ _

theorem ext_of_ricci_and_records {T U : Tensor} (hT : IsAlgebraic T) (hU : IsAlgebraic U)
    (hr : ricci T = ricci U) (hp : plusRecord T = plusRecord U)
    (hm : minusRecord T = minusRecord U) : T = U := by
  apply sub_eq_zero.mp
  apply zero_of_ricci_and_records (T - U) (hT.sub hU)
  · intro b c
    rw [ricci_sub]
    exact sub_eq_zero.mpr (congrArg (fun f => f b c) hr)
  · intro k
    simp only [plusRecord_sub, hp, sub_self, Pi.zero_apply]
  · intro k
    simp only [minusRecord_sub, hm, sub_self, Pi.zero_apply]

theorem weyl_reconstruction (T : Tensor) (ht : IsAlgebraic T)
    (hr : ∀ b c, ricci T b c = 0) : weyl (decodedPlus T) (decodedMinus T) = T := by
  have hz : T - weyl (decodedPlus T) (decodedMinus T) = 0 := by
    apply zero_of_ricci_and_records _ (ht.sub (IsAlgebraic.weyl _ _))
    · intro b c
      rw [ricci_sub, hr, ricci_weyl, sub_self]
    · intro k
      simp only [plusRecord_sub, plusRecord_weyl, record_decodedPlus,
        Pi.sub_apply, sub_self]
    · intro k
      simp only [minusRecord_sub, minusRecord_weyl, record_decodedMinus,
        Pi.sub_apply, sub_self]
  exact (sub_eq_zero.mp hz).symm

theorem isAlgebraic_weylPart (Λ : ℂ) {T : Tensor} (ht : IsAlgebraic T) :
    IsAlgebraic (weylPart Λ T) :=
  ht.sub (IsAlgebraic.scalarPart Λ)

theorem ricci_weylPart (Λ : ℂ) (T : Tensor)
    (hr : ∀ b c, ricci T b c = Λ * metric b c) (b c : Index) :
    ricci (weylPart Λ T) b c = 0 := by
  change ricci (T - scalarPart Λ) b c = 0
  rw [ricci_sub, hr, ricci_scalarPart, sub_self]

theorem einstein_reconstruction (Λ : ℂ) (T : Tensor) (ht : IsAlgebraic T)
    (hr : ∀ b c, ricci T b c = Λ * metric b c) :
    einstein (decodedPlus (weylPart Λ T)) (decodedMinus (weylPart Λ T)) Λ = T := by
  have h := weyl_reconstruction (weylPart Λ T) (isAlgebraic_weylPart Λ ht)
    (ricci_weylPart Λ T hr)
  funext a b c d
  have hw := congrArg (fun C : Tensor => C a b c d) h
  change weyl (decodedPlus (weylPart Λ T)) (decodedMinus (weylPart Λ T)) a b c d =
    T a b c d - scalarPart Λ a b c d at hw
  change weyl (decodedPlus (weylPart Λ T)) (decodedMinus (weylPart Λ T)) a b c d +
    scalarPart Λ a b c d = T a b c d
  linear_combination hw

theorem readPlus_decoded (T : Tensor) (ht : IsAlgebraic T)
    (hr : ∀ b c, ricci T b c = 0) (a b c d : SpinIndex) :
    readPlus T a b c d = component (decodedPlus T) a b c d := by
  have h := congrArg (fun C => readPlus C a b c d) (weyl_reconstruction T ht hr)
  exact h.symm.trans (readPlus_weyl _ _ a b c d)

theorem readMinus_decoded (T : Tensor) (ht : IsAlgebraic T)
    (hr : ∀ b c, ricci T b c = 0) (a b c d : SpinIndex) :
    readMinus T a b c d = component (decodedMinus T) a b c d := by
  have h := congrArg (fun C => readMinus C a b c d) (weyl_reconstruction T ht hr)
  exact h.symm.trans (readMinus_weyl _ _ a b c d)

theorem existsUnique_einstein_spinors (Λ : ℂ) (T : Tensor) (ht : IsAlgebraic T)
    (hr : ∀ b c, ricci T b c = Λ * metric b c) :
    ∃! ψ : SymmetricFour ℂ × SymmetricFour ℂ, einstein ψ.1 ψ.2 Λ = T := by
  let ψplus := decodedPlus (weylPart Λ T)
  let ψminus := decodedMinus (weylPart Λ T)
  have h : einstein ψplus ψminus Λ = T := einstein_reconstruction Λ T ht hr
  refine ⟨(ψplus, ψminus), h, ?_⟩
  intro ψ hψ
  obtain ⟨hp, hm, _⟩ := einstein_inputs_injective (hψ.trans h.symm)
  exact Prod.ext hp hm

theorem existsUnique_original_free_zero (Λ : ℂ) (T : Tensor) (ht : IsAlgebraic T)
    (hr : ∀ b c, ricci T b c = Λ * metric b c) :
    ∃! U : FreePlus ℂ 0 × FreeMinus ℂ 0, freeZeroCurvature U.1 U.2 Λ = T := by
  obtain ⟨ψ, hψ, _⟩ := existsUnique_einstein_spinors Λ T ht hr
  let U : FreePlus ℂ 0 × FreeMinus ℂ 0 :=
    ((plusZeroLinearEquiv ℂ).symm ψ.1, (minusZeroLinearEquiv ℂ).symm ψ.2)
  have hU : freeZeroCurvature U.1 U.2 Λ = T := by
    change einstein ((plusZeroLinearEquiv ℂ) ((plusZeroLinearEquiv ℂ).symm ψ.1))
      ((minusZeroLinearEquiv ℂ) ((minusZeroLinearEquiv ℂ).symm ψ.2)) Λ = T
    simpa only [LinearEquiv.apply_symm_apply] using hψ
  refine ⟨U, hU, ?_⟩
  intro V hV
  obtain ⟨hp, hm, _⟩ := freeZeroCurvature_inputs_injective (hV.trans hU.symm)
  exact Prod.ext hp hm

end ProjectiveTwistorEinsteinGerms.OrderZeroCurvature
