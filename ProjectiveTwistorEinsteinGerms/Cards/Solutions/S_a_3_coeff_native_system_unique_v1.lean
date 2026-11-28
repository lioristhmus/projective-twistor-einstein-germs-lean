module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_native_system_unique
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature

/-- The constant complex matrix, row by row, in the unit-jet basis. -/
theorem S_a_3_coeff_native_system_unique_v1.expand (r : ℕ) (J : HighestCurvature.Jet r)
    (row : Row r) :
    coefficientMap r J row =
      ∑ w : CoeffJetSlot r, coefficientMap r (unitJet r w) row *
        J w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 := by
  have hJ : J = ∑ w : CoeffJetSlot r,
      (J w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) • unitJet r w := by
    funext v a b c d
    simp [unitJet, Finset.sum_apply]
  conv_lhs => rw [hJ]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Base change of the injective constant matrix: an `R`-valued jet killed by every row is zero. -/
theorem S_a_3_coeff_native_system_unique_v1.over_injective {R : Type} [CommRing R]
    [Algebra ℂ R] (r : ℕ) (D : CoeffJet R r) (hD : ∀ row, coefficientMapOver r D row = 0) :
    ∀ v a b c d, D v a b c d = 0 := by
  intro v a b c d
  refine (Module.forall_dual_apply_eq_zero_iff ℂ (D v a b c d)).mp ?_
  intro f
  let K : HighestCurvature.Jet r := fun v a b c d => f (D v a b c d)
  have hK : coefficientMap r K = 0 := by
    funext row
    have hrow : coefficientMap r K row = f (coefficientMapOver r D row) := by
      rw [S_a_3_coeff_native_system_unique_v1.expand]
      simp only [K, coefficientMapOver, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
    simp only [hrow, hD row, map_zero, Pi.zero_apply]
  have hK0 : K = 0 := coefficientMap_injective r (hK.trans (map_zero (coefficientMap r)).symm)
  exact congrFun (congrFun (congrFun (congrFun (congrFun hK0 v) a) b) c) d

/-- The coefficient map over `R` is additive in the jet. -/
theorem S_a_3_coeff_native_system_unique_v1.sub {R : Type} [CommRing R] [Algebra ℂ R]
    (r : ℕ) (J K : CoeffJet R r) (row : Row r) :
    coefficientMapOver r (fun v a b c d => J v a b c d - K v a b c d) row =
      coefficientMapOver r J row - coefficientMapOver r K row := by
  simp only [coefficientMapOver, mul_sub, Finset.sum_sub_distrib]

/-- The order-`r` right-hand side reads only words shorter than `r`. -/
theorem S_a_3_coeff_native_system_unique_v1.rhs_eq {R : Type} [CommRing R] [Algebra ℂ R]
    (r : ℕ) (Λ : R) (U : FreeLists R) (F G : CoeffRaw R)
    (h : ∀ w : List Index, w.length < r → F w = G w) :
    rightHandSideOver r Λ F U = rightHandSideOver r Λ G U := by
  funext row
  rcases row with _ | x | _ | x | _
  · rfl
  · rcases x with ⟨_, _, _⟩
    rfl
  · rfl
  · rcases x with ⟨ps, pre, suf, a, b, q⟩
    have hb := OrderedCurvature.correction_mem_bounded (List.ofFn pre) (List.ofFn suf) a b q
    have he : Set.EqOn (evaluateOver F) (evaluateOver G)
        (OrderedCurvature.bounded ((List.ofFn suf).length + (List.ofFn pre).length)) := by
      apply AlgHom.eqOn_adjoin_iff.mpr
      rintro _ ⟨y, hy, rfl⟩
      have hy' : y.derivatives.length ≤ (List.ofFn suf).length + (List.ofFn pre).length := hy
      rw [List.length_ofFn, List.length_ofFn] at hy'
      have hps := ps.property
      simp only [evaluateOver, MvPolynomial.aeval_X]
      rw [h y.derivatives (by omega)]
    exact he hb
  · rfl

theorem S_a_3_coeff_native_system_unique_v1 : T_a_3_coeff_native_system_unique := by
  unfold T_a_3_coeff_native_system_unique
  intro R _ _ Λ U F G hF hG
  unfold NativeSystemOver at hF hG
  have key : ∀ n : ℕ, ∀ w : List Index, w.length < n → F w = G w := by
    intro n
    induction n with
    | zero => intro w hw; exact absurd hw (Nat.not_lt_zero _)
    | succ n ih =>
      intro w hw
      by_cases hlt : w.length < n
      · exact ih w hlt
      · have heq : w.length = n := by omega
        have hrhs := S_a_3_coeff_native_system_unique_v1.rhs_eq n Λ U F G ih
        have hD : ∀ row, coefficientMapOver n
            (fun v a b c d => atOrderJetOver n F v a b c d - atOrderJetOver n G v a b c d)
              row = 0 := by
          intro row
          rw [S_a_3_coeff_native_system_unique_v1.sub n (atOrderJetOver n F)
            (atOrderJetOver n G) row, congrFun (hF n) row, congrFun (hG n) row, hrhs, sub_self]
        have h0 := S_a_3_coeff_native_system_unique_v1.over_injective n _ hD
        subst heq
        funext a b c d
        have hz := h0 w.get a b c d
        simp only [atOrderJetOver, List.ofFn_get] at hz
        exact sub_eq_zero.mp hz
  funext w
  exact key (w.length + 1) w (Nat.lt_succ_self _)

end ProjectiveTwistorEinsteinGerms.Cards
