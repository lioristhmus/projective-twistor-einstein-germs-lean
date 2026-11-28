module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_optical_fundamental_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_mul
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_solution_transport
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

theorem S_6_3_optical_fundamental_jet_v1 (basic : T_5_jet_coeff_basic)
    (product : T_5_jet_coeff_mul) (transport : T_5_3_solution_transport) :
    T_6_3_optical_fundamental_jet := by
  intro N D K F G hOpen hConn hZero hF0 hG0 hODE
  obtain ⟨_, _, _, hConst, _, hExt⟩ := basic N
  let F₀ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t i j => jetCoeff N (F t i j) 0
  let K₀ : ℂ → ℂ := fun t => jetCoeff N (K t) 0
  have hFund : IsOpticalFundamentalOn D K₀ F₀ := by
    refine ⟨hOpen, hZero, ?_, ?_⟩
    · have hOne : jetCoeff N 1 0 = 1 := by simpa using hConst 1 0
      have hNil : jetCoeff N 0 0 = 0 := by simpa using hConst 0 0
      apply Matrix.ext
      intro i j
      change jetCoeff N (F 0 i j) 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      rw [hF0]
      fin_cases i <;> fin_cases j <;> simp [hOne, hNil]
    · intro t ht j
      have h := hODE F (Or.inl rfl) t ht j 0 (Nat.zero_le N)
      have hProd : jetCoeff N (K t * F t 0 j) 0 = K₀ t * F₀ t 0 j := by
        simpa [K₀, F₀, Finset.range_one] using product N (K t) (F t 0 j) 0 (Nat.zero_le N)
      rw [hProd] at h
      exact h
  have hCoeff (j : Fin 2) (k : ℕ) : k ≤ N → ∀ t ∈ D,
      jetCoeff N (F t 0 j) k = jetCoeff N (G t 0 j) k ∧
      jetCoeff N (F t 1 j) k = jetCoeff N (G t 1 j) k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let u : ℂ → ℂ := fun s => jetCoeff N (F s 0 j) k - jetCoeff N (G s 0 j) k
      let v : ℂ → ℂ := fun s => jetCoeff N (F s 1 j) k - jetCoeff N (G s 1 j) k
      have hSol (t : ℂ) (ht : t ∈ D) :
          HasDerivAt u (v t) t ∧ HasDerivAt v (-(K₀ t * u t)) t := by
        have hf := hODE F (Or.inl rfl) t ht j k hk
        have hg := hODE G (Or.inr rfl) t ht j k hk
        refine ⟨hf.1.sub hg.1, ?_⟩
        have hProd : jetCoeff N (K t * F t 0 j) k - jetCoeff N (K t * G t 0 j) k =
            K₀ t * u t := by
          rw [product N (K t) (F t 0 j) k hk, product N (K t) (G t 0 j) k hk,
            ← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
          · simp [K₀, u, mul_sub]
          · intro r hr hr0
            have hrk : r ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
            have hrPos : 0 < r := Nat.pos_of_ne_zero hr0
            have hlt : k - r < k := Nat.sub_lt (lt_of_lt_of_le hrPos hrk) hrPos
            rw [(ih (k - r) hlt (le_trans hlt.le hk) t ht).1, sub_self]
          · intro h
            exact False.elim (h (Finset.mem_range.mpr (Nat.succ_pos k)))
        apply (hf.2.sub hg.2).congr_deriv
        rw [← hProd]
        ring
      have hu : u 0 = 0 := by simp [u, hG0]
      have hv : v 0 = 0 := by simp [v, hG0]
      intro t ht
      have hState : (![u t, v t] : Fin 2 → ℂ) = 0 := by
        have h := transport ℂ D K₀ F₀ u v hConn hFund hSol t ht
        have ini : (![u 0, v 0] : Fin 2 → ℂ) = 0 := by
          funext i
          fin_cases i <;> simp [hu, hv]
        rw [ini, Matrix.mulVec_zero] at h
        exact h
      have hentry (i : Fin 2) := congrFun hState i
      exact ⟨sub_eq_zero.mp (hentry 0), sub_eq_zero.mp (hentry 1)⟩
  intro t ht
  apply Matrix.ext
  intro i j
  apply hExt
  intro k hk
  fin_cases i
  · exact (hCoeff j k hk t ht).1
  · exact (hCoeff j k hk t ht).2

end ProjectiveTwistorEinsteinGerms.Cards
