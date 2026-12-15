module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_finite_vertex_unit_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric Amplitude
open scoped Topology BigOperators

private theorem to_of_drop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  ext r y p
  unfold f1ToDrop f1OfDrop
  rw [ite_eq_left (by omega : m-(r : ℤ) ≤ m),
    show (m - (m - (r : ℤ))).toNat = r by omega]

private theorem skew_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt}
    (ho : IsOpen U) (hc : f1IsConic U) {H₁ H₂ : F1PhasePt → ℂ} (hH : EqOn H₁ H₂ U) :
    f1ZEqOn U (f1OfDrop 1 (f1SkewLift H₁)) (f1OfDrop 1 (f1SkewLift H₂)) := by
  let P₁ := f1OfDrop 1 (f1DropQ0 H₁)
  let P₂ := f1OfDrop 1 (f1DropQ0 H₂)
  have hP : f1ZEqOn U P₁ P₂ := by
    intro d q hq
    by_cases h : d ≤ 1
    · simp [P₁,P₂,f1OfDrop,f1DropQ0,h,hH hq]
    · simp [P₁,P₂,f1OfDrop,h]
  have hS := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U ho hc 1 P₁ P₂ hP
  intro d q hq
  by_cases h : d ≤ 1
  · have hP' := hP d q hq
    dsimp only [P₁,P₂,f1OfDrop] at hP'
    rw [ite_eq_left h,ite_eq_left h] at hP'
    have hS' := hS d q hq
    unfold f1ZAdjoint at hS'
    dsimp only [P₁,P₂] at hS'
    simp only [to_of_drop,f1OfDrop,h,↓reduceIte] at hS'
    unfold f1OfDrop f1SkewLift
    rw [ite_eq_left h,ite_eq_left h,hP',hS']
  · simp [f1OfDrop,h]


private theorem finite_fundamental_congr (hF1 : T_f_1_local_model_v1) (N : ℕ)
    {U : Set F1PhasePt} (ho : IsOpen U) {b₁ b₂ : ℕ → F1ZSym}
    (hb : ∀ n : ℕ, f1ZEqOn U (b₁ n) (b₂ n)) :
    f1JetEqOn N U (f4FiniteFundUnit N b₁) (f4FiniteFundUnit N b₂) := by
  have hProd := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U ho
  have hFund (n : ℕ) : f1ZEqOn U (f4FiniteFundCoeff b₁ n) (f4FiniteFundCoeff b₂ n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => intro d q hq; rw [f4FiniteFundCoeff,f4FiniteFundCoeff]
      | succ n =>
        intro d q hq
        rw [f4FiniteFundCoeff,f4FiniteFundCoeff]
        unfold f1ZSmul
        dsimp only
        apply congrArg (fun x : ℂ => ((↑(n+1) : ℂ))⁻¹ * x)
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact hProd 1 (n-k : ℕ) (b₁ k) (b₂ k) (f4FiniteFundCoeff b₁ (n-k)) (f4FiniteFundCoeff b₂ (n-k))
          (hb k) (ih (n-k) (by omega)) d q hq
  intro d q hq
  unfold f4FiniteFundUnit f4FiniteFundUnitAt f1JetOfCoeffs
  refine Finset.sum_congr rfl (fun n _ => ?_)
  dsimp only
  unfold f1ZSmul
  rw [hFund n d q hq]

set_option maxHeartbeats 1400000 in
theorem S_9_7_selected_finite_vertex_unit_gluing_v1_v1
    (hF1 : T_f_1_local_model_v1) :
    T_9_7_selected_finite_vertex_unit_gluing_v1 := by
  intro N Φ Ψ₁ Ψ₂ U₁ U₂ r₁ r₂ ho₁ ho₂ hc₁ hc₂ hr₁ hr₂ hΨ₁ hΨ₂ hReg H b
  let U := U₁ ∩ U₂
  have ho : IsOpen U := ho₁.inter ho₂
  have hc : f1IsConic U := fun v hv a ha => ⟨hc₁ v hv.1 a ha,hc₂ v hv.2 a ha⟩
  have hInv : ∀ v ∈ U, (fun a => Ψ₁ a v) =ᶠ[𝓝 (0 : ℂ)] fun a => Ψ₂ a v := by
    intro v hv
    have he' : ∀ᶠ a in 𝓝 (0 : ℂ), Ψ₂ a v ∈ U₁ := by
      apply (hReg v hv.2).2.eventually
      change U₁ ∈ 𝓝 (Ψ₂ 0 v)
      rw [(hReg v hv.2).1]
      exact ho₁.mem_nhds hv.1
    filter_upwards [ball_mem_nhds 0 hr₁,ball_mem_nhds 0 hr₂,he'] with a ha₁ ha₂ huv
    exact (congrArg (Ψ₁ a) (hΨ₂ a ha₂ v hv.2)).symm.trans (hΨ₁ a ha₁ (Ψ₂ a v) huv)
  have hb (n : ℕ) : f1ZEqOn U (b Ψ₁ n) (b Ψ₂ n) := by
    have ht : EqOn (fun w => ampTaylorCoeff (fun a => -H Ψ₁ a w) n)
        (fun w => ampTaylorCoeff (fun a => -H Ψ₂ a w) n) U := by
      intro w hw
      have hHe : (fun a => -H Ψ₁ a w) =ᶠ[𝓝 (0 : ℂ)] fun a => -H Ψ₂ a w := by
        filter_upwards [hInv w hw] with a ha
        dsimp only [H]
        rw [ha]
      unfold ampTaylorCoeff
      dsimp only
      rw [hHe.iteratedDeriv_eq n]
    exact skew_congr hF1 ho hc ht
  exact ⟨hInv,finite_fundamental_congr hF1 N ho hb⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
