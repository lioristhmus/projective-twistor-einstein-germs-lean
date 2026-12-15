module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_exact_op_transport_through_analytic_path_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

private lemma h4Path_family_congr {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {m : ℤ} {Ω : Set B} {U : Set F1PhasePt} {P Q : B → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ s ∈ Ω, f1ZEqOn U (P s) (Q s)) :
    f4FamilyIsAnalytic m Ω U Q := by
  rcases hP with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩

theorem S_h_4c2d_exact_op_transport_through_analytic_path_v1_v1
    (hCalc : T_h_4c2d_lorentz_family_schwarz_and_prod_v1) :
    T_h_4c2d_exact_op_transport_through_analytic_path_v1 := by
  constructor
  · intro B _ _ Ω Us Um Ut K₁ K₂ old C h₁ h₂ hC hCstar hOld m P hP
    have hComp := h₂ m (fun s => K₁ s (P s)) (h₁ m P hP)
    have hLeft : f4FamilyIsAnalytic m Ω Ut
        (fun s => f1ZProd 0 m (C s) (K₂ s (K₁ s (P s)))) := by
      simpa only [zero_add] using hCalc.2.2.2.1 0 m Ω Ut C
        (fun s => K₂ s (K₁ s (P s))) hC hComp
    have hSandwich : f4FamilyIsAnalytic m Ω Ut (fun s =>
        f1ZProd m 0 (f1ZProd 0 m (C s) (K₂ s (K₁ s (P s)))) (f1ZAdjoint 0 (C s))) := by
      simpa only [add_zero] using hCalc.2.2.2.1 m 0 Ω Ut
        (fun s => f1ZProd 0 m (C s) (K₂ s (K₁ s (P s))))
        (fun s => f1ZAdjoint 0 (C s)) hLeft hCstar
    apply h4Path_family_congr hSandwich
    intro s hs d q hq
    exact (hOld m P hP s hs d q hq).symm
  · intro B _ _ Ω Us Um Ut K KInv old known pullback hInv hLocal hKnown hSquare hCancel m P hP
    have hReturned := hInv m (fun s => known m s (P s)) (hKnown m P hP)
    apply h4Path_family_congr hReturned
    intro s hs d q hq
    have hSame := (hLocal s hs).1 _ _ (hSquare m P hP s hs)
    exact (hSame d q hq).symm.trans (hCancel m P hP s hs d q hq)


end ProjectiveTwistorEinsteinGerms.Cards

end
