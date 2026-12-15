module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_hilbert_contact_descent
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_hilbert_contact_descent_v2 : T_4_3_hilbert_contact_descent := by
  intro c g F q S f y A B v s μ dq dS df hloc hs hμ hvel hpair hB δ
  let coord (i : Index) : (Fin 5 → ℂ) →L[ℂ] ℂ :=
    if i = (p1Hat c.1,p1Hat c.2) then 0
    else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ)
      (if i = (p1Other c.1,p1Hat c.2) then 0 else if i = (p1Hat c.1,p1Other c.2) then 1 else 2)
  let H : (Fin 5 → ℂ) →L[ℂ] Point := ContinuousLinearMap.pi coord
  have hH (w : Fin 5 → ℂ) : H w = hitBase c w := by
    funext i
    change coord i w = hitBase c w i
    unfold coord hitBase
    split_ifs <;> rfl
  have hq := ((dq.hasFDerivAt.comp y dS.hasFDerivAt).congr_of_eventuallyEq
    (hloc.mono fun _ h => h.1.symm)).unique (hasFDerivAt_id y)
  have heq : q (S y) = y := hloc.self_of_nhds.1
  have hc := (H.hasFDerivAt.comp y df.hasFDerivAt).congr_of_eventuallyEq
    (hloc.mono fun w h => h.2.symm.trans (hH (f w)).symm)
  have hp := hc.unique dS.hasFDerivAt.fst
  have hδ := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L δ) hq
  have hδ' := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] Point => L δ) hp
  change fderiv ℂ q (S y) (fderiv ℂ S y δ) = δ at hδ
  change H (fderiv ℂ f y δ) = (fderiv ℂ S y δ).1 at hδ'
  rw [hH] at hδ'
  have hp' := hpair (fderiv ℂ S y δ)
  rw [hδ,hvel] at hp'
  rw [hB,hloc.self_of_nhds.2,hδ']
  change (s • canonDir F c (f y)) ⬝ᵥ (g (S y).1).mulVec (fderiv ℂ S y δ).1 = μ * A δ at hp'
  rw [smul_dotProduct,smul_eq_mul] at hp'
  unfold metricPair
  field_simp [hs]
  linear_combination hp'

end ProjectiveTwistorEinsteinGerms.Cards
