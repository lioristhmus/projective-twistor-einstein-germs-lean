module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_contact_phase_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_contact_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_form_jet_congruence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

private lemma h4c1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]


private lemma h4c1_symplect_comp {phi1 phi2 : P9Pt → P9Pt} {c1 c2 : P9Pt → ℂ}
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc1 : c1 (f1PhaseToContact q) ≠ 0) :
    f1ContactSymplect phi2 c2 (f1ContactSymplect phi1 c1 q) =
      f1ContactSymplect (fun y => phi2 (phi1 y)) (fun y => c2 (phi1 y) * c1 y) q := by
  dsimp only [f1ContactSymplect]
  rw [h4c1_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc1) hq)]
  refine Prod.ext rfl (by ext i; fin_cases i <;> simp only [f1ContactToPhase, Matrix.cons_val_zero, mul_inv_rev] <;> ring)


theorem S_9_7_finite_contact_phase_square_v1_v1
    (hCompose : T_9_7_finite_contact_composition_v1)
    (hForm : T_9_7_contact_form_jet_congruence_v1)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_finite_contact_phase_square_v1 := by
  intro N A B c d q hq z C hData hSquare Ψ
  let m := fun (k : Bool) (ε : ℂ) y => d k ε (A k ε y) * c k ε y
  let Ξ := fun k ε => f1ContactSymplect (C k ε) (m k ε) q
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, z)) 0 := analyticAt_id.prod analyticAt_const
  have hC (k : Bool) : AnalyticAt ℂ (fun p : ℂ × P9Pt => C k p.1 p.2) (0, z) :=
    (hData k).2.2.1.comp_of_eq (analyticAt_fst.prod (hData k).1) rfl
  have hCline (k : Bool) : AnalyticAt ℂ (fun ε => C k ε z) 0 := (hC k).comp_of_eq hLine rfl
  have hm (k : Bool) : AnalyticAt ℂ (fun ε => m k ε z) 0 := by
    have hA := (hData k).1.comp_of_eq hLine rfl
    have hD := (hData k).2.2.2.1.comp_of_eq (analyticAt_id.prod hA) rfl
    exact hD.fun_mul ((hData k).2.1.comp_of_eq hLine rfl)
  have hm0 (k : Bool) : m k 0 z ≠ 0 :=
    mul_ne_zero (hData k).2.2.2.2.2.1 (hData k).2.2.2.2.1
  have hJet (k : Bool) := hCompose N (A k) (B k) (c k) (d k) z
    (hData k).1 (hData k).2.2.1 (hData k).2.1 (hData k).2.2.2.1
    (hData k).2.2.2.2.2.2.1 (hData k).2.2.2.2.2.2.2
  have hmEq : jetTrunc N (fun ε => m false ε z) = jetTrunc N (fun ε => m true ε z) :=
    (hForm N (C false) (C true) z (hC false) (hC true) hSquare).2 _ _ (hJet false) (hJet true)
  have hΞ : ∀ k, (fun ε => Ψ k ε) =ᶠ[𝓝 (0 : ℂ)] fun ε => Ξ k ε := by
    intro k
    have hc : AnalyticAt ℂ (fun ε => c k ε z) 0 := (hData k).2.1.comp_of_eq hLine rfl
    filter_upwards [hc.continuousAt.eventually_ne (hData k).2.2.2.2.1] with ε he
    exact h4c1_symplect_comp hq he
  have hZ : z ∈ {y | jetTruncVec N (fun ε => C false ε y) =
      jetTruncVec N (fun ε => C true ε y)} := mem_of_mem_nhds hSquare
  have hVal (a : Fin 5) : jetTrunc N (fun ε => C false ε z a) =
      jetTrunc N (fun ε => C true ε z a) :=
    congrArg (fun w : Fin 5 → JetAlgebra N => w a)
      (show jetTruncVec N (fun ε => C false ε z) = jetTruncVec N (fun ε => C true ε z) from hZ)
  have hValueA (k : Bool) (a : Fin 5) : AnalyticAt ℂ (fun ε => C k ε z a) 0 := by
    let E : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj a
    exact (E.analyticAt _).comp (hCline k)
  have hCong := hCal.1.2.1
  have hMul := hCal.1.2.2.2.2.2.2.1
  have hInv := hCal.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hScaleA (k : Bool) : AnalyticAt ℂ (fun ε => (m k ε z)⁻¹ * q.2 0) 0 :=
    ((hm k).inv (hm0 k)).fun_mul analyticAt_const
  have hScale : jetTrunc N (fun ε => (m false ε z)⁻¹ * q.2 0) =
      jetTrunc N (fun ε => (m true ε z)⁻¹ * q.2 0) := by
    have hConstant : AnalyticAt ℂ (fun _ : ℂ => q.2 0) 0 := analyticAt_const
    have hProd (k : Bool) := hMul N ((hm k).inv (hm0 k)) hConstant
    calc
      _ = jetTrunc N (fun ε => (m false ε z)⁻¹) * jetTrunc N (fun _ => q.2 0) := hProd false
      _ = jetTrunc N (fun ε => (m true ε z)⁻¹) * jetTrunc N (fun _ => q.2 0) :=
        congrArg (· * jetTrunc N (fun _ => q.2 0)) (hInv N (hm false) (hm true) (hm0 false) hmEq)
      _ = _ := (hProd true).symm
  have hb (i : Fin 3) : jetTrunc N (fun ε => (Ξ false ε).1 i) =
      jetTrunc N (fun ε => (Ξ true ε).1 i) := by
    fin_cases i
    · exact hVal 0
    · exact hVal 1
    · exact hVal 4
  have hp (i : Fin 3) : jetTrunc N (fun ε => (Ξ false ε).2 i) =
      jetTrunc N (fun ε => (Ξ true ε).2 i) := by
    have hprod (a : Fin 5) : jetTrunc N (fun ε => (m false ε z)⁻¹ * q.2 0 * C false ε z a) =
        jetTrunc N (fun ε => (m true ε z)⁻¹ * q.2 0 * C true ε z a) := by
      rw [hMul N (hScaleA false) (hValueA false a), hMul N (hScaleA true) (hValueA true a), hScale, hVal]
    fin_cases i
    · exact hScale
    · exact hprod 2
    · exact hprod 3
  exact ⟨fun i => (hCong N ((hΞ false).mono fun _ h => congrArg (fun v : F1PhasePt => v.1 i) h)).trans
      ((hb i).trans (hCong N ((hΞ true).mono fun _ h => congrArg (fun v : F1PhasePt => v.1 i) h)).symm),
    fun i => (hCong N ((hΞ false).mono fun _ h => congrArg (fun v : F1PhasePt => v.2 i) h)).trans
      ((hp i).trans (hCong N ((hΞ true).mono fun _ h => congrArg (fun v : F1PhasePt => v.2 i) h)).symm)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
