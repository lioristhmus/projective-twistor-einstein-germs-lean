module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_joint_analytic_op_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_native_parents_from_quantized_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_actual_cones_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_native_parent_from_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_projective_finite_native_parents_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology Matrix


set_option maxHeartbeats 1600000

private theorem apt_inv (y : P9Pt) :
    f1PhaseToContact (f1ContactToPhase y 1) = y := by
  funext j
  fin_cases j <;> simp [f1PhaseToContact, f1ContactToPhase]

private theorem apt_left {ι : Type} {Q : IndependentOperatorTuple ι}
    (ha : IsHoloAtlas 5 Q.UY Q.OY Q.phiY) (i j : ι) {y z : ι × P9Pt}
    (hi : AtlasInChart Q.OY y i) (hj : AtlasInChart Q.OY z j)
    (h : AtlasSame Q.OY Q.phiY y z) :
    atlasCoord Q.phiY y i ∈ Q.OY i j ∧ atlasCoord Q.phiY z j ∈ Q.OY j i := by
  have hmap := ha.2.2.2.2.1
  have hinv := ha.2.2.2.2.2.1
  have hcomp := ha.2.2.2.2.2.2.1
  obtain ⟨hu,hv⟩ := h
  have e := hcomp _ _ j _ hu (by rw [hv]; exact hj)
  have f := hcomp i _ j _ (hmap _ i hi) (by rw [hinv _ _ _ hi]; exact e.1)
  have g := hmap i j f.1
  rw [← f.2, hinv _ _ _ hi, ← e.2, hv] at g
  exact ⟨f.1,g⟩

theorem S_h_1_native_parents_from_quantized_chart_v1_v1
    (cones : T_h_1_relative_actual_cones_v1)
    (parent : T_h_1_generated_native_parent_from_descent_v1)
    (finite : T_h_1_projective_finite_native_parents_v1) :
    T_h_1_native_parents_from_quantized_chart_v1 := by
  intro k ι V E U C _ D Ω O K σ F X H ha ho hg hc hk hinc hcoord
    Z _ _ M u V₀ E₂ E₃ t c hM hau hmu hV ht hcc hdata
  obtain ⟨_,_,_,hfour,hcone⟩ := cones Ω O ha ho hg hc
  refine ⟨hfour,finite (Ω := Ω) (D := D) (O := O) K σ hk (fun i p hp => (hinc i p hp).2.1) ?_ ?_⟩
  · intro i
    have hct : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
      apply Continuous.prodMk <;> apply continuous_pi <;> intro j <;> fin_cases j <;>
        simp [continuous_apply, continuous_const]
    refine (hct.comp_continuousOn (hcoord i)).congr ?_
    intro z hz
    simp only [h1SymbolSkyLift, (show (O z.1.1.1 z.1.1.2).modPatch i = σ i from
      (hinc i z hz).2.1), Function.comp_apply]
    rfl
  intro i j s q r hq hr hsame
  obtain ⟨hs,hi,hcompat,hqi⟩ := hinc i (s,q) hq
  obtain ⟨_,hj,_,hrj⟩ := hinc j (s,r) hr
  have e := apt_left (Q := X s.1) (ha s.1 hs).1 i j hqi hrj
    (hcompat _ _ _ _ _ _ hsame)
  let p := h1SymbolSkyLift (X s.1) s.2 i ((q 0,q 1),1)
  let p' := h1SymbolSkyLift (X s.1) s.2 j ((r 0,r 1),1)
  have hp : p ∈ (X s.1).OOp i j := by
    change (X s.1).modPatch i = σ i at hi
    rw [(ha s.1 hs).2.2.1]
    dsimp only [p,h1SymbolSkyLift]
    rw [hi]
    exact ⟨one_ne_zero, by rw [apt_inv]; exact e.1⟩
  have hp' : p' ∈ (X s.1).OOp j i := by
    change (X s.1).modPatch j = σ j at hj
    rw [(ha s.1 hs).2.2.1]
    dsimp only [p',h1SymbolSkyLift]
    rw [hj]
    exact ⟨one_ne_zero, by rw [apt_inv]; exact e.2⟩
  obtain ⟨A₁,U₁,ha₁,hs₁,h₁,hu₁,hc₁,hm₁,hsub₁,han₁⟩ := hcone i j s.1 p ⟨hs,hp⟩
  obtain ⟨A₂,U₂,ha₂,_,h₂,hu₂,hc₂,hm₂,hsub₂,han₂⟩ := hcone j i s.1 p' ⟨hs,hp'⟩
  have sub : A₁ ∩ A₂ ⊆ Ω := inter_subset_left.trans hs₁
  obtain ⟨hE,hF,_,_⟩ := hdata s.1 hs
  obtain ⟨B,hBi,hBj,hBp,hBU,hBV,_⟩ := parent (Ωorig := Ω) (O := O) (D := D)
    M u (t i j) (t j i) (c j i j) (c j j j)
    (E₂ i j) (E₂ j i) (E₃ j i j) (E₃ j j j) i j (A₁ ∩ A₂)
    U₁ U₂ (V₀ i) (V₀ j) s.1 p p' (ha₁.inter ha₂) sub ⟨h₁,h₂⟩
    hu₁ hc₁ hu₂ hc₂ (hV i).1 (hV i).2 (hV j).1 (hV j).2 hm₁ hm₂
    (fun v hv => ⟨(hsub₁ v hv.1).1,(hsub₁ v hv.1).2.1,(hsub₁ v hv.1).2.2,hsub₂ v hv.2⟩)
    (han₁.mono (fun _ hz => ⟨hz.1.1,hz.2⟩))
    (han₂.mono (fun _ hz => ⟨hz.1.2,hz.2⟩)) hM (hau.mono sub) (fun _ hz => hmu (sub hz))
    ((hsub₁ _ h₁).1.trans (hE i j)) ((hsub₂ _ h₂).1.trans (hE j i))
    ((hsub₂ _ h₂).2.1.trans (hF j i j)) ((hsub₂ _ h₂).2.2.trans (hF j j j))
    (ht i j) (ht j i) (hcc j i j) (hcc j j j)
    (fun v hv => by
      obtain ⟨_,_,hT,hC⟩ := hdata v (sub hv)
      exact ⟨hT i j,hT j i,hC j i j,hC j j j⟩)
  refine ⟨B,hBi,hBj,?_,?_,?_⟩
  · rw [hBp]; exact ⟨h₁,h₂⟩
  · rw [hBU]; exact hm₁
  · rw [hBV]; exact hm₂

end ProjectiveTwistorEinsteinGerms.Cards
end
