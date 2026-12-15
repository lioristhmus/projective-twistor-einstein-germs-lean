module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_common_actual_reference_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_f7_edge_vertex_window_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_flat_phase_good_sector_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_h5_fixed_reference_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_k5_reference_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

set_option maxHeartbeats 950000 in
theorem S_9_7_f7_common_actual_reference_windows_v1_v1 (hGlue : T_9_7_f7_edge_vertex_window_gluing_v1)
    (hGood : T_9_7_flat_phase_good_sector_v1) (hPhase : T_9_7_h5_fixed_reference_phase_v1)
    (hRef : T_h_5_k5_reference_family_v1) : T_9_7_f7_common_actual_reference_windows_v1 := by
  intro N i j O₁ O₂ O₃ O₄ U₀ V₀ Φi Φj Ψ₁ Ψ₂ Ψ₃ Ψ₄ t₁ t₂ t₃ t₄ R S Admits Vtx
    hi₁ hi₂ hj₁ hj₂ hoU₀ hcU₀ hoV₀ hcV₀ hsU₀ hsV₀ hU₀ hV₀ hLeft hRight q hq hRq
    B X₁ X₂ A₁ A₂ hX₁a hX₁i hX₂a hX₂i r s old hExp₁ hExp₂
  let U := U₀ ∩ R ⁻¹' V₀
  let V := V₀ ∩ S ⁻¹' U₀
  have window (a b : K5Chart) (P Q : Set F1PhasePt)
      (hoP : IsOpen P) (hoQ : IsOpen Q) (hcP : f1IsConic P) (hcQ : f1IsConic Q)
      (hP : P ⊆ f1ConicSector) (hQ : Q ⊆ f1ConicSector) :
      let F := f1ContactSymplect (k5Transition a b) (k5Multiplier a b)
      IsOpen (P ∩ F ⁻¹' Q) ∧ f1IsConic (P ∩ F ⁻¹' Q) := by
    intro F
    refine ⟨?_,?_⟩
    · rw [isOpen_iff_mem_nhds]
      intro v hv
      have hC := (hGood.2.2 a b v (hP hv.1) (hQ hv.2)).2
      have hHere : ∀ᶠ w in 𝓝 v, w ∈ P := hoP.mem_nhds hv.1
      exact hHere.and (hC.eventually (hoQ.mem_nhds hv.2))
    · intro v hv c hc
      refine ⟨hcP _ hv.1 c hc,?_⟩
      change F (v.1,c • v.2) ∈ Q
      rw [show F (v.1,c • v.2) = ((F v).1,c • (F v).2) from hGood.2.1 a b v c hc]
      exact hcQ _ hv.2 c hc
  obtain ⟨hoU,hcU⟩ := window i j U₀ V₀ hoU₀ hoV₀ hcU₀ hcV₀ hsU₀ hsV₀
  obtain ⟨hoV,hcV⟩ := window j i V₀ U₀ hoV₀ hoU₀ hcV₀ hcU₀ hsV₀ hsU₀
  have hR : MapsTo R U V := by
    intro v hv
    refine ⟨hv.2,?_⟩
    change S (R v) ∈ U₀
    rw [hLeft v hv.1 hv.2]
    exact hv.1
  have hS : MapsTo S V U := by
    intro v hv
    refine ⟨hv.2,?_⟩
    change R (S v) ∈ V₀
    rw [hRight v hv.1 hv.2]
    exact hv.1
  have hrCore (v : F1PhasePt) (hv : v ∈ U) : f1PhaseToContact v ∈ k5Overlap i j :=
    (hGood.2.2 i j v (hsU₀ hv.1) (hsV₀ hv.2)).1
  have hsCore (v : F1PhasePt) (hv : v ∈ V) : f1PhaseToContact v ∈ k5Overlap j i :=
    (hGood.2.2 j i v (hsV₀ hv.1) (hsU₀ hv.2)).1
  have hl := (hRef.2.1 i j V U hoV hoU hcV hcU (fun _ h => hsV₀ h.1)
    (fun v hv => by rw [hPhase i j v (hsU₀ hv.1) (hrCore v hv)]; exact hR hv)
    (fun v hv hn => (hrCore v hv).1 hn)).1
  have hr := (hRef.2.1 j i U V hoU hoV hcU hcV (fun _ h => hsU₀ h.1)
    (fun v hv => by rw [hPhase j i v (hsV₀ hv.1) (hsCore v hv)]; exact hS hv)
    (fun v hv hn => (hsCore v hv).1 hn)).1
  have keep {P : F1ZSym} (ho : IsOpen U) (hc : f1IsConic U) (hP : f1ZIsAnalytic 1 U₀ P) :
      f1ZIsAnalytic 1 U P := by
    exact ⟨fun d hd v hv => hP.1 d hd v hv.1,ho,hc,
      fun d => ⟨(hP.2.2.2.1 d).1.mono (fun _ h => h.1),
        fun v hv c hcz => (hP.2.2.2.1 d).2 v hv.1 c hcz⟩,
      fun K hK hKU => hP.2.2.2.2 K hK (fun v hv => (hKU hv).1)⟩
  have hEq := hGlue N O₁ O₂ O₃ O₄ U V Φi Φj Ψ₁ Ψ₂ Ψ₃ Ψ₄ t₁ t₂ t₃ t₄ hi₁ hi₂ hj₁ hj₂
    hoU hcU hoV hcV (fun _ h => hU₀ h.1) (fun _ h => hV₀ h.1) r s
    (fun f v => f (h5TrialRefPhase i j v)) (fun f v => f (h5TrialRefPhase j i v)) B X₁ X₂ A₁ A₂
    hl hr (fun n hn => keep hoU hcU (hX₁a n hn)) (fun d v h => hX₁i d v h.1)
    (fun n hn => keep hoU hcU (hX₂a n hn)) (fun d v h => hX₂i d v h.1)
    (fun d v h => hExp₁ d v h.1) (fun d v h => hExp₂ d v h.1)
  exact ⟨U,V,hoU,hcU,⟨hq,hRq⟩,fun _ h => h.1,hoV,hcV,hR (show q ∈ U from ⟨hq,hRq⟩),
    fun _ h => h.1,hR,hS,hEq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
