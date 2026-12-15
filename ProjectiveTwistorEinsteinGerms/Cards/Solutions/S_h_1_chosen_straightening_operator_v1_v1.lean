module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_operator_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

private lemma h4c2_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)


private lemma h4c2_f1IsLocalOpMap_comp {D1 D2 D3 : Set F1PhasePt}
    {psi1 psi2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap D1 D2 psi1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap D2 D3 psi2 (fun f q => f (Φ2 q)))
    (hm2 : Set.MapsTo Φ2 D3 D2) :
    f1IsLocalOpMap D1 D3 (fun P => psi2 (psi1 P)) (fun f q => f (Φ1 (Φ2 q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    h4c2_f1ZEqOn_trans (h2.1 _ _ h1.2.1) h2.2.1,
    fun P Q => h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.1 P Q)) (h2.2.2.1 _ _),
    fun c P => h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.1 c P)) (h2.2.2.2.1 c _),
    fun m P hP => ?_,
    fun m n P Q hP hQ => ?_,
    fun m P hP => ?_⟩
  · have h1P := h1.2.2.2.2.1 m P hP
    have h2P := h2.2.2.2.2.1 m (psi1 P) h1P.1
    exact ⟨h2P.1, fun q hq => by
      rw [h2P.2 q hq]; dsimp only; exact h1P.2 (Φ2 q) (hm2 hq)⟩
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    have h1Q := (h1.2.2.2.2.1 n Q hQ).1
    exact h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ))
      (h2.2.2.2.2.2.1 m n (psi1 P) (psi1 Q) h1P h1Q)
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    exact h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP))
      (h2.2.2.2.2.2.2 m (psi1 P) h1P)

private theorem chosen_intermediate
    {Vs Vt : Set H3ModQ} {rs rθs rt rθt : ℝ}
    {phiS phiT : F1PhasePt → F1PhasePt}
    (S : H1ChosenStraighteningPhaseInverseV1 Vs rs rθs phiS)
    (T : H1ChosenStraighteningPhaseInverseV1 Vt rt rθt phiT)
    {Ws Wt : Set F1PhasePt}
    (hWso : IsOpen Ws) (hWsc : f1IsConic Ws)
    (hWs : Ws ⊆ h3Tube Vs rs rθs ∩ phiS ⁻¹' T.U)
    (hWt : Wt ⊆ h3Tube Vt rt rθt ∩ phiT ⁻¹' S.U)
    (hΦ : Set.MapsTo (fun z => S.inv (phiT z)) Wt Ws) :
    ∃ U : Set F1PhasePt, IsOpen U ∧ f1IsConic U ∧ U ⊆ S.U ∧ U ⊆ T.U ∧
      Set.MapsTo S.inv U Ws ∧ Set.MapsTo phiT Wt U ∧ Set.MapsTo phiS Ws U := by
  let U := (S.U ∩ S.inv ⁻¹' Ws) ∩ T.U
  refine ⟨U, (S.analytic.continuousOn.isOpen_inter_preimage S.open_U hWso).inter T.open_U, ?_,
    fun _ h => h.1.1, fun _ h => h.2, fun _ h => h.1.2, ?_, ?_⟩
  · intro p hp c hc
    refine ⟨⟨S.conic_U p hp.1.1 c hc, ?_⟩, T.conic_U p hp.2 c hc⟩
    change S.inv (p.1, c • p.2) ∈ Ws
    rw [S.homogeneous _ hp.1.1 c hc]
    exact hWsc _ hp.1.2 c hc
  · intro p hp
    exact ⟨⟨(hWt hp).2, hΦ hp⟩, T.into_U (hWt hp).1⟩
  · intro p hp
    refine ⟨⟨S.into_U (hWs hp).1, ?_⟩, (hWs hp).2⟩
    change S.inv (phiS p) ∈ Ws
    rw [S.left_inv _ (hWs hp).1]
    exact hp

private theorem chosen_operator_direction
    {Vs Vt : Set H3ModQ} {rs rθs rt rθt : ℝ}
    {phiS phiT : F1PhasePt → F1PhasePt} {stS stT : F1ZSym → F1ZSym}
    (S : H1ChosenStraighteningPhaseInverseV1 Vs rs rθs phiS)
    (T : H1ChosenStraighteningPhaseInverseV1 Vt rt rθt phiT)
    (s : H1ChosenStraighteningOperatorInverseV1 S stS)
    (t : H1ChosenStraighteningOperatorInverseV1 T stT)
    {Ws Wt : Set F1PhasePt}
    (hWso : IsOpen Ws) (hWsc : f1IsConic Ws)
    (hWs : Ws ⊆ h3Tube Vs rs rθs ∩ phiS ⁻¹' T.U)
    (hWto : IsOpen Wt) (hWtc : f1IsConic Wt)
    (hWt : Wt ⊆ h3Tube Vt rt rθt ∩ phiT ⁻¹' S.U)
    (hΦ : Set.MapsTo (fun z => S.inv (phiT z)) Wt Ws) :
    f1IsLocalOpMap Ws Wt (fun a => stT (s.inv a)) (fun f p => f (S.inv (phiT p))) ∧
    (∀ m a, f1ZIsAnalytic m Ws a → f1ZEqOn Ws (stS (t.inv (stT (s.inv a)))) a) := by
  obtain ⟨U, hUo, hUc, hUs, hUt, hMaps, hφt, hφs⟩ := chosen_intermediate S T hWso hWsc hWs hWt hΦ
  have hsW : Ws ⊆ h3Tube Vs rs rθs := hWs.trans inter_subset_left
  have htW : Wt ⊆ h3Tube Vt rt rθt := hWt.trans inter_subset_left
  have hs := s.backward Ws U hWso hWsc hsW hUo hUc hUs hMaps
  have ht := t.forward U Wt hUo hUc hUt hWto hWtc htW hφt
  refine ⟨h4c2_f1IsLocalOpMap_comp hs ht hφt, ?_⟩
  intro m a ha
  have hsa := (hs.2.2.2.2.1 m a ha).1
  have hcancel := t.left_inv U hUo hUc hUt m (s.inv a) hsa
  have hforward := s.forward U Ws hUo hUc hUs hWso hWsc hsW hφs
  exact h4c2_f1ZEqOn_trans (hforward.1 _ _ hcancel) (s.right_inv Ws hWso hWsc hsW m a ha)

theorem S_h_1_chosen_straightening_operator_v1_v1 : T_h_1_chosen_straightening_operator_v1 := by
  intro Vs Vt rs rθs rt rθt phiS phiT stS stT S T s t D_s D_t Φ ΦInv ψ ψInv
  refine ⟨?_, ?_, ?_⟩
  · intro Us Ut hUso hUsc hUs hUto hUtc hUt hΦ
    exact (chosen_operator_direction S T s t hUso hUsc hUs hUto hUtc hUt hΦ).1
  · intro Ut Us hUto hUtc hUt hUso hUsc hUs hΦInv
    exact (chosen_operator_direction T S t s hUto hUtc hUt hUso hUsc hUs hΦInv).1
  · intro Us Ut hUso hUsc hUs hUto hUtc hUt hΦ hΦInv
    exact ⟨(chosen_operator_direction S T s t hUso hUsc hUs hUto hUtc hUt hΦ).2,
      (chosen_operator_direction T S t s hUto hUtc hUt hUso hUsc hUs hΦInv).2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
