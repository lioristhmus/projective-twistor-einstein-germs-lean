module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_compact_model_chart_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_compact_contact_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_two_level_contact_parents_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

private theorem twoLevel_shrink {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Y] {L D : Set E} {K U : Set X} {V : Set Y} {F : E × X → Y}
    (hL : IsCompact L) (hK : IsCompact K) (hLD : L ⊆ D) (hKU : K ⊆ U)
    (hD : IsOpen D) (hU : IsOpen U) (hV : IsOpen V)
    (hCont : ContinuousOn F (D ×ˢ U)) (hSeed : ∀ e ∈ L, MapsTo (fun x => F (e, x)) K V) :
    ∃ D' U', IsOpen D' ∧ L ⊆ D' ∧ IsOpen U' ∧ K ⊆ U' ∧ U' ⊆ U ∧
      ∀ e ∈ D', MapsTo (fun x => F (e, x)) U' V := by
  let G := (D ×ˢ U) ∩ F ⁻¹' V
  have hG : IsOpen G := hCont.isOpen_inter_preimage (hD.prod hU) hV
  have hLG : L ×ˢ K ⊆ G := fun x hx => ⟨⟨hLD hx.1, hKU hx.2⟩, hSeed x.1 hx.1 hx.2⟩
  obtain ⟨D', U', hD', hU', hLD', hKU', hProd⟩ := generalized_tube_lemma hL hK hG hLG
  exact ⟨D', U' ∩ U, hD', hLD', hU'.inter hU, fun _ hx => ⟨hKU' hx, hKU hx⟩,
    inter_subset_right, fun _ he _ hx => (hProd ⟨he, hx.1⟩).2⟩

theorem S_9_7_stored_two_level_contact_parents_v1_v1
    (hFlat : T_5_flat_charts_cocycle) (hCore : T_9_7_compact_model_chart_core_v1)
    (hParents : T_9_7_stored_compact_contact_parents_v1) :
    T_9_7_stored_two_level_contact_parents_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB R hR hRT A c C
  let R' := (R + B.Tc) / 2
  have hRR' : R < R' := by dsimp [R']; linarith
  have hR'T : R' < B.Tc := by dsimp [R']; linarith
  obtain ⟨Ω, O, hΩ, hRet, hΩB, hO⟩ :=
    hParents P a W B ℓ ℓMax K Cc ha hP hW hB R' (hR.trans hRR') hR'T
  let Q := Metric.closedBall (0 : ℂ) R
  let L := a.retained ×ˢ Q
  let D := Ω ×ˢ Metric.ball (0 : ℂ) R'
  have hL : IsCompact L := ha.2.1.prod (isCompact_closedBall _ _)
  have hLD : L ⊆ D := prod_mono hRet (closedBall_subset_ball hRR')
  have hD : IsOpen D := hΩ.prod isOpen_ball
  have hRadius : Q ⊆ Metric.closedBall (0 : ℂ) R' := closedBall_subset_closedBall hRR'.le
  have hCoreSwap (i j : K5Chart) : MapsTo (k5Transition i j) (C i j) (C j i) := by
    intro z hz
    have hInv := hFlat.2.1 i j z hz.2.1
    exact ⟨hz.2.2, hInv.1, hInv.2.symm ▸ hz.1⟩
  have hSeed (i j : K5Chart) (e : GenerationParam k × ℂ) (he : e ∈ L) :
      MapsTo (fun z => A i j (e, z)) (C i j) (C j i) := by
    intro z hz
    have h := (hO i j).2.2.2.2.2 e.1 (hRet he.1) e.2 (hRadius he.2) z ((hO i j).2.1 hz)
    change A i j (e, z) ∈ C j i
    have hCenter : A i j (e, z) = k5Transition i j z := h.2.2.2.2.2.2 hz
    rw [hCenter]
    exact hCoreSwap i j hz
  have hCont (i j : K5Chart) : ContinuousOn (A i j) (D ×ˢ O i j) :=
    (hO i j).2.2.1.continuousOn.mono
      (prod_mono (prod_mono Subset.rfl ball_subset_closedBall) Subset.rfl)
  let Spec := fun (i j : K5Chart) (Ω' : Set (GenerationParam k)) =>
    ∃ U_big U_mid U_tgt V_mid V_src : Set P9Pt,
      (∀ U ∈ ({U_big, U_mid, U_tgt} : Set (Set P9Pt)), IsOpen U ∧ C i j ⊆ U) ∧
      (∀ V ∈ ({O j i, V_mid, V_src} : Set (Set P9Pt)), IsOpen V ∧ C j i ⊆ V) ∧
      U_tgt ⊆ U_mid ∧ U_mid ⊆ U_big ∧ U_big ⊆ O i j ∧
      V_src ⊆ V_mid ∧ V_mid ⊆ O j i ∧
      ∀ e ∈ Ω' ×ˢ Q,
        MapsTo (fun z => A i j (e, z)) U_big (O j i) ∧
        MapsTo (fun z => A j i (e, z)) V_mid U_big ∧
        MapsTo (fun z => A i j (e, z)) U_mid V_mid ∧
        MapsTo (fun z => A j i (e, z)) V_src U_mid ∧
        MapsTo (fun z => A i j (e, z)) U_tgt V_src
  have hOne (i j : K5Chart) : ∃ Ω' : Set (GenerationParam k),
      IsOpen Ω' ∧ a.retained ⊆ Ω' ∧ Spec i j Ω' := by
    obtain ⟨D₁, U_big, hD₁, hL₁, hB₁, hC₁, hSub₁, hMap₁⟩ :=
      twoLevel_shrink hL (hCore.1 i j) hLD (hO i j).2.1 hD (hO i j).1 (hO j i).1
        (hCont i j) (fun e he _ hz => (hO j i).2.1 (hSeed i j e he hz))
    obtain ⟨D₂, V_mid, hD₂, hL₂, hB₂, hC₂, hSub₂, hMap₂⟩ :=
      twoLevel_shrink hL (hCore.1 j i) hLD (hO j i).2.1 hD (hO j i).1 hB₁
        (hCont j i) (fun e he _ hz => hC₁ (hSeed j i e he hz))
    obtain ⟨D₃, U_mid, hD₃, hL₃, hB₃, hC₃, hSub₃, hMap₃⟩ :=
      twoLevel_shrink hL (hCore.1 i j) hLD hC₁ hD hB₁ hB₂
        ((hCont i j).mono (prod_mono Subset.rfl hSub₁)) (fun e he _ hz => hC₂ (hSeed i j e he hz))
    obtain ⟨D₄, V_src, hD₄, hL₄, hB₄, hC₄, hSub₄, hMap₄⟩ :=
      twoLevel_shrink hL (hCore.1 j i) hLD hC₂ hD hB₂ hB₃
        ((hCont j i).mono (prod_mono Subset.rfl hSub₂)) (fun e he _ hz => hC₃ (hSeed j i e he hz))
    obtain ⟨D₅, U_tgt, hD₅, hL₅, hB₅, hC₅, hSub₅, hMap₅⟩ :=
      twoLevel_shrink hL (hCore.1 i j) hLD hC₃ hD hB₃ hB₄
        ((hCont i j).mono (prod_mono Subset.rfl (hSub₃.trans hSub₁)))
        (fun e he _ hz => hC₄ (hSeed i j e he hz))
    let Common := D₁ ∩ (D₂ ∩ (D₃ ∩ (D₄ ∩ D₅)))
    have hCommon : IsOpen Common := hD₁.inter (hD₂.inter (hD₃.inter (hD₄.inter hD₅)))
    have hLC : L ⊆ Common := fun _ he => ⟨hL₁ he, hL₂ he, hL₃ he, hL₄ he, hL₅ he⟩
    obtain ⟨Ω', V, hΩ', _, hRet', hQV, hProd⟩ :=
      generalized_tube_lemma ha.2.1 (isCompact_closedBall (0 : ℂ) R) hCommon hLC
    refine ⟨Ω', hΩ', hRet', U_big, U_mid, U_tgt, V_mid, V_src, ?_, ?_,
      hSub₅, hSub₃, hSub₁, hSub₄, hSub₂, ?_⟩
    · intro U hU
      have hCases : U = U_big ∨ U = U_mid ∨ U = U_tgt := by simpa only [mem_insert_iff, mem_singleton_iff] using hU
      rcases hCases with rfl | rfl | rfl
      exacts [⟨hB₁, hC₁⟩, ⟨hB₃, hC₃⟩, ⟨hB₅, hC₅⟩]
    · intro V' hV'
      have hCases : V' = O j i ∨ V' = V_mid ∨ V' = V_src := by simpa only [mem_insert_iff, mem_singleton_iff] using hV'
      rcases hCases with rfl | rfl | rfl
      exacts [⟨(hO j i).1, (hO j i).2.1⟩, ⟨hB₂, hC₂⟩, ⟨hB₄, hC₄⟩]
    · intro e he
      have h := hProd (show e ∈ Ω' ×ˢ V from ⟨he.1, hQV he.2⟩)
      exact ⟨hMap₁ e h.1, hMap₂ e h.2.1, hMap₃ e h.2.2.1, hMap₄ e h.2.2.2.1, hMap₅ e h.2.2.2.2⟩
  choose Ω' hOpen' hRet' hSpec using hOne
  let Ω_all := Ω ∩ ⋂ i : K5Chart, ⋂ j : K5Chart, Ω' i j
  refine ⟨Ω_all, hΩ.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite (hOpen' i)),
    fun p hp => ⟨hRet hp, mem_iInter.mpr fun i => mem_iInter.mpr fun j => hRet' i j hp⟩,
    inter_subset_left.trans hΩB, ?_⟩
  intro i j
  obtain ⟨U_big, U_mid, U_tgt, V_mid, V_src, hU, hV, hTM, hMB, hBO, hSM, hMO, hMaps⟩ := hSpec i j
  obtain ⟨_, _, hA, hc, hZero, hRead⟩ := hO i j
  obtain ⟨_, _, hG, hd, hZero', hRead'⟩ := hO j i
  have hDsub : Ω_all ×ˢ Q ⊆ Ω ×ˢ Metric.closedBall (0 : ℂ) R' :=
    prod_mono inter_subset_left hRadius
  refine ⟨U_big, U_mid, U_tgt, O j i, V_mid, V_src, hU, hV, hTM, hMB, hSM, hMO,
    hA.mono (prod_mono hDsub hBO), hG.mono (prod_mono hDsub Subset.rfl),
    hc.mono (prod_mono hDsub hBO), hd.mono (prod_mono hDsub Subset.rfl), ?_, ?_⟩
  · intro p hp
    exact ⟨(hZero p hp.1).1.mono hBO, (hZero p hp.1).2.mono hBO, hZero' p hp.1⟩
  intro p hp t ht
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
    hMaps (p, t) ⟨mem_iInter.mp (mem_iInter.mp hp.2 i) j, ht⟩
  have hRay := (hB.1.2.2.2.2.2.2.2.2 p (hΩB hp.1) t
    (closedBall_subset_closedBall hRT.le ht)).2.2.2.2.2.2.2.2.1
  refine ⟨hRay, ?_, ?_, h₁, h₂, h₃, h₄, h₅⟩
  · intro z hz
    obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hRead p hp.1 t (hRadius ht) z (hBO hz)
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro z hz
    obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hRead' p hp.1 t (hRadius ht) z hz
    exact ⟨h1, h2, h3, h4, h5, h6⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
