module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_finite_uniform_angular_cover_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical


private theorem facRadius {F : Type} [TopologicalSpace F] {M : Set F} (hM : IsCompact M)
    (A : ℝ → Set F)
    (anti : ∀ r u, 0 < r → r ≤ u → A u ⊆ A r)
    (cov : ∀ s ∈ M, ∃ r : ℝ, 0 < r ∧ A r ∈ 𝓝 s) :
    ∃ r : ℝ, 0 < r ∧ M ⊆ interior (A r) := by
  let J := {r : ℝ // 0 < r}
  have : Nonempty J := ⟨⟨1,one_pos⟩⟩
  let U := fun t : J => interior (A t.1)
  have H : M ⊆ ⋃ t, U t := by
    intro s hs
    obtain ⟨r,hr,h⟩ := cov s hs
    exact mem_iUnion.mpr ⟨⟨r,hr⟩,mem_interior_iff_mem_nhds.mpr h⟩
  obtain ⟨t,h⟩ := hM.elim_directed_cover U (fun _ => isOpen_interior) H (by
    intro r u
    let p := lt_min r.2 u.2
    exact ⟨⟨_,p⟩,interior_mono (anti _ _ p (min_le_left _ _)),
      interior_mono (anti _ _ p (min_le_right _ _))⟩)
  exact ⟨t,t.2,h⟩

theorem S_h_1_finite_uniform_angular_cover_v1_v1 :
    T_h_1_finite_uniform_angular_cover_v1 := by
  intro F _ M Ω δ V Y G c I E hM ho hsub hδ hv hc hY hzero loc
  have hcc : Continuous c := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [c] <;> fun_prop
  let B (i : K5Chart) (q : I) (r : ℝ) := {s : F |
    ∃ W : Set (F × MPt), IsOpen W ∧ (s,0) ∈ W ∧ W ⊆ E ∧
      ∀ U : Set P9Pt, U ⊆ ball (c q.1) r → G i U W}
  have hB (i : K5Chart) (q : I) : ∃ r : ℝ, 0 < r ∧ M ⊆ interior (B i q r) := by
    apply facRadius hM
    · rintro r u _ h s ⟨W,hw,hs,he,hu⟩
      exact ⟨W,hw,hs,he,fun U hU => hu _ (hU.trans (ball_subset_ball h))⟩
    intro s hs
    obtain ⟨W,hw,hw0,he,r,hr,hu⟩ := loc i q.1 q.2 s hs
    refine ⟨r,hr,mem_of_superset ((hw.preimage
      (show Continuous (fun t : F => (t,(0:MPt))) by fun_prop)).mem_nhds hw0) ?_⟩
    exact fun _ ht => ⟨W,hw,ht,he,hu⟩
  choose ρ hρ hrad using hB
  have hI : IsCompact I := isCompact_closedBall _ _
  let L (i : K5Chart) (q : I) := c ⁻¹' ball (c q.1) (ρ i q / 2)
  have hL (i : K5Chart) : ∃ t : Finset I, I ⊆ ⋃ q ∈ t, L i q := by
    apply hI.elim_finite_subcover (L i) (fun _ => isOpen_ball.preimage hcc)
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,mem_ball_self (half_pos (hρ i _))⟩
  choose T hT using hL
  let J := Σ i : K5Chart, ↥(T i)
  let n := Fintype.card J
  let e : Fin n ≃ J := (Fintype.equivFin J).symm
  let f (j : Fin n) := (e j).1
  let q (j : Fin n) : I := (e j).2.1
  let r (j : Fin n) := ρ (f j) (q j)
  let U (j : Fin n) := V ∩ ball (c (q j).1) (r j)
  let K (j : Fin n) := I ∩ c ⁻¹' closedBall (c (q j).1) (r j / 2)
  have hKo j : IsCompact (K j) := hI.inter_right (isClosed_closedBall.preimage hcc)
  have hUo j : IsOpen (U j) := hv.inter isOpen_ball
  let Good (d : ℝ) := {s : F | s ∈ Ω ∧ d ≤ δ ∧ ∀ j : Fin n,
    (∀ t ∈ ({s} : Set F) ×ˢ ball (0 : MPt) d, MapsTo (Y (f j) t) (K j) (U j)) ∧
    ∃ W, IsOpen W ∧ ({s} : Set F) ×ˢ ball (0 : MPt) d ⊆ W ∧ W ⊆ E ∧ G (f j) (U j) W}
  have hGood (s : F) (hs : s ∈ M) (j : Fin n) :
      ∃ W : Set (F × MPt), IsOpen W ∧ (s,0) ∈ W ∧ W ⊆ E ∧
        (∃ X, IsOpen X ∧ W ⊆ X ∧ X ⊆ E ∧ G (f j) (U j) X) ∧
        ∀ t ∈ W, MapsTo (Y (f j) t) (K j) (U j) := by
    obtain ⟨W,hw,hsW,hwe,hwg⟩ := interior_subset (hrad (f j) (q j) hs)
    obtain ⟨P,hPo,hP⟩ := continuousOn_iff'.mp (hY (f j)) (U j) (hUo j)
    have hpk : ({(s,(0:MPt))} : Set (F × MPt)) ×ˢ K j ⊆ P := by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      change t = (s,0) at ht
      subst t
      have hy : Y (f j) (s,0) z ∈ U j := by
        rw [hzero _ _ hs _ hz.1]
        exact ⟨hc hz.1,(closedBall_subset_ball (half_lt_self (hρ _ _))) hz.2⟩
      have hmem : ((s,(0:MPt)),z) ∈ (fun p => Y (f j) p.1 p.2) ⁻¹' (U j) ∩ (E ×ˢ I) :=
        ⟨hy,hwe hsW,hz.1⟩
      rw [hP] at hmem
      exact hmem.1
    obtain ⟨A,Q,hAo,_,hA,hQ,hAQ⟩ := generalized_tube_lemma isCompact_singleton (hKo j) hPo hpk
    refine ⟨W ∩ A,hw.inter hAo,⟨hsW,hA (mem_singleton _)⟩,fun _ ht => hwe ht.1,?_,?_⟩
    · exact ⟨W,hw,inter_subset_left,hwe,hwg _ inter_subset_right⟩
    intro t ht z hz
    have hmem : (t,z) ∈ P ∩ (E ×ˢ I) := ⟨hAQ ⟨ht.2,hQ hz⟩,hwe ht.1,hz.1⟩
    rw [← hP] at hmem
    exact hmem.1

  have H : ∃ d : ℝ, 0 < d ∧ M ⊆ interior (Good d) := by
    apply facRadius hM
    · intro a b _ hab s hs
      refine ⟨hs.1,hab.trans hs.2.1,fun j => ?_⟩
      obtain ⟨hy,W,hwo,hw,he,hg⟩ := hs.2.2 j
      have inc : ({s} : Set F) ×ˢ ball (0 : MPt) a ⊆ {s} ×ˢ ball (0 : MPt) b :=
        Set.prod_mono Subset.rfl (ball_subset_ball hab)
      exact ⟨fun _ ht => hy _ (inc ht),W,hwo,inc.trans hw,he,hg⟩
    intro s hs
    choose A hAo hAs hAe hG hMap using hGood s hs
    have h : (⋂ j, A j) ∈ 𝓝 (s,(0:MPt)) :=
      (isOpen_iInter_of_finite hAo).mem_nhds (mem_iInter.mpr hAs)
    obtain ⟨Z,hZ,R,hR,hZR⟩ := mem_nhds_prod_iff.mp h
    obtain ⟨a,ha,har⟩ := Metric.mem_nhds_iff.mp hR
    refine ⟨min a δ,lt_min ha hδ,mem_of_superset (inter_mem (ho.mem_nhds (hsub hs)) hZ) ?_⟩
    intro t ht
    refine ⟨ht.1,min_le_right _ _,fun j => ?_⟩
    have inc : ({t} : Set F) ×ˢ ball (0 : MPt) (min a δ) ⊆ A j := by
      rintro ⟨u,x⟩ ⟨hu,hx⟩
      change u = t at hu
      subst u
      exact mem_iInter.mp (hZR ⟨ht.2,har (ball_subset_ball (min_le_left _ _) hx)⟩) j
    obtain ⟨W,hwo,hw,he,hg⟩ := hG j
    exact ⟨fun _ ht => hMap j _ (inc ht),W,hwo,inc.trans hw,he,hg⟩
  obtain ⟨d,hd,hA⟩ := H
  let d' := min d δ
  refine ⟨n,f,U,K,interior (Good d),d',isOpen_interior,hA,
    fun _ hs => (interior_subset hs).1,lt_min hd hδ,min_le_right _ _,?_,?_,?_⟩
  · intro i p hp
    obtain ⟨w,hw,h⟩ := mem_iUnion₂.mp (hT i hp)
    let j : J := ⟨i,w,hw⟩
    refine ⟨e.symm j,?_,hp,?_⟩
    · simp only [f,e.apply_symm_apply,j]
    · change c p ∈ closedBall (c (e (e.symm j)).2.1.1)
        (ρ (e (e.symm j)).1 (e (e.symm j)).2.1 / 2)
      rw [e.apply_symm_apply]
      exact ball_subset_closedBall h
  · intro j
    refine ⟨hUo _,inter_subset_left,hKo _,inter_subset_left,?_⟩
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    exact ((interior_subset hs).2.2 j).1 (s,x)
      ⟨rfl,ball_subset_ball (min_le_left _ _) hx⟩
  intro s hs j
  obtain ⟨W,hw,hi,he,hg⟩ := ((interior_subset hs).2.2 j).2
  exact ⟨W,hw,(Set.prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _))).trans hi,he,hg⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
