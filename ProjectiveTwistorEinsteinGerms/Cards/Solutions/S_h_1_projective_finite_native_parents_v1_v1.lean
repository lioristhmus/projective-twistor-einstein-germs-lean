module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_projective_finite_native_parents_v1

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric
open scoped Topology Matrix


private lemma p4_closed_factor {X : Type} [TopologicalSpace X] (a b : Bool) {v w : X → ℂ}
    (hv : Continuous v) (hw : Continuous w) : IsClosed {x | P1Same a (v x) b (w x)} := by
  by_cases h : a = b
  · simpa [P1Same, h] using isClosed_eq hv hw
  · have e : {x | P1Same a (v x) b (w x)} = {x | v x * w x = 1} := by
      ext x
      change P1Same a (v x) b (w x) ↔ v x * w x = 1
      constructor
      · intro hp
        obtain ⟨_, hne, hval⟩ := hp.resolve_left (fun h' => h h'.1)
        rw [hval, mul_inv_cancel₀ hne]
      · intro hp
        have hn : v x ≠ 0 := by
          intro h0
          simp [h0] at hp
        refine Or.inr ⟨h, hn, ?_⟩
        exact mul_left_cancel₀ hn (hp.trans (mul_inv_cancel₀ hn).symm)
    rw [e]
    exact isClosed_eq (hv.mul hw) continuous_const

private lemma p4_graph {k : ℕ} (σ τ : P1P1Chart)
    {A B : Set (H1PassivePointV1 k × H3ModQ)} (ha : IsCompact A) (hb : IsCompact B) :
    IsCompact {t : (H1PassivePointV1 k × H3ModQ) × (H1PassivePointV1 k × H3ModQ) |
      t ∈ A ×ˢ B ∧ t.1.1 = t.2.1 ∧
      P1P1Same σ.1 σ.2 (t.1.2 0,t.1.2 1) τ.1 τ.2 (t.2.2 0,t.2.2 1)} := by
  let X := (H1PassivePointV1 k × H3ModQ) × (H1PassivePointV1 k × H3ModQ)
  have eq : IsClosed {t : X | t.1.1 = t.2.1} := isClosed_eq
    continuous_fst.fst continuous_snd.fst
  have hc (i : Fin 2) (u v : Bool) :
      IsClosed {t : X | P1Same u (t.1.2 i) v (t.2.2 i)} :=
    p4_closed_factor u v ((continuous_apply i).comp continuous_fst.snd)
      ((continuous_apply i).comp continuous_snd.snd)
  exact (ha.prod hb).inter_right (eq.inter ((hc 0 σ.1 τ.1).inter (hc 1 σ.2 τ.2)))

private lemma p4_enlarge {k : ℕ} {ι V E U C : Type}
    {Ω : Set (H1PassiveParameterV1 k)} {D : ConditionedDiagramData k V E U C}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    (B : H1BufferedOriginalOverlapV1 Ω D O)
    {p q : F1PhasePt} (hp : p ∈ B.U_i) (hq : q ∈ B.U_j) :
    ∃ B' : H1BufferedOriginalOverlapV1 Ω D O, B'.i = B.i ∧ B'.j = B.j ∧
      B'.param = B.param ∧ p ∈ interior B'.core_i ∧ q ∈ interior B'.core_j := by
  obtain ⟨a, ha, hpa⟩ := Metric.isOpen_iff.mp B.U_i_open p hp
  obtain ⟨b, hb, hqb⟩ := Metric.isOpen_iff.mp B.U_j_open q hq
  let r := min a b / 3
  have hr : 0 < r := div_pos (lt_min ha hb) (by norm_num)
  have buf (y : F1PhasePt) (U₀ : Set F1PhasePt) (c : ℝ)
      (hl : min a b ≤ c) (hsub : ball y c ⊆ U₀) :
      ∀ x ∈ closedBall y r, ball x r ⊆ U₀ := by
    intro x hx z hz
    apply hsub
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hx
    have ht : 0 < min a b := lt_min ha hb
    dsimp only [r] at hz hx
    linarith [dist_triangle z x y]
  let B' : H1BufferedOriginalOverlapV1 Ω D O :=
    { B with
      core_i := closedBall p r
      core_j := closedBall q r
      core_i_compact := isCompact_closedBall _ _
      core_j_compact := isCompact_closedBall _ _
      buffers := ⟨r,hr,buf p _ a (min_le_left _ _) hpa,buf q _ b (min_le_right _ _) hqb⟩ }
  exact ⟨B',rfl,rfl,rfl,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr),
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)⟩

private lemma p4_chart_change (σ τ : P1P1Chart) (q : H3ModQ)
    (hl : σ.1 ≠ τ.1 → q 0 ≠ 0) (hr : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (p1p1Coord σ τ (q 0,q 1)) := by
  have aux (a b : Bool) (z : ℂ) (hz : a ≠ b → z ≠ 0) :
      P1Same a z b (p1FactorCoord a b z) := by
    by_cases h : a = b
    · exact Or.inl ⟨h,by simp [p1FactorCoord,h]⟩
    · exact Or.inr ⟨h,hz h,by simp [p1FactorCoord,h]⟩
  exact ⟨aux _ _ _ hl,aux _ _ _ hr⟩

theorem S_h_1_projective_finite_native_parents_v1_v1 :
    T_h_1_projective_finite_native_parents_v1 := by
  classical
  intro k ι V E U C _ Ω D O K σ hc hpatch hcont hlocal
  let X := H1PassivePointV1 k × H3ModQ
  let Z := H1PassiveParameterV1 k × F1PhasePt × F1PhasePt
  let P := H1BufferedOriginalOverlapV1 Ω D O
  let graph := fun i j => {t : X × X | t ∈ K i ×ˢ K j ∧ t.1.1 = t.2.1 ∧
    P1P1Same (σ i).1 (σ i).2 (t.1.2 0,t.1.2 1) (σ j).1 (σ j).2 (t.2.2 0,t.2.2 1)}
  let R := fun i (p : X) =>
    h1SymbolSkyLift (O p.1.1.1 p.1.1.2) p.1.2 i ((p.2 0,p.2 1),1)
  let value := fun i j (t : X × X) => (t.1.1.1,R i t.1,R j t.2)
  let W := fun (i j : ι) (B : P) =>
    if B.i = i ∧ B.j = j then B.param ×ˢ interior B.core_i ×ˢ interior B.core_j
    else (∅ : Set Z)
  have opens (i j : ι) (B : P) : IsOpen (W i j B) := by
    dsimp only [W]
    split
    · exact B.param_open.prod (isOpen_interior.prod isOpen_interior)
    · exact isOpen_empty
  have pair (i j : ι) : ∃ t : Finset P, value i j '' graph i j ⊆ ⋃ b ∈ t, W i j b := by
    have img : IsCompact (value i j '' graph i j) := by
      apply (p4_graph (σ i) (σ j) (hc i) (hc j)).image_of_continuousOn
      exact continuous_fst.fst.fst.continuousOn.prodMk
        (((hcont i).comp continuous_fst.continuousOn (fun _ h => h.1.1)).prodMk
         ((hcont j).comp continuous_snd.continuousOn (fun _ h => h.1.2)))
    apply img.elim_finite_subcover _ (opens i j)
    rintro _ ⟨⟨⟨s,q⟩,⟨s',r⟩⟩,⟨⟨hi,hj⟩,he,hs⟩,rfl⟩
    change s = s' at he
    subst s'
    obtain ⟨B,hBi,hBj,hb,hx,hy⟩ := hlocal i j s q r hi hj hs
    obtain ⟨L,hLi,hLj,hEq,hp,hq⟩ := p4_enlarge B hx hy
    refine mem_iUnion.mpr ⟨L,?_⟩
    rw [show W i j L = L.param ×ˢ interior L.core_i ×ˢ interior L.core_j from
      ite_eq_left ⟨hLi.trans hBi,hLj.trans hBj⟩]
    exact ⟨hEq.symm ▸ hb,hp,hq⟩
  choose sets hsets using pair
  let H : Finset P := Finset.univ.biUnion (fun e : ι × ι => sets e.1 e.2)
  let e := (Fintype.equivFin (↥H)).symm
  refine ⟨_,fun l => (e l).val,?_⟩
  intro i j s q hi Q w hj hl hr
  have hs := p4_chart_change (Q.modPatch i) (Q.modPatch j) q hl hr
  have hp : Q.modPatch i = σ i := hpatch i (s,q) hi
  have hq : Q.modPatch j = σ j := hpatch j (s,(![w.1,w.2] : H3ModQ)) hj
  change P1P1Same (Q.modPatch i).1 (Q.modPatch i).2 (q 0,q 1)
    (Q.modPatch j).1 (Q.modPatch j).2 w at hs
  rw [hp,hq] at hs
  let z : X × X := ((s,q),(s,![w.1,w.2]))
  have hz : z ∈ graph i j := ⟨⟨hi,hj⟩,rfl,hs⟩
  obtain ⟨B,hB,hw⟩ := mem_iUnion₂.mp (hsets i j (mem_image_of_mem _ hz))
  have hBH : B ∈ H := Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,hB⟩
  refine ⟨e.symm ⟨B,hBH⟩,?_⟩
  simp only [e.apply_symm_apply]
  dsimp only [W] at hw
  split at hw
  · next h => exact ⟨h.1,h.2,hw.1,interior_subset hw.2.1,interior_subset hw.2.2⟩
  · exact (notMem_empty _ hw).elim

end ProjectiveTwistorEinsteinGerms.Cards
end
