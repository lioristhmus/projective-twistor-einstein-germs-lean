module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_joint_source_sectors_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Metric
open scoped Topology Matrix

private lemma chartNorm (x : P9Pt) (t : ℂ) (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  ext j
  fin_cases j <;> simp [f1PhaseToContact,f1ContactToPhase,ht]

private lemma sectorNorm (q : F1PhasePt) (h : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  apply Prod.ext <;> ext j <;> fin_cases j <;>
    simp [f1PhaseToContact,f1ContactToPhase,h,mul_div_cancel₀]

private lemma chartCont (q : F1PhasePt) (h : q.2 0 ≠ 0) :
    ContinuousAt f1PhaseToContact q := by
  refine continuousAt_pi.2 ?_
  intro j
  fin_cases j <;> simp [f1PhaseToContact] <;> fun_prop (disch := assumption)

private lemma commonChart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (h : IsHoloAtlas 5 U O φ) {p : ι × P9Pt} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j := by
  have rev := h.2.2.2.2.1 p.1 i hi
  have inv := h.2.2.2.2.2.1 p.1 i p.2 hi
  exact (h.2.2.2.2.2.2.1 i p.1 j _ rev (by rw [inv]; exact hj)).1

theorem S_h_3_joint_source_sectors_v5_v1 : T_h_3_joint_source_sectors_v5 := by
  intro D ι _ _ s Ω S A op sub valid b hb p i j k l hi hj hk hl
  let y := atlasCoord (s.phi b) p i
  let G := fun j => {x : D × P9Pt | x.1 ∈ s.V ∧ x.2 ∈ s.O x.1 i j}
  have hg (m) (hm : AtlasInChart (s.O b) p m) : (b,y) ∈ G m :=
    ⟨sub hb,commonChart (s.atlas b (sub hb)) hi hm⟩
  have o : IsOpen (G i ∩ G j ∩ (G k ∩ G l)) :=
    ((s.overlap i i).inter (s.overlap i j)).inter ((s.overlap i k).inter (s.overlap i l))
  obtain ⟨V,hV,T,hT,both⟩ := mem_nhds_prod_iff.mp
    (o.mem_nhds (show (b,y) ∈ _ from ⟨⟨hg i hi,hg j hj⟩,hg k hk,hg l hl⟩))
  let X := f1ConicSector ∩ f1PhaseToContact ⁻¹' interior T
  have ox : IsOpen X := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have h₀ : IsOpen f1ConicSector :=
      isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    exact inter_mem (h₀.mem_nhds hq.1) ((chartCont q hq.1) (isOpen_interior.mem_nhds hq.2))
  have cx : f1IsConic X := by
    intro q hq c hc
    refine ⟨mul_ne_zero hc hq.1,?_⟩
    have eq : f1PhaseToContact (q.1,c • q.2) = f1PhaseToContact q := by
      simp [f1PhaseToContact,mul_div_mul_left _ _ hc]
    change f1PhaseToContact (q.1,c • q.2) ∈ interior T
    rw [eq]
    exact hq.2
  refine ⟨interior V ∩ Ω,X,isOpen_interior.inter op,⟨mem_interior_iff_mem_nhds.mpr hV,hb⟩,
    inter_subset_right,ox,cx,inter_subset_left,?_,?_⟩
  · intro t ht
    refine ⟨ht,?_⟩
    change f1PhaseToContact (f1ContactToPhase y t) ∈ interior T
    rw [chartNorm y t ht]
    exact mem_interior_iff_mem_nhds.mpr hT
  intro u hu
  obtain ⟨eo,ef,ok⟩ := valid u hu.2
  let P := (A u).central
  have hphase := ok.2.2.2.2.2.2.2.2.1
  have cover (q : F1PhasePt) (hq : q ∈ X) :
      q ∈ P.UOp i ∧ q ∈ P.OOp i j ∧ q ∈ P.O3Op i j k ∧ q ∈ P.O4Op i j k l := by
    let x := f1PhaseToContact q
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := both
      (show (u,x) ∈ V ×ˢ T from ⟨interior_subset hu.1,interior_subset hq.2⟩)
    have cond (m) (hm : (u,x) ∈ G m) : AtlasInChart P.OY (i,x) m := by
      change x ∈ (S u).O i m
      rw [eo]
      exact hm.2
    have eq : atlasCoord P.phiY (i,x) i = x := by
      change (S u).phi i i x = x
      rw [ef]
      exact ((s.atlas u h₁.1).2.2.1 i).2 _ (((s.atlas u h₁.1).2.1 i i).2 h₁.2)
    have eq' : f1ContactToPhase (atlasCoord P.phiY (i,x) i) (q.2 0) = q :=
      (congrArg (fun z => f1ContactToPhase z (q.2 0)) eq).trans (sectorNorm q hq.1)
    have w := hphase (i,x) (q.2 0) hq.1
    have vi := cond i h₁
    have vj := cond j h₂
    have vk := cond k h₃
    rw [← eq']
    exact ⟨w.1 _ vi,w.2.1 _ _ vi vj,w.2.2.1 _ _ _ vi vj vk,w.2.2.2 _ _ _ _ vi vj vk (cond _ h₄)⟩
  exact ⟨fun _ q => (cover _ q).1,fun _ q => (cover _ q).2.1,
    fun _ q => (cover _ q).2.2.1,fun _ q => (cover _ q).2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
