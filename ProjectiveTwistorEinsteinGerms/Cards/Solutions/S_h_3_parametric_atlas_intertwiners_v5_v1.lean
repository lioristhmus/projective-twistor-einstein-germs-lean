module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_parametric_atlas_intertwiners_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_parametric_window_cover_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_quadric_cover_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_physical_intertwiners_v5

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

open Metric

theorem S_h_3_parametric_atlas_intertwiners_v5_v1
    (windows : T_h_3_parametric_window_cover_v5)
    (cone : T_h_3_quadric_cover_v5)
    (intertwine : T_h_3_relative_physical_intertwiners_v5) :
    T_h_3_parametric_atlas_intertwiners_v5 := by
  classical
  intro D ι I _ _ _ O B G mark N₀ angle core η val hit p same meet
    oG sub cb cc hη full move actual inner edge tri K slot W V F OK supplied an
  obtain ⟨L,R,all,H⟩ := windows B angle core η slot W V cb cc hη full
    (fun k => ⟨(OK k).1,(OK k).2.1⟩) supplied
  refine ⟨L,fun b => R b ∩ G,?_,?_⟩
  · intro s hs
    obtain ⟨b,t⟩ := mem_iUnion.mp (all hs)
    obtain ⟨m,h⟩ := mem_iUnion.mp t
    exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨m,h,sub hs⟩⟩
  intro b hb S
  obtain ⟨oR,bR,α,inst,idx,U₀,hU,cov⟩ := H b hb
  have os : IsOpen S := oR.inter oG
  have σ : S ⊆ G := inter_subset_right
  obtain ⟨Z,hZ,cover,cont,mem,pos⟩ := cone (angle ∘ slot ∘ idx) U₀
    (fun i => ⟨(hU i).2.1,(hU i).2.2.1,(hU i).2.2.2.1⟩) cov
  refine ⟨os,⟨bR,sub b.property⟩,σ,α,inst,idx,Z,?_⟩
  intro l lab N A J q U c solves
  have sw (i) : S ⊆ W (idx i) := fun _ m => (hU i).1 m.1
  have vm (i z) (m : z ∈ U i) : q i z ∈ V (idx i) :=
    (hU i).2.2.2.2.1 (mem i z m).2
  have cm (i z) (m : z ∈ U i) (s) (hs : s ∈ S) : (p s,q i z) ∈ core (l i) :=
    (hU i).2.2.2.2.2 s hs.1 _ (mem i z m).2
  have pair (i j z) (m : z ∈ U i ∩ U j) (s) (hs : s ∈ S) :
      meet s (l i) (l j) (q i z) (q j z) :=
    ⟨cm i z m.1 s hs,cm j z m.2 s hs,(pos i j z m).1⟩
  have eq (i j z) (m : z ∈ U i ∩ U j) (s) (hs : s ∈ S) :
      h3FibreMoveV5 (O s) (lab i) (lab j) (q i z) = q j z := by
    change h3FibreMoveV5 (O s) (mark (l i)) (mark (l j)) (q i z) = _
    unfold h3FibreMoveV5
    rw [move s (l i) _ (cm i z m.1 s hs),move s (l j) _ (cm j z m.2 s hs)]
    exact (pos i j z m).2
  have sym i j z (m : z ∈ U i ∩ U j) : AnalyticOnNhd ℂ (fun s => J s i j (q i z)) S :=
    fun s hs => (inner s (σ hs) _ _ _ _ (pair i j z m s hs)).1
  have arr : ∀ s i j z, ∃ T, s ∈ S → z ∈ U i ∩ U j → hit s (l i) (l j) (q i z) T := by
    intro s i j z
    by_cases h : s ∈ S ∧ z ∈ U i ∩ U j
    · obtain ⟨T,t⟩ := (inner s (σ h.1) _ _ _ _ (pair i j z h.2 s h.1)).2
      exact ⟨T,fun _ _ => t⟩
    · exact ⟨id,fun a b => (h ⟨a,b⟩).elim⟩
  choose T hT using arr
  refine ⟨fun i => ⟨sw i,(hZ i).1,(hZ i).2.1,(hZ i).2.2,cont i,
    fun z m => ⟨vm i z m,cm i z m⟩⟩,cover,
    fun i j z m => ⟨sym i j z m,fun s hs => ⟨_,hT _ _ _ _ hs m⟩⟩,?_⟩
  intro o
  refine intertwine S O p o Z q lab N A T J os hZ cover cont ?_ ?_
  · intro s hs Y
    obtain ⟨ha,hq,hφ,hl,hd,ht,hstd⟩ := actual s (σ hs)
    refine ⟨ha,hq,hφ,hl,hd,ht,hstd,?_,?_,?_⟩
    · intro i
      have h := (OK (idx i)).2.2 s (sw i hs)
      exact ⟨h.1,fun z m => h.2 (vm i z m)⟩
    · exact fun i j z m => ⟨eq i j z m s hs,edge s (σ hs) _ _ _ _ (hT _ _ _ _ hs m)⟩
    · intro i j k z m
      have jk : z ∈ U j ∩ U k := ⟨m.1.2,m.2⟩
      have ik : z ∈ U i ∩ U k := ⟨m.1.1,m.2⟩
      exact tri s (σ hs) _ _ _ _ _ _ (pair i j z m.1 s hs) (pair j k z jk s hs)
        (pair i k z ik s hs) _ _ _ (hT s i j z hs m.1) (hT s j k z hs jk) (hT s i k z hs ik)
  · intro i j z m
    refine ⟨?_,sym i j z m⟩
    intro s hs
    exact an (idx i) (idx j) s ⟨sw i hs,sw j hs⟩ _ (vm i z m.1)
      (by change h3FibreMoveV5 (O s) (lab i) (lab j) (q i z) ∈ V (idx j)
          rw [eq i j z m s hs]
          exact vm j z m.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
