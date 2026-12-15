module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_section_restriction
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter Topology

theorem S_4_2_sky_normal_section_restriction_v1 : T_4_2_sky_normal_section_restriction := by
  classical
  intro ι O φ σ
  let G := ∀ a b z A, (Fin 5 → ℂ) ⧸ skyTangentRange φ σ a b z A
  let full : SkyOpenPatch := ⟨fun _ _ => univ,fun _ _ => isOpen_univ,fun _ => Iff.rfl⟩
  let cut (W : SkyOpenPatch) (s : G) (a b z A) :=
    if z ∈ W.domain a b ∧ AtlasInChart O (σ a b z) A then s a b z A else 0
  have visible (W : SkyOpenPatch) (s : G) a b z A
      (hz : z ∈ W.domain a b) (ha : AtlasInChart O (σ a b z) A) :
      cut W s a b z A = s a b z A := ite_eq_left ⟨hz,ha⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro W V s sub hs
    refine ⟨fun a b z A hn => ite_eq_right hn,?_,?_⟩
    · intro a b z A hz ha
      obtain ⟨v,hv⟩ := hs.2.1 a b z A (sub a b hz) ha
      refine ⟨v,?_⟩
      filter_upwards [(V.isOpen a b).mem_nhds hz,hv] with y hy h
      exact ⟨hy,h.2.1,h.2.2.1,h.2.2.2.trans (visible V s a b y A hy h.2.2.1).symm⟩
    · intro a b z a' b' z' A B hz same ha hb v hv
      have hz' := (V.invariant same).mp hz
      exact (hs.2.2 a b z a' b' z' A B (sub a b hz) same ha hb v
        (hv.trans (visible V s a b z A hz ha))).trans (visible V s a' b' z' B hz' hb).symm
  · intro W s hs
    funext a b z A
    change cut W s a b z A = _
    by_cases h : z ∈ W.domain a b ∧ AtlasInChart O (σ a b z) A
    · exact ite_eq_left h
    · simp [cut,h,hs.1 a b z A h]
  · intro V U s sub
    funext a b z A
    change cut U (cut V s) a b z A = cut U s a b z A
    by_cases h : z ∈ U.domain a b ∧ AtlasInChart O (σ a b z) A
    · simp only [cut,ite_eq_left h,ite_eq_left (And.intro (sub a b h.1) h.2)]
    · simp only [cut,ite_eq_right h]
  · intro s
    have hval a b z A (h : AtlasInChart O (σ a b z) A) : cut full s a b z A = s a b z A :=
      ite_eq_left ⟨Set.mem_univ _,h⟩
    constructor
    · intro hs
      refine ⟨fun _ _ _ _ hn => ite_eq_right hn,?_,?_⟩
      · intro a b z A _ ha
        obtain ⟨V,hV⟩ := hs.1 a b z A ha
        refine ⟨V,?_⟩
        filter_upwards [hV] with y hy
        exact ⟨mem_univ _,hy.1,hy.2.1,hy.2.2.trans (hval a b y A hy.2.1).symm⟩
      · intro a b z a' b' z' A B _ same ha hb v hv
        exact (hs.2 _ _ _ _ _ _ _ _ same ha hb v (hv.trans (hval a b z A ha))).trans (hval a' b' z' B hb).symm
    · intro hs
      constructor
      · intro a b z A ha
        obtain ⟨V,hV⟩ := hs.2.1 a b z A (mem_univ _) ha
        refine ⟨V,?_⟩
        filter_upwards [hV] with y hy
        exact ⟨hy.2.1,hy.2.2.1,hy.2.2.2.trans (hval a b y A hy.2.2.1)⟩
      · intro a b z a' b' z' A B same ha hb v hv
        exact (hs.2.2 _ _ _ _ _ _ _ _ (mem_univ _) same ha hb v
          (hv.trans (hval a b z A ha).symm)).trans (hval a' b' z' B hb)
end ProjectiveTwistorEinsteinGerms.Cards
