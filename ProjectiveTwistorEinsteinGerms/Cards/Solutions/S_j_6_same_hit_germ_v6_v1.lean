module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_same_hit_germ_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_refine_onto_canonical_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_whole_sky_atlas_neighbourhood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_sky_branch_value
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compatible_core_neighbourhoods

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private theorem nearby_sky_symm {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q}
    (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h₁
  refine ⟨?_,?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem nearby_sky_trans {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q r}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

private theorem nearby_sky_normal (a : Bool) (z : ℂ) :
    P1Same a z (p1Normal a z).1 (p1Normal a z).2 ∧ ‖(p1Normal a z).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact ⟨Or.inl ⟨rfl,rfl⟩,h⟩
  · have hz : z ≠ 0 := fun hz => h (by simp [hz])
    refine ⟨Or.inr ⟨by change a ≠ !a; cases a <;> decide,hz,rfl⟩,?_⟩
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (not_le.mp h).le
private theorem atlasDifferentCoordinatesEventually {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (atlas : IsHoloAtlas n U O φ)
    (i j : ι) {x y : Fin n → ℂ} (hx : x ∈ U i) (hy : y ∈ U j)
    (different : ¬ AtlasSame O φ (i,x) (j,y)) :
    ∀ᶠ v in 𝓝 (x,y), ¬ AtlasSame O φ (i,v.1) (j,v.2) := by
  let same : Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
    {v | AtlasSame O φ (i,v.1) (j,v.2)}
  have outside : (x,y) ∉ closure same := by
    intro h
    obtain ⟨s,hs,tends⟩ := mem_closure_iff_seq_limit.mp h
    have tx : Tendsto (fun m => (s m).1) atTop (𝓝 x) :=
      continuous_fst.continuousAt.tendsto.comp tends
    have ty : Tendsto (fun m => φ i j (s m).1) atTop (𝓝 y) := by
      have eq : (fun m => φ i j (s m).1) = (fun m => (s m).2) := funext fun m => (hs m).2
      rw [eq]
      exact continuous_snd.continuousAt.tendsto.comp tends
    exact different (atlas.2.2.2.2.2.2.2 i j x hx y hy
      ⟨fun m => (s m).1,fun m => (hs m).1,tx,ty⟩)
  have eventuallyOutside : ∀ᶠ v in 𝓝 (x,y), v ∈ (closure same)ᶜ :=
    isClosed_closure.isOpen_compl.mem_nhds outside
  exact eventuallyOutside.mono fun v hv h =>
    hv (subset_closure (show v ∈ same from h))

private def centralPt (z : ℂ × ℂ) : Fin 5 → ℂ := ![0,0,0,z.1,z.2]

private theorem base_zero (c : Bool × Bool) (z : ℂ × ℂ) :
    hitBase c (centralPt z) = 0 := by
  funext i
  simp [hitBase,centralPt]

private theorem canon_open (s : ℝ) (c : Bool × Bool) : IsOpen (canonChart s c) := by
  have hb : Continuous (hitBase c) := by
    apply continuous_pi
    intro i
    simp only [hitBase]
    split_ifs <;> fun_prop
  exact (isOpen_lt hb.norm continuous_const).inter
    ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
      (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))

theorem S_j_6_same_hit_germ_v6_v1
    (hsmall : T_j_6_refine_onto_canonical_v6)
    (hwhole : T_4_3_whole_sky_atlas_neighbourhood)
    (hglue : T_4_2_sky_glue)
    (hcent : T_4_2_central_sky_branch_value)
    (hcore : T_4_3_compatible_core_neighbourhoods) : T_j_6_same_hit_germ_v6 := by
  unfold T_j_6_same_hit_germ_v6
  intro Λ g ι _ U O φ α c Q G H I Y T hcan f E η σ R L V hHit hsame lab ψ htr hsky hreg δ hδ
  obtain ⟨e,d,hd,hdR,hsub,hrep,hforw⟩ :=
    hsmall Λ g ι U O φ α c Q G H I Y T hcan f E η σ R L V hHit hsame htr
  let Z := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hZ : IsCompact Z := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have vz (z : ℂ × ℂ) (hz : z ∈ Z) : ‖z.1‖ < 5/4 ∧ ‖z.2‖ < 5/4 :=
    ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz.1) (by norm_num),
     lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz.2) (by norm_num)⟩
  let D := fun i => canonChart (min d δ) (e i)
  have sub (i : ι) {w} (hw : w ∈ D i) : w ∈ canonChart d (e i) :=
    ⟨(lt_min_iff.mp hw.1).1,hw.2⟩
  have subR (i : ι) {w} (hw : w ∈ D i) : w ∈ canonChart R (e i) :=
    ⟨(sub i hw).1.trans_le hdR,hw.2⟩
  let Core := fun _ : ι => centralPt '' Z
  have cover (i : ι) : IsCompact (Core i) ∧ IsOpen (D i) ∧ Core i ⊆ D i := by
    have cont : Continuous centralPt := by
      apply continuous_pi
      intro a
      fin_cases a <;> simp [centralPt] <;> fun_prop
    refine ⟨hZ.image cont,canon_open _ _,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨by rw [base_zero,norm_zero]; exact lt_min hd hδ,?_,?_⟩
    · exact (vz z hz).1.trans (by norm_num)
    · exact (vz z hz).2.trans (by norm_num)
  have reps (i : ι) (z) (hz : z ∈ Z) :
      AtlasSame O φ (i,centralPt z) (Q 0 (e i).1 (e i).2 z) := by
    have ht := hrep i (centralPt z) (sub i ((cover i).2.2 ⟨z,hz,rfl⟩))
    rw [base_zero] at ht
    exact ht
  let OH := fun a b => hitOverlap E η V R a b
  let rel := fun (i j : ι) (x y : Fin 5 → ℂ) =>
    AtlasSame O φ (i,x) (j,y) → AtlasSame OH ψ (e i,x) (e j,y)
  have h0 := hsky.2.2.2.self_of_nhds
  have relNear : ∀ i j, ∀ x ∈ Core i, ∀ y ∈ Core j, ∀ᶠ u in 𝓝 (x,y), rel i j u.1 u.2 := by
    rintro i j _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    have hzD := (cover i).2.2 ⟨z,hz,rfl⟩
    have hwD := (cover j).2.2 ⟨w,hw,rfl⟩
    by_cases h : AtlasSame O φ (i,centralPt z) (j,centralPt w)
    · have hs := nearby_sky_trans hsky.1 (nearby_sky_symm hsky.1 (reps i z hz))
        (nearby_sky_trans hsky.1 h (reps j w hw))
      have hp := h0.2.1.1 _ _ _ _ _ _ hs
      obtain ⟨hz1,hz2⟩ := vz z hz
      obtain ⟨hw1,hw2⟩ := vz w hw
      have eq := hglue f E η σ R L V R V (Bool × Bool) lab ψ hHit hHit.1 le_rfl
        hHit.2.1 le_rfl htr 0 (e i) (e j) z w (by rw [norm_zero]; exact div_pos hHit.1 (by norm_num))
        hz1 hz2 hw1 hw2 hp
      rw [hcent f E η σ R L V hHit (e i) z hz1 hz2, hcent f E η σ R L V hHit (e j) w hw1 hw2] at eq
      have hx : centralPt z ∈ OH (e i) (e j) := eq.1
      have ht : ψ (e i) (e j) (centralPt z) = centralPt w := eq.2
      have hdj : ∀ᶠ x in 𝓝 (centralPt z), ψ (e i) (e j) x ∈ D j :=
        (hreg.2.2.2.1 (e i) (e j) |>.continuousOn |>.continuousAt
          ((hreg.2.1 (e i) (e j)).1.mem_nhds hx)).tendsto.eventually_mem
            ((cover j).2.1.mem_nhds (by rwa [ht]))
      have loc : ∀ᶠ x in 𝓝 (centralPt z), ∀ y, rel i j x y := by
        filter_upwards [(cover i).2.1.mem_nhds hzD,
          (hreg.2.1 (e i) (e j)).1.mem_nhds hx,hdj] with x hxi hxj hψ
        intro y hxy
        have h' := hforw i j x _ (sub i hxi) (sub j hψ) ⟨hxj,rfl⟩
        exact ⟨hxj,Eq.trans h'.2.symm hxy.2⟩
      rw [nhds_prod_eq]
      exact (tendsto_fst.eventually loc).mono fun u hu => hu u.2
    · exact (atlasDifferentCoordinatesEventually hsky.1 i j
        (hsub i (sub i hzD)) (hsub j (sub j hwD)) h).mono fun u hu h' => (hu h').elim
  obtain ⟨W,hW,hrel⟩ := hcore ι Core D (fun _ _ => True) rel cover
    (fun _ _ _ => Eventually.of_forall fun _ => trivial) relNear
  have wD i := (hW i).2.2.1
  have hn : IsAtlasNbhd U O φ W {p | ∃ a b z, p = Q 0 a b z} := by
    refine ⟨fun i => ⟨(hW i).1,fun _ hx => hsub i (sub i (wD i hx))⟩,?_⟩
    rintro _ ⟨a,b,z,rfl⟩
    obtain ⟨ha,hza⟩ := nearby_sky_normal a z.1
    obtain ⟨hb,hzb⟩ := nearby_sky_normal b z.2
    let q := ((p1Normal a z.1).2,(p1Normal b z.2).2)
    let i := e.symm ((p1Normal a z.1).1,(p1Normal b z.2).1)
    have hq : q ∈ Z := ⟨mem_closedBall_zero_iff.mpr hza,mem_closedBall_zero_iff.mpr hzb⟩
    have hq' := reps i q hq
    have hi : e i = ((p1Normal a z.1).1,(p1Normal b z.2).1) := e.apply_symm_apply _
    rw [hi] at hq'
    refine ⟨(i,centralPt q),nearby_sky_trans hsky.1 ?_ (nearby_sky_symm hsky.1 hq'),
      (hW i).2.1 ⟨q,hq,rfl⟩⟩
    exact h0.1 a b z _ _ _ ⟨ha,hb⟩
  refine ⟨e,W,hn,hwhole ι U O φ α c Q W hsky hn,?_,?_,?_⟩
  · exact fun i => ⟨fun _ hx => subR i (wD i hx),fun _ hx =>
      ⟨(lt_min_iff.mp (wD i hx).1).2,(wD i hx).2⟩⟩
  · exact fun i w hw => hrep i w (sub i (wD i hw))
  exact fun i j w w' hx hy =>
    ⟨hrel i j w hx w' hy,hforw i j w w' (sub i (wD i hx)) (sub j (wD j hy))⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
