module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_fixed_theta_sky_windows_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6_same_hit_germ_v6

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


private theorem use_any_coordinate {κ : Type} {U O φ}
    (h : @IsHoloAtlas κ 5 U O φ) {f : (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)}
    {x : Fin 5 → ℂ} {j l : κ} (hf : IsAtlasHolAt O φ f x l)
    (hx : AtlasInChart O (f x) j) : IsAtlasHolAt O φ f x j := by
  let Y := fun y => atlasCoord φ (f y) l
  have ha : AtlasSame O φ (f x) (l,Y x) := ⟨hf.1.self_of_nhds,rfl⟩
  have hb : AtlasSame O φ (f x) (j,atlasCoord φ (f x) j) := ⟨hx,rfl⟩
  have hm : Y x ∈ O l j := (nearby_sky_trans h (nearby_sky_symm h ha) hb).1
  have hU := (h.2.1 l j).1.mem_nhds hm
  have hnear : ∀ᶠ y in 𝓝 x, AtlasInChart O (f y) j ∧
      φ l j (Y y) = atlasCoord φ (f y) j := by
    filter_upwards [hf.1,hf.2.continuousAt.tendsto.eventually_mem hU] with y hy hyl
    exact h.2.2.2.2.2.2.1 (f y).1 l j (f y).2 hy hyl
  refine ⟨hnear.mono fun y hy => hy.1, ?_⟩
  have he : (fun y => atlasCoord φ (f y) j) =ᶠ[𝓝 x] (φ l j ∘ Y) :=
    hnear.mono fun _ hy => hy.2.symm
  exact (((h.2.2.2.1 l j (Y x) hm).differentiableAt hU).comp x hf.2).congr_of_eventuallyEq he

private theorem restrict_comparison {ι κ : Type} {C : CalibratedAffineTuple ι}
    {D : CalibratedAffineTuple κ} {U O φ} (h : @IsHoloAtlas κ 5 U O φ)
    (inc : ∀ i j, D.O i j ⊆ O i j) (hφ : D.phi = φ)
    {θ : CalibratedAffineHom ι κ} (hθ : IsCalibratedAffineComparison C D θ)
    (hb : θ.base = id) {W : κ → Set (Fin 5 → ℂ)} (hop : ∀ i, IsOpen (W i))
    (hcov : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, AtlasIn O φ W (D.Q x a b z)) :
    let Y := fun (i : ι) (j : κ) (y : Fin 5 → ℂ) => atlasCoord D.phi (θ.f (i,y)) j
    let V := fun i j => {y | y ∈ θ.Vsrc i ∧ AtlasInChart O (θ.f (i,y)) j ∧ Y i j y ∈ W j}
    (∀ i j, IsOpen (V i j) ∧ DifferentiableOn ℂ (Y i j) (V i j)) ∧
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, ∃ i j y,
      AtlasSame C.O C.phi (C.Q x a b z) (i,y) ∧ y ∈ V i j ∧
      ∃ a' b' z', AtlasSame O D.phi (j,Y i j y) (D.Q x a' b' z')) ∧
    ∀ i j k l y w, y ∈ V i j → w ∈ V k l → AtlasSame C.O C.phi (i,y) (k,w) →
      AtlasSame O φ (j,Y i j y) (l,Y k l w) := by
  subst φ
  intro Y V
  have hmap := hθ.2.2.2.2.2.1
  have liftSame {p q} (hpq : AtlasSame D.O D.phi p q) :
      AtlasSame O D.phi p q := ⟨inc _ _ hpq.1,hpq.2⟩
  refine ⟨?_,?_,?_⟩
  · intro i j
    have hall (y) (hy : y ∈ V i j) :
        IsAtlasHolAt O D.phi (fun t => θ.f (i,t)) y j := by
      obtain ⟨l,hl,hd⟩ := hmap.2 (i,y) hy.1
      exact use_any_coordinate (l := l) h ⟨hl.mono fun _ hu => inc _ _ hu,hd⟩ hy.2.1
    refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun y hy => (hall y hy).2.differentiableWithinAt⟩
    intro y hy
    have q := hall y hy
    have hc : ContinuousAt (Y i j) y := q.2.continuousAt
    exact Filter.inter_mem ((hθ.2.2.2.1.1 i).1.mem_nhds hy.1)
      (Filter.inter_mem q.1 (hc (hop j |>.mem_nhds hy.2.2)))
  · filter_upwards [hcov,hθ.2.2.2.2.2.2.2.2.2.2.2.2] with x hx ht
    obtain ⟨r,s,hs⟩ := ht
    intro a b z
    let a' := (r a z.1).1
    let b' := (s b z.2).1
    let z' := ((r a z.1).2,(s b z.2).2)
    have hs' : AtlasMapsTo C.O C.phi D.O D.phi θ.Vsrc θ.f
        (C.Q x a b z) (D.Q x a' b' z') := by simpa only [hb,id_eq] using (hs a b z).1
    obtain ⟨⟨i,y⟩,hi,hy,hd⟩ := hs'
    obtain ⟨⟨j,w⟩,hw,hw'⟩ := hx a' b' z'
    have hlink := nearby_sky_trans h (liftSame hd) hw
    have he : Y i j y = w := hlink.2
    refine ⟨i,j,y,hi,⟨hy,hlink.1,he.symm ▸ show w ∈ W j from hw'⟩,a',b',z',?_⟩
    rw [he]
    exact nearby_sky_symm h hw
  · intro i j k l y w hy hw he
    have hm := liftSame (hmap.1 (i,y) (k,w) hy.1 hw.1 he)
    have hj : AtlasSame O D.phi (θ.f (i,y)) (j,Y i j y) := ⟨hy.2.1,rfl⟩
    have hl : AtlasSame O D.phi (θ.f (k,w)) (l,Y k l w) := ⟨hw.2.1,rfl⟩
    exact nearby_sky_trans h (nearby_sky_symm h hj) (nearby_sky_trans h hm hl)

theorem S_j_6_fixed_theta_sky_windows_v6_v1
    (hs : T_j_6_same_hit_germ_v6) : T_j_6_fixed_theta_sky_windows_v6 := by
  unfold T_j_6_fixed_theta_sky_windows_v6
  intro Λ ι α fi O root Can B M C θ hB hM F γ ρ R K T hHit lab ψ htr hA δ hδ Y
  let _ := M.fintype_can
  have hcan : J6CanonicalModel Λ M.g_can M.S_can M.C_can M.Q_can M.h_can_to M.h_can_from :=
    hM.2.2.1
  have hres := hM.2.2.2.1
  have hθ : IsCalibratedAffineComparison C M.C_can θ := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb : θ.base = id := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  change (match M.S_can with
   | (U_S, O_S, phi_S, _, _, Q_S, _, _, _, _, _) =>
     (∀ j, M.C_can.U j ⊆ U_S j) ∧
     (∀ (a b : Bool) (z : ℂ × ℂ) (j : M.κ_can), AtlasInChart O_S (Q_S 0 a b z) j →
       atlasCoord phi_S (Q_S 0 a b z) j ∈ M.C_can.U j) ∧
     M.C_can.O = (fun i j => O_S i j ∩ M.C_can.U i ∩ (phi_S i j) ⁻¹' M.C_can.U j)) at hres
  generalize M.S_can = S at hres hcan ⊢
  rcases S with ⟨U,O',φ,A,c,Q,G,H,I,X,Z⟩
  have hi : IsSkyIncidence U O' φ A c Q := hcan.1.1.1
  have hy := hi.1
  have hd := hcan.2.2.2.2.2.1
  obtain ⟨e,W,hW,hx,hsz,_,heq⟩ :=
    hs Λ M.g_can _ U O' φ A c Q G H I X Z hcan.2.2.1 B.gE F γ ρ R K T hHit
      (Filter.EventuallyEq.symm hM.1) htr hi hA δ hδ
  have inc (i j) : M.C_can.O i j ⊆ O' i j := by
    rw [hres.2.2]
    exact fun _ h => h.1.1
  have hc : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, AtlasIn O' φ W (M.C_can.Q x a b z) := by
    filter_upwards [hx,hd.2.2.2.2] with x hz hh
    intro a b z
    obtain ⟨p,hp,hw⟩ := hz a b z
    exact ⟨p,nearby_sky_trans hy (hh a b z) hp,hw⟩
  obtain ⟨ho,hsky,hpair⟩ := restrict_comparison hy inc hd.1 hθ hb (fun i => (hW.1 i).1) hc
  refine ⟨e,fun i j => {y | y ∈ θ.Vsrc i ∧ AtlasInChart O' (θ.f (i,y)) j ∧
    Y i j y ∈ W j},?_,hsky,?_⟩
  · intro i j
    refine ⟨(ho i j).1,fun _ h => h.1,(ho i j).2,?_⟩
    intro y h
    exact ⟨(hsz j).1 h.2.2,(hsz j).2 h.2.2⟩
  · intro i j k l y w h1 h2 hw
    exact (heq j l _ _ h1.2.2 h2.2.2).mp (hpair i j k l y w h1 h2 hw)

end ProjectiveTwistorEinsteinGerms.Cards

end
