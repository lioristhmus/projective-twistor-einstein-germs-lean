module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_sky_module_patch_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_compact_labels_avoid_atlas_point
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h4c1_p1p1_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ (ab1' ab2' : Bool) (w : ℂ × ℂ),
      ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z ab1' ab2' w := by
  have h1 : ∀ (a : Bool) (ζ : ℂ), ∃ (a' : Bool) (ξ : ℂ), ‖ξ‖ ≤ 1 ∧ P1Same a ζ a' ξ := fun a ζ => by
    by_cases h : ‖ζ‖ ≤ 1
    · exact ⟨a, ζ, h, Or.inl ⟨rfl, rfl⟩⟩
    · push Not at h
      have hne : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
      refine ⟨!a, ζ⁻¹, ?_, Or.inr ⟨by cases a <;> decide, hne, rfl⟩⟩
      rw [norm_inv, inv_le_one_iff₀]; exact Or.inr h.le
  obtain ⟨ab1', w1, hw1, hs1⟩ := h1 ab1 z.1
  obtain ⟨ab2', w2, hw2, hs2⟩ := h1 ab2 z.2
  exact ⟨ab1', ab2', (w1, w2), hw1, hw2, hs1, hs2⟩


private lemma h4c1_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩


private lemma h4c1_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have hs : ∀ {u u' : Bool} {x x' : ℂ}, P1Same u x u' x' → P1Same u' x' u x := by
    intro u u' x x' h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne, hx, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne.symm, inv_ne_zero hx, (inv_inv x).symm⟩
  exact ⟨hs h.1, hs h.2⟩


private lemma h4c1_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have ht : ∀ {u1 u2 u3 : Bool} {x1 x2 x3 : ℂ},
      P1Same u1 x1 u2 x2 → P1Same u2 x2 u3 x3 → P1Same u1 x1 u3 x3 := by
    intro u1 u2 u3 x1 x2 x3 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne1, hx1, rfl⟩
    · exact h2
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨hne2, _, rfl⟩
      · exact Or.inr ⟨hne1, hx1, rfl⟩
      · have heq : u1 = u3 := by cases u1 <;> cases u2 <;> cases u3 <;> simp_all
        exact Or.inl ⟨heq, (inv_inv x1).symm⟩
  exact ⟨ht h12.1 h23.1, ht h12.2 h23.2⟩


private lemma h4c1_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q' = p1p1Coord σ τ q := by
  have h1 : (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ q'.1 = (p1p1Coord σ τ q).1 := by
    rcases h.1 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  have h2 : (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q'.2 = (p1p1Coord σ τ q).2 := by
    rcases h.2 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  exact ⟨h1.1, h2.1, Prod.ext h1.2 h2.2⟩


private def inSkyPatch (τ : P1P1Chart) (s t : Bool) (z : ℂ × ℂ) : Prop :=
  (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0)

private lemma inSkyPatch_open (τ : P1P1Chart) (s t : Bool) :
    IsOpen {z : ℂ × ℂ | inSkyPatch τ s t z} := by
  apply IsOpen.inter
  · change IsOpen {z : ℂ × ℂ | s ≠ τ.1 → z.1 ≠ 0}
    by_cases h : s = τ.1
    · have he : {z : ℂ × ℂ | s ≠ τ.1 → z.1 ≠ 0} = Set.univ := by ext z; simp [h]
      rw [he]
      exact isOpen_univ
    · have he : {z : ℂ × ℂ | s ≠ τ.1 → z.1 ≠ 0} =
          ((fun z : ℂ × ℂ => z.1) ⁻¹' ({0} : Set ℂ))ᶜ := by ext z; simp [h]
      rw [he]
      exact (isClosed_singleton.preimage continuous_fst).isOpen_compl
  · change IsOpen {z : ℂ × ℂ | t ≠ τ.2 → z.2 ≠ 0}
    by_cases h : t = τ.2
    · have he : {z : ℂ × ℂ | t ≠ τ.2 → z.2 ≠ 0} = Set.univ := by ext z; simp [h]
      rw [he]
      exact isOpen_univ
    · have he : {z : ℂ × ℂ | t ≠ τ.2 → z.2 ≠ 0} =
          ((fun z : ℂ × ℂ => z.2) ⁻¹' ({0} : Set ℂ))ᶜ := by ext z; simp [h]
      rw [he]
      exact (isClosed_singleton.preimage continuous_snd).isOpen_compl

private lemma inSkyPatch_of_same {τ : P1P1Chart} {s t a b : Bool} {z w : ℂ × ℂ}
    (hs : P1P1Same s t z a b w) (hw : inSkyPatch τ a b w) :
    inSkyPatch τ s t z :=
  let hu := h4c1_p1p1Same_trans hs (h4c1_p1p1Same_coord (a,b) τ w hw.1 hw.2)
  let hr := h4c1_p1p1Same_eq_coord (σ := (s,t)) (τ := τ) hu
  ⟨hr.1,hr.2.1⟩

theorem S_h_4c2c_fixed_sky_module_patch_parent_v1_v1
    (hAvoid : T_4_2_compact_labels_avoid_atlas_point)
    (hSymm : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans) :
    T_h_4c2c_fixed_sky_module_patch_parent_v1 := by
  intro Lam ι C hC j τ
  have hAt := hC.1.1
  have hSky := hC.1.2.2.2.self_of_nhds
  obtain ⟨W,hW,hHol⟩ := hC.1.2.2.1
  let V : Set P9Pt := {y ∈ C.U j | ∀ s t z,
    AtlasSame C.O C.phi (C.Q 0 s t z) (j,y) → inSkyPatch τ s t z}
  have hVopen : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    let K := fun a b : Bool =>
      (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) ∩
        {w : ℂ × ℂ | inSkyPatch τ a b w}ᶜ
    have hK : ∀ a b, IsCompact (K a b) := fun a b =>
      ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).inter_right
        (inSkyPatch_open τ a b).isClosed_compl
    have hLocal : ∀ a b, ∀ᶠ y' in 𝓝 y, ∀ w ∈ K a b,
        ¬ AtlasSame C.O C.phi (C.Q 0 a b w) (j,y') := by
      intro a b
      have hFar := hAvoid hAt (fun p : MPt × (ℂ × ℂ) => C.Q p.1 a b p.2)
        (K a b) (hK a b) 0 j y hy.1 (fun w _ => hHol a b (0,w) ⟨mem_of_mem_nhds hW,trivial⟩)
        (fun w hw he => hw.2 (hy.2 a b w he))
      have ht : Tendsto (fun y' : P9Pt => ((0 : MPt), y')) (𝓝 y) (𝓝 (0,y)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      exact ht.eventually hFar
    filter_upwards [(hAt.1 j).mem_nhds hy.1,hLocal false false,hLocal false true,
      hLocal true false,hLocal true true] with y' hyU h00 h01 h10 h11
    refine ⟨hyU,?_⟩
    intro s t z hz
    obtain ⟨a,b,w,ha,hb,hs⟩ := h4c1_p1p1_unit_rep s t z
    apply inSkyPatch_of_same hs
    by_contra hbad
    have hw : w ∈ K a b :=
      ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using ha,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hb⟩,hbad⟩
    have he := hTrans hAt (hSymm hAt (hSky.1 _ _ _ _ _ _ hs)) hz
    cases a <;> cases b
    · exact h00 w hw he
    · exact h01 w hw he
    · exact h10 w hw he
    · exact h11 w hw he
  refine ⟨V,hVopen,fun _ hy => hy.1,?_⟩
  intro s t z hz
  let y := atlasCoord C.phi (C.Q 0 s t z) j
  have hSame : AtlasSame C.O C.phi (C.Q 0 s t z) (j,y) := ⟨hz,rfl⟩
  have hyU : y ∈ C.U j := (hAt.2.1 j (C.Q 0 s t z).1).2 (hAt.2.2.2.2.1 _ _ hz)
  constructor
  · intro hy
    exact hy.2 s t z hSame
  · intro hp
    refine ⟨hyU,?_⟩
    intro a b w hw
    have hm := hSky.2.1.1 _ _ _ _ _ _ (hTrans hAt hw (hSymm hAt hSame))
    exact inSkyPatch_of_same hm hp

end ProjectiveTwistorEinsteinGerms.Cards

end
