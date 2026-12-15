module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_original_local_root_finite_cover_v1
import Mathlib.Tactic.FinCases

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

private def rootInWindow (τ : P1P1Chart) (V : Set (ℂ × ℂ)) (s t : Bool) (z : ℂ × ℂ) : Prop :=
  inSkyPatch τ s t z ∧ p1p1Coord (s,t) τ z ∈ V

private theorem rootInWindow_open (τ : P1P1Chart) {V : Set (ℂ × ℂ)} (hV : IsOpen V) (s t : Bool) :
    IsOpen {z : ℂ × ℂ | rootInWindow τ V s t z} := by
  have hCont : ContinuousOn (p1p1Coord (s,t) τ) {z : ℂ × ℂ | inSkyPatch τ s t z} := by
    intro z hz
    refine (ContinuousAt.prodMk ?_ ?_).continuousWithinAt
    · dsimp only [p1p1Coord,p1FactorCoord]
      by_cases h : s = τ.1
      · simpa only [h,ite_true] using
          (continuous_fst.continuousAt : ContinuousAt (fun w : ℂ × ℂ => w.1) z)
      · simp only [h,ite_false]
        exact continuous_fst.continuousAt.inv₀ (hz.1 h)
    · dsimp only [p1p1Coord,p1FactorCoord]
      by_cases h : t = τ.2
      · simpa only [h,ite_true] using
          (continuous_snd.continuousAt : ContinuousAt (fun w : ℂ × ℂ => w.2) z)
      · simp only [h,ite_false]
        exact continuous_snd.continuousAt.inv₀ (hz.2 h)
  exact hCont.isOpen_inter_preimage (inSkyPatch_open τ s t) hV

private theorem rootInWindow_of_same {τ : P1P1Chart} {V : Set (ℂ × ℂ)}
    {s t a b : Bool} {z w : ℂ × ℂ}
    (hs : P1P1Same s t z a b w) (hw : rootInWindow τ V a b w) :
    rootInWindow τ V s t z := by
  have h := h4c1_p1p1Same_trans hs (h4c1_p1p1Same_coord (a,b) τ w hw.1.1 hw.1.2)
  obtain ⟨h1,h2,he⟩ := h4c1_p1p1Same_eq_coord (σ := (s,t)) (τ := τ) h
  exact ⟨⟨h1,h2⟩,he ▸ hw.2⟩

theorem S_h_1_original_local_root_finite_cover_v1_v1 : T_h_1_original_local_root_finite_cover_v1 := by
  classical
  intro ι α O x C hCov
  let K : Set (ℂ × ℂ) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let V := fun g : α => (fun q : ℂ × ℂ => (![q.1,q.2] : H3ModQ)) ⁻¹' C.V g
  have hCont : Continuous (fun q : ℂ × ℂ => (![q.1,q.2] : H3ModQ)) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_fst
    · exact continuous_snd
  let U := fun a b (g : α) =>
    {q : ℂ × ℂ | 0 ∈ C.X g ∧ rootInWindow (O.modPatch (C.index g)) (V g) a b q}
  have hU (a b : Bool) (g : α) : IsOpen (U a b g) := by
    by_cases hg : 0 ∈ C.X g
    · simpa [U,hg] using rootInWindow_open (O.modPatch (C.index g)) ((C.open_angle g).preimage hCont) a b
    · simp [U,hg]
  have hCoverOne (a b : Bool) : ∃ F : Finset α, K ⊆ ⋃ g ∈ F, U a b g := by
    apply hK.elim_finite_subcover (U a b) (hU a b)
    intro q _
    obtain ⟨g,hg,h1,h2,hv⟩ := hCov a b q
    exact Set.mem_iUnion.mpr ⟨g,hg,⟨h1,h2⟩,hv⟩
  choose F hF using hCoverOne
  let F₀ := F false false ∪ F false true ∪ F true false ∪ F true true
  refine ⟨F₀,?_⟩
  intro A a b q
  obtain ⟨a',b',w,hwa,hwb,hs⟩ := h4c1_p1p1_unit_rep a b q
  have hw : w ∈ K := ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hwa,
    by simpa [Metric.mem_closedBall,dist_zero_right] using hwb⟩
  have hh := hF a' b' hw
  simp only [Set.mem_iUnion] at hh
  obtain ⟨g,hg,hUgw⟩ := hh
  have hg₀ : g ∈ F₀ := by
    cases a' <;> cases b' <;> simp [F₀,hg]
  have hR := rootInWindow_of_same hs hUgw.2
  exact ⟨⟨g,hg₀⟩,hUgw.1,hR.1.1,hR.1.2,hR.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
