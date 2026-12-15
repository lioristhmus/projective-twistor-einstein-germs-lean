module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_all_designated_physical_hom_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_slit_angular_four_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_root_square_log_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h4c2c_p1Same_symm {a b : Bool} {z w : ℂ} (h : P1Same a z b w) : P1Same b w a z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hne.symm, inv_ne_zero hz, (inv_inv z).symm⟩

private lemma h4c2c_p1Same_trans {a b c : Bool} {z1 z2 z3 : ℂ}
    (h1 : P1Same a z1 b z2) (h2 : P1Same b z2 c z3) : P1Same a z1 c z3 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨h1ne, hz1, rfl⟩
  · exact h2
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨h2ne, _, rfl⟩
    · exact Or.inr ⟨h1ne, hz1, rfl⟩
    · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
      exact Or.inl ⟨hac, (inv_inv z1).symm⟩

private theorem h4c2c_p1p1Same_symm {a1 b1 a2 b2 : Bool} {z w : ℂ × ℂ}
    (h : P1P1Same a1 b1 z a2 b2 w) : P1P1Same a2 b2 w a1 b1 z :=
  ⟨h4c2c_p1Same_symm h.1, h4c2c_p1Same_symm h.2⟩

private theorem h4c2c_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h1 : P1P1Same a1 b1 z1 a2 b2 z2) (h2 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 :=
  ⟨h4c2c_p1Same_trans h1.1 h2.1, h4c2c_p1Same_trans h1.2 h2.2⟩

private theorem h4c2c_p1p1Same_p1p1Coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases heq : σ.1 = τ.1
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h1 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
  · by_cases heq : σ.2 = τ.2
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h2 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩

private theorem h4c2c_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]

private lemma h4b1_p1_norm_le_one (a : Bool) (z : ℂ) :
    ∃ (a' : Bool) (z' : ℂ), P1Same a z a' z' ∧ ‖z'‖ ≤ 1 := by
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨a, z, Or.inl ⟨rfl, rfl⟩, h⟩
  · push Not at h
    have hz : z ≠ 0 := by intro hz0; subst hz0; simp at h; linarith
    refine ⟨!a, z⁻¹, Or.inr ⟨by cases a <;> decide, hz, rfl⟩, ?_⟩
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ h.le

private lemma h4b1_p1p1_norm_le_one (a b : Bool) (z : ℂ × ℂ) :
    ∃ (a' b' : Bool) (z' : ℂ × ℂ), P1P1Same a b z a' b' z' ∧ ‖z'.1‖ ≤ 1 ∧ ‖z'.2‖ ≤ 1 := by
  obtain ⟨a', z1', h1, hn1⟩ := h4b1_p1_norm_le_one a z.1
  obtain ⟨b', z2', h2, hn2⟩ := h4b1_p1_norm_le_one b z.2
  exact ⟨a', b', (z1', z2'), ⟨h1, h2⟩, hn1, hn2⟩

private def angularOverlap (σ τ : P1P1Chart) : Set (ℂ × ℂ) :=
  {z | (σ.1 ≠ τ.1 → z.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → z.2 ≠ 0)}

private lemma angularOverlap_open (σ τ : P1P1Chart) : IsOpen (angularOverlap σ τ) := by
  have hz : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  have h₁ : IsOpen {z : ℂ × ℂ | σ.1 ≠ τ.1 → z.1 ≠ 0} := by
    by_cases hh : σ.1 = τ.1
    · simp [hh]
    · have heq : {z : ℂ × ℂ | σ.1 ≠ τ.1 → z.1 ≠ 0} = Prod.fst ⁻¹' {z : ℂ | z ≠ 0} := by
        ext z
        simp [hh]
      rw [heq]
      exact hz.preimage continuous_fst
  have h₂ : IsOpen {z : ℂ × ℂ | σ.2 ≠ τ.2 → z.2 ≠ 0} := by
    by_cases hh : σ.2 = τ.2
    · simp [hh]
    · have heq : {z : ℂ × ℂ | σ.2 ≠ τ.2 → z.2 ≠ 0} = Prod.snd ⁻¹' {z : ℂ | z ≠ 0} := by
        ext z
        simp [hh]
      rw [heq]
      exact hz.preimage continuous_snd
  exact h₁.inter h₂

private lemma angularOverlap_cont (σ τ : P1P1Chart) :
    ContinuousOn (fun z : ℂ × ℂ => (![(p1p1Coord σ τ z).1, (p1p1Coord σ τ z).2] : H3ModQ))
      (angularOverlap σ τ) := by
  have h₁ : ContinuousOn (fun z : ℂ × ℂ => p1FactorCoord σ.1 τ.1 z.1) (angularOverlap σ τ) := by
    by_cases h : σ.1 = τ.1
    · simpa only [p1FactorCoord,h,ite_true] using continuous_fst.continuousOn
    · have hinv := continuous_fst.continuousOn.inv₀ (s := angularOverlap σ τ) (fun z hz => hz.1 h)
      refine hinv.congr (fun z _ => ?_)
      simp [p1FactorCoord,h,Pi.inv_apply]
  have h₂ : ContinuousOn (fun z : ℂ × ℂ => p1FactorCoord σ.2 τ.2 z.2) (angularOverlap σ τ) := by
    by_cases h : σ.2 = τ.2
    · simpa only [p1FactorCoord,h,ite_true] using continuous_snd.continuousOn
    · have hinv := continuous_snd.continuousOn.inv₀ (s := angularOverlap σ τ) (fun z hz => hz.2 h)
      refine hinv.congr (fun z _ => ?_)
      simp [p1FactorCoord,h,Pi.inv_apply]
  exact continuousOn_pi.2 (Fin.forall_fin_two.2 ⟨h₁,h₂⟩)

private theorem choose_finite_sky_parents (α : Type)
    (patch : α → P1P1Chart) (win : α → Set H3ModQ) (center : α → ℂ × ℂ)
    (hOpen : ∀ a, IsOpen (win a))
    (hCenter : ∀ a, (![ (center a).1, (center a).2] : H3ModQ) ∈ win a)
    (hAll : ∀ a b (z : ℂ × ℂ), ∃ P : α,
      P1P1Same a b z (patch P).1 (patch P).2 (center P)) :
    ∃ parents : Finset (α),
      ∀ a b (z : ℂ × ℂ), ∃ P ∈ parents, ∃ w,
        P1P1Same a b z (patch P).1 (patch P).2 w ∧
        (![w.1,w.2] : H3ModQ) ∈ win P := by
  classical
  let K : Set (ℂ × ℂ) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  let G (σ : P1P1Chart) (P : α) : Set (ℂ × ℂ) :=
    {z ∈ angularOverlap σ (patch P) |
      (![ (p1p1Coord σ (patch P) z).1, (p1p1Coord σ (patch P) z).2] : H3ModQ) ∈ win P}
  have hGo (σ : P1P1Chart) (P : α) : IsOpen (G σ P) :=
    (angularOverlap_cont σ (patch P)).isOpen_inter_preimage
      (angularOverlap_open σ (patch P)) (hOpen P)
  have hCov (σ : P1P1Chart) : K ⊆ ⋃ P, G σ P := by
    intro z _
    obtain ⟨P,hP⟩ := hAll σ.1 σ.2 z
    obtain ⟨h₁,h₂,hcoord⟩ := h4c2c_p1p1Coord_of_same hP
    refine Set.mem_iUnion.mpr ⟨P,⟨⟨h₁,h₂⟩,?_⟩⟩
    rw [show p1p1Coord σ (patch P) z = (center P) from hcoord]
    exact hCenter P
  have hFin (σ : P1P1Chart) := hK.elim_finite_subcover (G σ) (hGo σ) (hCov σ)
  choose sub hSub using hFin
  refine ⟨Finset.univ.biUnion sub,?_⟩
  intro a b z
  obtain ⟨a',b',z',hz,hn1,hn2⟩ := h4b1_p1p1_norm_le_one a b z
  have hzK : z' ∈ K :=
    ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hn1,
     by simpa only [Metric.mem_closedBall, dist_zero_right] using hn2⟩
  have hCover := hSub (a',b') hzK
  simp only [Set.mem_iUnion] at hCover
  obtain ⟨P,hP,hz'⟩ := hCover
  let w := p1p1Coord (a',b') (patch P) z'
  have hIn : P1P1Same a' b' z' (patch P).1 (patch P).2 w :=
    h4c2c_p1p1Same_p1p1Coord hz'.1.1 hz'.1.2
  exact ⟨P,Finset.mem_biUnion.mpr ⟨(a',b'),Finset.mem_univ _,hP⟩,w,
    h4c2c_p1p1Same_trans hz hIn,hz'.2⟩

private theorem h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private theorem root_value_eq_on_connected {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set E} {f : E → ℂ}
    (hV : IsPreconnected V) (hf : AnalyticOnNhd ℂ f V)
    (hLoc : ∀ p ∈ V, f =ᶠ[𝓝 p] fun _ => f p) {p0 : E} (hp0 : p0 ∈ V) :
    ∀ p ∈ V, f p = f p0 := by
  let A : Set V := {p | f p = f p0}
  have hc : Continuous (fun p : V => f p) := hf.continuousOn.domRestrict
  have hAclosed : IsClosed A := isClosed_singleton.preimage hc
  have hAopen : IsOpen A := isOpen_iff_mem_nhds.mpr fun p hp => by
    have hEq : ∀ᶠ q : V in 𝓝 p, f q = f p :=
      continuous_subtype_val.continuousAt.tendsto.eventually (hLoc p p.property)
    filter_upwards [hEq] with q hq
    exact hq.trans hp
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hV
  have hall : A = Set.univ := (show IsClopen A from ⟨hAclosed, hAopen⟩).eq_univ ⟨⟨p0, hp0⟩, rfl⟩
  intro p hp
  change (⟨p, hp⟩ : V) ∈ A
  rw [hall]
  exact Set.mem_univ _

private theorem h4c2_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]


private theorem h4c2_opModIsAnalytic_mono {d : ℤ} {B : Set H3ModQ} {W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0})
    (hsub : {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} ⊆ W2)
    (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} v := by
  let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0}
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4c2_opModToH3Set_eq]; exact h1o.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩


private lemma h4c2c_exact_cal_atlas_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩


private lemma h4c2c_exact_cal_atlas_inChart_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') a := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c2c_exact_cal_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).1


private lemma h4c2c_exact_cal_atlasCoord_diffAt {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    DifferentiableAt ℂ (fun y' => atlasCoord phi (f y') a) y := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c2c_exact_cal_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  have hcomp : DifferentiableAt ℂ (fun y' => phi j a (atlasCoord phi (f y') j)) y :=
    ((hAt.2.2.2.1 j a).differentiableAt ((hAt.2.1 j a).1.mem_nhds hj_ja)).comp y hj_diff
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).2.symm


private theorem source_slice {ι : Type} {O : IndependentOperatorTuple ι}
    {W : Set MPt} {x : MPt} (hx : x ∈ W)
    (hHol : ∀ a b, IsAtlasHolOn O.OY O.phiY (W ×ˢ Set.univ)
      (fun p : MPt × (ℂ × ℂ) => O.Q p.1 a b p.2)) :
    ∀ a b, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x a b z) := by
  intro a b z _
  obtain ⟨j, hin, hd⟩ := hHol a b (x, z) ⟨hx, trivial⟩
  have hComp : ContinuousAt (fun w : ℂ × ℂ => (x, w)) z :=
    continuousAt_const.prodMk continuousAt_id
  exact ⟨j, hComp.eventually hin, hd.comp z ((differentiableAt_const x).prodMk differentiableAt_id)⟩

private def pairQ (q : H3ModQ) : ℂ × ℂ := (q 0,q 1)
private def vecQ (q : ℂ × ℂ) : H3ModQ := ![q.1,q.2]

@[simp] private lemma pairQ_vecQ (q : ℂ × ℂ) : pairQ (vecQ q) = q := by
  rcases q with ⟨z,w⟩
  simp [pairQ,vecQ]

@[simp] private lemma vecQ_pairQ (q : H3ModQ) : vecQ (pairQ q) = q := by
  funext j
  fin_cases j <;> rfl

private lemma pairQ_analyticAt (q : H3ModQ) : AnalyticAt ℂ pairQ q :=
  ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)).analyticAt q).prod
    ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)).analyticAt q)

private lemma vecQ_analyticAt (q : ℂ × ℂ) : AnalyticAt ℂ vecQ q := by
  apply AnalyticAt.pi
  intro j
  fin_cases j
  · exact (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt q
  · exact (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt q

private theorem fixedLine_transition {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop} {x : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained)
    {a b : α} (ha : x ∈ A.X a) (hb : x ∈ A.X b)
    {i j : ι} (hi : A.index a = i) (hj : A.index b = j) :
    h1IsAngularGermLineTransitionV1 (h4SingleRootSliceLineV1 A ha hi) (h4SingleRootSliceLineV1 A hb hj) := by
  subst i
  subst j
  intro y hy
  have h : y = x := Set.mem_singleton_iff.mp hy
  subst y
  exact A.angular a b x ha hb

private theorem fixedLine_coeff {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop} {x : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained)
    {a : α} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i) :
    (h4SingleRootSliceLineV1 A hx hi).frame.line = (A.line a).frame.line := by
  subst i
  rfl

private theorem physical_at
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 O1 O2 h k) {q : H3ModQ} (hq : q ∈ P.target) :
    P.angle q ∈ P.source ∧ P.angleInv (P.angle q) = q ∧
    (pairQ (P.angle q),(1 : ℂ)) ∈ h4ModSrcAtV1 O1 O2 h 0 P.i P.j ∧
    (pairQ q,(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 P.i P.j ∧
    AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch P.i).1 (O1.modPatch P.i).2 (pairQ (P.angle q)))
      (O2.Q (h.base 0) (O2.modPatch P.j).1 (O2.modPatch P.j).2 (pairQ q)) := by
  have ⟨_,_,_,hS,hT,_,_,hχ,_⟩ := P.spec
  obtain ⟨hs,hi,hg⟩ := hχ q hq
  exact ⟨hs,hi,hS ⟨by change vecQ (pairQ (P.angle q)) ∈ P.source; rwa [vecQ_pairQ],one_ne_zero⟩,
    hT ⟨by change vecQ (pairQ q) ∈ P.target; rwa [vecQ_pairQ],one_ne_zero⟩,hg⟩

private theorem gamma_read
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hStdS : h4RootSliceStandardAtV1 Cs) (hStdT : h4RootSliceStandardAtV1 Ct)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    AnalyticOnNhd ℂ R.gamma R.window ∧
    ∀ q ∈ R.window, R.gamma q ≠ 0 ∧
      ∀ (Va Vb : Set H3ModQ), IsOpen Va → ∀ hVa : Va ⊆ R.P.source ∩ Cs.V R.s,
        IsOpen Vb → ∀ hVb : Vb ⊆ R.P.target ∩ Ct.V R.t, Set.MapsTo R.P.angle Vb Va →
        ∀ (U_s U_t : Set F1PhasePt)
          (Ls : OpModDomLiftsInto O1 0 R.P.i U_s (h1SymbolCone Va))
          (Lt : OpModDomLiftsInto O2 (h.base 0) R.P.j U_t (h1SymbolCone Vb))
          (p_s p_t : (ℂ × ℂ) × ℂ),
          p_s.1 = pairQ (R.P.angle q) → p_t.1 = pairQ q →
          ∀ (hs : p_s ∈ h1SymbolCone Va) (ht : p_t ∈ h1SymbolCone Vb)
            (v : H1SymbolSection (h1SymbolCone Va))
            (hv : opModIsAnalytic 0 (h1SymbolCone Vb) (R.P.forward v.val)),
          h1GermAngularReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index) (h.base 0) (by simp)
            p_t ⟨(hVb ht.1).2,ht.2⟩ (Quot.mk _ ⟨U_t,_,Lt,ht,⟨R.P.forward v.val,hv⟩⟩) =
          R.gamma q *
            h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index) 0 (by simp)
              p_s ⟨(hVa hs.1).2,hs.2⟩ (Quot.mk _ ⟨U_s,_,Ls,hs,v⟩) := by
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hr⟩ := R.P.spec
  have hRoot := hr (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
    (h4SingleRootSliceLineV1 Ct R.target_base R.target_index) (Set.mem_singleton _) (Set.mem_singleton _)
    (Cs.open_angle R.s) (Ct.open_angle R.t) (hStdS R.s R.source_base) (hStdT R.t R.target_base)
  have hSub : R.window ⊆ (R.P.target ∩ Ct.V R.t) ∩ R.P.angle ⁻¹' Cs.V R.s :=
    fun q hq => ⟨⟨R.in_parent hq,R.in_target hq⟩,R.in_source hq⟩
  have hCoeffS := fixedLine_coeff Cs R.source_base R.source_index
  have hCoeffT := fixedLine_coeff Ct R.target_base R.target_index
  simp only [hCoeffS,hCoeffT] at hRoot
  refine ⟨hRoot.1.mono hSub, ?_⟩
  intro q hq
  refine ⟨(hRoot.2 q (hSub hq)).1, ?_⟩
  intro Va Vb hAo hA hBo hB hm Us Ut Ls Lt ps pt hps hpt hs ht v hv
  exact (hRoot.2 q (hSub hq)).2.2 pt.2 ht.2 ps pt hps
    (Prod.ext hpt rfl) ⟨(hA hs.1).2,hs.2⟩ ⟨(hB ht.1).2,ht.2⟩ Va Vb hAo hA hBo hB hm Us Ut Ls Lt hs ht v hv

private theorem rooted_at
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
    (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt)
    (hCovS : ∀ i j q, (q,(1 : ℂ)) ∈ h4ModSrcAtV1 O1 O2 h 0 i j → rs 0 i ![q.1,q.2])
    (hCovT : ∀ i j q, (q,(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j → rt (h.base 0) j ![q.1,q.2])
    (P : H4FinitePhysicalParentV1 O1 O2 h k) {q : H3ModQ} (hq : q ∈ P.target) :
    ∃ R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct, R.P = P ∧ R.center = q := by
  obtain ⟨_,_,hs,ht,_⟩ := physical_at P hq
  have hs' : rs 0 P.i (P.angle q) := by
    have he := hCovS P.i P.j _ hs
    change rs 0 P.i (vecQ (pairQ (P.angle q))) at he
    simpa only [vecQ_pairQ] using he
  have ht' : rt (h.base 0) P.j q := by
    have he := hCovT P.i P.j _ ht
    change rt (h.base 0) P.j (vecQ (pairQ q)) at he
    simpa only [vecQ_pairQ] using he
  obtain ⟨a,ha,hx,haq⟩ := Cs.cover 0 P.i (P.angle q) hs'
  obtain ⟨b,hb,hy,hbq⟩ := Ct.cover (h.base 0) P.j q ht'
  have ⟨_,_,_,_,_,hAn,_,_⟩ := P.spec
  have hopen : IsOpen (P.target ∩ P.angle ⁻¹' Cs.V a) :=
    hAn.continuousOn.isOpen_inter_preimage Metric.isOpen_ball (Cs.open_angle a)
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (hopen.inter (Ct.open_angle b)) q ⟨⟨hq,haq⟩,hbq⟩
  exact ⟨⟨P,a,b,ha,hb,hx,hy,q,r,hr,fun z hz => (hsub hz).1.1,
    fun z hz => (hsub hz).2,fun z hz => (hsub hz).1.2⟩,rfl,rfl⟩

private theorem factor_regular
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hOsg : T_holo_osgood)
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY) (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hHol : ∀ a b, IsAtlasHolOn O1.OY O1.phiY Set.univ (O1.Q 0 a b))
    (hVsrc : ∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1.UY i)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hDiff : ∀ i j, DifferentiableOn ℂ (h.unit i j)
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i,y)) j})
    (hUnit : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i,y)) j → h.unit i j y ≠ 0)
    (hStd1 : OpIsLocallyStandardModuleAtV2 O1 0) (hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    AnalyticOnNhd ℂ R.contactFactor R.window ∧ ∀ q ∈ R.window, R.contactFactor q ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hSkyS,_⟩ := hStd1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hSkyT,_⟩ := hStd2
  have ⟨_,_,_,_,_,hAn,_,_⟩ := R.P.spec
  have hSource (q : H3ModQ) (hq : q ∈ R.window) :
      AnalyticAt ℂ R.contactFactor q ∧ R.contactFactor q ≠ 0 := by
    obtain ⟨_,_,hs,ht,_⟩ := physical_at R.P (R.in_parent hq)
    let i := R.P.i
    let j := R.P.j
    let f := fun z => O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 z
    let z := pairQ (R.P.angle q)
    let y := atlasCoord O1.phiY (f z) i
    have hy : y ∈ h.Vsrc i := hs.1.2.2.1
    have hj : AtlasInChart O2.OY (h.f (i,y)) j := hs.1.2.2.2.1
    have hi : AtlasInChart O1.OY (f z) i := hs.1.2.1
    have hHolAt : IsAtlasHolOn O2.OY O2.phiY (h.Vsrc i) (fun y' => h.f (i,y')) :=
      fun y' hy' => hf.2 (i,y') hy'
    have hVev : ∀ᶠ y' in 𝓝 y, y' ∈ h.Vsrc i := (hVsrc i).1.mem_nhds hy
    have hU : ∀ᶠ y' in 𝓝 y, y' ∈ {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i,y)) j} :=
      hVev.and (h4c2c_exact_cal_atlas_inChart_open hAt2 hHolAt hy hj)
    obtain ⟨U,hUsub,hUo,hyU⟩ := mem_nhds_iff.mp hU
    have huA : AnalyticAt ℂ (h.unit i j) y :=
      hOsg P9Pt U (h.unit i j) hUo ((hDiff i j).mono hUsub) y hyU
    have hHolS := hHol (O1.modPatch i).1 (O1.modPatch i).2
    have hfN := h4c2c_exact_cal_atlas_inChart_open hAt1 hHolS (Set.mem_univ z) hi
    obtain ⟨B,hBsub,hBo,hzB⟩ := mem_nhds_iff.mp hfN
    have hfA : AnalyticAt ℂ (fun z' => atlasCoord O1.phiY (f z') i) z := by
      apply AnalyticAt.pi
      intro m
      apply hOsg (ℂ × ℂ) B _ hBo _ z hzB
      intro w hw
      have hdiff := h4c2c_exact_cal_atlasCoord_diffAt hAt1 hHolS (Set.mem_univ w) (hBsub hw)
      exact (((ContinuousLinearMap.proj (R := ℂ) m).differentiableAt).comp w hdiff).differentiableWithinAt
    have hZA := (pairQ_analyticAt (R.P.angle q)).comp (hAn q (R.in_parent hq))
    have huf := huA.comp (f := fun w : ℂ × ℂ => atlasCoord O1.phiY (f w) i) (x := z) hfA
    have hu := huf.comp (f := fun w : H3ModQ => pairQ (R.P.angle w)) (x := q) hZA
    have hsA := hSkyS i _ hs.1.1
    have htA := hSkyT j _ ht.1.1
    exact ⟨((hu.inv (hUnit i y j hy hj)).mul (htA.1.comp (f := pairQ) (pairQ_analyticAt q))).div
      (hsA.1.comp (f := fun w : H3ModQ => pairQ (R.P.angle w)) hZA) hsA.2,
      div_ne_zero (mul_ne_zero (inv_ne_zero (hUnit i y j hy hj)) htA.2) hsA.2⟩
  exact ⟨fun q hq => (hSource q hq).1,fun q hq => (hSource q hq).2⟩
private theorem h4c2_atlasMapsTo_coord {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {Vsrc : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    (hf : IsAtlasMapOn O1 phi1 O2 phi2 Vsrc f)
    {p : ι × P9Pt} {q : κ × P9Pt} {i : ι} {j : κ}
    (hi : AtlasInChart O1 p i) (hV : atlasCoord phi1 p i ∈ Vsrc i)
    (hj : AtlasInChart O2 q j) (hm : AtlasMapsTo O1 phi1 O2 phi2 Vsrc f p q) :
    AtlasInChart O2 (f (i, atlasCoord phi1 p i)) j ∧
      atlasCoord phi2 (f (i, atlasCoord phi1 p i)) j = atlasCoord phi2 q j := by
  rcases hm with ⟨p0, hp0s, hp0V, hfp0⟩
  have hsame1 : AtlasSame O1 phi1 (i, atlasCoord phi1 p i) p0 :=
    h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4c2_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same hAt2 (h4c2_atlasSame_symm hAt2 hsame2) hj


private theorem compare_geometric_pairs
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin} {k : ι → κ → F1ZSym → F1ZSym}
    (hPhys : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi h A)
    (hAtS : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAtT : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hConS : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hConT : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hSkyS : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hSkyT : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (P Q : H4FinitePhysicalParentV1 O1 O2 h k) {u v : H3ModQ}
    (hu : u ∈ P.target) (hv : v ∈ Q.target)
    (hSame : P1P1Same (O2.modPatch P.j).1 (O2.modPatch P.j).2 (pairQ u)
      (O2.modPatch Q.j).1 (O2.modPatch Q.j).2 (pairQ v)) :
    let p1 := O1.Q 0 (O1.modPatch P.i).1 (O1.modPatch P.i).2 (pairQ (P.angle u))
    let p2 := O1.Q 0 (O1.modPatch Q.i).1 (O1.modPatch Q.i).2 (pairQ (Q.angle v))
    let p1' := O2.Q (h.base 0) (O2.modPatch P.j).1 (O2.modPatch P.j).2 (pairQ u)
    let y1 := atlasCoord O1.phiY p1 P.i
    let y2 := atlasCoord O1.phiY p2 Q.i
    let y1' := atlasCoord O2.phiY p1' P.j
    P1P1Same (O1.modPatch P.i).1 (O1.modPatch P.i).2 (pairQ (P.angle u))
      (O1.modPatch Q.i).1 (O1.modPatch Q.i).2 (pairQ (Q.angle v)) ∧
    h.unit P.i P.j y1 ≠ 0 ∧ h.unit Q.i Q.j y2 ≠ 0 ∧
    O1.cY P.i Q.i y1 ≠ 0 ∧ O2.cY P.j Q.j y1' ≠ 0 ∧
    h.unit Q.i Q.j y2 * O1.cY P.i Q.i y1 = O2.cY P.j Q.j y1' * h.unit P.i P.j y1 := by
  intro p1 p2 p1' y1 y2 y1'
  obtain ⟨_,_,_,_,_,_,hf,hfInv,hFwd,_,_,hUnit,hCoc,_⟩ := hPhys
  obtain ⟨_,_,hp1,hpt1,hG1⟩ := physical_at P hu
  obtain ⟨_,_,hp2,hpt2,hG2⟩ := physical_at Q hv
  have hTsame := hSkyT.1 _ _ _ _ _ _ hSame
  obtain ⟨a,ha,haV,haI⟩ := hFwd _ _ hG1
  obtain ⟨b,hb,hbV,hbI⟩ := hFwd _ _ hG2
  have ht' := h4c2_atlasSame_trans hAtT (h4c2_atlasSame_symm hAtT ha)
    (h4c2_atlasSame_trans hAtT hTsame hb)
  have hs' := h4c2_atlasSame_trans hAtS (h4c2_atlasSame_symm hAtS haI)
    (h4c2_atlasSame_trans hAtS (hfInv.1 a b haV hbV ht') hbI)
  have hsCoords : AtlasSame O1.OY O1.phiY (P.i,y1) (Q.i,y2) := h4c2_atlasSame_trans hAtS
    (h4c2_atlasSame_symm hAtS (show AtlasSame O1.OY O1.phiY p1 (P.i,y1) from ⟨hp1.1.2.1,rfl⟩))
    (h4c2_atlasSame_trans hAtS hs' ⟨hp2.1.2.1,rfl⟩)
  have htCoords : AtlasSame O2.OY O2.phiY (P.j,y1')
      (Q.j,atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch Q.j).1 (O2.modPatch Q.j).2 (pairQ v)) Q.j) :=
    h4c2_atlasSame_trans hAtT
    (h4c2_atlasSame_symm hAtT (show AtlasSame O2.OY O2.phiY p1' (P.j,y1') from ⟨hpt1.1.2.1,rfl⟩))
    (h4c2_atlasSame_trans hAtT hTsame ⟨hpt2.1.2.1,rfl⟩)
  have hm1 := h4c2_atlasMapsTo_coord hAtS hAtT hf hp1.1.2.1 hp1.1.2.2.1 hpt1.1.2.1 hG1
  have hm2 := h4c2_atlasMapsTo_coord hAtS hAtT hf hp2.1.2.1 hp2.1.2.2.1 hpt2.1.2.1 hG2
  have hc := (hCoc P.i Q.i P.j Q.j y1 y2 hp1.1.2.2.1 hp2.1.2.2.1 hsCoords hm1.1 hm2.1).1
  have hCoord : atlasCoord O2.phiY (h.f (P.i,y1)) P.j = y1' := hm1.2
  change h.unit Q.i Q.j y2 * O1.cY P.i Q.i y1 =
    O2.cY P.j Q.j (atlasCoord O2.phiY (h.f (P.i,y1)) P.j) * h.unit P.i P.j y1 at hc
  rw [hCoord] at hc
  have hcs : O1.cY P.i Q.i y1 ≠ 0 := by
    have hmul := hConS.1.2.2 P.i Q.i P.i y1 hsCoords.1 (hAtS.2.2.2.2.1 _ _ hsCoords.1)
    rw [hConS.1.2.1 _ _ ((hAtS.2.1 _ _).2 hsCoords.1)] at hmul
    intro hz
    rw [hz,mul_zero] at hmul
    exact zero_ne_one hmul
  have hct : O2.cY P.j Q.j y1' ≠ 0 := by
    have hmul := hConT.1.2.2 P.j Q.j P.j y1' htCoords.1 (hAtT.2.2.2.2.1 _ _ htCoords.1)
    rw [hConT.1.2.1 _ _ ((hAtT.2.1 _ _).2 htCoords.1)] at hmul
    intro hz
    rw [hz,mul_zero] at hmul
    exact zero_ne_one hmul
  exact ⟨hSkyS.2.1.1 _ _ _ _ _ _ hs',
    (hUnit _ _ _ hp1.1.2.2.1 hm1.1).1,
    (hUnit _ _ _ hp2.1.2.2.1 hm2.1).1,hcs,hct,hc⟩

private def moveQ (a b : P1P1Chart) (q : H3ModQ) : H3ModQ :=
  vecQ (p1p1Coord a b (pairQ q))

private lemma moveQ_of_same {a b : P1P1Chart} {u v : H3ModQ}
    (he : P1P1Same a.1 a.2 (pairQ u) b.1 b.2 (pairQ v)) :
    moveQ a b u = v := by
  unfold moveQ
  rw [(h4c2c_p1p1Coord_of_same he).2.2,vecQ_pairQ]

private structure CommonRootWindows
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (P Q : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) (T : F1ZSym) (u v : H3ModQ) where
  Bs1 : Set H3ModQ
  Bs2 : Set H3ModQ
  Bt1 : Set H3ModQ
  Bt2 : Set H3ModQ
  Us1 : Set F1PhasePt
  Us2 : Set F1PhasePt
  Ut1 : Set F1PhasePt
  Ut2 : Set F1PhasePt
  openBs1 : IsOpen Bs1
  openBs2 : IsOpen Bs2
  openBt : IsOpen Bt1
  openBt2 : IsOpen Bt2
  Ls1 : OpModDomLiftsInto O1 0 P.P.i Us1 (h1SymbolCone Bs1)
  Ls2 : OpModDomLiftsInto O1 0 Q.P.i Us2 (h1SymbolCone Bs2)
  Lt1 : OpModDomLiftsInto O2 (h.base 0) P.P.j Ut1 (h1SymbolCone Bt1)
  Lt2 : OpModDomLiftsInto O2 (h.base 0) Q.P.j Ut2 (h1SymbolCone Bt2)
  in_s1 : (pairQ (P.P.angle u),(1 : ℂ)) ∈ h1SymbolCone Bs1
  in_s2 : (pairQ (Q.P.angle v),(1 : ℂ)) ∈ h1SymbolCone Bs2
  in_t1 : (pairQ u,(1 : ℂ)) ∈ h1SymbolCone Bt1
  in_t2 : (pairQ v,(1 : ℂ)) ∈ h1SymbolCone Bt2
  sub_s1 : Bs1 ⊆ P.P.source
  sub_s2 : Bs2 ⊆ Q.P.source
  sub_t1 : Bt1 ⊆ P.window
  sub_t2 : Bt2 ⊆ Q.window
  ov_s : OpModOvPair O1 0 P.P.i Q.P.i (h1SymbolCone Bs2) (h1SymbolCone Bs1)
  ov_t : OpModOvPair O2 (h.base 0) P.P.j Q.P.j (h1SymbolCone Bt2) (h1SymbolCone Bt1)
  map1 : Set.MapsTo P.P.angle Bt1 Bs1
  mapInv1 : Set.MapsTo P.P.angleInv Bs1 Bt1
  map2 : Set.MapsTo Q.P.angle Bt2 Bs2
  mapInv2 : Set.MapsTo Q.P.angleInv Bs2 Bt2
  unitAn : f1ZIsAnalytic 0 Ut1 T
  c : ℂ
  ratio_ne : c ≠ 0
  ratio_read : ∀ q ∈ Bt1, P.eta q = c * Q.eta (moveQ (O2.modPatch P.P.j) (O2.modPatch Q.P.j) q)
  scaled : ∀ q ∈ Bt1, ∀ d m, opModIsAnalytic d (h1SymbolCone Bs2) m →
    let ρ := O2.coneFrame (h.base 0) / O1.coneFrame 0
    opModEqOn (h1SymbolCone Bt1)
      (opModSmul (ρ / P.eta q) (P.P.forward (O1.tauMod 0 P.P.i Q.P.i m)))
      (O2.modAct (h.base 0) P.P.j T (O2.tauMod (h.base 0) P.P.j Q.P.j
        (opModSmul (ρ / Q.eta (moveQ (O2.modPatch P.P.j) (O2.modPatch Q.P.j) q)) (Q.P.forward m))))

private theorem angular_read_smul
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {X : Set MPt} {V : Set H3ModQ} {iso : MPt → OpModSec → OpModSec}
    (P : H1SlitProjectiveGermLineV1 (fun _ => O) id i X V iso) (hx : x ∈ X)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (L : OpModDomLiftsInto O x i U W) (hw : p ∈ W) (hW : W ⊆ h1SymbolCone V)
    (a : ℂ) (v : H1SymbolSection W)
    (ha : opModPrincipal 0 (iso x (opModSmul a v.val)) p.1 p.2 =
      a * opModPrincipal 0 (iso x v.val) p.1 p.2) :
    h1GermAngularReadV1 P x hx p hp
      (Quot.mk _ ⟨U,W,L,hw,⟨opModSmul a v.val, h4c2_opModIsAnalytic_smul a v.property⟩⟩) =
      a * h1GermAngularReadV1 P x hx p hp (Quot.mk _ ⟨U,W,L,hw,v⟩) := by
  unfold h1GermAngularReadV1
  rw [P.model_reads x hx p hp _ hW, P.model_reads x hx p hp _ hW, ha]
  rw [← smul_eq_mul a _, map_smul, smul_eq_mul]

private theorem comparison_reads_mark
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hStdS : h4RootSliceStandardAtV1 Cs) (hStdT : h4RootSliceStandardAtV1 Ct)
    (hModS : OpIsLocallyStandardModuleAtV2 O1 0)
    (hFlatS : f1IsConeLocalSystemIso (O1.coneLocSys 0) f1TrivialConeLocalSystem (Cs.flat 0))
    (href : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false,false),false))
    (hcS : O1.coneFrame 0 ≠ 0)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    (heta : ∀ q ∈ R.window, R.eta q ≠ 0 ∧ R.eta q = R.eta R.center) :
    h4SliceWindowSlitMarkComparisonV1 R := by
  intro q hq Vs Vt hVoS hVs hVoT hVt hMap Us Ut Ls Lt Is It zs zt hzs _
    ps pt hps hpt hs ht v hv f hs' ht' source νs νt ks kt y
  let a := (O2.coneFrame (h.base 0) / O1.coneFrame 0) / R.eta R.center
  let ρ := O2.coneFrame (h.base 0) / O1.coneFrame 0
  have hlin := (hStdT R.t R.target_base Vt hVoT (fun _ hz => (hVt hz).2)).2
  have hf := h4c2_opModIsAnalytic_smul a hv
  have hγ := (gamma_read hStdS hStdT R).2 q hq
  have hRaw := hγ.2 Vs Vt hVoS hVs hVoT hVt hMap Us Ut Ls Lt ps pt hps hpt hs ht v hv
  have hFactor : R.contactFactor q ≠ 0 := fun hz =>
    (heta q hq).1 (by simp [H4RootedPhysicalSliceWindowV1.eta,hz])
  have hCoeff : a * R.gamma q = ρ * R.contactFactor q := by
    dsimp only [a]
    rw [← (heta q hq).2]
    change (ρ / (R.gamma q / R.contactFactor q)) * R.gamma q = ρ * R.contactFactor q
    field_simp [hγ.1,hFactor]
  refine ⟨hf,?_⟩
  intro target
  have he : target * νs = ρ * R.contactFactor q * source * νt := by
    dsimp only [target,source,h1GermSlitReadV1]
    have hscale := angular_read_smul (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
      (Set.mem_singleton _) pt ht' Lt ht (fun _ hz => ⟨(hVt hz.1).2,hz.2⟩)
      a ⟨R.P.forward v.val,hv⟩ (hlin a _ hv 0 pt ht)
    rw [hscale,hRaw]
    calc
      _ = (a * R.gamma q) * source * νt := by dsimp only [source,h1GermSlitReadV1]; ring
      _ = _ := by simp only [hCoeff,source,h1GermSlitReadV1]
  refine ⟨he,?_⟩
  intro hMark
  have hνs : νs ≠ 0 := div_ne_zero (hFlatS.2.1 Is zs hzs) (hFlatS.2.1 _ _ href)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hFrameS,_⟩ := hModS
  have hks : ks ≠ 0 := (hFrameS R.P.i ps (Ls.2.2.2.2.2.1 hs)).2
  apply mul_right_cancel₀ hνs
  rw [he,hMark]
  have hb : R.contactFactor q = (h.unit R.P.i R.P.j y)⁻¹ * kt / ks := by
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor,ks,kt,y,hps,hpt]
  rw [hb]
  dsimp only [ρ]
  field_simp [hcS,hks]

private theorem scaled_physical_parent_inverse
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 O1 O2 h k) {c : ℂ} (hc : c ≠ 0)
    {Vs Vt : Set H3ModQ} (hSo : IsOpen Vs) (hSs : Vs ⊆ P.source)
    (hTo : IsOpen Vt) (hTs : Vt ⊆ P.target) (hMap : Set.MapsTo P.angle Vt Vs)
    (hInv : Set.MapsTo P.angleInv Vs Vt) :
    let Ws := h1SymbolCone Vs
    let Wt := h1SymbolCone Vt
    let F : OpModSec → OpModSec := fun v => opModSmul c (P.forward v)
    let G : OpModSec → OpModSec := fun w => opModSmul c⁻¹ (P.reverse w)
    (∀ d v, opModIsAnalytic d Ws v →
      opModIsAnalytic d Wt (F v) ∧ opModEqOn Ws (G (F v)) v) ∧
    (∀ d w, opModIsAnalytic d Wt w →
      opModIsAnalytic d Ws (G w) ∧ opModEqOn Wt (F (G w)) w) := by
  intro Ws Wt F G
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hFP,hRP,hPair,_,_,_⟩ := P.spec
  have hF := hFP Vs Vt hSo hSs hTo hTs hMap
  have hG := hRP Vs Vt hSo hSs hTo hTs hInv
  have hFG := hPair Vs Vt hSo hSs hTo hTs hMap hInv
  constructor
  · intro d v hv
    have hAn := hF.2.2.2.1 d v hv
    refine ⟨h4c2_opModIsAnalytic_smul c hAn, ?_⟩
    intro l p hp
    change c⁻¹ * P.reverse (opModSmul c (P.forward v)) l p.1 p.2 = v l p.1 p.2
    rw [hG.2.2.1 d c (P.forward v) hAn l p hp]
    change c⁻¹ * (c * P.reverse (P.forward v) l p.1 p.2) = v l p.1 p.2
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact hFG.1 d v hv l p hp
  · intro d w hw
    have hAn := hG.2.2.2 d w hw
    refine ⟨h4c2_opModIsAnalytic_smul c⁻¹ hAn, ?_⟩
    intro l p hp
    change c * P.forward (opModSmul c⁻¹ (P.reverse w)) l p.1 p.2 = w l p.1 p.2
    rw [hF.2.2.1 d c⁻¹ (P.reverse w) hAn l p hp]
    change c * (c⁻¹ * P.forward (P.reverse w) l p.1 p.2) = w l p.1 p.2
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    exact hFG.2 d w hw l p hp

private theorem h4c2_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) : opModIsAnalytic d W v2 := by
  have hEqH3 : ∀ r, ∀ qt ∈ opModToH3Set W,
      h3ModPiece (opModToH3Form d v2) r qt = h3ModPiece (opModToH3Form d v1) r qt :=
    fun r qt hqt => (heq (d - r) _ hqt).symm
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hv1.1 k hk pt hpt,
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hv1.2.1.mem_nhds hqt,
          fun z hz => (hEqH3 r z hz).symm⟩),
      fun qt hqt c hc => by
        rw [hEqH3 r _ (hv1.2.2.1 qt hqt c hc), hEqH3 r qt hqt]
        exact (hv1.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv1.2.2.2.2.2 K hKc hKW
      exact ⟨M, A, hM, hA, fun r qt hqt => by
        change ‖h3ModPiece (opModToH3Form d v2) r qt‖ ≤ _
        rw [hEqH3 r qt (hKW hqt)]; exact hbd r qt hqt⟩⟩

private theorem diagonalModuleInclude {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U V : Set ((ℂ × ℂ) × ℂ)}
    (h : OpModOvPair O x i i U V) : V ⊆ U := by
  intro p hp
  simpa [p1p1Coord, p1FactorCoord] using h.2.2.2.2.2.2 p hp

private theorem diagonalModuleCondition {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U V : Set ((ℂ × ℂ) × ℂ)}
    (h : OpModOvPair O x i i U V) : OpModOvPair O x i i U U := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.1,h.2.1,h.2.2.1,?_⟩
  intro p hp
  simpa [p1p1Coord, p1FactorCoord] using hp

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem angularSubsetOfCone {A B : Set H3ModQ}
    (h : h1SymbolCone A ⊆ h1SymbolCone B) : A ⊆ B := by
  intro q hq
  have ha : (pairQ q,(1 : ℂ)) ∈ h1SymbolCone A :=
    ⟨by change vecQ (pairQ q) ∈ A; rwa [vecQ_pairQ],one_ne_zero⟩
  have hb : vecQ (pairQ q) ∈ B := (h ha).1
  rwa [vecQ_pairQ] at hb

private theorem moduleAnalyticOnSmallCone {d : ℤ} {A B : Set H3ModQ} {m : OpModSec}
    (ho : IsOpen A) (h : A ⊆ B) (hm : opModIsAnalytic d (h1SymbolCone B) m) :
    opModIsAnalytic d (h1SymbolCone A) m :=
  h4c2_opModIsAnalytic_mono (B := A) (W2 := h1SymbolCone B) (h4c2_isOpen_opCone ho)
    (fun _ hq => ⟨h hq.1,hq.2⟩) hm


/-- On a repeated comparison chart pair, the two original diagonal module
transitions can be removed from the common-window descent equation. -/
private theorem forgetDiagonalModuleTransitions
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {x : MPt} {i : ι} {j : κ}
    {A1 A2 B1 B2 : Set H3ModQ} {U : Set F1PhasePt} {T : F1ZSym}
    {F K : OpModSec → OpModSec}
    (hStd1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (hStd2 : OpIsLocallyStandardModuleAtV2 O2 x)
    (hA1o : IsOpen A1) (hB1o : IsOpen B1)
    (hOvS : OpModOvPair O1 0 i i (h1SymbolCone A2) (h1SymbolCone A1))
    (hOvT : OpModOvPair O2 x j j (h1SymbolCone B2) (h1SymbolCone B1))
    (hL : OpModDomLiftsInto O2 x j U (h1SymbolCone B1)) (hT : f1ZIsAnalytic 0 U T)
    (hCongr : ∀ d u v, opModIsAnalytic d (h1SymbolCone A1) u →
      opModIsAnalytic d (h1SymbolCone A1) v →
      opModEqOn (h1SymbolCone A1) u v → opModEqOn (h1SymbolCone B1) (F u) (F v))
    (hAn : ∀ d v, opModIsAnalytic d (h1SymbolCone A2) v → opModIsAnalytic d (h1SymbolCone B2) (K v))
    (hSquare : ∀ d v, opModIsAnalytic d (h1SymbolCone A2) v →
      opModEqOn (h1SymbolCone B1) (F (O1.tauMod 0 i i v))
        (O2.modAct x j T (O2.tauMod x j j (K v)))) :
    ∀ d v, opModIsAnalytic d (h1SymbolCone A2) v →
      opModEqOn (h1SymbolCone B1) (F v) (O2.modAct x j T (K v)) := by
  have hSa := diagonalModuleInclude hOvS
  have hTa := diagonalModuleInclude hOvT
  have hAS := angularSubsetOfCone hSa
  have hBT := angularSubsetOfCone hTa
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTauBasics1,_,_,hTauId1,_⟩ := hStd1
  obtain ⟨_,_,_,_,hAct2,_,_,_,_,_,_,_,_,_,hTauBasics2,_,_,hTauId2,_⟩ := hStd2
  intro d v hv
  have hVs : opModIsAnalytic d (h1SymbolCone A1) v :=
    moduleAnalyticOnSmallCone hA1o hAS hv
  have hSd := hTauId1 i _ d v (diagonalModuleCondition hOvS) hv
  have hKAn := hAn d v hv
  have hKt : opModIsAnalytic d (h1SymbolCone B1) (K v) :=
    moduleAnalyticOnSmallCone hB1o hBT hKAn
  have hTd := hTauId2 j _ d (K v) (diagonalModuleCondition hOvT) hKAn
  have hTausAn := (hTauBasics1 i i _ _ hOvS).2.2.2 d v hv
  have hTautAn := (hTauBasics2 j j _ _ hOvT).2.2.2 d (K v) hKAn
  have hFx := hCongr d _ _ hTausAn hVs (fun l p hp => hSd l p (hSa hp))
  have hAx := hAct2 j U (h1SymbolCone B1) 0 d T T _ (K v) hL hT hT hTautAn hKt
    (fun _ _ _ => rfl) (fun l p hp => hTd l p (hTa hp))
  intro l p hp
  exact (hFx l p hp).symm.trans ((hSquare d v hv l p hp).trans (hAx l p hp))

theorem S_h_4c2c_fixed_slice_designated_root_gluing_v1_v1
    (hFinite : T_h_4c2c_all_designated_physical_hom_parents_v1)
    (hFour : T_h_4c2b_slit_angular_four_window_v1)
    (hLog : T_h_1_root_square_log_descent_v1)
    (hOsg : T_holo_osgood) :
    T_h_4c2c_fixed_slice_designated_root_gluing_v1 := by
  classical
  intro Lam ι κ α β _ _ O1 O2 rho E phi psi h A k hO1 hO2 hPhys hk hBase hGraph
    hLoc1 hLoc2 hGuard1 hGuard2 T hT rs rt Cs Ct hStdS hStdT hRetS hRetT hRefS hRefT
  obtain ⟨allPairs,parents,hCov,hOverlap⟩ := hFinite O1 O2 h A k hO1 hO2 hPhys hk hBase hGraph
    hLoc1 hLoc2 hGuard1 hGuard2 T hT
  let R := H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct
  let patch (P : R) := O2.modPatch P.P.j
  let cv := h.base 0
  let ρ := O2.coneFrame cv / O1.coneFrame 0
  have hAll (a b : Bool) (z : ℂ × ℂ) : ∃ P : R, P1P1Same a b z (patch P).1 (patch P).2 (pairQ P.center) := by
    obtain ⟨P,_,w,hw,hwp⟩ := hCov a b z
    obtain ⟨P',he,hr⟩ := rooted_at Cs Ct hRetS hRetT P hwp
    refine ⟨P', ?_⟩
    change P1P1Same a b z (O2.modPatch P'.P.j).1 (O2.modPatch P'.P.j).2 (pairQ P'.center)
    rw [he,hr]
    change P1P1Same a b z (O2.modPatch P.j).1 (O2.modPatch P.j).2 (pairQ (vecQ w))
    rwa [pairQ_vecQ]
  have hCenter (P : R) : P.center ∈ P.window := Metric.mem_ball_self P.positive_radius
  obtain ⟨cover,hCovered⟩ := choose_finite_sky_parents R patch (fun P => P.window) (fun P => pairQ P.center)
    (fun _ => Metric.isOpen_ball) (fun P => by change vecQ (pairQ P.center) ∈ P.window; rw [vecQ_pairQ]; exact hCenter P) hAll
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCalS,_,_⟩ := hO1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hCalT,_,_⟩ := hO2
  have hAtS := hCalS.1.1
  have hAtT := hCalT.1.1
  have hConS := hCalS.1.2.1
  have hConT := hCalT.1.2.1
  obtain ⟨Xs,hXs,_,hHolS,hLocS⟩ := hLoc1
  obtain ⟨Xt,hXt,_,_,hLocT⟩ := hLoc2
  have h0S := mem_of_mem_nhds hXs
  obtain ⟨hSkyS,_,hModS⟩ := hLocS 0 h0S
  obtain ⟨hSkyT,_,hModT⟩ := hLocT cv (mem_of_mem_nhds hXt)
  have hPhys' := hPhys
  obtain ⟨_,_,_,_,hVs,_,hf,_,_,_,hDiff,hUnit,_,_⟩ := hPhys'
  have hRegP : ∀ P : R, AnalyticOnNhd ℂ P.eta P.window ∧ ∀ q ∈ P.window, P.eta q ≠ 0 := by
    intro P
    have hh := gamma_read hStdS hStdT P
    have hb := factor_regular hOsg hAtS hAtT (source_slice h0S hHolS) hVs.1 hf (fun i j => (hDiff i j).1)
      (fun i y j hy hj => (hUnit i y j hy hj).1) hModS hModT P
    exact ⟨hh.1.div hb.1 hb.2, fun q hq => div_ne_zero (hh.2 q hq).1 (hb.2 q hq)⟩
  obtain ⟨P₀,_⟩ := hAll false false 0
  have hFlatS := Cs.flat_iso 0 ⟨P₀.s,P₀.source_base⟩
  have hFlatT := Ct.flat_iso cv ⟨P₀.t,P₀.target_base⟩
  have href : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false,false),false) := by
    norm_num [f1SkyConeSlitDom, f1SkyConeSet, f1CalibratedConePt, f1SkyConeSlot, f1SlitPlane]
  have hcfS : O1.coneFrame 0 ≠ 0 := by
    rw [← hRefS]
    exact hFlatS.2.1 _ _ href
  have hcfT : O2.coneFrame cv ≠ 0 := by
    rw [show cv = h.base 0 from rfl, ← hRefT]
    exact hFlatT.2.1 _ _ href
  have hCommon (P Q : R) (u v : H3ModQ) (hu : u ∈ P.window) (hv : v ∈ Q.window)
      (hsame : P1P1Same (patch P).1 (patch P).2 (pairQ u) (patch Q).1 (patch Q).2 (pairQ v)) :
      ∀ (N_s N_t : Set H3ModQ), IsOpen N_s → IsOpen N_t → Q.P.angle v ∈ N_s → u ∈ N_t →
      ∃ Z : CommonRootWindows P Q (T P.P.i Q.P.i P.P.j Q.P.j) u v,
        Z.Bs2 ⊆ N_s ∧ Z.Bt1 ⊆ N_t := by
    intro N_s N_t hNs hNt hNs0 hNt0
    let N := ((Q.P.source ∩ Q.P.angleInv ⁻¹' Q.window) ∩ Cs.V Q.s) ∩ N_s
    let M := P.window ∩ N_t
    have ⟨_,hQso,_,_,_,_,hQi,hQc,_,_,_,_,_,_,_,_,_,_,_,hFQ,_,_,_,_,_⟩ := Q.P.spec
    have ⟨_,_,_,_,_,_,_,_,hPcI,_,_,_,_,_,_,_,_,_,_,hFP,_,_,_,_,_⟩ := P.P.spec
    have hN : IsOpen N := ((hQi.continuousOn.isOpen_inter_preimage hQso Metric.isOpen_ball).inter (Cs.open_angle Q.s)).inter hNs
    have hN0 : Q.P.angle v ∈ N :=
      ⟨⟨⟨(hQc v (Q.in_parent hv)).1, by change Q.P.angleInv (Q.P.angle v) ∈ Q.window; rwa [(hQc v (Q.in_parent hv)).2.1]⟩,
        Q.in_source hv⟩, hNs0⟩
    obtain ⟨Bs1,Bs2,Bt1,Bt2,Us1,Us2,Ut1,Ut2,hBso1,hBso2,hBto1,hBto2,Ls1,Ls2,Lt1,Lt2,
      hs1,hs2,ht1,ht2,hsubS1,hsubS2,hsubT1,hsubT2,hOvS,hOvT,hMap1,hMapI1,hMap2,hMapI2,hTA,hTU,c,hc,hRatio,_⟩ :=
      hOverlap P.P Q.P u (P.in_parent hu) v (Q.in_parent hv) hsame
        N M hN (Metric.isOpen_ball.inter hNt) hN0 ⟨hu,hNt0⟩
    let WS1 := h1SymbolCone Bs1
    let WS2 := h1SymbolCone Bs2
    let WT1 := h1SymbolCone Bt1
    let WT2 := h1SymbolCone Bt2
    have hsubP : Bt1 ⊆ P.window := fun q hq => (hsubT1 hq).2.1
    have hsubQ : Bt2 ⊆ Q.window := by
      intro q hq
      have hh := (hsubS2 (hMap2 hq)).2.1.1.2
      change Q.P.angleInv (Q.P.angle q) ∈ Q.window at hh
      rw [(hQc q (hsubT2 hq)).2.1] at hh
      exact hh
    have hsubA1 : Bs1 ⊆ Cs.V P.s := by
      intro q hq
      have hh := P.in_source (hsubP (hMapI1 hq))
      rw [(hPcI q (hsubS1 hq)).2] at hh
      exact hh
    have hsubA2 : Bs2 ⊆ Cs.V Q.s := fun _ hq => (hsubS2 hq).2.1.2
    have hsubB1 : Bt1 ⊆ Ct.V P.t := hsubP.trans P.in_target
    have hsubB2 : Bt2 ⊆ Ct.V Q.t := hsubQ.trans Q.in_target
    have hFan1 := (hFP Bs1 Bt1 hBso1 hsubS1 hBto1 (fun _ hq => (hsubT1 hq).1) hMap1).2.2.2.1
    have hFan2 := (hFQ Bs2 Bt2 hBso2 (fun _ hq => (hsubS2 hq).1) hBto2 hsubT2 hMap2).2.2.2.1
    have hvcoord : moveQ (patch P) (patch Q) u = v := moveQ_of_same hsame
    have ht2' : (pairQ v,(1 : ℂ)) ∈ WT2 := by
      rw [← hvcoord]
      unfold moveQ
      rw [pairQ_vecQ]
      exact ht2
    have hAt (q : H3ModQ) (hq : q ∈ Bt1) :
        P.eta q = c * Q.eta (moveQ (patch P) (patch Q) q) ∧
        ∀ d m, opModIsAnalytic d WS2 m →
          opModEqOn WT1 (opModSmul (ρ / P.eta q) (P.P.forward (O1.tauMod 0 P.P.i Q.P.i m)))
            (O2.modAct cv P.P.j (T P.P.i Q.P.i P.P.j Q.P.j)
              (O2.tauMod cv P.P.j Q.P.j
                (opModSmul (ρ / Q.eta (moveQ (patch P) (patch Q) q)) (Q.P.forward m)))) := by
      let q' := moveQ (patch P) (patch Q) q
      let pt1 := (pairQ q,(1 : ℂ))
      let pt2 := (pairQ q',(1 : ℂ))
      let ps1 := (pairQ (P.P.angle q),(1 : ℂ))
      let ps2 := (pairQ (Q.P.angle q'),(1 : ℂ))
      have ht₁ : pt1 ∈ WT1 := ⟨by change vecQ (pairQ q) ∈ Bt1; rw [vecQ_pairQ]; exact hq,one_ne_zero⟩
      have hOvt := hOvT.2.2.2.2.2.1 ht₁
      have hSame : P1P1Same (patch P).1 (patch P).2 (pairQ q) (patch Q).1 (patch Q).2 (pairQ q') := by
        dsimp only [q',moveQ]
        rw [pairQ_vecQ]
        exact h4c2c_p1p1Same_p1p1Coord (hOvt.2.1) (hOvt.2.2.1)
      have ht₂ : pt2 ∈ WT2 := by
        unfold pt2 q' moveQ
        rw [pairQ_vecQ]
        exact hOvT.2.2.2.2.2.2 pt1 ht₁
      have hv' : q' ∈ Bt2 := by
        have he : vecQ (pairQ q') ∈ Bt2 := ht₂.1
        rwa [vecQ_pairQ] at he
      have hs₁ : ps1 ∈ WS1 := ⟨by change vecQ (pairQ (P.P.angle q)) ∈ Bs1; rw [vecQ_pairQ]; exact hMap1 hq,one_ne_zero⟩
      have hs₂ : ps2 ∈ WS2 := ⟨by change vecQ (pairQ (Q.P.angle q')) ∈ Bs2; rw [vecQ_pairQ]; exact hMap2 hv',one_ne_zero⟩
      obtain ⟨hSS,hu1,hu2,hcs,hct,hContact⟩ := compare_geometric_pairs hPhys hAtS hAtT hConS hConT hSkyS hSkyT
        P.P Q.P (P.in_parent (hsubP hq)) (Q.in_parent (hsubQ hv')) hSame
      let g := Q.P.iso1Inv opModGen0
      have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hGen,_⟩ := Q.P.spec
      have hgen : opModIsAnalytic 0 WS2 g :=
        h4c2_opModIsAnalytic_mono (B := Bs2) (W2 := h1SymbolCone Q.P.source) Ls2.2.2.2.1 (fun _ hz => ⟨(hsubS2 hz.1).1,hz.2⟩) hGen.1
      have hg1 := (gamma_read hStdS hStdT P).2 q (hsubP hq)
      have hg2 := (gamma_read hStdS hStdT Q).2 q' (hsubQ hv')
      let m := opModPrincipal 0 (Cs.standard Q.s 0 g) ps2.1 ps2.2
      have hm : m ≠ 0 := by
        intro hm
        have h0 : opModPrincipal 0 (Cs.standard Q.s 0 (Q.P.iso1Inv opModGen0)) (pairQ (Q.P.angle q')) 1 = 0 := hm
        apply hg2.1
        unfold H4RootedPhysicalSliceWindowV1.gamma
        dsimp only
        rw [show opModPrincipal 0 (Cs.standard Q.s 0 (Q.P.iso1Inv opModGen0))
          (Q.P.angle q' 0,Q.P.angle q' 1) 1 = 0 from h0, mul_zero, div_zero]
      let e : H1SymbolSection WS2 := ⟨opModSmul m⁻¹ g,h4c2_opModIsAnalytic_smul m⁻¹ hgen⟩
      have hLinS2 := (hStdS Q.s Q.source_base Bs2 hBso2 hsubA2).2
      have hLinT1 := (hStdT P.t P.target_base Bt1 hBto1 hsubB1).2
      have hLinT2 := (hStdT Q.t Q.target_base Bt2 hBto2 hsubB2).2
      have he : opModPrincipal 0 (Cs.standard Q.s 0 e.val) ps2.1 ps2.2 = 1 :=
        (hLinS2 m⁻¹ g hgen 0 ps2 hs₂).trans (inv_mul_cancel₀ hm)
      have hW := hFour 0
        (h4SingleRootSliceLineV1 Cs P.source_base P.source_index) (h4SingleRootSliceLineV1 Cs Q.source_base Q.source_index)
        (h4SingleRootSliceLineV1 Ct P.target_base P.target_index) (h4SingleRootSliceLineV1 Ct Q.target_base Q.target_index)
        (Set.mem_singleton _) (Set.mem_singleton _) P.P.forward Q.P.forward (T P.P.i Q.P.i P.P.j Q.P.j)
        c (P.gamma q) (Q.gamma q')
        (fixedLine_transition Cs P.source_base Q.source_base P.source_index Q.source_index)
        (fixedLine_transition Ct P.target_base Q.target_base P.target_index Q.target_index)
        hModS hModT hc hg1.1 hg2.1 hcfS hcfT
        Bs1 Bs2 Bt1 Bt2 hBso1 hsubA1 hBso2 hsubA2 hBto1 hsubB1 hBto2 hsubB2
        Us1 Us2 Ut1 Ut2 Ls1 Ls2 Lt1 Lt2 hOvS hOvT ps1 ps2 pt1 pt2 hs₁ hs₂ ht₁ ht₂
        (h4c2c_p1p1Coord_of_same hSS).2.2 (h4c2c_p1p1Coord_of_same hSame).2.2
        hu1 hu2 hcs hct hContact hTA (hTU.2 _ (Lt1.2.2.2.2.2.2 pt1 ht₁).2)
        (hg1.2 Bs1 Bt1 hBso1 (fun _ hz => ⟨hsubS1 hz,hsubA1 hz⟩) hBto1
          (fun _ hz => ⟨(hsubT1 hz).1,hsubB1 hz⟩) hMap1 Us1 Ut1 Ls1 Lt1 ps1 pt1 rfl rfl hs₁ ht₁)
        (hg2.2 Bs2 Bt2 hBso2 (fun _ hz => ⟨(hsubS2 hz).1,hsubA2 hz⟩) hBto2
          (fun _ hz => ⟨hsubT2 hz,hsubB2 hz⟩) hMap2 Us2 Ut2 Ls2 Lt2 ps2 pt2 rfl rfl hs₂ ht₂)
        hFan1 hFan2 hRatio
        (fun a v => hLinS2 a v.val v.property 0 ps2 hs₂)
        (fun a v => hLinT1 a v.val v.property 0 pt1 ht₁)
        (fun a v => hLinT2 a v.val v.property 0 pt2 ht₂) e he
      exact ⟨hW.2.2.2.1,hW.2.2.2.2.1⟩
    exact ⟨⟨Bs1,Bs2,Bt1,Bt2,Us1,Us2,Ut1,Ut2,hBso1,hBso2,hBto1,hBto2,Ls1,Ls2,Lt1,Lt2,hs1,hs2,ht1,ht2',
      hsubS1,fun _ z => (hsubS2 z).1,hsubP,hsubQ,hOvS,hOvT,hMap1,hMapI1,hMap2,hMapI2,hTA,c,hc,fun q hq => (hAt q hq).1,fun q hq => (hAt q hq).2⟩,
      fun _ hq => (hsubS2 hq).2.2,fun _ hq => (hsubT1 hq).2.2⟩
  let V := fun P : R => vecQ ⁻¹' P.window
  let η := fun P : R => P.eta ∘ vecQ
  have hvOpen : ∀ P : R, IsOpen (V P) :=
    fun P => Metric.isOpen_ball.preimage (continuous_iff_continuousAt.mpr (fun q => (vecQ_analyticAt q).continuousAt))
  have hvAn : ∀ P : R, AnalyticOnNhd ℂ (η P) (V P) :=
    fun P q hq => ((hRegP P).1 (vecQ q) hq).comp (vecQ_analyticAt q)
  have hvNe : ∀ P : R, ∀ p ∈ V P, η P p ≠ 0 := fun P q hq => (hRegP P).2 (vecQ q) hq
  have hCovV (σ : P1P1Chart) (q : ℂ × ℂ) : ∃ P : R,
      (σ.1 ≠ (patch P).1 → q.1 ≠ 0) ∧ (σ.2 ≠ (patch P).2 → q.2 ≠ 0) ∧
      p1p1Coord σ (patch P) q ∈ V P := by
    obtain ⟨P,_,w,hw,hm⟩ := hCovered σ.1 σ.2 q
    obtain ⟨h1,h2,he⟩ := h4c2c_p1p1Coord_of_same hw
    exact ⟨P,h1,h2,he.symm ▸ hm⟩
  have hLoc := hLog patch V η hvOpen hvAn hvNe hCovV (by
    intro P Q q hd1 hd2 hp hq
    let z := p1p1Coord (patch P) (patch Q) q
    have hs : P1P1Same (patch P).1 (patch P).2 (pairQ (vecQ q))
        (patch Q).1 (patch Q).2 (pairQ (vecQ z)) := by
      simp only [pairQ_vecQ]
      exact h4c2c_p1p1Same_p1p1Coord hd1 hd2
    obtain ⟨Z,_,_⟩ := hCommon P Q (vecQ q) (vecQ z) hp hq hs Set.univ Set.univ
      isOpen_univ isOpen_univ (Set.mem_univ _) (Set.mem_univ _)
    have hM : vecQ q ∈ Z.Bt1 := by
      have ht : vecQ (pairQ (vecQ q)) ∈ Z.Bt1 := Z.in_t1.1
      rwa [vecQ_pairQ] at ht
    have hVev := (vecQ_analyticAt q).continuousAt.preimage_mem_nhds (Z.openBt.mem_nhds hM)
    refine ⟨Z.c,Z.ratio_ne,?_⟩
    filter_upwards [hVev] with w hw
    simpa only [η, Function.comp_apply, moveQ, pairQ_vecQ] using Z.ratio_read (vecQ w) hw)
  have hConst (P : R) (q : H3ModQ) (hq : q ∈ P.window) : P.eta q = P.eta P.center := by
    have hLoc' (z : H3ModQ) (hz : z ∈ P.window) :
        P.eta =ᶠ[𝓝 z] fun _ => P.eta z := by
      have hzz : pairQ z ∈ V P := by
        change vecQ (pairQ z) ∈ P.window
        rwa [vecQ_pairQ]
      have h := (pairQ_analyticAt z).continuousAt.tendsto.eventually (hLoc P (pairQ z) hzz)
      change ∀ᶠ w in 𝓝 z, P.eta w = P.eta z
      simpa only [η,Function.comp_apply,vecQ_pairQ] using h
    exact root_value_eq_on_connected (convex_ball _ _).isPreconnected (hRegP P).1 hLoc' (hCenter P) q hq
  let F (P : R) (v : OpModSec) := opModSmul (ρ / P.eta P.center) (P.P.forward v)
  let G (P : R) (w : OpModSec) := opModSmul (ρ / P.eta P.center)⁻¹ (P.P.reverse w)
  have hScaleNe (P : R) : ρ / P.eta P.center ≠ 0 :=
    div_ne_zero (div_ne_zero hcfT hcfS) ((hRegP P).2 P.center (hCenter P))
  have hInverse (P : R) {Vs Vt : Set H3ModQ} (hSo : IsOpen Vs) (hSs : Vs ⊆ P.P.source)
      (hTo : IsOpen Vt) (hTs : Vt ⊆ P.window)
      (hMap : Set.MapsTo P.P.angle Vt Vs) (hInv : Set.MapsTo P.P.angleInv Vs Vt) :=
    scaled_physical_parent_inverse P.P (hScaleNe P) hSo hSs hTo (hTs.trans P.in_parent) hMap hInv
  have hCongr (P : R) {Vs Vt : Set H3ModQ} (hSo : IsOpen Vs) (hSs : Vs ⊆ P.P.source)
      (hTo : IsOpen Vt) (hTs : Vt ⊆ P.window) (hm : Set.MapsTo P.P.angle Vt Vs)
      (d : ℤ) (v w : OpModSec) (hv : opModIsAnalytic d (h1SymbolCone Vs) v)
      (hw : opModIsAnalytic d (h1SymbolCone Vs) w) (he : opModEqOn (h1SymbolCone Vs) v w) :
      opModEqOn (h1SymbolCone Vt) (F P v) (F P w) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hFP,_,_,_,_,_⟩ := P.P.spec
    have hl := (hFP Vs Vt hSo hSs hTo (hTs.trans P.in_parent) hm).1 d v w hv hw he
    intro l p hp
    exact congrArg ((ρ / P.eta P.center) * ·) (hl l p hp)
  have hScaleSq (P Q : R) {u v : H3ModQ} (hu : u ∈ P.window) (hv : v ∈ Q.window)
      (hsame : P1P1Same (patch P).1 (patch P).2 (pairQ u) (patch Q).1 (patch Q).2 (pairQ v))
      (Z : CommonRootWindows P Q (T P.P.i Q.P.i P.P.j Q.P.j) u v) :
      ∀ d m, opModIsAnalytic d (h1SymbolCone Z.Bs2) m →
        opModEqOn (h1SymbolCone Z.Bt1) (F P (O1.tauMod 0 P.P.i Q.P.i m))
          (O2.modAct cv P.P.j (T P.P.i Q.P.i P.P.j Q.P.j)
            (O2.tauMod cv P.P.j Q.P.j (F Q m))) := by
    have hIn : vecQ (pairQ u) ∈ Z.Bt1 := Z.in_t1.1
    have hMu : u ∈ Z.Bt1 := by rwa [vecQ_pairQ] at hIn
    have hqv : moveQ (O2.modPatch P.P.j) (O2.modPatch Q.P.j) u = v := moveQ_of_same hsame
    intro d m hm
    simpa only [F,hqv,hConst P u hu,hConst Q v hv] using Z.scaled u hMu d m hm
  have hForget (P Q : R) (hi : P.P.i = Q.P.i) (hj : P.P.j = Q.P.j)
      {u v : H3ModQ} (hu : u ∈ P.window) (hv : v ∈ Q.window)
      (hsame : P1P1Same (patch P).1 (patch P).2 (pairQ u) (patch Q).1 (patch Q).2 (pairQ v))
      (Z : CommonRootWindows P Q (T P.P.i Q.P.i P.P.j Q.P.j) u v) :
      ∀ d m, opModIsAnalytic d (h1SymbolCone Z.Bs2) m →
        opModEqOn (h1SymbolCone Z.Bt1) (F P m)
          (O2.modAct cv P.P.j (T P.P.i P.P.i P.P.j P.P.j) (F Q m)) := by
    have hOS : OpModOvPair O1 0 P.P.i P.P.i (h1SymbolCone Z.Bs2) (h1SymbolCone Z.Bs1) := by
      simpa only [← hi] using Z.ov_s
    have hOT : OpModOvPair O2 cv P.P.j P.P.j (h1SymbolCone Z.Bt2) (h1SymbolCone Z.Bt1) := by
      simpa only [cv, ← hj] using Z.ov_t
    have hTA : f1ZIsAnalytic 0 Z.Ut1 (T P.P.i P.P.i P.P.j P.P.j) := by
      simpa only [← hi, ← hj] using Z.unitAn
    refine forgetDiagonalModuleTransitions hModS hModT Z.openBs1 Z.openBt hOS hOT Z.Lt1 hTA
      (hCongr P Z.openBs1 Z.sub_s1 Z.openBt Z.sub_t1 Z.map1) ?_ ?_
    · intro d m hm
      exact ((hInverse Q Z.openBs2 Z.sub_s2 Z.openBt2 Z.sub_t2 Z.map2 Z.mapInv2).1 d m hm).1
    · intro d m hm
      simpa only [←hi, ←hj] using hScaleSq P Q hu hv hsame Z d m hm
  have hActSelf (P : R) {u : H3ModQ} (hu : u ∈ P.window)
      (Z : CommonRootWindows P P (T P.P.i P.P.i P.P.j P.P.j) u u) :
      ∀ d w, opModIsAnalytic d (h1SymbolCone Z.Bt2) w →
        opModEqOn (h1SymbolCone Z.Bt1)
          (O2.modAct cv P.P.j (T P.P.i P.P.i P.P.j P.P.j) w) w := by
    have hr : P1P1Same (patch P).1 (patch P).2 (pairQ u) (patch P).1 (patch P).2 (pairQ u) :=
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    have hIncl := diagonalModuleInclude Z.ov_t
    have hBT := angularSubsetOfCone hIncl
    obtain ⟨_,_,_,_,hAct, _⟩ := hModT
    intro d w hw
    obtain ⟨hg,hfg⟩ := (hInverse P Z.openBs2 Z.sub_s2 Z.openBt2 Z.sub_t2 Z.map2 Z.mapInv2).2 d w hw
    have hF := ((hInverse P Z.openBs2 Z.sub_s2 Z.openBt2 Z.sub_t2 Z.map2 Z.mapInv2).1 d (G P w) hg).1
    have hAn := moduleAnalyticOnSmallCone Z.openBt hBT hF
    have hW := moduleAnalyticOnSmallCone Z.openBt hBT hw
    have hf := hForget P P rfl rfl hu hu hr Z d (G P w) hg
    have hAc := hAct P.P.j Z.Ut1 (h1SymbolCone Z.Bt1) 0 d _ _ _ _ Z.Lt1
      Z.unitAn Z.unitAn hAn hW (fun _ _ _ => rfl) (fun l p hp => hfg l p (hIncl hp))
    intro l p hp
    exact (hAc l p hp).symm.trans ((hf l p hp).symm.trans (hfg l p (hIncl hp)))
  have hSameSlot (P Q : R) (hi : P.P.i = Q.P.i) (hj : P.P.j = Q.P.j)
      (u : H3ModQ) (huP : u ∈ P.window) (huQ : u ∈ Q.window)
      (N : Set H3ModQ) (hNo : IsOpen N) (hN : Q.P.angle u ∈ N) :
      ∃ V : Set H3ModQ, IsOpen V ∧ u ∈ V ∧ V ⊆ P.window ∩ Q.window ∧
        ∀ d m, opModIsAnalytic d (h1SymbolCone N) m → opModEqOn (h1SymbolCone V) (F P m) (F Q m) := by
    have hSame : P1P1Same (patch P).1 (patch P).2 (pairQ u) (patch Q).1 (patch Q).2 (pairQ u) :=
      ⟨Or.inl ⟨congrArg (fun j => (O2.modPatch j).1) hj,rfl⟩,
        Or.inl ⟨congrArg (fun j => (O2.modPatch j).2) hj,rfl⟩⟩
    obtain ⟨Z,hSN,_⟩ := hCommon P Q u u huP huQ hSame N Set.univ hNo isOpen_univ hN (Set.mem_univ _)
    have hZu1 : u ∈ Z.Bt1 := by
      have ht : vecQ (pairQ u) ∈ Z.Bt1 := Z.in_t1.1
      rwa [vecQ_pairQ] at ht
    have hZu2 : u ∈ Z.Bt2 := by
      have ht : vecQ (pairQ u) ∈ Z.Bt2 := Z.in_t2.1
      rwa [vecQ_pairQ] at ht
    obtain ⟨_,hPS,_,_,_,_,hPAI,hPA,_,_⟩ := P.P.spec
    let S := P.P.source ∩ P.P.angleInv ⁻¹' Z.Bt2
    let B := Z.Bt1 ∩ Z.Bt2
    have hSo : IsOpen S := hPAI.continuousOn.isOpen_inter_preimage hPS Z.openBt2
    have hSu : P.P.angle u ∈ S := by
      have hP := hPA u (P.in_parent huP)
      exact ⟨hP.1, by change P.P.angleInv (P.P.angle u) ∈ Z.Bt2; rw [hP.2.1]; exact hZu2⟩
    have hRefl : P1P1Same (patch P).1 (patch P).2 (pairQ u) (patch P).1 (patch P).2 (pairQ u) :=
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨D,hDS,hDB⟩ := hCommon P P u u huP huP hRefl S B hSo (Z.openBt.inter Z.openBt2)
      hSu ⟨hZu1,hZu2⟩
    have hSubD : D.Bt2 ⊆ Z.Bt2 := by
      intro q hq
      have hx := (hDS (D.map2 hq)).2
      change P.P.angleInv (P.P.angle q) ∈ Z.Bt2 at hx
      rwa [(hPA q (P.in_parent (D.sub_t2 hq))).2.1] at hx
    have hDu : u ∈ D.Bt1 := by
      have ht : vecQ (pairQ u) ∈ D.Bt1 := D.in_t1.1
      rwa [vecQ_pairQ] at ht
    refine ⟨D.Bt1,D.openBt,hDu,fun q hq => ⟨Z.sub_t1 (hDB hq).1,Z.sub_t2 (hDB hq).2⟩,?_⟩
    intro d m hm
    have hMA := moduleAnalyticOnSmallCone Z.openBs2 hSN hm
    have hW := ((hInverse Q Z.openBs2 Z.sub_s2 Z.openBt2 Z.sub_t2 Z.map2 Z.mapInv2).1 d m hMA).1
    have hFD := moduleAnalyticOnSmallCone D.openBt2 hSubD hW
    have hEq1 := hForget P Q hi hj huP huQ hSame Z d m hMA
    have hEq2 := hActSelf P huP D d (F Q m) hFD
    intro l q hq
    exact (hEq1 l q ⟨(hDB hq.1).1,hq.2⟩).trans (hEq2 l q hq)
  have hAngles (P Q : R) (hi : P.P.i = Q.P.i) (hj : P.P.j = Q.P.j)
      (u : H3ModQ) (huP : u ∈ P.window) (huQ : u ∈ Q.window) :
      P.P.angle u = Q.P.angle u := by
    have ht : P1P1Same (patch P).1 (patch P).2 (pairQ u)
        (patch Q).1 (patch Q).2 (pairQ u) :=
      ⟨Or.inl ⟨congrArg (fun j => (O2.modPatch j).1) hj,rfl⟩,
        Or.inl ⟨congrArg (fun j => (O2.modPatch j).2) hj,rfl⟩⟩
    have hs := (compare_geometric_pairs hPhys hAtS hAtT hConS hConT hSkyS hSkyT
      P.P Q.P (P.in_parent huP) (Q.in_parent huQ) ht).1
    have e := moveQ_of_same hs
    simpa [moveQ,← hi,p1p1Coord,p1FactorCoord,vecQ_pairQ] using e
  have hAllRoots (i : ι) (j : κ) (q : ℂ × ℂ)
      (hq : (q,(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j) :
      ∃ P : R, P.P.i = i ∧ P.P.j = j ∧ P.center = vecQ q := by
    obtain ⟨P,hi,hj,hcenter⟩ := allPairs i j q hq
    have hP : vecQ q ∈ P.target := by
      rw [← hcenter]
      exact Metric.mem_ball_self P.spec.1
    obtain ⟨Q,hQP,hQc⟩ := rooted_at Cs Ct hRetS hRetT P hP
    exact ⟨Q,by rw [hQP,hi],by rw [hQP,hj],hQc⟩
  let FMod (i : ι) (j : κ) (m : OpModSec) : OpModSec := fun l q t =>
    if hq : (q, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j then
      F (Classical.choose (hAllRoots i j q hq)) m l q t
    else 0
  have hRealizes (P : R) (Vs Vt : Set H3ModQ)
      (hSo : IsOpen Vs) (hTo : IsOpen Vt) (hTs : Vt ⊆ P.window)
      (hMap : Set.MapsTo P.P.angle Vt Vs) :
      ∀ d m, opModIsAnalytic d (h1SymbolCone Vs) m →
        opModEqOn (h1SymbolCone Vt) (FMod P.P.i P.P.j m) (F P m) := by
    intro d m hm l p hp
    let u := vecQ p.1
    have hu : u ∈ P.window := hTs hp.1
    have hd : (p.1,(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 P.P.i P.P.j := by
      have hmem := (physical_at P.P (P.in_parent hu)).2.2.2.1
      simpa only [u,pairQ_vecQ] using hmem
    let Q := Classical.choose (hAllRoots P.P.i P.P.j p.1 hd)
    have hQ := Classical.choose_spec (hAllRoots P.P.i P.P.j p.1 hd)
    have hQu : Q.center = u := hQ.2.2
    have huQ : u ∈ Q.window := hQu ▸ hCenter Q
    have hs : Q.P.angle u ∈ Vs := hAngles P Q hQ.1.symm hQ.2.1.symm u hu huQ ▸ hMap hp.1
    obtain ⟨V,_,hVu,_,hEq⟩ := hSameSlot P Q hQ.1.symm hQ.2.1.symm u hu huQ Vs hSo hs
    change (if hp' : (p.1,(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 P.P.i P.P.j then
      F (Classical.choose (hAllRoots P.P.i P.P.j p.1 hp')) m l p.1 p.2 else 0) = F P m l p.1 p.2
    rw [dite_eq_left_of_eq_true (eq_true hd)]
    exact (hEq d m hm l p ⟨hVu,hp.2⟩).symm
  have hCompareReverse (P Q : R) (hi : P.P.i = Q.P.i) (hj : P.P.j = Q.P.j)
      (u : H3ModQ) (huP : u ∈ P.window) (huQ : u ∈ Q.window)
      (N : Set H3ModQ) (hNo : IsOpen N) (hNu : u ∈ N) :
      ∃ M : Set H3ModQ, IsOpen M ∧ P.P.angle u ∈ M ∧
        ∀ d w, opModIsAnalytic d (h1SymbolCone N) w →
          opModEqOn (h1SymbolCone M) (G P w) (G Q w) := by
    obtain ⟨_,hSo,_,_,_,_,hIA,hPA,hPI,_,_,_,_,_,_,_,_,_,_,_,hGl,_,_,_,_⟩ := P.P.spec
    obtain ⟨_,_,_,_,_,_,_,hQA,_⟩ := Q.P.spec
    let Vt := (P.window ∩ Q.window) ∩ N
    have hVto : IsOpen Vt := (Metric.isOpen_ball.inter Metric.isOpen_ball).inter hNo
    have hVtu : u ∈ Vt := ⟨⟨huP,huQ⟩,hNu⟩
    let Vs := P.P.source ∩ P.P.angleInv ⁻¹' Vt
    have hVso : IsOpen Vs := hIA.continuousOn.isOpen_inter_preimage hSo hVto
    have hVsm : Set.MapsTo P.P.angle Vt Vs := by
      intro z hz
      have hP := hPA z (P.in_parent hz.1.1)
      refine ⟨hP.1,?_⟩
      change P.P.angleInv (P.P.angle z) ∈ Vt
      rwa [hP.2.1]
    have hVsi : Set.MapsTo P.P.angleInv Vs Vt := fun _ hz => hz.2
    have hVst : Vt ⊆ P.window := fun _ hz => hz.1.1
    have hVqt : Vt ⊆ Q.window := fun _ hz => hz.1.2
    have hVqm : Set.MapsTo Q.P.angle Vt Vs := fun z hz =>
      hAngles P Q hi hj z hz.1.1 hz.1.2 ▸ hVsm hz
    have hVqs : Vs ⊆ Q.P.source := by
      intro z hz
      have hq := (hQA (P.P.angleInv z) (Q.in_parent (hVqt (hVsi hz)))).1
      rwa [← hAngles P Q hi hj (P.P.angleInv z) (hVst (hVsi hz)) (hVqt (hVsi hz)),
        (hPI z hz.1).2] at hq
    have hVqi : Set.MapsTo Q.P.angleInv Vs Vt := by
      intro z hz
      have eq := (hQA (P.P.angleInv z) (Q.in_parent (hVqt (hVsi hz)))).2.1
      rw [← hAngles P Q hi hj (P.P.angleInv z) (hVst (hVsi hz)) (hVqt (hVsi hz)),
        (hPI z hz.1).2] at eq
      exact eq ▸ hVsi hz
    obtain ⟨V,hVo,hVu,_,hEq⟩ := hSameSlot P Q hi hj u huP huQ Vs hVso (hVqm hVtu)
    let Y := V ∩ Vt
    let X := P.P.source ∩ P.P.angleInv ⁻¹' Y
    have hYo : IsOpen Y := hVo.inter hVto
    have hXo : IsOpen X := hIA.continuousOn.isOpen_inter_preimage hSo hYo
    have hXY : Set.MapsTo P.P.angleInv X Y := fun _ hz => hz.2
    have hYX : Set.MapsTo P.P.angle Y X := by
      intro y hy
      have hh := hPA y (P.in_parent (hVst hy.2))
      exact ⟨hh.1,by change P.P.angleInv (P.P.angle y) ∈ Y; rwa [hh.2.1]⟩
    refine ⟨X,hXo,hYX ⟨hVu,hVtu⟩,?_⟩
    intro d w hw
    have hW := moduleAnalyticOnSmallCone hVto (fun _ hz => hz.2) hw
    obtain ⟨hGQ,hFQGQ⟩ :=
      (hInverse Q hVso hVqs hVto hVqt hVqm hVqi).2 d w hW
    have hFPGQ := (hInverse P hVso Set.inter_subset_left hVto hVst hVsm hVsi).1 d (G Q w) hGQ
    have hR : opModEqOn (h1SymbolCone Y) (F P (G Q w)) w := by
      intro l p hp
      exact (hEq d (G Q w) hGQ l p ⟨hp.1.1,hp.2⟩).trans
        (hFQGQ l p ⟨hp.1.2,hp.2⟩)
    have hU : opModIsAnalytic d (h1SymbolCone Y) (F P (G Q w)) :=
      moduleAnalyticOnSmallCone hYo Set.inter_subset_right hFPGQ.1
    have hwY : opModIsAnalytic d (h1SymbolCone Y) w :=
      moduleAnalyticOnSmallCone hYo Set.inter_subset_right hW
    have hXS : X ⊆ Vs := fun _ hz => ⟨hz.1,hz.2.2⟩
    have hLeft := (hInverse P hXo Set.inter_subset_left hYo
      (fun y hy => hVst hy.2) hYX hXY).1 d (G Q w)
      (moduleAnalyticOnSmallCone hXo hXS hGQ)
    have hC := (hGl X Y hXo Set.inter_subset_left hYo
      (fun y hy => P.in_parent (hVst hy.2)) hXY).1 d (F P (G Q w)) w hU hwY hR
    intro l p hp
    exact ((congrArg ((ρ / P.eta P.center)⁻¹ * ·) (hC l p hp)).symm).trans (hLeft.2 l p hp)
  let Mate (i : ι) (j : κ) (q : ℂ × ℂ) := ∃ q' : ℂ × ℂ,
    (q',(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j ∧
    AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q)
      (O2.Q cv (O2.modPatch j).1 (O2.modPatch j).2 q')
  let GMod (i : ι) (j : κ) (w : OpModSec) : OpModSec := fun l q t =>
    if hp : Mate i j q then
      G (Classical.choose (hAllRoots i j (Classical.choose hp) (Classical.choose_spec hp).1)) w l q t
    else 0
  have hRealizesInv (P : R) (Vs Vt : Set H3ModQ)
      (hSs : Vs ⊆ P.P.source) (hTo : IsOpen Vt) (hTs : Vt ⊆ P.window)
      (hMap : Set.MapsTo P.P.angleInv Vs Vt) :
      ∀ d w, opModIsAnalytic d (h1SymbolCone Vt) w →
        opModEqOn (h1SymbolCone Vs) (GMod P.P.i P.P.j w) (G P w) := by
    intro d w hw l p hp
    let z := vecQ p.1
    let u := P.P.angleInv z
    have hU : u ∈ Vt := hMap hp.1
    have hu := hTs hU
    have ⟨_,_,_,_,_,_,_,_,hPI,_⟩ := P.P.spec
    have hPu : P.P.angle u = z := (hPI z (hSs hp.1)).2
    have hData := physical_at P.P (P.in_parent hu)
    have hGraph := hData.2.2.2.2
    rw [hPu] at hGraph
    have hPair : pairQ z = p.1 := pairQ_vecQ _
    rw [hPair] at hGraph
    have hd : Mate P.P.i P.P.j p.1 := ⟨pairQ u, hData.2.2.2.1,hGraph⟩
    let q := Classical.choose hd
    have hq := Classical.choose_spec hd
    have hv : q = pairQ u := by
      obtain ⟨a,ha,haV,haF⟩ := hq.2
      obtain ⟨b,hb,hbV,hbF⟩ := hGraph
      have hm := hf.1 a b haV hbV (h4c2_atlasSame_trans hAtS (h4c2_atlasSame_symm hAtS ha) hb)
      have hs := h4c2_atlasSame_trans hAtT (h4c2_atlasSame_symm hAtT haF)
        (h4c2_atlasSame_trans hAtT hm hbF)
      simpa [p1p1Coord,p1FactorCoord] using
        (h4c2c_p1p1Coord_of_same (hSkyT.2.1.1 _ _ _ _ _ _ hs)).2.2
    let Q := Classical.choose (hAllRoots P.P.i P.P.j q hq.1)
    have hQ := Classical.choose_spec (hAllRoots P.P.i P.P.j q hq.1)
    have hCu : Q.center = u := by rw [hQ.2.2,hv,vecQ_pairQ]
    have huQ : u ∈ Q.window := hCu ▸ hCenter Q
    obtain ⟨X,_,hXu,hEq⟩ := hCompareReverse P Q hQ.1.symm hQ.2.1.symm u hu huQ Vt hTo hU
    have hXp : p ∈ h1SymbolCone X := ⟨by change z ∈ X; rwa [← hPu],hp.2⟩
    change (if h' : Mate P.P.i P.P.j p.1 then
      G (Classical.choose (hAllRoots P.P.i P.P.j (Classical.choose h') (Classical.choose_spec h').1))
        w l p.1 p.2 else 0) = G P w l p.1 p.2
    rw [dite_eq_left_of_eq_true (eq_true hd)]
    exact (hEq d w hw l p hXp).symm
  have hRealizesBoth (P : R) (Vs Vt : Set H3ModQ)
      (hSo : IsOpen Vs) (hSs : Vs ⊆ P.P.source) (hTo : IsOpen Vt) (hTs : Vt ⊆ P.window)
      (hMap : Set.MapsTo P.P.angle Vt Vs) (hMapInv : Set.MapsTo P.P.angleInv Vs Vt) :
      let A := FMod P.P.i P.P.j
      let B := GMod P.P.i P.P.j
      let Ws := h1SymbolCone Vs
      let Wt := h1SymbolCone Vt
      (∀ d v, opModIsAnalytic d Ws v → opModEqOn Wt (A v) (F P v) ∧
        opModIsAnalytic d Wt (A v) ∧ opModEqOn Ws (B (A v)) v) ∧
      (∀ d w, opModIsAnalytic d Wt w → opModEqOn Ws (B w) (G P w) ∧
        opModIsAnalytic d Ws (B w) ∧ opModEqOn Wt (A (B w)) w) := by
    let A := FMod P.P.i P.P.j
    let B := GMod P.P.i P.P.j
    let Ws := h1SymbolCone Vs
    let Wt := h1SymbolCone Vt
    have hI := hInverse P hSo hSs hTo hTs hMap hMapInv
    have hEqA := hRealizes P Vs Vt hSo hTo hTs hMap
    have hEqB := hRealizesInv P Vs Vt hSs hTo hTs hMapInv
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hG,_,_,_,_⟩ := P.P.spec
    have hCongrB (d : ℤ) (w₁ w₂ : OpModSec) (hw₁ : opModIsAnalytic d Wt w₁)
        (hw₂ : opModIsAnalytic d Wt w₂) (hw : opModEqOn Wt w₁ w₂) :
        opModEqOn Ws (G P w₁) (G P w₂) := by
      have heq := (hG Vs Vt hSo hSs hTo (hTs.trans P.in_parent) hMapInv).1 d w₁ w₂ hw₁ hw₂ hw
      intro l p hp
      exact congrArg ((ρ / P.eta P.center)⁻¹ * ·) (heq l p hp)
    constructor
    · intro d v hv
      obtain ⟨hFa,hGFa⟩ := hI.1 d v hv
      have hEq := hEqA d v hv
      have hAn : opModIsAnalytic d Wt (A v) :=
        h4c2_opModIsAnalytic_congr hFa (fun l p hp => (hEq l p hp).symm)
      refine ⟨hEq,hAn,?_⟩
      have h1 := hEqB d (A v) hAn
      have h2 := hCongrB d (A v) (F P v) hAn hFa hEq
      intro l p hp
      exact (h1 l p hp).trans ((h2 l p hp).trans (hGFa l p hp))
    · intro d w hw
      obtain ⟨hGa,hFGa⟩ := hI.2 d w hw
      have hEq := hEqB d w hw
      have hAn : opModIsAnalytic d Ws (B w) :=
        h4c2_opModIsAnalytic_congr hGa (fun l p hp => (hEq l p hp).symm)
      refine ⟨hEq,hAn,?_⟩
      have h1 := hEqA d (B w) hAn
      have h2 := hCongr P hSo hSs hTo hTs hMap d (B w) (G P w) hAn hGa hEq
      intro l p hp
      exact (h1 l p hp).trans ((h2 l p hp).trans (hFGa l p hp))
  have hSemi (P : R) (Vs Vt : Set H3ModQ)
      (hSo : IsOpen Vs) (hSs : Vs ⊆ P.P.source) (hTo : IsOpen Vt) (hTs : Vt ⊆ P.window)
      (hMap : Set.MapsTo P.P.angle Vt Vs)
      (Us Ut : Set F1PhasePt)
      (Ls : OpModDomLiftsInto O1 0 P.P.i Us (h1SymbolCone Vs))
      (Lt : OpModDomLiftsInto O2 cv P.P.j Ut (h1SymbolCone Vt))
      (hUt : Ut ⊆ opCompDtgt O1 O2 h P.P.i P.P.j)
      (hPhase : Set.MapsTo (opCompPhaseMap O1 h P.P.i P.P.j) Ut Us) :
      ∀ m d Q v, f1ZIsAnalytic m Us Q → opModIsAnalytic d (h1SymbolCone Vs) v →
        opModEqOn (h1SymbolCone Vt)
          (FMod P.P.i P.P.j (O1.modAct 0 P.P.i Q v))
          (O2.modAct cv P.P.j (k P.P.i P.P.j Q) (FMod P.P.i P.P.j v)) := by
    obtain ⟨_,_,_,_,_,hActS,_⟩ := hModS
    obtain ⟨_,_,_,_,hActT,_,_,_,_,_,_,hSmulT,_⟩ := hModT
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hSpec,_,_,_,_,_⟩ := P.P.spec
    let c := ρ / P.eta P.center
    let F₀ := P.P.forward
    let A := FMod P.P.i P.P.j
    let Ws := h1SymbolCone Vs
    let Wt := h1SymbolCone Vt
    have hProp := hSpec Vs Vt hSo hSs hTo (hTs.trans P.in_parent) hMap
    have hK := hk P.P.i P.P.j Us Ut Ls.1 Ls.2.1 Ls.2.2.1 Lt.1 Lt.2.1 hUt hPhase
    intro m d Q v hQ hv
    let Q' := k P.P.i P.P.j Q
    have hQa : f1ZIsAnalytic m Ut Q' := (hK.2.2.2.2.1 m Q hQ).1
    have hRaw : opModIsAnalytic d Wt (F₀ v) := hProp.2.2.2.1 d v hv
    have hs : opModIsAnalytic (m+d) Ws (O1.modAct 0 P.P.i Q v) :=
      hActS P.P.i Us Ws m d Q v Ls hQ hv
    have hR := hRealizes P Vs Vt hSo hTo hTs hMap
    have hF := hR d v hv
    have ha := h4c2_opModIsAnalytic_smul c hRaw
    have hb := h4c2_opModIsAnalytic_congr ha (fun l p hp => (hF l p hp).symm)
    have h1 := hR (m+d) (O1.modAct 0 P.P.i Q v) hs
    have h2 := hProp.2.2.2.2 Us Ut Ls Lt hUt hPhase m d Q v hQ hv
    have h3 := hSmulT P.P.j Ut Wt m d c Q' (F₀ v) Lt hQa hRaw
    have h4 := hActT P.P.j Ut Wt m d Q' Q' (F P v) (A v) Lt hQa hQa ha hb
      (fun _ _ _ => rfl) (fun l p hp => (hF l p hp).symm)
    intro l p hp
    exact (h1 l p hp).trans ((congrArg (c * ·) (h2 l p hp)).trans
      ((h3 l p hp).symm.trans (h4 l p hp)))
  have hGlue (P Q : R) {u v : H3ModQ} (hu : u ∈ P.window) (hv : v ∈ Q.window)
      (hSame : P1P1Same (patch P).1 (patch P).2 (pairQ u)
        (patch Q).1 (patch Q).2 (pairQ v))
      (Z : CommonRootWindows P Q (T P.P.i Q.P.i P.P.j Q.P.j) u v) :
      ∀ d m, opModIsAnalytic d (h1SymbolCone Z.Bs2) m →
        opModEqOn (h1SymbolCone Z.Bt1)
          (FMod P.P.i P.P.j (O1.tauMod 0 P.P.i Q.P.i m))
          (O2.modAct cv P.P.j (T P.P.i Q.P.i P.P.j Q.P.j)
            (O2.tauMod cv P.P.j Q.P.j (FMod Q.P.i Q.P.j m))) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTauS,_⟩ := hModS
    obtain ⟨_,_,_,_,hAct,_,_,_,_,_,_,_,_,_,hTauT,_⟩ := hModT
    intro d m hm
    let q := O1.tauMod 0 P.P.i Q.P.i m
    let L := O2.tauMod cv P.P.j Q.P.j
    let U := T P.P.i Q.P.i P.P.j Q.P.j
    have hq := (hTauS P.P.i Q.P.i _ _ Z.ov_s).2.2.2 d m hm
    have hF := hRealizes P Z.Bs1 Z.Bt1 Z.openBs1 Z.openBt Z.sub_t1 Z.map1 d q hq
    have hp := (hRealizesBoth Q Z.Bs2 Z.Bt2 Z.openBs2 Z.sub_s2 Z.openBt2 Z.sub_t2
      Z.map2 Z.mapInv2).1 d m hm
    have hn := ((hInverse Q Z.openBs2 Z.sub_s2 Z.openBt2 Z.sub_t2 Z.map2 Z.mapInv2).1 d m hm).1
    have hτ := hTauT P.P.j Q.P.j _ _ Z.ov_t
    have hτEq := hτ.1 d _ _ hn hp.2.1 (fun l p hp' => (hp.1 l p hp').symm)
    have hA := hAct P.P.j Z.Ut1 (h1SymbolCone Z.Bt1) 0 d U U (L (F Q m))
      (L (FMod Q.P.i Q.P.j m)) Z.Lt1 Z.unitAn Z.unitAn
      (hτ.2.2.2 d _ hn) (hτ.2.2.2 d _ hp.2.1) (fun _ _ _ => rfl) hτEq
    have hS := hScaleSq P Q hu hv hSame Z d m hm
    intro l p hp'
    exact (hF l p hp').trans ((hS l p hp').trans (hA l p hp'))
  refine ⟨cover,FMod,GMod,hCovered,hAllRoots,hFlatS,hFlatT,div_ne_zero hcfT hcfS,?_,?_,?_,hSameSlot,
    hRealizesBoth,hSemi,?_⟩
  · exact fun P => ⟨(hRegP P).1,fun q hq => ⟨(hRegP P).2 q hq,hConst P q hq⟩⟩
  · exact fun P => comparison_reads_mark hStdS hStdT hModS hFlatS href hcfS P
      (fun q hq => ⟨(hRegP P).2 q hq,hConst P q hq⟩)
  · intro R Vs Vt hSo hSs hTo hTs hMap hInv
    have ha : ρ / R.eta R.center ≠ 0 :=
      div_ne_zero (div_ne_zero hcfT hcfS) ((hRegP R).2 R.center (hCenter R))
    exact scaled_physical_parent_inverse R.P ha hSo hSs hTo (hTs.trans R.in_parent) hMap hInv
  intro P Q u hu v hv huq Ns Nt hNs hNt hs ht
  obtain ⟨Z,hSubS,hSubT⟩ := hCommon P Q u v hu hv huq Ns Nt hNs hNt hs ht
  refine ⟨Z.Bs1,Z.Bs2,Z.Bt1,Z.Bt2,Z.Us1,Z.Us2,Z.Ut1,Z.Ut2,
    Z.openBs1,Z.openBs2,Z.openBt,Z.openBt2,Z.Ls1,Z.Ls2,Z.Lt1,Z.Lt2,Z.in_s1,Z.in_s2,Z.in_t1,Z.in_t2,
    Z.sub_s1,Z.sub_s2,Z.sub_t1,Z.sub_t2,hSubS,hSubT,Z.ov_s,Z.ov_t,Z.map1,Z.mapInv1,Z.map2,Z.mapInv2,Z.unitAn,?_⟩
  exact hGlue P Q hu hv huq Z


end ProjectiveTwistorEinsteinGerms.Cards

end
