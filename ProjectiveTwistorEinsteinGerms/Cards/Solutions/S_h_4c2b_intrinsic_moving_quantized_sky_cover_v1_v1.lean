module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! The sky-surjectivity argument uses the fixed construction of H.4. -/

private lemma h4c2c_p1p1_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ a b : Bool, ∃ w : ℂ × ℂ, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z a b w := by
  by_cases h1 : ‖z.1‖ ≤ 1
  · by_cases h2 : ‖z.2‖ ≤ 1
    · exact ⟨ab1, ab2, z, h1, h2, by simp [P1P1Same, P1Same]⟩
    · have hz2 : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; linarith
      have hinv2 : ‖z.2⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h2)
      exact ⟨ab1, !ab2, (z.1, z.2⁻¹), h1, hinv2, by
        cases ab2 <;> simp [P1P1Same, P1Same, hz2]⟩
  · have hz1 : z.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
    have hinv1 : ‖z.1⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h1)
    by_cases h2 : ‖z.2‖ ≤ 1
    · exact ⟨!ab1, ab2, (z.1⁻¹, z.2), hinv1, h2, by
        cases ab1 <;> simp [P1P1Same, P1Same, hz1]⟩
    · have hz2 : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; linarith
      have hinv2 : ‖z.2⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h2)
      exact ⟨!ab1, !ab2, (z.1⁻¹, z.2⁻¹), hinv1, hinv2, by
        cases ab1 <;> cases ab2 <;> simp [P1P1Same, P1Same, hz1, hz2]⟩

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

private theorem h4c2c_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  h4c2c_p1p1Same_p1p1Coord h1 h2

private theorem h4c2c_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ p1p1Coord σ τ q = q' :=
  h4c2c_p1p1Coord_of_same h

private lemma h4c2c_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h4c2c_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4c2c_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩

private theorem h4c2c_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι}
    (hj : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨hj, rfl⟩

private lemma h4c2c_atlasIn_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {j k : ι} (hj : AtlasInChart O p j) (hk : AtlasInChart O p k) :
    atlasCoord phi p j ∈ O j k ∧ phi j k (atlasCoord phi p j) = atlasCoord phi p k := by
  have h1 := h4c2c_atlasSame_symm hAt ((h4c2c_atlasSame_coord hj) : AtlasSame O phi p (j, atlasCoord phi p j))
  exact h4c2c_atlasSame_trans hAt h1 (h4c2c_atlasSame_coord hk)

private lemma h4c2c_atlasMapsTo_coord {ι κ : Type}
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
  obtain ⟨p0, hSp, hp0V, hSq⟩ := hm
  have hS1 := h4c2c_atlasSame_trans hAt1 (h4c2c_atlasSame_symm hAt1 (h4c2c_atlasSame_coord hi)) hSp
  have hS2 := h4c2c_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hS1) hSq
  exact h4c2c_atlasSame_trans hAt2 hS2 (h4c2c_atlasSame_coord hj)

private theorem h4c2c_exists_left_inv_c2_p9 (T : (ℂ × ℂ) →L[ℂ] P9Pt)
    (hInj : Function.Injective T) :
    ∃ L : P9Pt →L[ℂ] ℂ × ℂ, ∀ v, L (T v) = v := by
  obtain ⟨L, hL⟩ := T.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hInj)
  exact ⟨L.toContinuousLinearMap, fun v => DFunLike.congr_fun hL v⟩

private theorem h4c2c_cle_of_inj_c2 (T : (ℂ × ℂ) →L[ℂ] ℂ × ℂ)
    (hInj : Function.Injective T) :
    ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), e.toContinuousLinearMap = T := by
  have hSurj : Function.Surjective T :=
    LinearMap.surjective_of_injective (f := T.toLinearMap) hInj
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj), rfl⟩

private theorem h4c2c_inf_pair (a b : ℕ → Bool) :
    ∃ (a1 b1 : Bool), Set.Infinite {n : ℕ | a n = a1 ∧ b n = b1} := by
  classical
  by_contra hall
  push Not at hall
  have huniv : (Set.univ : Set ℕ) = ⋃ p : Bool × Bool, {n : ℕ | a n = p.1 ∧ b n = p.2} := by
    ext n
    simp
  have hFinite : (⋃ p : Bool × Bool, {n : ℕ | a n = p.1 ∧ b n = p.2}).Finite :=
    Set.finite_iUnion (fun p : Bool × Bool => hall p.1 p.2)
  rw [← huniv] at hFinite
  exact Set.infinite_univ hFinite

private theorem h4c2c_inf_subseq {S : Set ℕ} (hS : S.Infinite) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ k, s k ∈ S := by
  classical
  let next : ℕ → ℕ := fun n => (hS.exists_gt n).choose
  have hnext (n : ℕ) : next n ∈ S ∧ n < next n := (hS.exists_gt n).choose_spec
  let s : ℕ → ℕ := fun k => Nat.rec (next 0) (fun _ n => next n) k
  refine ⟨s, strictMono_nat_of_lt_succ (fun n => (hnext (s n)).2), ?_⟩
  intro n
  cases n with
  | zero => exact (hnext 0).1
  | succ n => exact (hnext (s n)).1

private lemma h4c2c_sky_seq_patch_near {ι : Type}
    {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {Q : Bool → Bool → ℂ × ℂ → ι × P9Pt}
    (hAt : IsHoloAtlas 5 U O phi)
    (hCompat : IsSkyChartCompatible O phi Q)
    (hEmb : IsSkyEmbedding O phi Q)
    (hHol : ∀ a b, IsAtlasHolOn O phi Set.univ (fun z : ℂ × ℂ => Q a b z))
    {a0 b0 : Bool} {z0 : ℂ × ℂ} {j0 : ι} (hj0 : AtlasInChart O (Q a0 b0 z0) j0) :
    ∀ ε > 0, ∃ δ > 0, ∀ (a b : Bool) (z : ℂ × ℂ),
      AtlasInChart O (Q a b z) j0 →
      ‖atlasCoord phi (Q a b z) j0 - atlasCoord phi (Q a0 b0 z0) j0‖ < δ →
      ∃ w : ℂ × ℂ, ‖w - z0‖ < ε ∧ P1P1Same a b z a0 b0 w := by
  intro ε hε
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ a b : Bool, ∃ z : ℂ × ℂ,
      ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧
      AtlasInChart O (Q a b z) j0 ∧
      ‖atlasCoord phi (Q a b z) j0 - atlasCoord phi (Q a0 b0 z0) j0‖ < (1 : ℝ) / (n + 1) ∧
      ∀ w : ℂ × ℂ, ‖w - z0‖ < ε → ¬ P1P1Same a b z a0 b0 w := by
    intro n
    obtain ⟨a, b, z, hIn, hdist, hnot⟩ := hno ((1 : ℝ) / (n + 1)) (by positivity)
    obtain ⟨a', b', z', hz1, hz2, hp1⟩ := h4c2c_p1p1_unit_rep a b z
    have hSame := hCompat a b z a' b' z' hp1
    have hIn' : AtlasInChart O (Q a' b' z') j0 :=
      (h4c2c_atlasSame_trans hAt (h4c2c_atlasSame_symm hAt hSame) (h4c2c_atlasSame_coord hIn)).1
    have hEqc : atlasCoord phi (Q a' b' z') j0 = atlasCoord phi (Q a b z) j0 :=
      (h4c2c_atlasSame_trans hAt (h4c2c_atlasSame_symm hAt hSame) (h4c2c_atlasSame_coord hIn)).2
    refine ⟨a', b', z', hz1, hz2, hIn', by rw [hEqc]; exact hdist, fun w hw hp =>
      hnot w hw (h4c2c_p1p1Same_trans hp1 hp)⟩
  choose a b z hz1 hz2 hIn hdist hnot using hseq
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hzK : ∀ n, z n ∈ K := fun n => ⟨by simpa using hz1 n, by simpa using hz2 n⟩
  obtain ⟨a1, b1, hInf⟩ := h4c2c_inf_pair a b
  obtain ⟨s, hs_mono, hs_mem⟩ := h4c2c_inf_subseq hInf
  obtain ⟨z1, _, ss, hφ_mono, hφ_tend⟩ := hKc.tendsto_subseq (fun k => hzK (s k))
  let idx : ℕ → ℕ := fun k => s (ss k)
  have hidx_mono : StrictMono idx := hs_mono.comp hφ_mono
  obtain ⟨j1, hj1_in, hj1_diff⟩ := hHol a1 b1 z1 trivial
  have hj1_at : AtlasInChart O (Q a1 b1 z1) j1 := hj1_in.self_of_nhds
  have hQ_eq : ∀ k, Q (a (idx k)) (b (idx k)) (z (idx k)) = Q a1 b1 (z (idx k)) := fun k => by
    rw [(hs_mem (ss k)).1, (hs_mem (ss k)).2]
  have hev_j1 : ∀ᶠ k in Filter.atTop, AtlasInChart O (Q a1 b1 (z (idx k))) j1 :=
    hφ_tend.eventually hj1_in
  have h_tend_j1 : Filter.Tendsto (fun k => atlasCoord phi (Q a1 b1 (z (idx k))) j1)
      Filter.atTop (𝓝 (atlasCoord phi (Q a1 b1 z1) j1)) :=
    hj1_diff.continuousAt.tendsto.comp hφ_tend
  have h_tend_j0 : Filter.Tendsto (fun k => atlasCoord phi (Q a1 b1 (z (idx k))) j0)
      Filter.atTop (𝓝 (atlasCoord phi (Q a0 b0 z0) j0)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk => ?_⟩
    have hk_le : N ≤ idx k := hk.trans (hidx_mono.id_le k)
    have h1 := hdist (idx k)
    rw [hQ_eq k] at h1
    have h2 : (1 : ℝ) / ((idx k : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk_le 1)
    simpa only [dist_eq_norm] using lt_trans (lt_of_lt_of_le h1 h2) hN
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev_j1
  have hHaus : AtlasSame O phi (j1, atlasCoord phi (Q a1 b1 z1) j1)
      (j0, atlasCoord phi (Q a0 b0 z0) j0) := hAt.2.2.2.2.2.2.2 j1 j0
    (atlasCoord phi (Q a1 b1 z1) j1) ((hAt.2.1 j1 _).2 (hAt.2.2.2.2.1 _ _ hj1_at))
    (atlasCoord phi (Q a0 b0 z0) j0) ((hAt.2.1 j0 _).2 (hAt.2.2.2.2.1 _ _ hj0))
    ⟨fun k => atlasCoord phi (Q a1 b1 (z (idx (k + N0)))) j1,
     fun k => (h4c2c_atlasIn_overlap hAt (hN0 (k + N0) (Nat.le_add_left N0 k))
       (by rw [← hQ_eq]; exact hIn (idx (k + N0)))).1,
     h_tend_j1.comp (tendsto_add_atTop_nat N0),
     by
       have hEq : (fun k => phi j1 j0 (atlasCoord phi (Q a1 b1 (z (idx (k + N0)))) j1)) =
           fun k => atlasCoord phi (Q a1 b1 (z (idx (k + N0)))) j0 := funext fun k =>
         (h4c2c_atlasIn_overlap hAt (hN0 (k + N0) (Nat.le_add_left N0 k))
           (by rw [← hQ_eq]; exact hIn (idx (k + N0)))).2
       rw [hEq]; exact h_tend_j0.comp (tendsto_add_atTop_nat N0)⟩
  have hSame_lim : AtlasSame O phi (Q a1 b1 z1) (Q a0 b0 z0) :=
    h4c2c_atlasSame_trans hAt (h4c2c_atlasSame_coord hj1_at)
      (h4c2c_atlasSame_trans hAt hHaus (h4c2c_atlasSame_symm hAt (h4c2c_atlasSame_coord hj0)))
  have hp1_lim := hEmb.1 a1 b1 z1 a0 b0 z0 hSame_lim
  have ⟨hne1, hne2, hz0_eq⟩ := h4c2c_p1p1Same_eq_coord (σ := (a1, b1)) (τ := (a0, b0)) hp1_lim
  have hcont_p1 : ContinuousAt (p1p1Coord (a1, b1) (a0, b0)) z1 := by
    refine ContinuousAt.prodMk ?_ ?_
    · by_cases h1 : a1 = a0
      · simp only [p1FactorCoord, h1, ↓reduceIte]; exact continuousAt_fst
      · simp only [p1FactorCoord, h1, ↓reduceIte]; exact continuousAt_fst.inv₀ (hne1 h1)
    · by_cases h2 : b1 = b0
      · simp only [p1FactorCoord, h2, ↓reduceIte]; exact continuousAt_snd
      · simp only [p1FactorCoord, h2, ↓reduceIte]; exact continuousAt_snd.inv₀ (hne2 h2)
  have hev_ne1 : ∀ᶠ k in Filter.atTop, a1 ≠ a0 → (z (idx k)).1 ≠ 0 := by
    by_cases h1 : a1 = a0
    · exact Filter.Eventually.of_forall fun _ h => absurd h1 h
    · filter_upwards [(continuous_fst.continuousAt.tendsto.comp hφ_tend).eventually
        (isOpen_ne.mem_nhds (hne1 h1))] with k hk _ using hk
  have hev_ne2 : ∀ᶠ k in Filter.atTop, b1 ≠ b0 → (z (idx k)).2 ≠ 0 := by
    by_cases h2 : b1 = b0
    · exact Filter.Eventually.of_forall fun _ h => absurd h2 h
    · filter_upwards [(continuous_snd.continuousAt.tendsto.comp hφ_tend).eventually
        (isOpen_ne.mem_nhds (hne2 h2))] with k hk _ using hk
  have hev_ball : ∀ᶠ k in Filter.atTop, ‖p1p1Coord (a1, b1) (a0, b0) (z (idx k)) - z0‖ < ε := by
    have h1 := (hcont_p1.tendsto.comp hφ_tend).eventually
      (Metric.isOpen_ball.mem_nhds (show p1p1Coord (a1, b1) (a0, b0) z1 ∈ Metric.ball z0 ε from
        hz0_eq.symm ▸ Metric.mem_ball_self hε))
    filter_upwards [h1] with k hk
    simpa [dist_eq_norm] using hk
  obtain ⟨k, hk1, hk2, hkb⟩ := (hev_ne1.and (hev_ne2.and hev_ball)).exists
  have hp1_k : P1P1Same (a (idx k)) (b (idx k)) (z (idx k)) a0 b0
      (p1p1Coord (a1, b1) (a0, b0) (z (idx k))) := by
    rw [(hs_mem (ss k)).1, (hs_mem (ss k)).2]
    exact h4c2c_p1p1Same_coord (a1, b1) (a0, b0) (z (idx k)) hk1 hk2
  exact hnot (idx k) _ hkb hp1_k

private lemma h4c2c_comp_sky_surj (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {x x2 : MPt} {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 C1.U C1.O C1.phi) (hAt2 : IsHoloAtlas 5 C2.U C2.O C2.phi)
    (hSky1 : IsSkyAt C1.O C1.phi C1.alpha C1.c C1.Q x)
    (hSky2 : IsSkyAt C2.O C2.phi C2.alpha C2.c C2.Q x2)
    (hHol1 : ∀ a b, IsAtlasHolOn C1.O C1.phi Set.univ (fun z : ℂ × ℂ => C1.Q x a b z))
    (hHol2 : ∀ a b, IsAtlasHolOn C2.O C2.phi Set.univ (fun z : ℂ × ℂ => C2.Q x2 a b z))
    (hVsrc : IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ ab1 ab2 z, p = C1.Q x ab1 ab2 z})
    (hVtgt : IsAtlasNbhd C2.U C2.O C2.phi h.Vtgt {q | ∃ ab1 ab2 z, q = C2.Q x2 ab1 ab2 z})
    (hf : IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f)
    (hfInv : IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q ↔
      AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p)
    (hMapSky : ∀ ab1 ab2 z, ∃ a' b' z',
      AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q x ab1 ab2 z) (C2.Q x2 a' b' z')) :
    ∀ a' b' w, ∃ ab1 ab2 z,
      AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q x ab1 ab2 z) (C2.Q x2 a' b' w) := by
  let S : Bool → Bool → Set (ℂ × ℂ) := fun a' b' =>
    {w | ∃ ab1 ab2 z, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q x ab1 ab2 z) (C2.Q x2 a' b' w)}
  have hS_closed : ∀ a' b', IsClosed (S a' b') := by
    intro a' b'
    rw [← isSeqClosed_iff_isClosed]
    intro wn w hwn hwtend
    have hpre : ∀ n, ∃ a b : Bool, ∃ z : ℂ × ℂ, ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧
        AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q x a b z) (C2.Q x2 a' b' (wn n)) := by
      intro n
      obtain ⟨a0, b0, z0, hm0⟩ := hwn n
      obtain ⟨a1, b1, z1, h1, h2, hp1⟩ := h4c2c_p1p1_unit_rep a0 b0 z0
      obtain ⟨p0, hSp, hp0V, hSq⟩ := hm0
      exact ⟨a1, b1, z1, h1, h2, ⟨p0, h4c2c_atlasSame_trans hAt1
        (hSky1.1 a1 b1 z1 a0 b0 z0 (h4c2c_p1p1Same_symm hp1)) hSp, hp0V, hSq⟩⟩
    choose a b z hz1 hz2 hm using hpre
    let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
    have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
    obtain ⟨a1, b1, hInf⟩ := h4c2c_inf_pair a b
    obtain ⟨s, hs_mono, hs_mem⟩ := h4c2c_inf_subseq hInf
    obtain ⟨z1, _, ss, hφ_mono, hφ_tend⟩ := hKc.tendsto_subseq (fun k => ⟨by simpa using hz1 (s k), by simpa using hz2 (s k)⟩)
    let idx : ℕ → ℕ := fun k => s (ss k)
    have hidx_tend : Filter.Tendsto (fun k => wn (idx k)) Filter.atTop (𝓝 w) :=
      hwtend.comp (hs_mono.comp hφ_mono).tendsto_atTop
    obtain ⟨⟨i0, y0⟩, hSp0, hy0V⟩ := hVsrc.2 _ ⟨a1, b1, z1, rfl⟩
    obtain ⟨i1, hi1_in, hi1_diff⟩ := hHol1 a1 b1 z1 trivial
    have hi0_at : AtlasInChart C1.O (C1.Q x a1 b1 z1) i0 := hSp0.1
    have hov_i : atlasCoord C1.phi (C1.Q x a1 b1 z1) i1 ∈ C1.O i1 i0 :=
      (h4c2c_atlasIn_overlap hAt1 hi1_in.self_of_nhds hi0_at).1
    have hi0_ev : ∀ᶠ k in Filter.atTop, AtlasInChart C1.O (C1.Q x a1 b1 (z (idx k))) i0 ∧
        atlasCoord C1.phi (C1.Q x a1 b1 (z (idx k))) i0 ∈ h.Vsrc i0 := by
      have hdiff_i0 : DifferentiableAt ℂ (fun z' => atlasCoord C1.phi (C1.Q x a1 b1 z') i0) z1 := by
        have hEq : (fun z' => atlasCoord C1.phi (C1.Q x a1 b1 z') i0) =ᶠ[𝓝 z1]
            (fun z' => C1.phi i1 i0 (atlasCoord C1.phi (C1.Q x a1 b1 z') i1)) := by
          filter_upwards [hi1_in, hi1_diff.continuousAt.preimage_mem_nhds
            ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)] with z' h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ i1 i0 _ h1 h2).2.symm
        exact (((hAt1.2.2.2.1 i1 i0).differentiableAt ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)).comp z1 hi1_diff).congr_of_eventuallyEq hEq
      have hin_i0 : ∀ᶠ z' in 𝓝 z1, AtlasInChart C1.O (C1.Q x a1 b1 z') i0 := by
        filter_upwards [hi1_in, hi1_diff.continuousAt.preimage_mem_nhds
          ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)] with z' h1 h2
        exact (hAt1.2.2.2.2.2.2.1 _ i1 i0 _ h1 h2).1
      have hy0_eq : atlasCoord C1.phi (C1.Q x a1 b1 z1) i0 = y0 := hSp0.2
      exact hφ_tend.eventually (hin_i0.and (hdiff_i0.continuousAt.preimage_mem_nhds
        ((hVsrc.1 i0).1.mem_nhds (by rw [hy0_eq]; exact hy0V))))
    have htend_y : Filter.Tendsto (fun k => atlasCoord C1.phi (C1.Q x a1 b1 (z (idx k))) i0)
        Filter.atTop (𝓝 y0) := by
      have hdiff_i0 : DifferentiableAt ℂ (fun z' => atlasCoord C1.phi (C1.Q x a1 b1 z') i0) z1 := by
        have hEq : (fun z' => atlasCoord C1.phi (C1.Q x a1 b1 z') i0) =ᶠ[𝓝 z1]
            (fun z' => C1.phi i1 i0 (atlasCoord C1.phi (C1.Q x a1 b1 z') i1)) := by
          filter_upwards [hi1_in, hi1_diff.continuousAt.preimage_mem_nhds
            ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)] with z' h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ i1 i0 _ h1 h2).2.symm
        exact (((hAt1.2.2.2.1 i1 i0).differentiableAt ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)).comp z1 hi1_diff).congr_of_eventuallyEq hEq
      have hy0_eq : atlasCoord C1.phi (C1.Q x a1 b1 z1) i0 = y0 := hSp0.2
      rw [← hy0_eq]
      exact hdiff_i0.continuousAt.tendsto.comp
        (show Tendsto (fun k => z (idx k)) atTop (𝓝 z1) from hφ_tend)
    obtain ⟨j1, hj1_in, hj1_diff⟩ := hf.2 (i0, y0) hy0V
    obtain ⟨j2, hj2_in, hj2_diff⟩ := hHol2 a' b' w trivial
    have hev_all : ∀ᶠ k in Filter.atTop,
        AtlasInChart C1.O (C1.Q x a1 b1 (z (idx k))) i0 ∧
        atlasCoord C1.phi (C1.Q x a1 b1 (z (idx k))) i0 ∈ h.Vsrc i0 ∧
        AtlasInChart C2.O (h.f (i0, atlasCoord C1.phi (C1.Q x a1 b1 (z (idx k))) i0)) j1 ∧
        AtlasInChart C2.O (C2.Q x2 a' b' (wn (idx k))) j2 :=
      by
        filter_upwards [hi0_ev, htend_y.eventually hj1_in, hidx_tend.eventually hj2_in] with k hk₀ hk₁ hk₂
        exact ⟨hk₀.1, hk₀.2, hk₁, hk₂⟩
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev_all
    have hHaus : AtlasSame C2.O C2.phi (j1, atlasCoord C2.phi (h.f (i0, y0)) j1)
        (j2, atlasCoord C2.phi (C2.Q x2 a' b' w) j2) := hAt2.2.2.2.2.2.2.2 j1 j2
      (atlasCoord C2.phi (h.f (i0, y0)) j1) ((hAt2.2.1 j1 _).2 (hAt2.2.2.2.2.1 _ _ hj1_in.self_of_nhds))
      (atlasCoord C2.phi (C2.Q x2 a' b' w) j2) ((hAt2.2.1 j2 _).2 (hAt2.2.2.2.2.1 _ _ hj2_in.self_of_nhds))
      ⟨fun k => atlasCoord C2.phi (h.f (i0, atlasCoord C1.phi (C1.Q x a1 b1 (z (idx (k + N0)))) i0)) j1,
       fun k => by
         have ⟨hk1, hk2, hk3, hk4⟩ := hN0 (k + N0) (Nat.le_add_left N0 k)
         have hmk := hm (idx (k + N0))
         rw [(hs_mem (ss (k + N0))).1, (hs_mem (ss (k + N0))).2] at hmk
         have hc := h4c2c_atlasMapsTo_coord hAt1 hAt2 hf hk1 hk2 hk4 hmk
         exact (h4c2c_atlasIn_overlap hAt2 hk3 hc.1).1,
       (hj1_diff.continuousAt.tendsto.comp htend_y).comp (tendsto_add_atTop_nat N0),
       by
         have hEq : (fun k => C2.phi j1 j2 (atlasCoord C2.phi
             (h.f (i0, atlasCoord C1.phi (C1.Q x a1 b1 (z (idx (k + N0)))) i0)) j1)) =
             fun k => atlasCoord C2.phi (C2.Q x2 a' b' (wn (idx (k + N0)))) j2 := funext fun k => by
           have ⟨hk1, hk2, hk3, hk4⟩ := hN0 (k + N0) (Nat.le_add_left N0 k)
           have hmk := hm (idx (k + N0))
           rw [(hs_mem (ss (k + N0))).1, (hs_mem (ss (k + N0))).2] at hmk
           have hc := h4c2c_atlasMapsTo_coord hAt1 hAt2 hf hk1 hk2 hk4 hmk
           exact ((h4c2c_atlasIn_overlap hAt2 hk3 hc.1).2).trans hc.2
         rw [hEq]; exact (hj2_diff.continuousAt.tendsto.comp hidx_tend).comp (tendsto_add_atTop_nat N0)⟩
    have hSame_f : AtlasSame C2.O C2.phi (h.f (i0, y0)) (C2.Q x2 a' b' w) :=
      h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_coord hj1_in.self_of_nhds)
        (h4c2c_atlasSame_trans hAt2 hHaus (h4c2c_atlasSame_symm hAt2 (h4c2c_atlasSame_coord hj2_in.self_of_nhds)))
    exact ⟨a1, b1, z1, ⟨(i0, y0), hSp0, hy0V, hSame_f⟩⟩
  have hS_open : ∀ a' b', IsOpen (S a' b') := by
    intro a' b'
    rw [Metric.isOpen_iff]
    intro w0 ⟨a0, b0, z0, hm0⟩
    obtain ⟨⟨i0, y0⟩, hSp0, hy0V, hSq0⟩ := hm0
    obtain ⟨j0, hj0_in, hj0_diff⟩ := hHol2 a' b' w0 trivial
    have hj0_at := hj0_in.self_of_nhds
    have hfj0_at : AtlasInChart C2.O (h.f (i0, y0)) j0 :=
      (h4c2c_atlasSame_trans hAt2 hSq0 (h4c2c_atlasSame_coord hj0_at)).1
    have hfj0_coord : atlasCoord C2.phi (h.f (i0, y0)) j0 = atlasCoord C2.phi (C2.Q x2 a' b' w0) j0 :=
      (h4c2c_atlasSame_trans hAt2 hSq0 (h4c2c_atlasSame_coord hj0_at)).2
    -- Local differentiability of Q1 in chart i0 and h.f in chart j0
    obtain ⟨i1, hi1_in, hi1_diff⟩ := hHol1 a0 b0 z0 trivial
    have hov_i := (h4c2c_atlasIn_overlap hAt1 hi1_in.self_of_nhds hSp0.1).1
    have hQ1_in_ev : ∀ᶠ z in 𝓝 z0, AtlasInChart C1.O (C1.Q x a0 b0 z) i0 := by
      filter_upwards [hi1_in, hi1_diff.continuousAt.preimage_mem_nhds
        ((hAt1.2.1 i1 i0).1.mem_nhds hov_i)] with z h1 h2
      exact (hAt1.2.2.2.2.2.2.1 _ i1 i0 _ h1 h2).1
    let Q1c : ℂ × ℂ → P9Pt := fun z => atlasCoord C1.phi (C1.Q x a0 b0 z) i0
    have hQ1c_diff : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ Q1c z := by
      have hO_z := (hi1_diff.continuousAt.preimage_mem_nhds ((hAt1.2.1 i1 i0).1.mem_nhds hov_i))
      have hopen_hol : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ (fun z' => atlasCoord C1.phi (C1.Q x a0 b0 z') i1) z := by
        have hopen1 : IsOpen {z : ℂ × ℂ | AtlasInChart C1.O (C1.Q x a0 b0 z) i1} := by
          rw [Metric.isOpen_iff]; intro z hz
          obtain ⟨i2, hi2_in, hi2_diff⟩ := hHol1 a0 b0 z trivial
          have hov2 := (h4c2c_atlasIn_overlap hAt1 hi2_in.self_of_nhds hz).1
          obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
            (hi2_in.and (hi2_diff.continuousAt.preimage_mem_nhds ((hAt1.2.1 i2 i1).1.mem_nhds hov2)))
          exact ⟨r, hr, fun z' hz' => let ⟨h1, h2⟩ := hsub (Metric.mem_ball.mp hz');
            (hAt1.2.2.2.2.2.2.1 _ i2 i1 _ h1 h2).1⟩
        filter_upwards [hopen1.mem_nhds hi1_in.self_of_nhds] with z hz
        obtain ⟨i2, hi2_in, hi2_diff⟩ := hHol1 a0 b0 z trivial
        have hov2 := (h4c2c_atlasIn_overlap hAt1 hi2_in.self_of_nhds hz).1
        have hEq : (fun z' => atlasCoord C1.phi (C1.Q x a0 b0 z') i1) =ᶠ[𝓝 z]
            (fun z' => C1.phi i2 i1 (atlasCoord C1.phi (C1.Q x a0 b0 z') i2)) := by
          filter_upwards [hi2_in, hi2_diff.continuousAt.preimage_mem_nhds
            ((hAt1.2.1 i2 i1).1.mem_nhds hov2)] with z' h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ i2 i1 _ h1 h2).2.symm
        exact (((hAt1.2.2.2.1 i2 i1).differentiableAt ((hAt1.2.1 i2 i1).1.mem_nhds hov2)).comp z hi2_diff).congr_of_eventuallyEq hEq
      filter_upwards [hi1_in, hO_z, hopen_hol] with z hz1 hz2 hdz
      have hEq : Q1c =ᶠ[𝓝 z] (fun z' => C1.phi i1 i0 (atlasCoord C1.phi (C1.Q x a0 b0 z') i1)) := by
        have hnh1 : ∀ᶠ z' in 𝓝 z, AtlasInChart C1.O (C1.Q x a0 b0 z') i1 := by
          obtain ⟨i2, hi2_in, hi2_diff⟩ := hHol1 a0 b0 z trivial
          have hov2 := (h4c2c_atlasIn_overlap hAt1 hi2_in.self_of_nhds hz1).1
          filter_upwards [hi2_in, hi2_diff.continuousAt.preimage_mem_nhds
            ((hAt1.2.1 i2 i1).1.mem_nhds hov2)] with z' h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ i2 i1 _ h1 h2).1
        filter_upwards [hnh1, hdz.continuousAt.preimage_mem_nhds ((hAt1.2.1 i1 i0).1.mem_nhds hz2)] with z' h1 h2
        exact (hAt1.2.2.2.2.2.2.1 _ i1 i0 _ h1 h2).2.symm
      exact (((hAt1.2.2.2.1 i1 i0).differentiableAt ((hAt1.2.1 i1 i0).1.mem_nhds hz2)).comp z hdz).congr_of_eventuallyEq hEq
    -- Local differentiability of E : w ↦ atlasCoord C2.phi (C2.Q x2 a' b' w) j0 near w0
    let E : ℂ × ℂ → P9Pt := fun w => atlasCoord C2.phi (C2.Q x2 a' b' w) j0
    have hE_diff_nhds : ∀ᶠ w in 𝓝 w0, DifferentiableAt ℂ E w := by
      have hopenE : IsOpen {w : ℂ × ℂ | AtlasInChart C2.O (C2.Q x2 a' b' w) j0} := by
        rw [Metric.isOpen_iff]; intro w hw
        obtain ⟨j1, hj1_in, hj1_diff⟩ := hHol2 a' b' w trivial
        have hov1 := (h4c2c_atlasIn_overlap hAt2 hj1_in.self_of_nhds hw).1
        obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
          (hj1_in.and (hj1_diff.continuousAt.preimage_mem_nhds ((hAt2.2.1 j1 j0).1.mem_nhds hov1)))
        exact ⟨r, hr, fun w' hw' => let ⟨h1, h2⟩ := hsub (Metric.mem_ball.mp hw');
          (hAt2.2.2.2.2.2.2.1 _ j1 j0 _ h1 h2).1⟩
      filter_upwards [hopenE.mem_nhds hj0_at] with w hw
      obtain ⟨j1, hj1_in, hj1_diff⟩ := hHol2 a' b' w trivial
      have hov1 := (h4c2c_atlasIn_overlap hAt2 hj1_in.self_of_nhds hw).1
      have hEq : E =ᶠ[𝓝 w] (fun w' => C2.phi j1 j0 (atlasCoord C2.phi (C2.Q x2 a' b' w') j1)) := by
        filter_upwards [hj1_in, hj1_diff.continuousAt.preimage_mem_nhds
          ((hAt2.2.1 j1 j0).1.mem_nhds hov1)] with w' h1 h2
        exact (hAt2.2.2.2.2.2.2.1 _ j1 j0 _ h1 h2).2.symm
      exact (((hAt2.2.2.2.1 j1 j0).differentiableAt ((hAt2.2.1 j1 j0).1.mem_nhds hov1)).comp w hj1_diff).congr_of_eventuallyEq hEq
    -- Local differentiability of F : y ↦ atlasCoord C2.phi (h.f (i0, y)) j0 near y0 and injectivity of fderiv F y0
    let F : P9Pt → P9Pt := fun y => atlasCoord C2.phi (h.f (i0, y)) j0
    have hF_in_ev : ∀ᶠ y in 𝓝 y0, y ∈ h.Vsrc i0 ∧ AtlasInChart C2.O (h.f (i0, y)) j0 := by
      obtain ⟨j1, hj1_in, hj1_diff⟩ := hf.2 (i0, y0) hy0V
      have hov1 := (h4c2c_atlasIn_overlap hAt2 hj1_in.self_of_nhds hfj0_at).1
      filter_upwards [(hVsrc.1 i0).1.mem_nhds hy0V, hj1_in,
        hj1_diff.continuousAt.preimage_mem_nhds ((hAt2.2.1 j1 j0).1.mem_nhds hov1)] with y h1 h2 h3
      exact ⟨h1, (hAt2.2.2.2.2.2.2.1 _ j1 j0 _ h2 h3).1⟩
    have hF_diff_nhds : ∀ᶠ y in 𝓝 y0, DifferentiableAt ℂ F y := by
      have hopenF : IsOpen {y | y ∈ h.Vsrc i0 ∧ AtlasInChart C2.O (h.f (i0, y)) j0} := by
        rw [Metric.isOpen_iff]; intro y ⟨hyV, hyj⟩
        obtain ⟨j1, hj1_in, hj1_diff⟩ := hf.2 (i0, y) hyV
        have hov1 := (h4c2c_atlasIn_overlap hAt2 hj1_in.self_of_nhds hyj).1
        have hVsrc_ev : ∀ᶠ y' in 𝓝 y, y' ∈ h.Vsrc i0 := (hVsrc.1 i0).1.mem_nhds hyV
        obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp
          (hVsrc_ev.and (hj1_in.and
            (hj1_diff.continuousAt.preimage_mem_nhds ((hAt2.2.1 j1 j0).1.mem_nhds hov1))))
        exact ⟨r, hr, fun y' hy' => let ⟨h1, h2, h3⟩ := hsub (Metric.mem_ball.mp hy');
          ⟨h1, (hAt2.2.2.2.2.2.2.1 _ j1 j0 _ h2 h3).1⟩⟩
      filter_upwards [hopenF.mem_nhds ⟨hy0V, hfj0_at⟩] with y ⟨hyV, hyj⟩
      obtain ⟨j1, hj1_in, hj1_diff⟩ := hf.2 (i0, y) hyV
      have hov1 := (h4c2c_atlasIn_overlap hAt2 hj1_in.self_of_nhds hyj).1
      have hEq : F =ᶠ[𝓝 y] (fun y' => C2.phi j1 j0 (atlasCoord C2.phi (h.f (i0, y')) j1)) := by
        filter_upwards [hj1_in, hj1_diff.continuousAt.preimage_mem_nhds
          ((hAt2.2.1 j1 j0).1.mem_nhds hov1)] with y' h1 h2
        exact (hAt2.2.2.2.2.2.2.1 _ j1 j0 _ h1 h2).2.symm
      exact (((hAt2.2.2.2.1 j1 j0).differentiableAt ((hAt2.2.1 j1 j0).1.mem_nhds hov1)).comp y hj1_diff).congr_of_eventuallyEq hEq
    -- Left-inverse of fderiv F y0 via h.fInv
    have hF_inj : Function.Injective (fderiv ℂ F y0) := by
      obtain ⟨⟨k0, u0⟩, hSk0, hu0V⟩ := hVtgt.2 _ ⟨a', b', w0, rfl⟩
      have hm_inv := (hbij (i0, y0) (k0, u0)).mp
        ⟨(i0, y0), h4c2c_atlasSame_refl hAt1 ((hVsrc.1 i0).2 hy0V), hy0V,
         h4c2c_atlasSame_trans hAt2 hSq0 hSk0⟩
      have hk0_at : AtlasInChart C2.O (h.f (i0, y0)) k0 :=
        (h4c2c_atlasSame_trans hAt2 hSq0 hSk0).1
      have hu0_eq : atlasCoord C2.phi (k0, u0) k0 = u0 :=
        (hAt2.2.2.1 k0).2 u0 ((hVtgt.1 k0).2 hu0V)
      have hInv_at : AtlasInChart C1.O (h.fInv (k0, u0)) i0 := by
        have h := h4c2c_atlasMapsTo_coord hAt2 hAt1 hfInv
          (h4c2c_atlasSame_refl hAt2 ((hVtgt.1 k0).2 hu0V)).1
          (show atlasCoord C2.phi (k0, u0) k0 ∈ h.Vtgt k0 from hu0_eq.symm ▸ hu0V)
          (h4c2c_atlasSame_refl hAt1 ((hVsrc.1 i0).2 hy0V)).1 hm_inv
        simpa only [hu0_eq] using h.1
      obtain ⟨i2, hi2_in, hi2_diff⟩ := hfInv.2 (k0, u0) hu0V
      have hov2 := (h4c2c_atlasIn_overlap hAt1 hi2_in.self_of_nhds hInv_at).1
      have hFInv_diff : DifferentiableAt ℂ (fun u => atlasCoord C1.phi (h.fInv (k0, u)) i0) u0 := by
        have hEq : (fun u => atlasCoord C1.phi (h.fInv (k0, u)) i0) =ᶠ[𝓝 u0]
            (fun u => C1.phi i2 i0 (atlasCoord C1.phi (h.fInv (k0, u)) i2)) := by
          filter_upwards [hi2_in, hi2_diff.continuousAt.preimage_mem_nhds
            ((hAt1.2.1 i2 i0).1.mem_nhds hov2)] with u h1 h2
          exact (hAt1.2.2.2.2.2.2.1 _ i2 i0 _ h1 h2).2.symm
        exact (((hAt1.2.2.2.1 i2 i0).differentiableAt ((hAt1.2.1 i2 i0).1.mem_nhds hov2)).comp u0 hi2_diff).congr_of_eventuallyEq hEq
      have hov_jk := (h4c2c_atlasIn_overlap hAt2 hfj0_at hk0_at).1
      have hphi_eq : C2.phi j0 k0 (F y0) = u0 := by
        have h1 := (h4c2c_atlasIn_overlap hAt2 hfj0_at hk0_at).2
        have h2 : atlasCoord C2.phi (h.f (i0, y0)) k0 = u0 := (h4c2c_atlasSame_trans hAt2 hSq0 hSk0).2
        exact h1.trans h2
      let Hinv : P9Pt → P9Pt := fun u => atlasCoord C1.phi (h.fInv (k0, C2.phi j0 k0 u)) i0
      have hHinv_diff : DifferentiableAt ℂ Hinv (F y0) := by
        have hd1 : DifferentiableAt ℂ (C2.phi j0 k0) (F y0) :=
          (hAt2.2.2.2.1 j0 k0).differentiableAt ((hAt2.2.1 j0 k0).1.mem_nhds hov_jk)
        have hd2 : DifferentiableAt ℂ (fun u => atlasCoord C1.phi (h.fInv (k0, u)) i0) (C2.phi j0 k0 (F y0)) := by
          rw [hphi_eq]; exact hFInv_diff
        exact hd2.comp (F y0) hd1
      have hcomp_id : (fun y => Hinv (F y)) =ᶠ[𝓝 y0] id := by
        have hcontF := hF_diff_nhds.self_of_nhds.continuousAt
        have hcontPhi : ContinuousAt (C2.phi j0 k0) (F y0) :=
          ((hAt2.2.2.2.1 j0 k0).differentiableAt ((hAt2.2.1 j0 k0).1.mem_nhds hov_jk)).continuousAt
        have hCoeffV : C2.phi j0 k0 (F y0) ∈ h.Vtgt k0 := hphi_eq.symm ▸ hu0V
        filter_upwards [hF_in_ev,
          hcontF.preimage_mem_nhds ((hAt2.2.1 j0 k0).1.mem_nhds hov_jk),
          (hcontPhi.comp hcontF).preimage_mem_nhds ((hVtgt.1 k0).1.mem_nhds hCoeffV)] with y ⟨hyV, hyj⟩ hyjk hykV
        have hSjk : AtlasSame C2.O C2.phi (h.f (i0, y)) (k0, C2.phi j0 k0 (F y)) :=
          h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_coord hyj) (h4c2c_atlasSame_coord hyjk)
        have hmi := (hbij (i0, y) (k0, C2.phi j0 k0 (F y))).mp
          ⟨(i0, y), h4c2c_atlasSame_refl hAt1 ((hVsrc.1 i0).2 hyV), hyV, hSjk⟩
        have h1 : atlasCoord C1.phi (i0, y) i0 = y := (hAt1.2.2.1 i0).2 y ((hVsrc.1 i0).2 hyV)
        have h2 : atlasCoord C2.phi (k0, C2.phi j0 k0 (F y)) k0 = C2.phi j0 k0 (F y) :=
          (hAt2.2.2.1 k0).2 _ ((hVtgt.1 k0).2 hykV)
        have hcr := h4c2c_atlasMapsTo_coord hAt2 hAt1 hfInv
          (h4c2c_atlasSame_refl hAt2 ((hVtgt.1 k0).2 hykV)).1
          (h2.symm ▸ hykV) (h4c2c_atlasSame_refl hAt1 ((hVsrc.1 i0).2 hyV)).1 hmi
        simpa [Hinv, h1, h2] using hcr.2
      have hderiv := (hHinv_diff.hasFDerivAt.comp y0 hF_diff_nhds.self_of_nhds.hasFDerivAt).congr_of_eventuallyEq hcomp_id.symm
      have hEqd := hderiv.unique (hasFDerivAt_id y0)
      intro v1 v2 hv
      have h1 := congrArg (fun L => L v1) hEqd
      have h2 := congrArg (fun L => L v2) hEqd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hv]
    -- Build analytic local left inverse ψInv of L ∘ E near w0
    obtain ⟨L, hL⟩ := h4c2c_exists_left_inv_c2_p9 (fderiv ℂ E w0) (hSky2.2.1.2 a' b' w0 j0 hj0_at)
    let ψ : ℂ × ℂ → ℂ × ℂ := fun w => L (E w)
    have hψ_an : AnalyticAt ℂ ψ w0 := by
      obtain ⟨rE, hrE, hsubE⟩ := Metric.eventually_nhds_iff.mp hE_diff_nhds
      have hE_an : AnalyticOnNhd ℂ E (Metric.ball w0 rE) :=
        hC2a.1.2.1 (ℂ × ℂ) 5 (Metric.ball w0 rE) E Metric.isOpen_ball
          (fun w hw => (hsubE (Metric.mem_ball.mp hw)).differentiableWithinAt)
      exact (L.analyticAt (E w0)).comp (hE_an w0 (Metric.mem_ball_self hrE))
    have hψ_fderiv : HasStrictFDerivAt ψ (ContinuousLinearMap.id ℂ (ℂ × ℂ)) w0 := by
      have hfd : HasFDerivAt ψ (ContinuousLinearMap.id ℂ (ℂ × ℂ)) w0 := by
        have h1 := L.hasFDerivAt.comp w0 hE_diff_nhds.self_of_nhds.hasFDerivAt
        have hEqL : L.comp (fderiv ℂ E w0) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
          exact ContinuousLinearMap.ext fun v => hL v
        rwa [hEqL] at h1
      have hsf := hψ_an.hasStrictFDerivAt
      exact hsf.congr_fderiv (hsf.hasFDerivAt.unique hfd)
    have hψ_eq : HasStrictFDerivAt ψ
        ((ContinuousLinearEquiv.refl ℂ (ℂ × ℂ)) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) w0 := hψ_fderiv
    let eψ := hψ_eq.toOpenPartialHomeomorph ψ
    have heψ_mem : w0 ∈ eψ.source := hψ_eq.mem_toOpenPartialHomeomorph_source
    obtain ⟨ε, hε, hball_ε⟩ := Metric.isOpen_iff.mp eψ.open_source w0 heψ_mem
    obtain ⟨δ, hδ, hnear⟩ := h4c2c_sky_seq_patch_near hAt2 hSky2.1 hSky2.2.1 hHol2 hj0_at ε hε
    -- G(z) = F(Q1c(z)) lands on C2.Q x2 near E(w0), so w_fn(z) = eψ.symm (L (G z)) obeys E(w_fn z) = G z
    let G : ℂ × ℂ → P9Pt := fun z => F (Q1c z)
    have hQ1c_z0 : Q1c z0 = y0 := hSp0.2
    have hG_z0 : G z0 = E w0 := by
      change F (Q1c z0) = E w0
      rw [hQ1c_z0]
      exact hfj0_coord
    have hG_an : AnalyticAt ℂ G z0 := by
      have hQ1_an : AnalyticAt ℂ Q1c z0 := by
        obtain ⟨r1, hr1, hsub1⟩ := Metric.eventually_nhds_iff.mp hQ1c_diff
        exact (hC2a.1.2.1 (ℂ × ℂ) 5 (Metric.ball z0 r1) Q1c Metric.isOpen_ball
          (fun z hz => (hsub1 (Metric.mem_ball.mp hz)).differentiableWithinAt)) z0 (Metric.mem_ball_self hr1)
      have hF_an : AnalyticAt ℂ F y0 := by
        obtain ⟨rF, hrF, hsubF⟩ := Metric.eventually_nhds_iff.mp hF_diff_nhds
        exact (hC2a.1.2.1 P9Pt 5 (Metric.ball y0 rF) F Metric.isOpen_ball
          (fun y hy => (hsubF (Metric.mem_ball.mp hy)).differentiableWithinAt)) y0 (Metric.mem_ball_self hrF)
      have hy0_eq : Q1c z0 = y0 := hSp0.2
      exact (by rw [hy0_eq]; exact hF_an : AnalyticAt ℂ F (Q1c z0)).comp hQ1_an
    let w_fn : ℂ × ℂ → ℂ × ℂ := fun z => eψ.symm (L (G z))
    have hw_z0 : w_fn z0 = w0 := by
      dsimp only [w_fn]; rw [hG_z0]; exact eψ.left_inv heψ_mem
    have hLG_ev : ∀ᶠ z in 𝓝 z0, AtlasInChart C1.O (C1.Q x a0 b0 z) i0 ∧
        Q1c z ∈ h.Vsrc i0 ∧ AtlasInChart C2.O (h.f (i0, Q1c z)) j0 ∧
        ‖G z - E w0‖ < δ := by
      have hQ1_cont := hQ1c_diff.self_of_nhds.continuousAt
      have hF_ev : ∀ᶠ y in 𝓝 (Q1c z0), y ∈ h.Vsrc i0 ∧ AtlasInChart C2.O (h.f (i0, y)) j0 :=
        hQ1c_z0.symm ▸ hF_in_ev
      have hF_ev_z := hQ1_cont.eventually hF_ev
      have hG_dist := hG_an.continuousAt.eventually
        (Metric.isOpen_ball.mem_nhds
          (show G z0 ∈ Metric.ball (E w0) δ from hG_z0.symm ▸ Metric.mem_ball_self hδ))
      filter_upwards [hQ1_in_ev, hF_ev_z, hG_dist] with z h1 h2 h3
      exact ⟨h1, h2.1, h2.2, by simpa [dist_eq_norm] using h3⟩
    have hE_wfn_ev : ∀ᶠ z in 𝓝 z0, E (w_fn z) = G z ∧
        AtlasInChart C2.O (C2.Q x2 a' b' (w_fn z)) j0 ∧
        AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f (C1.Q x a0 b0 z) (C2.Q x2 a' b' (w_fn z)) := by
      filter_upwards [hLG_ev] with z ⟨hzIn, hzV, hfzj, hdist⟩
      obtain ⟨a1, b1, w1, hm1⟩ := hMapSky a0 b0 z
      have hS_f1 : AtlasSame C2.O C2.phi (h.f (i0, Q1c z)) (C2.Q x2 a1 b1 w1) := by
        obtain ⟨p0, hSp, hp0V, hSq⟩ := hm1
        have hS1 := h4c2c_atlasSame_trans hAt1 (h4c2c_atlasSame_symm hAt1 (h4c2c_atlasSame_coord hzIn)) hSp
        exact h4c2c_atlasSame_trans hAt2 (hf.1 _ _ hzV hp0V hS1) hSq
      have hw1_j0 : AtlasInChart C2.O (C2.Q x2 a1 b1 w1) j0 :=
        (h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 hS_f1) (h4c2c_atlasSame_coord hfzj)).1
      have hw1_eq : atlasCoord C2.phi (C2.Q x2 a1 b1 w1) j0 = G z :=
        (h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 hS_f1) (h4c2c_atlasSame_coord hfzj)).2
      obtain ⟨w2, hw2_ball, hp1_w2⟩ := hnear a1 b1 w1 hw1_j0 (by rw [hw1_eq]; exact hdist)
      have hS_w12 := hSky2.1 a1 b1 w1 a' b' w2 hp1_w2
      have hw2_j0 : AtlasInChart C2.O (C2.Q x2 a' b' w2) j0 :=
        (h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 hS_w12) (h4c2c_atlasSame_coord hw1_j0)).1
      have hEw2 : E w2 = G z :=
        ((h4c2c_atlasSame_trans hAt2 (h4c2c_atlasSame_symm hAt2 hS_w12) (h4c2c_atlasSame_coord hw1_j0)).2).trans hw1_eq
      have hw2_eq : w_fn z = w2 := by
        dsimp only [w_fn]; rw [← hEw2]
        exact eψ.left_inv (hball_ε (by simpa [dist_eq_norm] using hw2_ball))
      rw [hw2_eq]
      exact ⟨hEw2, hw2_j0, ⟨(i0, Q1c z), (h4c2c_atlasSame_coord hzIn), hzV, h4c2c_atlasSame_trans hAt2 hS_f1 hS_w12⟩⟩
    -- w_fn has strict invertible fderiv at z0, hence maps a neighborhood of z0 onto a neighborhood of w0
    have heψ_inv_sf : HasStrictFDerivAt eψ.symm (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (ψ w0) :=
      hψ_eq.to_localInverse
    have hLG_sf : HasStrictFDerivAt (fun z => L (G z)) (L.comp (fderiv ℂ G z0)) z0 := by
      have h1 := ((L.analyticAt (G z0)).comp hG_an).hasStrictFDerivAt
      have h2 := L.hasFDerivAt.comp z0 hG_an.differentiableAt.hasFDerivAt
      exact h1.congr_fderiv (h1.hasFDerivAt.unique h2)
    have hwfn_sf : HasStrictFDerivAt w_fn (L.comp (fderiv ℂ G z0)) z0 := by
      have hout : HasStrictFDerivAt eψ.symm (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (L (G z0)) :=
        (show ψ w0 = L (G z0) from congrArg L hG_z0.symm) ▸ heψ_inv_sf
      exact (hout.comp z0 hLG_sf).congr_fderiv (ContinuousLinearMap.id_comp _)
    have hwfn_inj : Function.Injective (L.comp (fderiv ℂ G z0)) := by
      have hout : HasFDerivAt E (fderiv ℂ E w0) (w_fn z0) :=
        hw_z0.symm ▸ hE_diff_nhds.self_of_nhds.hasFDerivAt
      have hG_eq : G =ᶠ[𝓝 z0] E ∘ w_fn :=
        hE_wfn_ev.mono fun _ hz => hz.1.symm
      have hcomp := (hout.comp z0 hwfn_sf.hasFDerivAt).congr_of_eventuallyEq hG_eq
      have hEq1 : (fderiv ℂ E w0).comp (L.comp (fderiv ℂ G z0)) = fderiv ℂ G z0 :=
        hcomp.unique hG_an.differentiableAt.hasFDerivAt
      have hG_fd : fderiv ℂ G z0 = (fderiv ℂ F y0).comp (fderiv ℂ Q1c z0) := by
        have h1 := (by rw [hQ1c_z0]; exact hF_diff_nhds.self_of_nhds.hasFDerivAt :
          HasFDerivAt F (fderiv ℂ F y0) (Q1c z0)).comp z0 hQ1c_diff.self_of_nhds.hasFDerivAt
        exact h1.fderiv
      have hG_inj : Function.Injective (fderiv ℂ G z0) := by
        rw [hG_fd]; exact hF_inj.comp (hSky1.2.1.2 a0 b0 z0 i0 hSp0.1)
      intro v1 v2 hv
      apply hG_inj
      rw [← hEq1]; simp only [ContinuousLinearMap.comp_apply, hv]
    obtain ⟨ew, hew⟩ := h4c2c_cle_of_inj_c2 (L.comp (fderiv ℂ G z0)) hwfn_inj
    have hwfn_sf' : HasStrictFDerivAt w_fn (ew : (ℂ × ℂ) →L[ℂ] ℂ × ℂ) z0 := by rwa [hew]
    let Hw := hwfn_sf'.toOpenPartialHomeomorph w_fn
    have hHw_mem : z0 ∈ Hw.source := hwfn_sf'.mem_toOpenPartialHomeomorph_source
    have hHw_tgt : w0 ∈ Hw.target := by
      rw [← hw_z0]; exact Hw.map_source hHw_mem
    have hHw_pre : Hw.symm w0 = z0 := by
      rw [← hw_z0]
      exact Hw.left_inv hHw_mem
    have hHw_ev := (Hw.continuousAt_symm hHw_tgt).eventually (hHw_pre.symm ▸ hE_wfn_ev)
    have hTgt_ev : ∀ᶠ w in 𝓝 w0, w ∈ Hw.target := Hw.open_target.mem_nhds hHw_tgt
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp (hTgt_ev.and hHw_ev)
    refine ⟨r, hr, fun w hw => ?_⟩
    have ⟨hwt, hEw⟩ := hsub (Metric.mem_ball.mp hw)
    have hww : w_fn (Hw.symm w) = w := Hw.right_inv hwt
    rw [hww] at hEw
    exact ⟨a0, b0, Hw.symm w, hEw.2.2⟩
  -- Clopen in connected ℂ × ℂ, nonempty in one patch, spreads to all 4 patches via (1, 1)
  have hS_dich : ∀ a' b', S a' b' = ∅ ∨ S a' b' = Set.univ := fun a' b' =>
    isClopen_iff.mp ⟨hS_closed a' b', hS_open a' b'⟩
  obtain ⟨a0', b0', z0', hm0'⟩ := hMapSky false false (0, 0)
  have hS0 : S a0' b0' = Set.univ :=
    (hS_dich a0' b0').resolve_left (Set.nonempty_iff_ne_empty.mp ⟨z0', false, false, (0, 0), hm0'⟩)
  have h11_0 : ((1 : ℂ), (1 : ℂ)) ∈ S a0' b0' := by rw [hS0]; trivial
  obtain ⟨ab1_0, ab2_0, z1_0, hm11⟩ := h11_0
  intro a' b' w
  have h11_ab : ((1 : ℂ), (1 : ℂ)) ∈ S a' b' := by
    refine ⟨ab1_0, ab2_0, z1_0, ?_⟩
    obtain ⟨p0, hSp, hp0V, hSq⟩ := hm11
    have hp1 : P1P1Same a0' b0' (1, 1) a' b' (1, 1) := by
      cases a0' <;> cases a' <;> cases b0' <;> cases b' <;> simp [P1P1Same, P1Same]
    exact ⟨p0, hSp, hp0V, h4c2c_atlasSame_trans hAt2 hSq (hSky2.1 a0' b0' (1, 1) a' b' (1, 1) hp1)⟩
  have hSab : S a' b' = Set.univ :=
    (hS_dich a' b').resolve_left (Set.nonempty_iff_ne_empty.mp ⟨(1, 1), h11_ab⟩)
  have hw_mem : w ∈ S a' b' := by rw [hSab]; trivial
  exact hw_mem

private lemma h4c2c_exact_op_p1p1_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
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

private lemma h4c2c_exact_op_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩

private lemma h4c2c_exact_op_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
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

private lemma h4c2c_exact_op_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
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

private lemma h4c2c_exact_op_atlas_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

private lemma h4c2c_exact_op_atlas_inChart_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') a := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c2c_exact_op_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).1

private lemma h4c2c_exact_op_atlasCoord_diffAt {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    DifferentiableAt ℂ (fun y' => atlasCoord phi (f y') a) y := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c2c_exact_op_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  have hcomp : DifferentiableAt ℂ (fun y' => phi j a (atlasCoord phi (f y') j)) y :=
    ((hAt.2.2.2.1 j a).differentiableAt ((hAt.2.1 j a).1.mem_nhds hj_ja)).comp y hj_diff
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).2.symm

private theorem moving_patch_cover_near {ι κ : Type} {O : IndependentOperatorTuple ι}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY) (ref : κ → ι) (U' : κ → Set P9Pt)
    (hOU' : ∀ a, IsOpen (U' a)) : ∀ (x0 : MPt) (Wx : Set MPt), IsOpen Wx → x0 ∈ Wx →
    (∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (Wx ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => O.Q y.1 ab1 ab2 y.2)) →
    (∀ x ∈ Wx, IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x) →
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
      let τ := O.modPatch (ref a)
      (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart O.OY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
      atlasCoord O.phiY (O.Q x0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ U' a) →
    ∃ Wp : Set MPt, Wp ∈ 𝓝 x0 ∧ IsOpen Wp ∧ Wp ⊆ Wx ∧
      ∀ x ∈ Wp, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
        let τ := O.modPatch (ref a)
        (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∧
        atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref a) ∈ U' a := by
  intro x0 Wx hOWx hx0W hQ_hol_x hSky_x hP0
  let D1 : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK_D1 : IsCompact D1 := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hChart : ∀ (ab1 ab2 : Bool), ∃ δ > 0, Metric.ball x0 δ ⊆ Wx ∧
      ∀ x ∈ Metric.ball x0 δ, ∀ w ∈ D1, ∃ a : κ,
        let τ := O.modPatch (ref a)
        (ab1 ≠ τ.1 → w.1 ≠ 0) ∧ (ab2 ≠ τ.2 → w.2 ≠ 0) ∧
        AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w)) (ref a) ∧
        atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w)) (ref a) ∈ U' a := by
    intro ab1 ab2
    have hloc : ∀ w ∈ D1, ∃ (a : κ) (δw : ℝ), 0 < δw ∧ Metric.ball x0 δw ⊆ Wx ∧
        ∀ x ∈ Metric.ball x0 δw, ∀ w' ∈ Metric.ball w δw,
          let τ := O.modPatch (ref a)
          (ab1 ≠ τ.1 → w'.1 ≠ 0) ∧ (ab2 ≠ τ.2 → w'.2 ≠ 0) ∧
          AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w')) (ref a) ∧
          atlasCoord O.phiY (O.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ w')) (ref a) ∈ U' a := by
      intro w _
      obtain ⟨a, hne1, hne2, hIn, hMem⟩ := hP0 ab1 ab2 w
      let τ := O.modPatch (ref a)
      have hCont_p1 : ContinuousAt (fun p : MPt × (ℂ × ℂ) => (p.1, p1p1Coord (ab1, ab2) τ p.2)) (x0, w) := by
        refine continuous_fst.continuousAt.prodMk (ContinuousAt.prodMk ?_ ?_)
        · dsimp only [p1p1Coord, p1FactorCoord]; by_cases h1 : ab1 = τ.1
          · simp only [h1, ↓reduceIte]; exact (continuous_fst.comp continuous_snd).continuousAt
          · simp only [h1, ↓reduceIte]; exact (continuous_fst.comp continuous_snd).continuousAt.inv₀ (hne1 h1)
        · dsimp only [p1p1Coord, p1FactorCoord]; by_cases h2 : ab2 = τ.2
          · simp only [h2, ↓reduceIte]; exact (continuous_snd.comp continuous_snd).continuousAt
          · simp only [h2, ↓reduceIte]; exact (continuous_snd.comp continuous_snd).continuousAt.inv₀ (hne2 h2)
      have hIn_ev := hCont_p1.eventually (h4c2c_exact_op_atlas_inChart_open hAt (hQ_hol_x τ.1 τ.2) (y := (x0, p1p1Coord (ab1, ab2) τ w)) ⟨hx0W, trivial⟩ hIn)
      have hDiff := h4c2c_exact_op_atlasCoord_diffAt hAt (hQ_hol_x τ.1 τ.2) (y := (x0, p1p1Coord (ab1, ab2) τ w)) ⟨hx0W, trivial⟩ hIn
      have hMem_ev := hCont_p1.eventually (hDiff.continuousAt.preimage_mem_nhds ((hOU' a).mem_nhds hMem))
      have hW_ev : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, w), p.1 ∈ Wx :=
        continuous_fst.continuousAt.eventually (hOWx.mem_nhds hx0W)
      have hNe1 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, w), ab1 ≠ τ.1 → p.2.1 ≠ 0 := by
        by_cases h1 : ab1 = τ.1
        · exact Filter.Eventually.of_forall fun _ h => absurd h1 h
        · filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hne1 h1))] with p hp _; exact hp
      have hNe2 : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x0, w), ab2 ≠ τ.2 → p.2.2 ≠ 0 := by
        by_cases h2 : ab2 = τ.2
        · exact Filter.Eventually.of_forall fun _ h => absurd h2 h
        · filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (hne2 h2))] with p hp _; exact hp
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hW_ev.and (hNe1.and (hNe2.and (hIn_ev.and hMem_ev))))
      refine ⟨a, r, hr_pos, fun x hx => ?_, fun x hx w' hw' => ?_⟩
      · have hd : dist (x, w) (x0, w) < r := by rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp hx) hr_pos
        exact (hr hd).1
      · have hd : dist (x, w') (x0, w) < r := by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hw')
        exact (hr hd).2
    choose af δf hδf hWf hCovf using hloc
    obtain ⟨F, hF_cov⟩ := hK_D1.elim_nhds_subcover (fun w => if h : w ∈ D1 then Metric.ball w (δf w h) else ∅)
      (fun w hw => by rw [dite_eq_left hw]; exact Metric.ball_mem_nhds w (hδf w hw))
    let F' : Finset (ℂ × ℂ) := F.filter (fun w => w ∈ D1)
    have hF'_ne : F'.Nonempty := by
      have h00 : ((0 : ℂ), (0 : ℂ)) ∈ D1 := ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩
      have hmem := hF_cov.2 h00; simp only [Set.mem_iUnion] at hmem
      obtain ⟨w, hwF, hbw⟩ := hmem
      by_cases hwD : w ∈ D1
      · exact ⟨w, Finset.mem_filter.mpr ⟨hwF, hwD⟩⟩
      · simp [hwD] at hbw
    let δ_min : ℝ := F'.inf' hF'_ne fun w => if h : w ∈ D1 then δf w h else 1
    have hδ_pos : 0 < δ_min := by
      rw [Finset.lt_inf'_iff]; intro w hw
      have hwD := (Finset.mem_filter.mp hw).2; rw [dite_eq_left hwD]; exact hδf w hwD
    obtain ⟨w0, hw0⟩ := hF'_ne
    have hw0D := (Finset.mem_filter.mp hw0).2
    have hle0 : δ_min ≤ δf w0 hw0D := by
      have := Finset.inf'_le (f := fun w => if h : w ∈ D1 then δf w h else 1) hw0; rwa [dite_eq_left hw0D] at this
    refine ⟨δ_min, hδ_pos, (Metric.ball_subset_ball hle0).trans (hWf w0 hw0D), fun x hx w hw => ?_⟩
    have hmem := hF_cov.2 hw; simp only [Set.mem_iUnion] at hmem
    obtain ⟨w1, hw1F, hbw⟩ := hmem
    by_cases hw1D : w1 ∈ D1
    · rw [dite_eq_left hw1D] at hbw
      have hle : δ_min ≤ δf w1 hw1D := by
        have := Finset.inf'_le (f := fun w => if h : w ∈ D1 then δf w h else 1) (Finset.mem_filter.mpr ⟨hw1F, hw1D⟩)
        rwa [dite_eq_left hw1D] at this
      exact ⟨af w1 hw1D, hCovf w1 hw1D x (Metric.ball_subset_ball hle hx) w hbw⟩
    · simp [hw1D] at hbw
  choose δc hδc_pos hδc_sub hδc_cov using hChart
  let δ : ℝ := min (min (δc false false) (δc false true)) (min (δc true false) (δc true true))
  have hδ_pos : 0 < δ := lt_min (lt_min (hδc_pos false false) (hδc_pos false true))
    (lt_min (hδc_pos true false) (hδc_pos true true))
  have hδ_le : ∀ a b : Bool, δ ≤ δc a b := fun a b => by
    cases a <;> cases b
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Metric.ball x0 δ, Metric.ball_mem_nhds x0 hδ_pos, Metric.isOpen_ball,
    (Metric.ball_subset_ball (hδ_le false false)).trans (hδc_sub false false), fun x hx ab1 ab2 z => ?_⟩
  obtain ⟨ab1', ab2', w, hw1, hw2, hSame_p1⟩ := h4c2c_exact_op_p1p1_unit_rep ab1 ab2 z
  have hwD : w ∈ D1 := ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hw1,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hw2⟩
  obtain ⟨a, hne1', hne2', hIn', hMem'⟩ := hδc_cov ab1' ab2' x (Metric.ball_subset_ball (hδ_le ab1' ab2') hx) w hwD
  let τ := O.modPatch (ref a)
  have hSame_τ := h4c2c_exact_op_p1p1Same_trans hSame_p1 (h4c2c_exact_op_p1p1Same_coord (ab1', ab2') τ w hne1' hne2')
  obtain ⟨hne1, hne2, hCoordEq⟩ := h4c2c_exact_op_p1p1Same_eq_coord (σ := (ab1, ab2)) (τ := τ) hSame_τ
  exact ⟨a, hne1, hne2, by rw [← hCoordEq]; exact hIn', by rw [← hCoordEq]; exact hMem'⟩

private lemma h4c2c_exact_op_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]


private theorem moving_sky_slice {ι : Type} {O : IndependentOperatorTuple ι}
    {W : Set MPt} {x : MPt} (hx : x ∈ W)
    (hHol : ∀ a b, IsAtlasHolOn O.OY O.phiY (W ×ˢ Set.univ)
      (fun p : MPt × (ℂ × ℂ) => O.Q p.1 a b p.2)) :
    ∀ a b, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x a b z) := by
  intro a b z _
  obtain ⟨j, hin, hd⟩ := hHol a b (x, z) ⟨hx, trivial⟩
  have hComp : ContinuousAt (fun w : ℂ × ℂ => (x, w)) z :=
    continuousAt_const.prodMk continuousAt_id
  exact ⟨j, hComp.eventually hin,
    hd.comp z ((differentiableAt_const x).prodMk differentiableAt_id)⟩

private theorem moving_guard_atlas_nbhd {ι α : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {ref : α → ι} {V : α → Set P9Pt} {G : ι → Set P9Pt}
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (hG : ∀ i, IsOpen (G i) ∧ G i ⊆ O.UY i)
    (hCov : h4c2c_chartsCoverSky O x ref (fun a => V a ∩ G (ref a))) :
    IsAtlasNbhd O.UY O.OY O.phiY G {p | ∃ a b z, p = O.Q x a b z} := by
  refine ⟨hG, ?_⟩
  rintro p ⟨a, b, z, rfl⟩
  obtain ⟨l, hn1, hn2, hIn, hMem⟩ := hCov a b z
  let τ := O.modPatch (ref l)
  let q := p1p1Coord (a, b) τ z
  have hSame := hSky.1 a b z τ.1 τ.2 q (h4c2c_p1p1Same_coord (a, b) τ z hn1 hn2)
  exact ⟨(ref l, atlasCoord O.phiY (O.Q x τ.1 τ.2 q) (ref l)),
    h4c2c_atlasSame_trans hAt hSame (h4c2c_atlasSame_coord hIn), hMem.2⟩

private theorem local_sky_module_data_of_independent
    {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι)
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    ∀ᶠ x in 𝓝 (0 : MPt), h4HasLocalSkyModuleDataV1 O x := by
  obtain ⟨_, _, _, _, _, _, _, _, hLift, _, _, _, hCal, hStd, _⟩ := hO
  have hInc := hCal.1
  change IsSkyIncidence O.UY O.OY O.phiY O.alphaY O.cY O.Q at hInc
  obtain ⟨_, _, ⟨V, hV, hHol⟩, hSky⟩ := hInc
  obtain ⟨V₁, hV₁, _, hPhase⟩ := hLift
  obtain ⟨V₂, hV₂, _, hLocal, _⟩ := hStd
  have h1 : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ V := hV
  have h2 : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ V₁ := hV₁
  have h3 : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ V₂ := hV₂
  obtain ⟨W,hW,hOpen,h0⟩ := mem_nhds_iff.mp (((h1.and h2).and h3).and hSky)
  filter_upwards [hOpen.mem_nhds h0] with x hx
  refine ⟨W,hOpen.mem_nhds hx,hOpen,?_,?_⟩
  · intro a b z hz
    exact hHol a b z ⟨(hW hz.1).1.1.1,hz.2⟩
  · intro y hy
    obtain ⟨⟨⟨_,hy₁⟩,hy₂⟩,h⟩ := hW hy
    exact ⟨h,hPhase y hy₁,hLocal y hy₂⟩

theorem S_h_4c2b_intrinsic_moving_quantized_sky_cover_v1_v1
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) : T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1 := by
  refine ⟨local_sky_module_data_of_independent,?_⟩
  intro Lam ι κ α β O1 O2 rho E phi psi h spin x₀ ref1 ref2 V1 V2 k
    hO1 hO2 hArr hBase hGraph hLoc1 hLoc2 hOpen1 hOpen2 hGu1 hGu2 hk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCal1, _, _⟩ := hO1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCal2, _, _⟩ := hO2
  have hAt1 := hCal1.1.1
  have hAt2 := hCal2.1.1
  obtain ⟨_, _, _, _, hVs, hVt, hf, hfI, hForward, hReverse, _, hContact, _, _⟩ := hArr
  obtain ⟨W1, hW1, hO_W1, hHol1, hData1⟩ := hLoc1
  obtain ⟨W2, hW2, hO_W2, hHol2, hData2⟩ := hLoc2
  let U1 := fun a => V1 a ∩ h.Vsrc (ref1 a)
  let U2 := fun b => V2 b ∩ h.Vtgt (ref2 b)
  obtain ⟨N1, hN1, _, hSub1, hCov1near⟩ :=
    moving_patch_cover_near hAt1 ref1 U1 (fun a => (hOpen1 a).inter (hVs.1 (ref1 a)).1)
      x₀ W1 hO_W1 (mem_of_mem_nhds hW1) hHol1 (fun x hx => (hData1 x hx).1) hGu1
  obtain ⟨N2, hN2, _, hSub2, hCov2near⟩ :=
    moving_patch_cover_near hAt2 ref2 U2 (fun b => (hOpen2 b).inter (hVt.1 (ref2 b)).1)
      (h.base x₀) W2 hO_W2 (mem_of_mem_nhds hW2) hHol2 (fun x hx => (hData2 x hx).1) hGu2
  have hPull : ∀ᶠ x in 𝓝 x₀, h.base x ∈ N2 := hBase.preimage_mem_nhds hN2
  have hN1' : ∀ᶠ x in 𝓝 x₀, x ∈ N1 := hN1
  have hNear := (hN1'.and hPull).and hGraph
  obtain ⟨W, hSub, hOpen, h0⟩ := mem_nhds_iff.mp hNear
  refine ⟨W, hOpen.mem_nhds h0, hOpen, ?_⟩
  intro x hx
  obtain ⟨⟨hx1, hx2⟩, r1, r2, hR⟩ := hSub hx
  obtain ⟨hSky1, hLift1, hStd1⟩ := hData1 x (hSub1 hx1)
  obtain ⟨hSky2, hLift2, hStd2⟩ := hData2 (h.base x) (hSub2 hx2)
  have hCov1x : h4c2c_chartsCoverSky O1 x ref1 U1 := hCov1near x hx1
  have hCov2x : h4c2c_chartsCoverSky O2 (h.base x) ref2 U2 := hCov2near (h.base x) hx2
  have hV1x := moving_guard_atlas_nbhd hAt1 hSky1 hVs.1 hCov1x
  have hV2x := moving_guard_atlas_nbhd hAt2 hSky2 hVt.1 hCov2x
  have hOnto := h4c2c_comp_sky_surj hC2a
    (C1 := opToCalibratedAffine O1) (C2 := opToCalibratedAffine O2) (h := h)
    hAt1 hAt2 hSky1 hSky2 (moving_sky_slice (hSub1 hx1) hHol1) (moving_sky_slice (hSub2 hx2) hHol2)
    hV1x hV2x hf hfI (fun p p' => ⟨hForward p p', hReverse p p'⟩)
    (fun a b z => ⟨(r1 a z.1).1, (r2 b z.2).1, ((r1 a z.1).2, (r2 b z.2).2), (hR a b z).1⟩)
  refine ⟨hStd1, hStd2, ?_⟩
  intro a' b' w
  obtain ⟨bCell, hn1', hn2', hIn2, hm2⟩ := hCov2x a' b' w
  let j := ref2 bCell
  let τ := O2.modPatch j
  let q' := p1p1Coord (a', b') τ w
  have hSame2 : P1P1Same a' b' w τ.1 τ.2 q' :=
    h4c2c_p1p1Same_coord (a', b') τ w hn1' hn2'
  obtain ⟨a, b, z, hMapOrig⟩ := hOnto τ.1 τ.2 q'
  obtain ⟨aCell, hn1, hn2, hIn1, hm1⟩ := hCov1x a b z
  let i := ref1 aCell
  let σ := O1.modPatch i
  let q := p1p1Coord (a, b) σ z
  let P := O1.Q x σ.1 σ.2 q
  let P' := O2.Q (h.base x) τ.1 τ.2 q'
  let y := atlasCoord O1.phiY P i
  let y' := atlasCoord O2.phiY P' j
  let C := h4c2c_cellPhase O1 O2 h i j (V1 aCell) (V2 bCell)
  have hSame1 : P1P1Same a b z σ.1 σ.2 q := h4c2c_p1p1Same_coord (a, b) σ z hn1 hn2
  have hMap : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f P P' := by
    obtain ⟨v, hv, hvV, hvMap⟩ := hMapOrig
    have hEq := hSky1.1 σ.1 σ.2 q a b z (h4c2c_p1p1Same_symm hSame1)
    exact ⟨v, h4c2c_atlasSame_trans hAt1 hEq hv, hvV, hvMap⟩
  have hInvMap : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv P' P :=
    hForward P P' hMap
  have hy : y ∈ h.Vsrc i := hm1.2
  have hy' : y' ∈ h.Vtgt j := hm2.2
  have hFwd : AtlasInChart O2.OY (h.f (i, y)) j ∧ atlasCoord O2.phiY (h.f (i, y)) j = y' :=
    h4c2c_atlasMapsTo_coord hAt1 hAt2 hf hIn1 hy hIn2 hMap
  have hInv : AtlasInChart O1.OY (h.fInv (j, y')) i ∧ atlasCoord O1.phiY (h.fInv (j, y')) i = y :=
    h4c2c_atlasMapsTo_coord hAt2 hAt1 hfI hIn2 hy' hIn1 hInvMap
  have hUnit : h.unit i j y ≠ 0 := (hContact i y j hy hFwd.1).1
  have hPhase (t : ℂ) (ht : t ≠ 0) :
      opCompPhaseMap O1 h i j (f1ContactToPhase y' t) = f1ContactToPhase y (h.unit i j y * t) := by
    simp only [opCompPhaseMap, h4c2c_exact_op_phaseToContact_contactToPhase _ ht, hInv.2]
    rfl
  have hCell (t : ℂ) (ht : t ≠ 0) : f1ContactToPhase y' t ∈ C := by
    have htU : f1ContactToPhase y' t ∈ O2.UOp j := (hLift2 τ.1 τ.2 q' t ht).1 j hIn2
    have hsU : f1ContactToPhase y (h.unit i j y * t) ∈ O1.UOp i :=
      (hLift1 σ.1 σ.2 q (h.unit i j y * t) (mul_ne_zero hUnit ht)).1 i hIn1
    have hpull : opCompPhaseMap O1 h i j (f1ContactToPhase y' t) ∈ O1.UOp i := by
      rw [hPhase t ht]
      exact hsU
    exact ⟨⟨htU, by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht]; exact
      ⟨hy', hInv.1, hpull⟩⟩, by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht]; exact hm2.1,
      by rw [h4c2c_exact_op_phaseToContact_contactToPhase _ ht, hInv.2]; exact hm1.1⟩
  refine ⟨aCell, bCell, q, q', hSame2, hIn1, hIn2, hm1.1, hm2.1, hy, hy',
    hMap, hInvMap, hFwd.2, hInv.2, hUnit, hk aCell bCell, ?_⟩
  intro t ht
  have hPS : (q, t) ∈ h4ModSrcPhaseAtV1 O1 O2 h x i j := by
    refine ⟨(hStd1.2.1 i q t).2 ⟨ht, hIn1⟩, hIn1, hy, hFwd.1, ?_⟩
    change f1ContactToPhase (atlasCoord O2.phiY (h.f (i, y)) j) ((h.unit i j y)⁻¹ * t)
      ∈ opCompDtgt O1 O2 h i j
    rw [hFwd.2]
    exact (hCell _ (mul_ne_zero (inv_ne_zero hUnit) ht)).1
  have hPT : (q', t) ∈ h4ModTgtPhaseAtV1 O1 O2 h x i j :=
    ⟨(hStd2.2.1 j q' t).2 ⟨ht, hIn2⟩, hIn2, (hCell t ht).1⟩
  exact ⟨hCell t ht, hPhase t ht, ⟨hPS, q', hPT, hMap⟩, ⟨hPT, q, hPS, hMap⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
