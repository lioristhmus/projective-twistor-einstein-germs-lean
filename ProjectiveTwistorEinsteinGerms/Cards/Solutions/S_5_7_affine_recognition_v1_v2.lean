module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_canon_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compared_kodaira_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_kodaira_injective
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Proof of `T_5_7_affine_recognition_v1`

Combines canonical lift recognition (`T_5_7_affine_canon_lift_v1`) with groupoid laws (`id`,
`comp`, `inv`), full faithfulness at the fixed mark, and equivalence-relation properties of
`CalibratedAffineComparisonGermEq` on the independent calibrated affine domain `ℭ_Λ`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-! ### 1. Atlas, Sky, and Contact-Kodaira Utilities -/

private lemma ar_atlasSame_refl {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩

private lemma ar_atlasCoord_overlap {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have hback : atlasCoord φ p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : φ i p.1 (atlasCoord φ p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord φ p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private lemma ar_atlasInChart_of_same {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hs := ar_atlasSame_symm hAt hpq
  have hcoc := hAt.2.2.2.2.2.2.1 q.1 p.1 i q.2 hs.1 (by rw [hs.2]; exact hi)
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hcoc.2, hs.2]⟩

private lemma ar_atlasMapsTo_congr {ι κ : Type} {U₁ O₁ φ₁ U₂ O₂ φ₂}
    (hA₁ : IsHoloAtlas (ι := ι) 5 U₁ O₁ φ₁) (hA₂ : IsHoloAtlas (ι := κ) 5 U₂ O₂ φ₂)
    {V : ι → Set (Fin 5 → ℂ)} {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)}
    {p p' : ι × (Fin 5 → ℂ)} {q q' : κ × (Fin 5 → ℂ)}
    (hp : AtlasSame O₁ φ₁ p p') (hq : AtlasSame O₂ φ₂ q q') :
    AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q ↔ AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p' q' := by
  constructor
  · rintro ⟨r, hpr, hrV, hfr⟩
    exact ⟨r, ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp) hpr, hrV,
      ar_atlasSame_trans hA₂ hfr hq⟩
  · rintro ⟨r, hpr, hrV, hfr⟩
    exact ⟨r, ar_atlasSame_trans hA₁ hp hpr, hrV,
      ar_atlasSame_trans hA₂ hfr (ar_atlasSame_symm hA₂ hq)⟩

private lemma ar_atlasHolAt_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {k i : ι}
    (hk : IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  have hki := ar_atlasCoord_overlap hAt hk.1.self_of_nhds hi
  have hevO : ∀ᶠ x in 𝓝 x₀, atlasCoord φ (g x) k ∈ O k i :=
    hk.2.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1)
  refine ⟨?_, ?_⟩
  · filter_upwards [hk.1, hevO] with x h1 h2
    exact (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 h1 h2).1
  · have hEq : (fun x => atlasCoord φ (g x) i) =ᶠ[𝓝 x₀] fun x => φ k i (atlasCoord φ (g x) k) := by
      filter_upwards [hk.1, hevO] with x h1 h2
      exact (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 h1 h2).2.symm
    have hComp : DifferentiableAt ℂ (fun x => φ k i (atlasCoord φ (g x) k)) x₀ := by
      simpa only [Function.comp_def] using
        (((hAt.2.2.2.1 k i) _ hki.1).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki.1)).comp x₀ hk.2
    exact hComp.congr_of_eventuallyEq hEq

private lemma ar_atlasMap_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {i : ι}
    (hEx : ∃ k, IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  obtain ⟨k, hk⟩ := hEx
  exact ar_atlasHolAt_inChart hAt hk hi

private lemma ar_atlasSame_limit {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ℕ → ι × (Fin 5 → ℂ)} {p₀ q₀ : ι × (Fin 5 → ℂ)} {i j : ι}
    (hpi : ∀ᶠ n in atTop, AtlasInChart O (p n) i) (hpi₀ : AtlasInChart O p₀ i)
    (hplim : Tendsto (fun n => atlasCoord φ (p n) i) atTop (𝓝 (atlasCoord φ p₀ i)))
    (hqj : ∀ᶠ n in atTop, AtlasInChart O (q n) j) (hqj₀ : AtlasInChart O q₀ j)
    (hqlim : Tendsto (fun n => atlasCoord φ (q n) j) atTop (𝓝 (atlasCoord φ q₀ j)))
    (hsame : ∀ᶠ n in atTop, AtlasSame O φ (p n) (q n)) :
    AtlasSame O φ p₀ q₀ := by
  have hxU : atlasCoord φ p₀ i ∈ U i := (hAt.2.1 i p₀.1).2 (hAt.2.2.2.2.1 p₀.1 i hpi₀)
  have hyU : atlasCoord φ q₀ j ∈ U j := (hAt.2.1 j q₀.1).2 (hAt.2.2.2.2.1 q₀.1 j hqj₀)
  have hEv : ∀ᶠ n in atTop, atlasCoord φ (p n) i ∈ O i j ∧
      φ i j (atlasCoord φ (p n) i) = atlasCoord φ (q n) j := by
    filter_upwards [hpi, hqj, hsame] with n h1 h2 h3
    have hq_i := ar_atlasInChart_of_same hAt h3 h1
    have hov := ar_atlasCoord_overlap hAt hq_i.1 h2
    exact ⟨by rw [← hq_i.2]; exact hov.1, by rw [← hq_i.2]; exact hov.2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  have hH := hAt.2.2.2.2.2.2.2 i j (atlasCoord φ p₀ i) hxU (atlasCoord φ q₀ j) hyU
    ⟨fun n => atlasCoord φ (p (n + N)) i,
     fun n => (hN (n + N) (Nat.le_add_left N n)).1,
     hplim.comp (tendsto_add_atTop_nat N),
     by
       have hEq : (fun n => φ i j (atlasCoord φ (p (n + N)) i)) =
           fun n => atlasCoord φ (q (n + N)) j :=
         funext fun n => (hN (n + N) (Nat.le_add_left N n)).2
       rw [hEq]; exact hqlim.comp (tendsto_add_atTop_nat N)⟩
  have hP0 : AtlasSame O φ p₀ (i, atlasCoord φ p₀ i) := ⟨hpi₀, rfl⟩
  have hQ0 : AtlasSame O φ q₀ (j, atlasCoord φ q₀ j) := ⟨hqj₀, rfl⟩
  have hH' : AtlasSame O φ (i, atlasCoord φ p₀ i) (j, atlasCoord φ q₀ j) := hH
  exact ar_atlasSame_trans hAt hP0 (ar_atlasSame_trans hAt hH' (ar_atlasSame_symm hAt hQ0))

private lemma ar_c_ne_zero {ι : Type} {U O φ c}
    (hAt : IsHoloAtlas (ι := ι) 5 U O φ) (hLB : IsHoloLineBundle U O φ c)
    {i j : ι} {y : Fin 5 → ℂ} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have hji : φ i j y ∈ O j i := hAt.2.2.2.2.1 i j hy
  have hcoc := hLB.2.2 i j i y hy hji
  have h1 : c i i y = 1 := hLB.2.1 i y ((hAt.2.1 i j).2 hy)
  rw [h1] at hcoc
  exact right_ne_zero_of_mul (by rw [hcoc]; exact one_ne_zero)

private lemma ar_p1_unit_disk (a : Bool) (z : ℂ) :
    ∃ (a' : Bool) (w : ℂ), P1Same a z a' w ∧ w ∈ Metric.closedBall (0 : ℂ) 1 := by
  by_cases h : ‖z‖ ≤ 1
  · exact ⟨a, z, Or.inl ⟨rfl, rfl⟩, by simpa [Metric.mem_closedBall] using h⟩
  · push Not at h
    have hnz : z ≠ 0 := by intro hz; rw [hz, norm_zero] at h; linarith
    refine ⟨!a, z⁻¹, Or.inr ⟨by cases a <;> decide, hnz, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt h)

private lemma ar_bool_pair_subseq (s : ℕ → Bool × Bool) :
    ∃ (ab : Bool × Bool) (σ : ℕ → ℕ), StrictMono σ ∧ ∀ n, s (σ n) = ab := by
  have hex : ∃ ab : Bool × Bool, {n : ℕ | s n = ab}.Infinite := by
    by_contra h
    push Not at h
    have hFin : (Set.univ : Set ℕ).Finite := by
      have hsub : (Set.univ : Set ℕ) ⊆ ⋃ ab : Bool × Bool, {n | s n = ab} :=
        fun n _ => Set.mem_iUnion.mpr ⟨s n, rfl⟩
      exact (Set.finite_iUnion fun ab => h ab).subset hsub
    exact Set.infinite_univ hFin
  obtain ⟨ab, hab_inf⟩ := hex
  have hgt : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ s m = ab := fun n =>
    let ⟨m, hm, hlt⟩ := hab_inf.exists_gt n; ⟨m, hlt, hm⟩
  let σ : ℕ → ℕ := Nat.rec (Classical.choose (hgt 0)) (fun _ prev => Classical.choose (hgt prev))
  have hσ_step : ∀ n : ℕ, σ n < σ (n + 1) := fun n => (Classical.choose_spec (hgt (σ n))).1
  have hσ_eq : ∀ n : ℕ, s (σ n) = ab := fun n => by
    cases n with
    | zero => exact (Classical.choose_spec (hgt 0)).2
    | succ k => exact (Classical.choose_spec (hgt (σ k))).2
  exact ⟨ab, σ, strictMono_nat_of_lt_succ hσ_step, hσ_eq⟩

private lemma ar_p1p1_tau_eq {ι : Type} {C : CalibratedAffineTuple ι}
    (hAt : IsHoloAtlas 5 C.U C.O C.phi)
    {x : MPt}
    (hSkyAt : IsSkyAt C.O C.phi C.alpha C.c C.Q x)
    (hLiftAt :
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
        DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z)) ∧
      (∀ (b : Bool) (z : ℂ × ℂ) (i : ι), z.1 ≠ 0 →
        AtlasInChart C.O (C.Q x false b z) i → AtlasInChart C.O (C.Q x true b (z.1⁻¹, z.2)) i →
        C.tau x false b z i = C.tau x true b (z.1⁻¹, z.2) i) ∧
      (∀ (ab1 : Bool) (z : ℂ × ℂ) (i : ι), z.2 ≠ 0 →
        AtlasInChart C.O (C.Q x ab1 false z) i → AtlasInChart C.O (C.Q x ab1 true (z.1, z.2⁻¹)) i →
        C.tau x ab1 false z i = C.tau x ab1 true (z.1, z.2⁻¹) i) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
        AtlasInChart C.O (C.Q x ab1 ab2 z) i → AtlasInChart C.O (C.Q x ab1 ab2 z) j →
        let y := atlasCoord C.phi (C.Q x ab1 ab2 z) i
        C.tau x ab1 ab2 z j = (C.c i j y)⁻¹ * C.tau x ab1 ab2 z i + C.a i j y) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
          (v, w) ≠ 0 →
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) ≠ 0))
    {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ} {i : ι}
    (hp : P1P1Same a1 b1 z1 a2 b2 z2)
    (h1 : AtlasInChart C.O (C.Q x a1 b1 z1) i) (h2 : AtlasInChart C.O (C.Q x a2 b2 z2) i) :
    C.tau x a1 b1 z1 i = C.tau x a2 b2 z2 i := by
  have hmid : AtlasInChart C.O (C.Q x a2 b1 (z2.1, z1.2)) i := by
    have hsm := hSkyAt.1 a1 b1 z1 a2 b1 (z2.1, z1.2) ⟨hp.1, Or.inl ⟨rfl, rfl⟩⟩
    exact (ar_atlasInChart_of_same hAt hsm h1).1
  have hstep1 : C.tau x a1 b1 z1 i = C.tau x a2 b1 (z2.1, z1.2) i := by
    rcases hp.1 with ⟨ha, hz⟩ | ⟨hne, hnz, hz⟩
    · subst ha; rw [← hz]
    · cases a1 <;> cases a2
      · exact absurd rfl hne
      · rw [hz]; exact hLiftAt.2.1 b1 z1 i hnz h1 (by rwa [← hz])
      · have hnz' : z2.1 ≠ 0 := by rw [hz]; exact inv_ne_zero hnz
        have h := hLiftAt.2.1 b1 (z2.1, z1.2) i hnz' hmid (by simpa [hz, inv_inv] using h1)
        simpa [hz, inv_inv] using h.symm
      · exact absurd rfl hne
  have hstep2 : C.tau x a2 b1 (z2.1, z1.2) i = C.tau x a2 b2 z2 i := by
    rcases hp.2 with ⟨hb, hz⟩ | ⟨hne, hnz, hz⟩
    · subst hb
      have hEq : (z2.1, z1.2) = z2 := Prod.ext rfl hz
      rw [hEq]
    · cases b1 <;> cases b2
      · exact absurd rfl hne
      · have hEq : (z2.1, z1.2⁻¹) = z2 := Prod.ext rfl hz.symm
        rw [← hEq]; exact hLiftAt.2.2.1 a2 (z2.1, z1.2) i hnz hmid (by rwa [hEq])
      · have hnz' : z2.2 ≠ 0 := by rw [hz]; exact inv_ne_zero hnz
        have hEq : (z2.1, z2.2⁻¹) = (z2.1, z1.2) := Prod.ext rfl (by rw [hz, inv_inv])
        have h := hLiftAt.2.2.1 a2 z2 i hnz' h2 (by rwa [hEq])
        rw [hEq] at h; exact h.symm
      · exact absurd rfl hne
  exact hstep1.trans hstep2

private lemma ar_atlasHolOn_inChart_open_analytic
    (hOsg : T_holo_osgood)
    {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Set E} {F : E → ι × (Fin 5 → ℂ)} {x₀ : E} {j : ι}
    (hS : IsOpen S) (hHol : ∀ x ∈ S, ∃ k, IsAtlasHolAt O φ F x k)
    (hx₀ : x₀ ∈ S) (hj : AtlasInChart O (F x₀) j) :
    IsOpen {x ∈ S | AtlasInChart O (F x) j} ∧
    AnalyticAt ℂ (fun x => atlasCoord φ (F x) j) x₀ := by
  have hOpen : IsOpen {x ∈ S | AtlasInChart O (F x) j} := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxS, hxj⟩
    obtain ⟨k, hk⟩ := hHol x hxS
    have hjAt := ar_atlasHolAt_inChart hAt hk hxj
    filter_upwards [hS.mem_nhds hxS, hjAt.1] with y hyS hyj
    exact ⟨hyS, hyj⟩
  have hDiff : DifferentiableOn ℂ (fun x => atlasCoord φ (F x) j) {x ∈ S | AtlasInChart O (F x) j} := by
    intro x ⟨hxS, hxj⟩
    obtain ⟨k, hk⟩ := hHol x hxS
    exact (ar_atlasHolAt_inChart hAt hk hxj).2.differentiableWithinAt
  have hCoord : ∀ m : Fin 5, AnalyticAt ℂ (fun x => atlasCoord φ (F x) j m) x₀ := fun m =>
    hOsg E {x ∈ S | AtlasInChart O (F x) j} (fun x => atlasCoord φ (F x) j m) hOpen
      (fun x hx => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).differentiableAt.comp_differentiableWithinAt x (hDiff x hx))
      x₀ ⟨hx₀, hj⟩
  have hDec : (fun x => atlasCoord φ (F x) j) = fun x => ∑ m : Fin 5, atlasCoord φ (F x) j m • Pi.single m (1 : ℂ) := by
    funext x m; simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨hOpen, ?_⟩
  rw [hDec]
  exact Finset.analyticAt_fun_sum Finset.univ fun m _ => (hCoord m).smul analyticAt_const

/-! ### 2. Contact-Kodaira Comparison Chain & Sky Surjectivity -/

private lemma ar_contact_kodaira_law
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hSky₁ : IsSkyIncidence C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q)
    (hSky₂ : IsSkyIncidence C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q)
    (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0)
    (hV : IsAtlasNbhd C₁.U C₁.O C₁.phi V {p | ∃ a b z, p = C₁.Q 0 a b z})
    (hf : IsAtlasMapOn C₁.O C₁.phi C₂.O C₂.phi V f)
    (_hCon : ∀ i y j, y ∈ V i → AtlasInChart C₂.O (f (i, y)) j →
      ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, C₂.alpha j (atlasCoord C₂.phi (f (i, y)) j)
        (fderiv ℂ (fun u => atlasCoord C₂.phi (f (i, u)) j) y v) = μ * C₁.alpha i y v)
    (hMap : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
      AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (C₁.Q x a b z)
        (C₂.Q (ψ x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι) (j : κ) (μ : ℂ),
      AtlasInChart C₁.O (C₁.Q x a b z) i →
      let y := atlasCoord C₁.phi (C₁.Q x a b z) i
      y ∈ V i → AtlasInChart C₂.O (f (i, y)) j →
      (∀ v, C₂.alpha j (atlasCoord C₂.phi (f (i, y)) j)
        (fderiv ℂ (fun u => atlasCoord C₂.phi (f (i, u)) j) y v) = μ * C₁.alpha i y v) →
      ∀ (a' b' : Bool) (w : ℂ × ℂ),
        AtlasSame C₂.O C₂.phi (f (i, y)) (C₂.Q (ψ x) a' b' w) →
        AtlasInChart C₂.O (C₂.Q (ψ x) a' b' w) j →
        ∀ v : MPt,
          skyKod C₂.phi C₂.alpha C₂.Q (ψ x) (fderiv ℂ ψ x v) a' b' w j =
            μ * skyKod C₁.phi C₁.alpha C₁.Q x v a b z i := by
  have hΨ : Tendsto ψ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by simpa only [hψ0] using hψ.continuousAt.tendsto
  have hT := hΨ.eventually ((hLift κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hSky₂).and
    ((hChart κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hSky₂).and hSky₂.2.2.2))
  filter_upwards [hT, hψ.eventually_analyticAt,
    hChart ι C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q hSky₁, hMap.eventually_nhds]
    with x hx hψx hChartx hMapx a b z i j μ hi y hy hj hμ a' b' w hIm hWj
  let q := fun u : MPt => atlasCoord C₁.phi (C₁.Q u a b z) i
  have hqy : q x = y := rfl
  have hfJ := ar_atlasMap_inChart hSky₂.1 (hf.2 (i, y) hy) hj
  let F := fun u : Fin 5 → ℂ => atlasCoord C₂.phi (f (i, u)) j
  let g := fun u : MPt => F (q u)
  have hfixZ : DifferentiableAt ℂ (fun u : MPt => (u, z)) x :=
    (hasFDerivAt_prodMk_left x z).differentiableAt
  obtain ⟨hqChart, hqd⟩ := hChartx a b z i hi
  have hq : DifferentiableAt ℂ q x := (hqd.differentiableAt (by decide)).fun_comp' x hfixZ
  have hqLocal := hfixZ.continuousAt.tendsto.eventually hqChart
  have hVLocal : ∀ᶠ u in 𝓝 x, q u ∈ V i := hq.continuousAt.tendsto.eventually ((hV.1 i).1.mem_nhds hy)
  have hFLocal := hq.continuousAt.tendsto.eventually hfJ.1
  have hExist : ∀ᶠ u in 𝓝 x, ∃ a₁ b₁ w₁, AtlasSame C₂.O C₂.phi (C₂.Q (ψ u) a₁ b₁ w₁) (j, g u) := by
    filter_upwards [hMapx, hqLocal, hVLocal, hFLocal] with u hu hqi hvi hfj
    obtain ⟨r₁, r₂, hr⟩ := hu
    obtain ⟨p₀, h₀, hVp, hTarget⟩ := hr a b z
    let P := C₂.Q (ψ u) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)
    have hp : AtlasSame C₁.O C₁.phi (C₁.Q u a b z) (i, q u) := ⟨hqi, rfl⟩
    have hsp := ar_atlasSame_trans hSky₁.1 (ar_atlasSame_symm hSky₁.1 h₀) hp
    have hff := hf.1 p₀ (i, q u) hVp hvi hsp
    have ht : AtlasSame C₂.O C₂.phi (f (i, q u)) (j, g u) := ⟨hfj, rfl⟩
    exact ⟨_, _, _, ar_atlasSame_trans hSky₂.1 (ar_atlasSame_symm hSky₂.1 hTarget)
      (ar_atlasSame_trans hSky₂.1 hff ht)⟩
  have hW : AtlasSame C₂.O C₂.phi (C₂.Q (ψ x) a' b' w) (j, g x) :=
    ar_atlasSame_trans hSky₂.1 (ar_atlasSame_symm hSky₂.1 hIm) ⟨hj, rfl⟩
  obtain ⟨L, hL0, hLd, hLocalL⟩ := hx.1 a' b' w j hWj
  have hwCoord : atlasCoord C₂.phi (C₂.Q (ψ x) a' b' w) j = g x := hW.2
  rw [hwCoord] at hL0 hLd hLocalL
  let Z := fun u : MPt => L (ψ u, g u)
  have hZ0 : Z x = w := hL0
  have hg : DifferentiableAt ℂ g x := hfJ.2.fun_comp' x hq
  have hPair := hψx.differentiableAt.prodMk hg
  have hZ : DifferentiableAt ℂ Z x := hLd.fun_comp' x hPair
  have hPairLocal := hPair.continuousAt.tendsto.eventually hLocalL
  let R := fun s : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q s.1 a' b' s.2) j
  have hEq : (fun u => R (ψ u, Z u)) =ᶠ[𝓝 x] g := by
    filter_upwards [hExist, hPairLocal] with u hu hl
    exact (hl hu).2
  have hR : DifferentiableAt ℂ R (ψ x, Z x) := by
    rw [hZ0]; exact ((hx.2.1 a' b' w j hWj).2).differentiableAt (by decide)
  have hLegendrian : ∀ v, C₂.alpha j (g x) (fderiv ℂ (fun z' => R (ψ x, z')) (Z x) v) = 0 := by
    rw [hZ0, ← hwCoord]; exact hx.2.2.2.2.1 a' b' w j hWj
  have hK := hChain q F R ψ Z x (C₁.alpha i (q x)) (C₂.alpha j (g x)) μ hq hfJ.2 hR
    hψx.differentiableAt hZ hEq hμ hLegendrian
  rw [hZ0] at hK
  intro v
  simpa only [skyKod, hwCoord, R, q] using hK v

private lemma ar_sky_surjective_at
    (hOsg : T_holo_osgood)
    {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hA₁ : IsHoloAtlas 5 C₁.U C₁.O C₁.phi) (hA₂ : IsHoloAtlas 5 C₂.U C₂.O C₂.phi)
    {x₁ x₂ : MPt}
    (hSky₁ : IsSkyAt C₁.O C₁.phi C₁.alpha C₁.c C₁.Q x₁)
    (hSky₂ : IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x₂)
    (hHol₁ : ∀ a b (z : ℂ × ℂ), ∃ k, IsAtlasHolAt C₁.O C₁.phi (C₁.Q x₁ a b) z k)
    (hHol₂ : ∀ a b (z : ℂ × ℂ), ∃ k, IsAtlasHolAt C₂.O C₂.phi (C₂.Q x₂ a b) z k)
    {V : ι → Set (Fin 5 → ℂ)} {V' : κ → Set (Fin 5 → ℂ)}
    {f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)} {f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)}
    (hVopen : ∀ i, IsOpen (V i) ∧ V i ⊆ C₁.U i) (hV'open : ∀ j, IsOpen (V' j) ∧ V' j ⊆ C₂.U j)
    (hVcov : ∀ a b z, ∃ p, AtlasSame C₁.O C₁.phi (C₁.Q x₁ a b z) p ∧ p.2 ∈ V p.1)
    (hV'cov : ∀ a b z, ∃ q, AtlasSame C₂.O C₂.phi (C₂.Q x₂ a b z) q ∧ q.2 ∈ V' q.1)
    (hfmap : IsAtlasMapOn C₁.O C₁.phi C₂.O C₂.phi V f)
    (hf'map : IsAtlasMapOn C₂.O C₂.phi C₁.O C₁.phi V' f')
    (hmf : ∀ p q, AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f p q → AtlasMapsTo C₂.O C₂.phi C₁.O C₁.phi V' f' q p)
    (r₁ r₂ : Bool → ℂ → Bool × ℂ)
    (hr : ∀ a b z, AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (C₁.Q x₁ a b z)
      (C₂.Q x₂ (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) :
    ∀ (a' b' : Bool) (z' : ℂ × ℂ), ∃ (a b : Bool) (z : ℂ × ℂ),
      AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (C₁.Q x₁ a b z) (C₂.Q x₂ a' b' z') := by
  classical
  let S_img : Bool → Bool → Set (ℂ × ℂ) :=
    fun a' b' => {z' | ∃ a b z, AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (C₁.Q x₁ a b z) (C₂.Q x₂ a' b' z')}
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hClosed : ∀ a' b', IsClosed (S_img a' b') := by
    intro a' b'
    refine IsSeqClosed.isClosed fun z'n z'₀ hz'n hz'_lim => ?_
    have hKlift : ∀ n, ∃ (ab : Bool × Bool) (z : ℂ × ℂ),
        z ∈ K ∧ AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (C₁.Q x₁ ab.1 ab.2 z) (C₂.Q x₂ a' b' (z'n n)) := by
      intro n
      obtain ⟨a, b, z, hmap⟩ := hz'n n
      obtain ⟨a₁, w₁, hp1, hw1⟩ := ar_p1_unit_disk a z.1
      obtain ⟨b₁, w₂, hp2, hw2⟩ := ar_p1_unit_disk b z.2
      have hs := hSky₁.1 a b z a₁ b₁ (w₁, w₂) ⟨hp1, hp2⟩
      have hself2 := ar_atlasSame_refl hA₂ ((hA₂.2.1 _ _).2 (hHol₂ a' b' (z'n n)).choose_spec.1.self_of_nhds)
      exact ⟨(a₁, b₁), (w₁, w₂), ⟨hw1, hw2⟩, (ar_atlasMapsTo_congr hA₁ hA₂ hs hself2).mp hmap⟩
    choose ab_n z_n hz_K hz_map using hKlift
    obtain ⟨⟨a₀, b₀⟩, σ, hσ_mono, hσ_eq⟩ := ar_bool_pair_subseq ab_n
    obtain ⟨z₀, _, τ, hτ_mono, hz_lim⟩ := hK.tendsto_subseq fun n => hz_K (σ n)
    let idx : ℕ → ℕ := fun n => σ (τ n)
    have hz'_sub : Tendsto (fun n => z'n (idx n)) atTop (𝓝 z'₀) :=
      hz'_lim.comp (hσ_mono.comp hτ_mono).tendsto_atTop
    obtain ⟨p₀, hp₀_same, hp₀_V⟩ := hVcov a₀ b₀ z₀
    let i := p₀.1
    have hi₀ : AtlasInChart C₁.O (C₁.Q x₁ a₀ b₀ z₀) i := hp₀_same.1
    have hq₁_at := ar_atlasHolAt_inChart hA₁ (hHol₁ a₀ b₀ z₀).choose_spec hi₀
    have hy₀_V : atlasCoord C₁.phi (C₁.Q x₁ a₀ b₀ z₀) i ∈ V i := by
      change C₁.phi (C₁.Q x₁ a₀ b₀ z₀).1 i (C₁.Q x₁ a₀ b₀ z₀).2 ∈ V i
      rw [hp₀_same.2]; exact hp₀_V
    have hq₁_ev : ∀ᶠ n in atTop,
        AtlasInChart C₁.O (C₁.Q x₁ a₀ b₀ (z_n (idx n))) i ∧
        atlasCoord C₁.phi (C₁.Q x₁ a₀ b₀ (z_n (idx n))) i ∈ V i :=
      (hz_lim.eventually hq₁_at.1).and
        ((hq₁_at.2.continuousAt.tendsto.comp hz_lim).eventually ((hVopen i).1.mem_nhds hy₀_V))
    obtain ⟨k₁, hk₁_ev, hk₁_diff⟩ := hfmap.2 (i, atlasCoord C₁.phi (C₁.Q x₁ a₀ b₀ z₀) i) hy₀_V
    obtain ⟨k₂, hk₂_ev, hk₂_diff⟩ := hHol₂ a' b' z'₀
    have hyn_lim : Tendsto (fun n => atlasCoord C₁.phi (C₁.Q x₁ a₀ b₀ (z_n (idx n))) i) atTop
        (𝓝 (atlasCoord C₁.phi (C₁.Q x₁ a₀ b₀ z₀) i)) := hq₁_at.2.continuousAt.tendsto.comp hz_lim
    have hSame_ev : ∀ᶠ n in atTop,
        AtlasSame C₂.O C₂.phi (f (i, atlasCoord C₁.phi (C₁.Q x₁ a₀ b₀ (z_n (idx n))) i)) (C₂.Q x₂ a' b' (z'n (idx n))) := by
      filter_upwards [hq₁_ev] with n ⟨hin, hVn⟩
      have hm := hz_map (idx n)
      have hab : ab_n (idx n) = (a₀, b₀) := hσ_eq (τ n)
      rw [hab] at hm
      obtain ⟨r₀, hr₀_same, hr₀_V, hr₀_f⟩ := hm
      have hs_ir := ar_atlasSame_trans hA₁
        (ar_atlasSame_symm hA₁ (⟨hin, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x₁ a₀ b₀ (z_n (idx n)))
          (i, atlasCoord C₁.phi (C₁.Q x₁ a₀ b₀ (z_n (idx n))) i))) hr₀_same
      exact ar_atlasSame_trans hA₂ (hfmap.1 _ _ hVn hr₀_V hs_ir) hr₀_f
    have hLim := ar_atlasSame_limit hA₂
      (hyn_lim.eventually hk₁_ev) hk₁_ev.self_of_nhds (hk₁_diff.continuousAt.tendsto.comp hyn_lim)
      (hz'_sub.eventually hk₂_ev) hk₂_ev.self_of_nhds (hk₂_diff.continuousAt.tendsto.comp hz'_sub) hSame_ev
    exact ⟨a₀, b₀, z₀, (i, atlasCoord C₁.phi (C₁.Q x₁ a₀ b₀ z₀) i), ⟨hi₀, rfl⟩, hy₀_V, hLim⟩
  have hOpen : ∀ a' b', IsOpen (S_img a' b') := by
    intro a' b'
    rw [isOpen_iff_mem_nhds]
    intro z'₀ hz'₀
    obtain ⟨a₀, b₀, z₀, ⟨i, y₀⟩, hp₀_same, hy₀_V, hf_same⟩ := hz'₀
    obtain ⟨⟨k, w₀⟩, hq₀_same, hw₀_V'⟩ := hV'cov a' b' z'₀
    have hi₀ : AtlasInChart C₁.O (C₁.Q x₁ a₀ b₀ z₀) i := hp₀_same.1
    have hy₀_eq : atlasCoord C₁.phi (C₁.Q x₁ a₀ b₀ z₀) i = y₀ := hp₀_same.2
    have hfk_same := ar_atlasSame_trans hA₂ hf_same hq₀_same
    have hfk_in : AtlasInChart C₂.O (f (i, y₀)) k := hfk_same.1
    have hfk_eq : atlasCoord C₂.phi (f (i, y₀)) k = w₀ := hfk_same.2
    have hk₀_in : AtlasInChart C₂.O (C₂.Q x₂ a' b' z'₀) k := hq₀_same.1
    have hk₀_eq : atlasCoord C₂.phi (C₂.Q x₂ a' b' z'₀) k = w₀ := hq₀_same.2
    let q₁ : ℂ × ℂ → Fin 5 → ℂ := fun z => atlasCoord C₁.phi (C₁.Q x₁ a₀ b₀ z) i
    let F : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C₂.phi (f (i, y)) k
    let g₁ : ℂ × ℂ → Fin 5 → ℂ := fun z => F (q₁ z)
    let g₂ : ℂ × ℂ → Fin 5 → ℂ := fun z' => atlasCoord C₂.phi (C₂.Q x₂ a' b' z') k
    have hq₁_oa := ar_atlasHolOn_inChart_open_analytic hOsg hA₁ isOpen_univ (fun z _ => hHol₁ a₀ b₀ z) (Set.mem_univ z₀) hi₀
    have hF_oa := ar_atlasHolOn_inChart_open_analytic hOsg hA₂ (F := fun y => f (i, y))
      (hVopen i).1 (fun y hy => hfmap.2 (i, y) hy) hy₀_V hfk_in
    have hg₂_oa := ar_atlasHolOn_inChart_open_analytic hOsg hA₂ isOpen_univ (fun z _ => hHol₂ a' b' z) (Set.mem_univ z'₀) hk₀_in
    have hg₁_ana : AnalyticAt ℂ g₁ z₀ := hF_oa.2.comp_of_eq hq₁_oa.2 hy₀_eq
    have hinj₂ : Function.Injective (fderiv ℂ g₂ z'₀) := hSky₂.2.1.2 a' b' z'₀ k hk₀_in
    obtain ⟨π_lin, hπ_lin⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℂ g₂ z'₀).toLinearMap
      (LinearMap.ker_eq_bot.mpr hinj₂)
    let π : (Fin 5 → ℂ) →L[ℂ] (ℂ × ℂ) := π_lin.toContinuousLinearMap
    let G₂ : ℂ × ℂ → ℂ × ℂ := fun z' => π (g₂ z')
    have hG₂_ana : AnalyticAt ℂ G₂ z'₀ := (π.analyticAt (g₂ z'₀)).comp hg₂_oa.2
    have hG₂_fd : fderiv ℂ G₂ z'₀ = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      have hfd : fderiv ℂ G₂ z'₀ = π.comp (fderiv ℂ g₂ z'₀) :=
        (π.hasFDerivAt.comp z'₀ hg₂_oa.2.differentiableAt.hasFDerivAt).fderiv
      rw [hfd]; apply ContinuousLinearMap.ext; intro v; exact LinearMap.congr_fun hπ_lin v
    have hG₂_strict : HasStrictFDerivAt G₂ (ContinuousLinearEquiv.refl ℂ (ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z'₀ := by
      have h1 := hG₂_ana.hasStrictFDerivAt; rwa [hG₂_fd] at h1
    let e₂ := hG₂_strict.toOpenPartialHomeomorph G₂
    have hz'₀_src : z'₀ ∈ e₂.source := hG₂_strict.mem_toOpenPartialHomeomorph_source
    let η : ℂ × ℂ → ℂ × ℂ := fun z => e₂.symm (π (g₁ z))
    have hg₁_0 : g₁ z₀ = g₂ z'₀ := by dsimp only [g₁, F, q₁, g₂]; rw [hy₀_eq, hfk_eq, hk₀_eq]
    have hη_0 : η z₀ = z'₀ := by change e₂.symm (π (g₁ z₀)) = z'₀; rw [hg₁_0]; exact e₂.left_inv hz'₀_src
    have hη_strict : HasStrictFDerivAt η (π.comp (fderiv ℂ g₁ z₀)) z₀ := by
      have h1 : HasStrictFDerivAt e₂.symm (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (π (g₁ z₀)) := by
        rw [hg₁_0]; exact hG₂_strict.to_localInverse
      simpa only [ContinuousLinearMap.id_comp] using
        h1.comp z₀ (π.hasStrictFDerivAt.comp z₀ hg₁_ana.hasStrictFDerivAt)
    have hTq₁ : Tendsto q₁ (𝓝 z₀) (𝓝 y₀) := by
      have h1 := hq₁_oa.2.continuousAt.tendsto
      change Tendsto q₁ (𝓝 z₀) (𝓝 (q₁ z₀)) at h1
      rwa [show q₁ z₀ = y₀ from hy₀_eq] at h1
    have hη_maps : ∀ᶠ z in 𝓝 z₀,
        AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (C₁.Q x₁ a₀ b₀ z) (C₂.Q x₂ a' b' (η z)) ∧ η z ∈ e₂.source := by
      by_contra hnot
      have hEx : ∀ n : ℕ, ∃ z ∈ Metric.ball z₀ (1 / ((n : ℝ) + 1)),
          ¬ (AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (C₁.Q x₁ a₀ b₀ z) (C₂.Q x₂ a' b' (η z)) ∧ η z ∈ e₂.source) := by
        intro n; by_contra hall; push Not at hall
        exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds z₀ (by positivity)) hall)
      choose z_n hz_ball hz_bad using hEx
      have hz_lim : Tendsto z_n atTop (𝓝 z₀) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ => dist_nonneg) (fun n => le_of_lt (Metric.mem_ball.mp (hz_ball n)))
          tendsto_one_div_add_atTop_nhds_zero_nat
      have hWlift : ∀ n, ∃ (ab : Bool × Bool) (w : ℂ × ℂ),
          w ∈ K ∧ AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (C₁.Q x₁ a₀ b₀ (z_n n)) (C₂.Q x₂ ab.1 ab.2 w) := by
        intro n
        let a1 := (r₁ a₀ (z_n n).1).1; let b1 := (r₂ b₀ (z_n n).2).1
        let u1 := (r₁ a₀ (z_n n).1).2; let u2 := (r₂ b₀ (z_n n).2).2
        obtain ⟨a2, v1, hp1, hv1⟩ := ar_p1_unit_disk a1 u1
        obtain ⟨b2, v2, hp2, hv2⟩ := ar_p1_unit_disk b1 u2
        have hs := hSky₂.1 a1 b1 (u1, u2) a2 b2 (v1, v2) ⟨hp1, hp2⟩
        have hself := ar_atlasSame_refl hA₁ ((hA₁.2.1 _ _).2 (hHol₁ a₀ b₀ (z_n n)).choose_spec.1.self_of_nhds)
        exact ⟨(a2, b2), (v1, v2), ⟨hv1, hv2⟩, (ar_atlasMapsTo_congr hA₁ hA₂ hself hs).mp (hr a₀ b₀ (z_n n))⟩
      choose ab_n w_n hw_K hw_map using hWlift
      obtain ⟨⟨a'₁, b'₁⟩, σ, hσ_mono, hσ_eq⟩ := ar_bool_pair_subseq ab_n
      obtain ⟨w₀', _, τ, hτ_mono, hw_lim⟩ := hK.tendsto_subseq fun n => hw_K (σ n)
      let idx : ℕ → ℕ := fun n => σ (τ n)
      have hz_sub : Tendsto (fun n => z_n (idx n)) atTop (𝓝 z₀) :=
        hz_lim.comp (hσ_mono.comp hτ_mono).tendsto_atTop
      have hq₁_ev : ∀ᶠ n in atTop,
          AtlasInChart C₁.O (C₁.Q x₁ a₀ b₀ (z_n (idx n))) i ∧ q₁ (z_n (idx n)) ∈ V i := by
        have h1 := hq₁_oa.1.mem_nhds ⟨Set.mem_univ z₀, hi₀⟩
        have h2 := hTq₁.eventually ((hVopen i).1.mem_nhds hy₀_V)
        exact (hz_sub.eventually (Filter.inter_mem h1 h2)).mono fun n hn => ⟨hn.1.2, hn.2⟩
      have hqn_lim : Tendsto (fun n => q₁ (z_n (idx n))) atTop (𝓝 y₀) := hTq₁.comp hz_sub
      obtain ⟨k₂, hk₂_ev, hk₂_diff⟩ := hHol₂ a'₁ b'₁ w₀'
      have hSame_ev : ∀ᶠ n in atTop,
          AtlasSame C₂.O C₂.phi (f (i, q₁ (z_n (idx n)))) (C₂.Q x₂ a'₁ b'₁ (w_n (idx n))) := by
        filter_upwards [hq₁_ev] with n ⟨hin, hVn⟩
        have hm := hw_map (idx n); rw [hσ_eq (τ n)] at hm
        obtain ⟨r₀, hr₀_same, hr₀_V, hr₀_f⟩ := hm
        exact ar_atlasSame_trans hA₂ (hfmap.1 _ _ hVn hr₀_V (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ ⟨hin, rfl⟩) hr₀_same)) hr₀_f
      have hLim := ar_atlasSame_limit hA₂
        ((hqn_lim.eventually (hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩)).mono fun _ h => h.2) hfk_in
        (hF_oa.2.continuousAt.tendsto.comp hqn_lim)
        (hw_lim.eventually hk₂_ev) hk₂_ev.self_of_nhds (hk₂_diff.continuousAt.tendsto.comp hw_lim) hSame_ev
      have hp1p1 := hSky₂.2.1.1 a'₁ b'₁ w₀' a' b' z'₀ (ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hLim) hf_same)
      let M₁ : ℂ → ℂ := fun u => if a'₁ = a' then u else u⁻¹
      let M₂ : ℂ → ℂ := fun v => if b'₁ = b' then v else v⁻¹
      let M : ℂ × ℂ → ℂ × ℂ := fun w => (M₁ w.1, M₂ w.2)
      have hM0 : M w₀' = z'₀ := Prod.ext
        (by rcases hp1p1.1 with ⟨h1, h2⟩ | ⟨h1, _, h2⟩
            · simp [M, M₁, h1, h2]
            · simp [M, M₁, h1, h2])
        (by rcases hp1p1.2 with ⟨h1, h2⟩ | ⟨h1, _, h2⟩
            · simp [M, M₂, h1, h2]
            · simp [M, M₂, h1, h2])
      have hM_cont : ContinuousAt M w₀' := by
        have hM1 : ContinuousAt M₁ w₀'.1 := by
          rcases hp1p1.1 with ⟨h1, _⟩ | ⟨h1, hw0, _⟩
          · have hEq : M₁ = id := funext fun u => by simp [M₁, h1]
            rw [hEq]; exact continuousAt_id
          · have hEq : M₁ = Inv.inv := funext fun u => by simp [M₁, h1]
            rw [hEq]; exact continuousAt_inv₀ hw0
        have hM2 : ContinuousAt M₂ w₀'.2 := by
          rcases hp1p1.2 with ⟨h1, _⟩ | ⟨h1, hw0, _⟩
          · have hEq : M₂ = id := funext fun u => by simp [M₂, h1]
            rw [hEq]; exact continuousAt_id
          · have hEq : M₂ = Inv.inv := funext fun u => by simp [M₂, h1]
            rw [hEq]; exact continuousAt_inv₀ hw0
        exact (hM1.comp continuousAt_fst).prodMk (hM2.comp continuousAt_snd)
      have hM_lim : Tendsto (fun n => M (w_n (idx n))) atTop (𝓝 z'₀) :=
        (by have h1 := hM_cont.tendsto; rwa [hM0] at h1 : Tendsto M (𝓝 w₀') (𝓝 z'₀)).comp hw_lim
      have hM_p1 : ∀ᶠ n in atTop, P1P1Same a'₁ b'₁ (w_n (idx n)) a' b' (M (w_n (idx n))) := by
        refine Filter.Eventually.and ?_ ?_
        · rcases hp1p1.1 with ⟨h1, _⟩ | ⟨h1, hw0, _⟩
          · exact Eventually.of_forall fun n => Or.inl ⟨h1, by simp [M, M₁, h1]⟩
          · exact ((continuousAt_fst.tendsto.comp hw_lim).eventually (isOpen_ne.mem_nhds hw0)).mono fun n hn =>
              Or.inr ⟨h1, hn, by simp [M, M₁, h1]⟩
        · rcases hp1p1.2 with ⟨h1, _⟩ | ⟨h1, hw0, _⟩
          · exact Eventually.of_forall fun n => Or.inl ⟨h1, by simp [M, M₂, h1]⟩
          · exact ((continuousAt_snd.tendsto.comp hw_lim).eventually (isOpen_ne.mem_nhds hw0)).mono fun n hn =>
              Or.inr ⟨h1, hn, by simp [M, M₂, h1]⟩
      have hBig : ∀ᶠ n in atTop,
          (AtlasInChart C₁.O (C₁.Q x₁ a₀ b₀ (z_n (idx n))) i ∧ q₁ (z_n (idx n)) ∈ V i) ∧
          AtlasInChart C₂.O (f (i, q₁ (z_n (idx n)))) k ∧ M (w_n (idx n)) ∈ e₂.source ∧
          AtlasInChart C₂.O (C₂.Q x₂ a' b' (M (w_n (idx n)))) k ∧
          AtlasSame C₂.O C₂.phi (f (i, q₁ (z_n (idx n)))) (C₂.Q x₂ a'₁ b'₁ (w_n (idx n))) ∧
          P1P1Same a'₁ b'₁ (w_n (idx n)) a' b' (M (w_n (idx n))) := by
        filter_upwards [hq₁_ev, (hqn_lim.eventually (hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩)).mono fun _ h => h.2,
          hM_lim.eventually (e₂.open_source.mem_nhds hz'₀_src),
          (hM_lim.eventually (hg₂_oa.1.mem_nhds ⟨Set.mem_univ z'₀, hk₀_in⟩)).mono fun _ h => h.2,
          hSame_ev, hM_p1] with n h1 h2 h3 h4 h5 h6
        exact ⟨h1, h2, h3, h4, h5, h6⟩
      obtain ⟨N, ⟨hin, hVn⟩, hfkN, hsrcN, hgkN, hsameN, hp1N⟩ := hBig.exists
      have hsame_M := ar_atlasSame_trans hA₂ hsameN (hSky₂.1 _ _ _ _ _ _ hp1N)
      have hcoord_eq : g₁ (z_n (idx N)) = g₂ (M (w_n (idx N))) := by
        have h1 := ar_atlasSame_trans hA₂
          (ar_atlasSame_symm hA₂ (⟨hfkN, rfl⟩ : AtlasSame C₂.O C₂.phi (f (i, q₁ (z_n (idx N)))) (k, g₁ (z_n (idx N)))))
          (ar_atlasSame_trans hA₂ hsame_M (⟨hgkN, rfl⟩ : AtlasSame C₂.O C₂.phi (C₂.Q x₂ a' b' (M (w_n (idx N)))) (k, g₂ (M (w_n (idx N))))))
        have hu : g₁ (z_n (idx N)) ∈ C₂.U k := (hA₂.2.1 k _).2 (hA₂.2.2.2.2.1 _ k hfkN)
        have h2 := h1.2; rwa [(hA₂.2.2.1 k).2 _ hu] at h2
      have hM_eq_η : M (w_n (idx N)) = η (z_n (idx N)) := by
        change M (w_n (idx N)) = e₂.symm (π (g₁ (z_n (idx N))))
        rw [hcoord_eq]; exact (e₂.left_inv hsrcN).symm
      rw [hM_eq_η] at hsame_M hsrcN
      exact hz_bad (idx N) ⟨⟨(i, q₁ (z_n (idx N))), ⟨hin, rfl⟩, hVn, hsame_M⟩, hsrcN⟩
    have hg2η : (fun z => g₂ (η z)) =ᶠ[𝓝 z₀] g₁ := by
      have hTη : Tendsto η (𝓝 z₀) (𝓝 z'₀) := by simpa only [hη_0] using hη_strict.continuousAt.tendsto
      filter_upwards [hη_maps, hq₁_oa.1.mem_nhds ⟨Set.mem_univ z₀, hi₀⟩,
        hTq₁.eventually ((hVopen i).1.mem_nhds hy₀_V),
        hTq₁.eventually (hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩),
        hTη.eventually (hg₂_oa.1.mem_nhds ⟨Set.mem_univ z'₀, hk₀_in⟩)]
        with z ⟨⟨r₀, hr₀_same, hr₀_V, hr₀_f⟩, _⟩ ⟨_, hin⟩ hVn ⟨_, hfk_z⟩ ⟨_, hgk_z⟩
      have hsame_f := ar_atlasSame_trans hA₂
        (hfmap.1 (i, q₁ z) r₀ hVn hr₀_V (ar_atlasSame_trans hA₁
          (ar_atlasSame_symm hA₁ (⟨hin, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x₁ a₀ b₀ z) (i, q₁ z))) hr₀_same)) hr₀_f
      have h1 := ar_atlasSame_trans hA₂
        (ar_atlasSame_symm hA₂ (⟨hfk_z, rfl⟩ : AtlasSame C₂.O C₂.phi (f (i, q₁ z)) (k, g₁ z)))
        (ar_atlasSame_trans hA₂ hsame_f (⟨hgk_z, rfl⟩ : AtlasSame C₂.O C₂.phi (C₂.Q x₂ a' b' (η z)) (k, g₂ (η z))))
      have hu : g₁ z ∈ C₂.U k := (hA₂.2.1 k _).2 (hA₂.2.2.2.2.1 _ k hfk_z)
      have h2 := h1.2; rw [(hA₂.2.2.1 k).2 _ hu] at h2; exact h2.symm
    have hF_inj : Function.Injective (fderiv ℂ F y₀) := by
      let F' : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun w => atlasCoord C₁.phi (f' (k, w)) i
      have hmap_0 := hmf (i, y₀) (k, w₀) ⟨(i, y₀), ar_atlasSame_refl hA₁ ((hVopen i).2 hy₀_V), hy₀_V, hfk_same⟩
      obtain ⟨r₀, hr₀_same, hr₀_V', hr₀_f'⟩ := hmap_0
      have hf'_same := ar_atlasSame_trans hA₁ (hf'map.1 (k, w₀) r₀ hw₀_V' hr₀_V' hr₀_same) hr₀_f'
      have hF'_at := ar_atlasMap_inChart hA₁ (hf'map.2 (k, w₀) hw₀_V') hf'_same.1
      have hFF' : (fun y => F' (F y)) =ᶠ[𝓝 y₀] id := by
        filter_upwards [hF_oa.1.mem_nhds ⟨hy₀_V, hfk_in⟩,
          hF_oa.2.continuousAt.tendsto.eventually ((hV'open k).1.mem_nhds (by rwa [hfk_eq]))]
          with y ⟨hyV, hfk_y⟩ hFyV'
        have hm1 : AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (i, y) (k, F y) :=
          ⟨(i, y), ar_atlasSame_refl hA₁ ((hVopen i).2 hyV), hyV, ⟨hfk_y, rfl⟩⟩
        obtain ⟨q₀, hq₀_s, hq₀_V', hq₀_f'⟩ := hmf _ _ hm1
        exact (ar_atlasSame_trans hA₁ (hf'map.1 (k, F y) q₀ hFyV' hq₀_V' hq₀_s) hq₀_f').2
      have hcomp : (fderiv ℂ F' w₀).comp (fderiv ℂ F y₀) = ContinuousLinearMap.id ℂ (Fin 5 → ℂ) := by
        have h1 : DifferentiableAt ℂ F' (F y₀) := by rw [show F y₀ = w₀ from hfk_eq]; exact hF'_at.2
        have h2 : fderiv ℂ (fun y => F' (F y)) y₀ = (fderiv ℂ F' (F y₀)).comp (fderiv ℂ F y₀) :=
          (h1.hasFDerivAt.comp y₀ hF_oa.2.differentiableAt.hasFDerivAt).fderiv
        rw [show F y₀ = w₀ from hfk_eq] at h2; rw [← h2, Filter.EventuallyEq.fderiv_eq hFF', fderiv_id]
      intro u v huv
      have h1 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L u) hcomp
      have h2 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => L v) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, huv]
    have hg₁_inj : Function.Injective (fderiv ℂ g₁ z₀) := by
      have h1 : DifferentiableAt ℂ F (q₁ z₀) := by rw [show q₁ z₀ = y₀ from hy₀_eq]; exact hF_oa.2.differentiableAt
      have hfd : fderiv ℂ g₁ z₀ = (fderiv ℂ F (q₁ z₀)).comp (fderiv ℂ q₁ z₀) :=
        (h1.hasFDerivAt.comp z₀ hq₁_oa.2.differentiableAt.hasFDerivAt).fderiv
      rw [show q₁ z₀ = y₀ from hy₀_eq] at hfd; rw [hfd]
      exact hF_inj.comp (hSky₁.2.1.2 a₀ b₀ z₀ i hi₀)
    have hη_inj : Function.Injective (fderiv ℂ η z₀) := by
      have h1 : DifferentiableAt ℂ g₂ (η z₀) := by rw [hη_0]; exact hg₂_oa.2.differentiableAt
      have hfd : fderiv ℂ (fun z => g₂ (η z)) z₀ = (fderiv ℂ g₂ (η z₀)).comp (fderiv ℂ η z₀) :=
        (h1.hasFDerivAt.comp z₀ hη_strict.hasFDerivAt.differentiableAt.hasFDerivAt).fderiv
      rw [hη_0, Filter.EventuallyEq.fderiv_eq hg2η] at hfd
      intro u v huv; apply hg₁_inj; rw [hfd]; simp only [ContinuousLinearMap.comp_apply, huv]
    let L_η : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ η z₀).toLinearMap
        ⟨hη_inj, LinearMap.injective_iff_surjective.mp hη_inj⟩).toContinuousLinearEquiv
    have hη_strict' : HasStrictFDerivAt η (L_η : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z₀ := by
      have hcoe : (L_η : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = fderiv ℂ η z₀ := ContinuousLinearMap.ext fun _ => rfl
      rw [hcoe, hη_strict.hasFDerivAt.fderiv]; exact hη_strict
    let e_η := hη_strict'.toOpenPartialHomeomorph η
    have hz₀_src : z₀ ∈ e_η.source := hη_strict'.mem_toOpenPartialHomeomorph_source
    have hz'₀_tgt : z'₀ ∈ e_η.target := by rw [← hη_0]; exact e_η.map_source hz₀_src
    have htend_symm : Tendsto e_η.symm (𝓝 z'₀) (𝓝 z₀) := by
      have hc := (e_η.continuousOn_symm.continuousAt (e_η.open_target.mem_nhds hz'₀_tgt)).tendsto
      rwa [show e_η.symm z'₀ = z₀ by rw [← hη_0]; exact e_η.left_inv hz₀_src] at hc
    filter_upwards [e_η.open_target.mem_nhds hz'₀_tgt, htend_symm.eventually hη_maps] with z' hz'_tgt ⟨hmap, _⟩
    have hR : η (e_η.symm z') = z' := e_η.right_inv hz'_tgt
    rw [hR] at hmap; exact ⟨a₀, b₀, e_η.symm z', hmap⟩
  let a'₀ := (r₁ false 0).1; let b'₀ := (r₂ false 0).1
  have hU0 : S_img a'₀ b'₀ = Set.univ :=
    (isClopen_iff.mp ⟨hClosed a'₀ b'₀, hOpen a'₀ b'₀⟩).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨((r₁ false 0).2, (r₂ false 0).2), false, false, (0, 0), hr false false (0, 0)⟩)
  have h11_0 : ((1 : ℂ), (1 : ℂ)) ∈ S_img a'₀ b'₀ := by rw [hU0]; exact Set.mem_univ _
  intro a' b' z'
  have h11 : ((1 : ℂ), (1 : ℂ)) ∈ S_img a' b' := by
    obtain ⟨a, b, z, hmap⟩ := h11_0
    have hp : P1P1Same a'₀ b'₀ (1, 1) a' b' (1, 1) :=
      ⟨if h : a'₀ = a' then Or.inl ⟨h, rfl⟩ else Or.inr ⟨h, one_ne_zero, inv_one.symm⟩,
       if h : b'₀ = b' then Or.inl ⟨h, rfl⟩ else Or.inr ⟨h, one_ne_zero, inv_one.symm⟩⟩
    have hself := ar_atlasSame_refl hA₁ ((hA₁.2.1 _ _).2 (hHol₁ a b z).choose_spec.1.self_of_nhds)
    exact ⟨a, b, z, (ar_atlasMapsTo_congr hA₁ hA₂ hself (hSky₂.1 _ _ _ _ _ _ hp)).mp hmap⟩
  have hU : S_img a' b' = Set.univ :=
    (isClopen_iff.mp ⟨hClosed a' b', hOpen a' b'⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨(1, 1), h11⟩)
  have hz'mem : z' ∈ S_img a' b' := by rw [hU]; exact Set.mem_univ _
  exact hz'mem

/-! ### 3. Open Holomorphic Angular Lift, Local Shift Patch, and Global Shift Lifting (Clause 1) -/


private lemma ar_sky_in_nbhd
    {ι : Type} {U O φ α c Q}
    (hSky : IsSkyIncidence (ι := ι) U O φ α c Q)
    {W : ι → Set (Fin 5 → ℂ)}
    (hW : IsAtlasNbhd U O φ W {p | ∃ a b z, p = Q 0 a b z}) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ), AtlasIn O φ W (Q x a b z) := by
  classical
  have hAt := hSky.1
  obtain ⟨W_h, hWh, hHol⟩ := hSky.2.2.1
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hAB : ∀ a b : Bool, ∀ᶠ x in 𝓝 (0 : MPt), ∀ z ∈ K, AtlasIn O φ W (Q x a b z) := by
    intro a b
    have hPt : ∀ z₀ ∈ K, ∃ (Wx : Set MPt) (Uz : Set (ℂ × ℂ)),
        Wx ∈ 𝓝 (0 : MPt) ∧ IsOpen Uz ∧ z₀ ∈ Uz ∧
        ∀ x ∈ Wx, ∀ z ∈ Uz, AtlasIn O φ W (Q x a b z) := by
      intro z₀ _
      obtain ⟨⟨i, y₀⟩, hpS, hy₀W⟩ := hW.2 (Q 0 a b z₀) ⟨a, b, z₀, rfl⟩
      obtain ⟨k, hk⟩ := hHol a b (0, z₀) ⟨mem_of_mem_nhds hWh, Set.mem_univ _⟩
      have hAtI := ar_atlasHolAt_inChart hAt hk hpS.1
      have hpSEq : atlasCoord φ (Q 0 a b z₀) i = y₀ := hpS.2
      have hJoint : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 ((0 : MPt), z₀),
          AtlasInChart O (Q p.1 a b p.2) i ∧ atlasCoord φ (Q p.1 a b p.2) i ∈ W i := by
        filter_upwards [hAtI.1, hAtI.2.continuousAt.tendsto.eventually
          (by change W i ∈ 𝓝 (atlasCoord φ (Q 0 a b z₀) i); rw [hpSEq]; exact (hW.1 i).1.mem_nhds hy₀W)] with p h1 h2; exact ⟨h1, h2⟩
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hJoint
      obtain ⟨Px, hPx, Pz, hPz, hProd⟩ := hJoint
      obtain ⟨Uz, hUzSub, hUzOpen, hz₀Uz⟩ := _root_.mem_nhds_iff.mp hPz
      exact ⟨{x | Px x}, Uz, hPx, hUzOpen, hz₀Uz, fun x hx z hz =>
        let h := hProd hx (hUzSub hz)
        ⟨(i, atlasCoord φ (Q x a b z) i), ⟨h.1, rfl⟩, h.2⟩⟩
    let WxF : (ℂ × ℂ) → Set MPt := fun z₀ => if h : z₀ ∈ K then Classical.choose (hPt z₀ h) else Set.univ
    let UzF : (ℂ × ℂ) → Set (ℂ × ℂ) := fun z₀ =>
      if h : z₀ ∈ K then Classical.choose (Classical.choose_spec (hPt z₀ h)) else ∅
    have hOpenU : ∀ z₀, IsOpen (UzF z₀) := by
      intro z₀; by_cases h : z₀ ∈ K
      · simp only [UzF, dite_eq_left h]; exact (Classical.choose_spec (Classical.choose_spec (hPt z₀ h))).2.1
      · simp only [UzF, dite_eq_right h]; exact isOpen_empty
    have hCov : K ⊆ ⋃ z₀, UzF z₀ := fun z₀ hz₀ => Set.mem_iUnion.mpr ⟨z₀, by
      simp only [UzF, dite_eq_left hz₀]; exact (Classical.choose_spec (Classical.choose_spec (hPt z₀ hz₀))).2.2.1⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover UzF hOpenU hCov
    let s' := s.filter (· ∈ K)
    have hWxAll : ∀ᶠ x in 𝓝 (0 : MPt), ∀ z₀ ∈ s', x ∈ WxF z₀ := by
      rw [Filter.eventually_all_finset]; intro z₀ hz₀
      have hzK : z₀ ∈ K := (Finset.mem_filter.mp hz₀).2
      simp only [WxF, dite_eq_left hzK]; exact (Classical.choose_spec (Classical.choose_spec (hPt z₀ hzK))).1
    filter_upwards [hWxAll] with x hx z hzK
    obtain ⟨z₀, hz₀s, hzUz⟩ := Set.mem_iUnion₂.mp (hs hzK)
    by_cases hz₀K : z₀ ∈ K
    · have hmem : z₀ ∈ s' := Finset.mem_filter.mpr ⟨hz₀s, hz₀K⟩
      have hsp := Classical.choose_spec (Classical.choose_spec (hPt z₀ hz₀K))
      have hx' := hx z₀ hmem; simp only [WxF, dite_eq_left hz₀K] at hx'
      simp only [UzF, dite_eq_left hz₀K] at hzUz
      exact hsp.2.2.2 x hx' z hzUz
    · simp only [UzF, dite_eq_right hz₀K] at hzUz; exact False.elim hzUz
  have h4 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool), ∀ z ∈ K, AtlasIn O φ W (Q x a b z) := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b; exact hAB a b
  filter_upwards [hSky.2.2.2, h4] with x hSkyx hKcov a b z
  obtain ⟨a₁, w₁, hp1, hw1⟩ := ar_p1_unit_disk a z.1
  obtain ⟨b₁, w₂, hp2, hw2⟩ := ar_p1_unit_disk b z.2
  obtain ⟨p, hpS, hpW⟩ := hKcov a₁ b₁ (w₁, w₂) ⟨hw1, hw2⟩
  have hSame := hSkyx.1 a b z a₁ b₁ (w₁, w₂) ⟨hp1, hp2⟩
  exact ⟨p, ar_atlasSame_trans hAt hSame hpS, hpW⟩

/-! ### 4. Clause 1: Canonical Recognition over `id` -/

/-! ### 5. Clause 2: Groupoid Laws (`id`, `comp`, `inv`) on `ℭ_Λ` -/

private lemma ar_id_comparison
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C) :
    IsCalibratedAffineComparison C C (idCalibratedAffineHom C) := by
  have hA := hObj.1.1; have hCon := hObj.1.2.1; have hLB := hCon.1
  have hTor := hObj.2.2.2.1; have hLift := hObj.2.2.2.2.1
  have hUNbhd : IsAtlasNbhd C.U C.O C.phi C.U {p | ∃ a b z, p = C.Q 0 a b z} := by
    refine ⟨fun i => ⟨hA.1 i, Subset.rfl⟩, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    have hU : (C.Q 0 a b z).2 ∈ C.U (C.Q 0 a b z).1 :=
      (hA.2.1 _ _).2 (hObj.1.2.2.2.self_of_nhds.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    exact ⟨C.Q 0 a b z, ar_atlasSame_refl hA hU, hU⟩
  have hidMap : IsAtlasMapOn C.O C.phi C.O C.phi C.U id := by
    refine ⟨fun _ _ _ _ h => h, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · filter_upwards [(hA.1 p.1).mem_nhds hp] with u hu
      change u ∈ C.O p.1 p.1; rw [(hA.2.2.1 p.1).1]; exact hu
    · have hEq : (fun u => atlasCoord C.phi (p.1, u) p.1) =ᶠ[𝓝 p.2] id := by
        filter_upwards [(hA.1 p.1).mem_nhds hp] with u hu; exact (hA.2.2.1 p.1).2 u hu
      exact differentiableAt_id.congr_of_eventuallyEq hEq
  refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hUNbhd, hUNbhd, hidMap, hidMap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p q ⟨r, hpr, hrU, hrq⟩; exact ⟨r, ar_atlasSame_symm hA hrq, hrU, ar_atlasSame_symm hA hpr⟩
  · rintro p q ⟨r, hqr, hrU, hrp⟩; exact ⟨r, ar_atlasSame_symm hA hrp, hrU, ar_atlasSame_symm hA hqr⟩
  · intro i j
    have hSub : {y | y ∈ C.U i ∧ AtlasInChart C.O (i, y) j} ⊆ C.O i j := fun y ⟨_, h2⟩ => h2
    exact ⟨(hLB.1 i j).mono hSub, (hTor.1 i j).mono hSub⟩
  · intro i y j _ hj
    exact ⟨ar_c_ne_zero hA hLB hj, fun w => hCon.2.2.2.2 i j y hj w⟩
  · intro i i₂ j j₂ y y₂ _ _ hS hj hj₂ y'
    have hyO : y ∈ C.O i i₂ := hS.1
    have hyEq : C.phi i i₂ y = y₂ := hS.2
    have hO2 := ar_atlasCoord_overlap hA hj (ar_atlasInChart_of_same hA (ar_atlasSame_symm hA hS) hj₂).1
    have hjj₂ : C.phi i j y ∈ C.O j j₂ := hO2.1
    have hji₂ : C.phi i i₂ y ∈ C.O i₂ j₂ := by rwa [hyEq]
    have hcocC1 := hLB.2.2 i i₂ j₂ y hyO hji₂
    have hcocC2 := hLB.2.2 i j j₂ y hj hjj₂
    rw [hyEq] at hcocC1
    have hCeq : C.c i₂ j₂ y₂ * C.c i i₂ y = C.c j j₂ y' * C.c i j y := hcocC1.trans hcocC2.symm
    have ha1 := hTor.2.2 i i₂ j₂ y hyO hji₂
    have ha2 := hTor.2.2 i j j₂ y hj hjj₂
    rw [hyEq] at ha1
    refine ⟨hCeq, ?_⟩
    dsimp only [idCalibratedAffineHom, y', atlasCoord, id_eq]
    linear_combination ha2 - ha1
  · filter_upwards [hObj.1.2.2.2, hLift] with x hSkyx hLiftx
    refine ⟨fun a z => (a, z), fun b z => (b, z), fun a b z => ?_⟩
    have hU : (C.Q x a b z).2 ∈ C.U (C.Q x a b z).1 :=
      (hA.2.1 _ _).2 (hSkyx.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    refine ⟨⟨C.Q x a b z, ar_atlasSame_refl hA hU, hU, ar_atlasSame_refl hA hU⟩,
      fun i j hi _ _ hj => hLiftx.2.2.2.1 a b z i j hi hj⟩

private lemma ar_comp_sky_surj
    (hOsg : T_holo_osgood)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂)
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C₁ C₂ h) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ,
      (∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h.Vsrc h.f
          (C₁.Q x a b z) (C₂.Q (h.base x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) ∧
      (∀ (a' b' : Bool) (z' : ℂ × ℂ), ∃ (a b : Bool) (z : ℂ × ℂ),
        AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h.Vsrc h.f (C₁.Q x a b z) (C₂.Q (h.base x) a' b' z')) := by
  obtain ⟨hBAn, hB0, _, hV, hW, hf, hbk, hfw, _, _, _, _, hSky⟩ := hc
  obtain ⟨W₁, hW₁, hHol₁⟩ := hObj₁.1.2.2.1
  obtain ⟨W₂, hW₂, hHol₂⟩ := hObj₂.1.2.2.1
  have hBT : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by simpa only [hB0] using hBAn.continuousAt.tendsto
  have hInV := ar_sky_in_nbhd hObj₁.1 hV
  have hInW := ar_sky_in_nbhd hObj₂.1 hW
  filter_upwards [hW₁, hBT.eventually hW₂, hObj₁.1.2.2.2, hBT.eventually hObj₂.1.2.2.2,
    hInV, hBT.eventually hInW, hSky] with x hx1 hx2 hS1 hS2 hVx hWx ⟨r₁, r₂, hr⟩
  have hHol₁x : ∀ a b (z : ℂ × ℂ), ∃ k, IsAtlasHolAt C₁.O C₁.phi (C₁.Q x a b) z k := by
    intro a b z
    obtain ⟨k, hk1, hk2⟩ := hHol₁ a b (x, z) ⟨hx1, Set.mem_univ _⟩
    have hInj : DifferentiableAt ℂ (fun w : ℂ × ℂ => (x, w)) z := (hasFDerivAt_prodMk_right x z).differentiableAt
    exact ⟨k, hInj.continuousAt.tendsto.eventually hk1, by simpa only [Function.comp_def] using hk2.comp z hInj⟩
  have hHol₂x : ∀ a b (z : ℂ × ℂ), ∃ k, IsAtlasHolAt C₂.O C₂.phi (C₂.Q (h.base x) a b) z k := by
    intro a b z
    obtain ⟨k, hk1, hk2⟩ := hHol₂ a b (h.base x, z) ⟨hx2, Set.mem_univ _⟩
    have hInj : DifferentiableAt ℂ (fun w : ℂ × ℂ => (h.base x, w)) z := (hasFDerivAt_prodMk_right (h.base x) z).differentiableAt
    exact ⟨k, hInj.continuousAt.tendsto.eventually hk1, by simpa only [Function.comp_def] using hk2.comp z hInj⟩
  exact ⟨r₁, r₂, fun a b z => (hr a b z).1,
    ar_sky_surjective_at hOsg hObj₁.1.1 hObj₂.1.1 hS1 hS2 hHol₁x hHol₂x hV.1 hW.1 hVx hWx hf hbk hfw r₁ r₂
      fun a b z => (hr a b z).1⟩

private lemma ar_comp_comparison
    (hOsg : T_holo_osgood)
    {Λ : ℂ} {ι κ μ : Type}
    {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ} {C₃ : CalibratedAffineTuple μ}
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂)
    (hObj₃ : IsCalibratedAffineObject Λ C₃)
    {h₁₂ : CalibratedAffineHom ι κ} {h₂₃ : CalibratedAffineHom κ μ}
    (hc₁₂ : IsCalibratedAffineComparison C₁ C₂ h₁₂) (hc₂₃ : IsCalibratedAffineComparison C₂ C₃ h₂₃) :
    ∃ h₁₃ : CalibratedAffineHom ι μ, IsCalibratedAffineComparison C₁ C₃ h₁₃ ∧ h₁₃.base = h₂₃.base ∘ h₁₂.base ∧
      (∀ (i : ι) (j : κ) (y : Fin 5 → ℂ),
        y ∈ h₁₂.Vsrc i → AtlasInChart C₂.O (h₁₂.f (i, y)) j →
        let w := atlasCoord C₂.phi (h₁₂.f (i, y)) j
        w ∈ h₂₃.Vsrc j →
        y ∈ h₁₃.Vsrc i ∧
        AtlasSame C₃.O C₃.phi (h₁₃.f (i, y)) (h₂₃.f (j, w)) ∧
        ∀ (k : μ), AtlasInChart C₃.O (h₂₃.f (j, w)) k →
          AtlasInChart C₃.O (h₁₃.f (i, y)) k ∧
          h₁₃.unit i k y = h₂₃.unit j k w * h₁₂.unit i j y ∧
          h₁₃.shift i k y = (h₂₃.unit j k w)⁻¹ * h₁₂.shift i j y + h₂₃.shift j k w) := by
  classical
  have hA₁ := hObj₁.1.1; have hA₂ := hObj₂.1.1; have hA₃ := hObj₃.1.1
  have hLB₁ := hObj₁.1.2.1.1; have hLB₂ := hObj₂.1.2.1.1; have hLB₃ := hObj₃.1.2.1.1
  have hTor₁ := hObj₁.2.2.2.1; have hTor₂ := hObj₂.2.2.2.1; have hTor₃ := hObj₃.2.2.2.1
  have hSur₂₃ := (ar_comp_sky_surj hOsg hObj₂ hObj₃ hc₂₃).self_of_nhds
  obtain ⟨hB₁₂An, hB₁₂0, hB₁₂D, hV₁₂, hW₁₂, hf₁₂, hbk₁₂, hfw₁₂, hbw₁₂, hDiff₁₂, hCon₁₂, hCoc₁₂, hSky₁₂⟩ := hc₁₂
  obtain ⟨hB₂₃An, hB₂₃0, hB₂₃D, hV₂₃, hW₂₃, hf₂₃, hbk₂₃, hfw₂₃, hbw₂₃, hDiff₂₃, hCon₂₃, hCoc₂₃, hSky₂₃⟩ := hc₂₃
  let Vsrc : ι → Set (Fin 5 → ℂ) := fun i =>
    {y | y ∈ h₁₂.Vsrc i ∧ ∃ j : κ, AtlasInChart C₂.O (h₁₂.f (i, y)) j ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j ∈ h₂₃.Vsrc j}
  let Vtgt : μ → Set (Fin 5 → ℂ) := fun k =>
    {z | z ∈ h₂₃.Vtgt k ∧ ∃ j : κ, AtlasInChart C₂.O (h₂₃.fInv (k, z)) j ∧ atlasCoord C₂.phi (h₂₃.fInv (k, z)) j ∈ h₁₂.Vtgt j}
  let f₁₃ : ι × (Fin 5 → ℂ) → μ × (Fin 5 → ℂ) := fun p =>
    if h : ∃ j : κ, AtlasInChart C₂.O (h₁₂.f p) j ∧ atlasCoord C₂.phi (h₁₂.f p) j ∈ h₂₃.Vsrc j
    then h₂₃.f (Classical.choose h, atlasCoord C₂.phi (h₁₂.f p) (Classical.choose h))
    else (Classical.choice ⟨(h₂₃.f (h₁₂.f p)).1⟩, 0)
  let bk₁₃ : μ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ) := fun q =>
    if h : ∃ j : κ, AtlasInChart C₂.O (h₂₃.fInv q) j ∧ atlasCoord C₂.phi (h₂₃.fInv q) j ∈ h₁₂.Vtgt j
    then h₁₂.fInv (Classical.choose h, atlasCoord C₂.phi (h₂₃.fInv q) (Classical.choose h))
    else (Classical.choice ⟨(h₁₂.fInv (h₂₃.fInv q)).1⟩, 0)
  let unit₁₃ : ι → μ → (Fin 5 → ℂ) → ℂ := fun i k y =>
    if h : ∃ j : κ, AtlasInChart C₂.O (h₁₂.f (i, y)) j ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j ∈ h₂₃.Vsrc j
    then let j := Classical.choose h; let w := atlasCoord C₂.phi (h₁₂.f (i, y)) j
      h₂₃.unit j k w * h₁₂.unit i j y
    else 1
  let shift₁₃ : ι → μ → (Fin 5 → ℂ) → ℂ := fun i k y =>
    if h : ∃ j : κ, AtlasInChart C₂.O (h₁₂.f (i, y)) j ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j ∈ h₂₃.Vsrc j
    then let j := Classical.choose h; let w := atlasCoord C₂.phi (h₁₂.f (i, y)) j
      (h₂₃.unit j k w)⁻¹ * h₁₂.shift i j y + h₂₃.shift j k w
    else 0
  have hVsrcOpen : ∀ i, IsOpen (Vsrc i) := by
    intro i; rw [isOpen_iff_mem_nhds]; intro y ⟨hy1, j, hjIn, hjV⟩
    have hAt := ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, y) hy1) hjIn
    filter_upwards [(hV₁₂.1 i).1.mem_nhds hy1, hAt.1,
      hAt.2.continuousAt.tendsto.eventually ((hV₂₃.1 j).1.mem_nhds hjV)] with u h1 h2 h3
    exact ⟨h1, j, h2, h3⟩
  have hVtgtOpen : ∀ k, IsOpen (Vtgt k) := by
    intro k; rw [isOpen_iff_mem_nhds]; intro z ⟨hz1, j, hjIn, hjW⟩
    have hAt := ar_atlasMap_inChart hA₂ (hbk₂₃.2 (k, z) hz1) hjIn
    filter_upwards [(hW₂₃.1 k).1.mem_nhds hz1, hAt.1,
      hAt.2.continuousAt.tendsto.eventually ((hW₁₂.1 j).1.mem_nhds hjW)] with u h1 h2 h3
    exact ⟨h1, j, h2, h3⟩
  have hVsrcNbhd : IsAtlasNbhd C₁.U C₁.O C₁.phi Vsrc {p | ∃ a b z, p = C₁.Q 0 a b z} := by
    refine ⟨fun i => ⟨hVsrcOpen i, fun y hy => (hV₁₂.1 i).2 hy.1⟩, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    obtain ⟨r₁, r₂, hr⟩ := hSky₁₂.self_of_nhds
    rw [hB₁₂0] at hr
    obtain ⟨p₀, hp₀S, hp₀V, hfp₀⟩ := (hr a b z).1
    obtain ⟨⟨j, w⟩, hqS, hwV⟩ := hV₂₃.2 _ ⟨_, _, _, rfl⟩
    have hS := ar_atlasSame_trans hA₂ hfp₀ hqS
    have hSEq : atlasCoord C₂.phi (h₁₂.f (p₀.1, p₀.2)) j = w := hS.2
    exact ⟨p₀, hp₀S, hp₀V, j, hS.1, by rw [hSEq]; exact hwV⟩
  have hVtgtNbhd : IsAtlasNbhd C₃.U C₃.O C₃.phi Vtgt {q | ∃ a b z, q = C₃.Q 0 a b z} := by
    refine ⟨fun k => ⟨hVtgtOpen k, fun z hz => (hW₂₃.1 k).2 hz.1⟩, ?_⟩
    rintro q ⟨a', b', z', rfl⟩
    obtain ⟨_, _, _, hsur⟩ := hSur₂₃
    rw [hB₂₃0] at hsur
    obtain ⟨a, b, z, hMap⟩ := hsur a' b' z'
    obtain ⟨q₀, hq₀S, hq₀W, hbkq₀⟩ := hfw₂₃ _ _ hMap
    obtain ⟨⟨j, w⟩, hpS, hwW⟩ := hW₁₂.2 (C₂.Q 0 a b z) ⟨a, b, z, rfl⟩
    have hS := ar_atlasSame_trans hA₂ hbkq₀ hpS
    have hSEq : atlasCoord C₂.phi (h₂₃.fInv (q₀.1, q₀.2)) j = w := hS.2
    exact ⟨q₀, hq₀S, hq₀W, j, hS.1, by rw [hSEq]; exact hwW⟩
  -- Independence of intermediate chart `j`
  have hf₁₃_indep : ∀ i y j, y ∈ h₁₂.Vsrc i → AtlasInChart C₂.O (h₁₂.f (i, y)) j →
      atlasCoord C₂.phi (h₁₂.f (i, y)) j ∈ h₂₃.Vsrc j →
      AtlasSame C₃.O C₃.phi (f₁₃ (i, y)) (h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j)) := by
    intro i y j _ hjIn hjV
    have hEx : ∃ j', AtlasInChart C₂.O (h₁₂.f (i, y)) j' ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j' ∈ h₂₃.Vsrc j' := ⟨j, hjIn, hjV⟩
    have hsp := Classical.choose_spec hEx
    simp only [f₁₃, dite_eq_left hEx]
    exact hf₂₃.1 _ _ hsp.2 hjV (ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hsp.1, rfl⟩) ⟨hjIn, rfl⟩)
  have hbk₁₃_indep : ∀ k z j, z ∈ h₂₃.Vtgt k → AtlasInChart C₂.O (h₂₃.fInv (k, z)) j →
      atlasCoord C₂.phi (h₂₃.fInv (k, z)) j ∈ h₁₂.Vtgt j →
      AtlasSame C₁.O C₁.phi (bk₁₃ (k, z)) (h₁₂.fInv (j, atlasCoord C₂.phi (h₂₃.fInv (k, z)) j)) := by
    intro k z j _ hjIn hjW
    have hEx : ∃ j', AtlasInChart C₂.O (h₂₃.fInv (k, z)) j' ∧ atlasCoord C₂.phi (h₂₃.fInv (k, z)) j' ∈ h₁₂.Vtgt j' := ⟨j, hjIn, hjW⟩
    have hsp := Classical.choose_spec hEx
    simp only [bk₁₃, dite_eq_left hEx]
    exact hbk₁₂.1 _ _ hsp.2 hjW (ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hsp.1, rfl⟩) ⟨hjIn, rfl⟩)
  have hus_indep : ∀ i k y j, y ∈ h₁₂.Vsrc i → AtlasInChart C₂.O (h₁₂.f (i, y)) j →
      let w := atlasCoord C₂.phi (h₁₂.f (i, y)) j
      w ∈ h₂₃.Vsrc j → AtlasInChart C₃.O (h₂₃.f (j, w)) k →
      unit₁₃ i k y = h₂₃.unit j k w * h₁₂.unit i j y ∧
      shift₁₃ i k y = (h₂₃.unit j k w)⁻¹ * h₁₂.shift i j y + h₂₃.shift j k w := by
    intro i k y j hyV hjIn w hwV hkIn
    have hEx : ∃ j', AtlasInChart C₂.O (h₁₂.f (i, y)) j' ∧ atlasCoord C₂.phi (h₁₂.f (i, y)) j' ∈ h₂₃.Vsrc j' := ⟨j, hjIn, hwV⟩
    let j₁ := Classical.choose hEx
    have hsp := Classical.choose_spec hEx
    let w₁ := atlasCoord C₂.phi (h₁₂.f (i, y)) j₁
    simp only [unit₁₃, shift₁₃, dite_eq_left hEx]
    have hSame12 : AtlasSame C₂.O C₂.phi (j₁, w₁) (j, w) :=
      ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hsp.1, rfl⟩) ⟨hjIn, rfl⟩
    have hf₂₃S := hf₂₃.1 _ _ hsp.2 hwV hSame12
    have hk₁ := (ar_atlasInChart_of_same hA₃ (ar_atlasSame_symm hA₃ hf₂₃S) hkIn).1
    have hSelf1 : AtlasSame C₁.O C₁.phi (i, y) (i, y) := ar_atlasSame_refl hA₁ ((hV₁₂.1 i).2 hyV)
    have hc1 := hCoc₁₂ i i j₁ j y y hyV hyV hSelf1 hsp.1 hjIn
    have hc2 := hCoc₂₃ j₁ j k k w₁ w hsp.2 hwV hSame12 hk₁ hkIn
    have hC1ii : C₁.c i i y = 1 := hLB₁.2.1 i y ((hV₁₂.1 i).2 hyV)
    have hA1ii : C₁.a i i y = 0 := hTor₁.2.1 i y ((hV₁₂.1 i).2 hyV)
    have hzU : atlasCoord C₃.phi (h₂₃.f (j₁, w₁)) k ∈ C₃.U k := (hA₃.2.1 k _).2 (hA₃.2.2.2.2.1 _ k hk₁)
    have hC3kk : C₃.c k k (atlasCoord C₃.phi (h₂₃.f (j₁, w₁)) k) = 1 := hLB₃.2.1 k _ hzU
    have hA3kk : C₃.a k k (atlasCoord C₃.phi (h₂₃.f (j₁, w₁)) k) = 0 := hTor₃.2.1 k _ hzU
    rw [hC1ii, mul_one, hA1ii, mul_zero, zero_add] at hc1
    dsimp only at hc2
    rw [hC3kk, one_mul, inv_one, one_mul, hA3kk, add_zero] at hc2
    have hu12 : h₂₃.unit j k w * h₁₂.unit i j y = h₂₃.unit j₁ k w₁ * h₁₂.unit i j₁ y := by
      rw [hc1.1, ← mul_assoc, hc2.1]
    refine ⟨hu12.symm, ?_⟩
    dsimp only [w₁] at hc2
    rw [hc1.2, mul_add, ← mul_assoc, ← mul_inv, hc2.1, add_assoc, hc2.2]
  have hf₁₃Map : IsAtlasMapOn C₁.O C₁.phi C₃.O C₃.phi Vsrc f₁₃ := by
    refine ⟨fun p q hp hq hS => ?_, fun p hp => ?_⟩
    · obtain ⟨hp1, j₁, hj₁In, hj₁V⟩ := hp
      obtain ⟨hq1, j₂, hj₂In, hj₂V⟩ := hq
      have hfS := hf₁₂.1 p q hp1 hq1 hS
      have hMid : AtlasSame C₂.O C₂.phi (j₁, atlasCoord C₂.phi (h₁₂.f p) j₁) (j₂, atlasCoord C₂.phi (h₁₂.f q) j₂) :=
        ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hj₁In, rfl⟩) (ar_atlasSame_trans hA₂ hfS ⟨hj₂In, rfl⟩)
      exact ar_atlasSame_trans hA₃ (hf₁₃_indep p.1 p.2 j₁ hp1 hj₁In hj₁V)
        (ar_atlasSame_trans hA₃ (hf₂₃.1 _ _ hj₁V hj₂V hMid) (ar_atlasSame_symm hA₃ (hf₁₃_indep q.1 q.2 j₂ hq1 hj₂In hj₂V)))
    · obtain ⟨hp1, j, hjIn, hjV⟩ := hp
      have hAt1 := ar_atlasMap_inChart hA₂ (hf₁₂.2 p hp1) hjIn
      obtain ⟨k, hkEv, hkD⟩ := hf₂₃.2 (j, atlasCoord C₂.phi (h₁₂.f p) j) hjV
      have hT : Tendsto (fun u => atlasCoord C₂.phi (h₁₂.f (p.1, u)) j) (𝓝 p.2) (𝓝 (atlasCoord C₂.phi (h₁₂.f p) j)) :=
        hAt1.2.continuousAt.tendsto
      refine ⟨k, ?_, ?_⟩
      · filter_upwards [(hV₁₂.1 p.1).1.mem_nhds hp1, hAt1.1, hT.eventually ((hV₂₃.1 j).1.mem_nhds hjV), hT.eventually hkEv]
          with u h1 h2 h3 h4
        exact (ar_atlasInChart_of_same hA₃ (ar_atlasSame_symm hA₃ (hf₁₃_indep p.1 u j h1 h2 h3)) h4).1
      · have hEq : (fun u => atlasCoord C₃.phi (f₁₃ (p.1, u)) k) =ᶠ[𝓝 p.2]
            fun u => atlasCoord C₃.phi (h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f (p.1, u)) j)) k := by
          filter_upwards [(hV₁₂.1 p.1).1.mem_nhds hp1, hAt1.1, hT.eventually ((hV₂₃.1 j).1.mem_nhds hjV), hT.eventually hkEv]
            with u h1 h2 h3 h4
          exact (ar_atlasInChart_of_same hA₃ (ar_atlasSame_symm hA₃ (hf₁₃_indep p.1 u j h1 h2 h3)) h4).2
        exact (by simpa only [Function.comp_def] using hkD.comp p.2 hAt1.2 : DifferentiableAt ℂ _ p.2).congr_of_eventuallyEq hEq
  have hbk₁₃Map : IsAtlasMapOn C₃.O C₃.phi C₁.O C₁.phi Vtgt bk₁₃ := by
    refine ⟨fun p q hp hq hS => ?_, fun p hp => ?_⟩
    · obtain ⟨hp1, j₁, hj₁In, hj₁W⟩ := hp
      obtain ⟨hq1, j₂, hj₂In, hj₂W⟩ := hq
      have hbkS := hbk₂₃.1 p q hp1 hq1 hS
      have hMid : AtlasSame C₂.O C₂.phi (j₁, atlasCoord C₂.phi (h₂₃.fInv p) j₁) (j₂, atlasCoord C₂.phi (h₂₃.fInv q) j₂) :=
        ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hj₁In, rfl⟩) (ar_atlasSame_trans hA₂ hbkS ⟨hj₂In, rfl⟩)
      exact ar_atlasSame_trans hA₁ (hbk₁₃_indep p.1 p.2 j₁ hp1 hj₁In hj₁W)
        (ar_atlasSame_trans hA₁ (hbk₁₂.1 _ _ hj₁W hj₂W hMid) (ar_atlasSame_symm hA₁ (hbk₁₃_indep q.1 q.2 j₂ hq1 hj₂In hj₂W)))
    · obtain ⟨hp1, j, hjIn, hjW⟩ := hp
      have hAt1 := ar_atlasMap_inChart hA₂ (hbk₂₃.2 p hp1) hjIn
      obtain ⟨i, hiEv, hiD⟩ := hbk₁₂.2 (j, atlasCoord C₂.phi (h₂₃.fInv p) j) hjW
      have hT : Tendsto (fun u => atlasCoord C₂.phi (h₂₃.fInv (p.1, u)) j) (𝓝 p.2) (𝓝 (atlasCoord C₂.phi (h₂₃.fInv p) j)) :=
        hAt1.2.continuousAt.tendsto
      refine ⟨i, ?_, ?_⟩
      · filter_upwards [(hW₂₃.1 p.1).1.mem_nhds hp1, hAt1.1, hT.eventually ((hW₁₂.1 j).1.mem_nhds hjW), hT.eventually hiEv]
          with u h1 h2 h3 h4
        exact (ar_atlasInChart_of_same hA₁ (ar_atlasSame_symm hA₁ (hbk₁₃_indep p.1 u j h1 h2 h3)) h4).1
      · have hEq : (fun u => atlasCoord C₁.phi (bk₁₃ (p.1, u)) i) =ᶠ[𝓝 p.2]
            fun u => atlasCoord C₁.phi (h₁₂.fInv (j, atlasCoord C₂.phi (h₂₃.fInv (p.1, u)) j)) i := by
          filter_upwards [(hW₂₃.1 p.1).1.mem_nhds hp1, hAt1.1, hT.eventually ((hW₁₂.1 j).1.mem_nhds hjW), hT.eventually hiEv]
            with u h1 h2 h3 h4
          exact (ar_atlasInChart_of_same hA₁ (ar_atlasSame_symm hA₁ (hbk₁₃_indep p.1 u j h1 h2 h3)) h4).2
        exact (by simpa only [Function.comp_def] using hiD.comp p.2 hAt1.2 : DifferentiableAt ℂ _ p.2).congr_of_eventuallyEq hEq
  have hfw₁₃ : ∀ p q, AtlasMapsTo C₁.O C₁.phi C₃.O C₃.phi Vsrc f₁₃ p q →
      AtlasMapsTo C₃.O C₃.phi C₁.O C₁.phi Vtgt bk₁₃ q p := by
    rintro p q ⟨p₀, hp₀S, ⟨hp₀V, j, hjIn, hjV⟩, hf₁₃S⟩
    have hMid := hf₁₃_indep p₀.1 p₀.2 j hp₀V hjIn hjV
    have hMap23 : AtlasMapsTo C₂.O C₂.phi C₃.O C₃.phi h₂₃.Vsrc h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f p₀) j) q :=
      ⟨(j, atlasCoord C₂.phi (h₁₂.f p₀) j), ar_atlasSame_refl hA₂ ((hV₂₃.1 j).2 hjV), hjV,
        ar_atlasSame_trans hA₃ (ar_atlasSame_symm hA₃ hMid) hf₁₃S⟩
    obtain ⟨q₀, hq₀S, hq₀W, hbk23S⟩ := hfw₂₃ _ _ hMap23
    have hMap12 : AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h₁₂.Vsrc h₁₂.f p (j, atlasCoord C₂.phi (h₁₂.f p₀) j) :=
      ⟨p₀, hp₀S, hp₀V, ⟨hjIn, rfl⟩⟩
    obtain ⟨r₀, hr₀S, hr₀W, hbk12S⟩ := hfw₁₂ _ _ hMap12
    have hSameR : AtlasSame C₂.O C₂.phi (h₂₃.fInv q₀) r₀ := ar_atlasSame_trans hA₂ hbk23S hr₀S
    have hSameREq : atlasCoord C₂.phi (h₂₃.fInv (q₀.1, q₀.2)) r₀.1 = r₀.2 := hSameR.2
    have hq₀Vtgt : q₀.2 ∈ Vtgt q₀.1 := ⟨hq₀W, r₀.1, hSameR.1, by rw [hSameREq]; exact hr₀W⟩
    have hbk13S := ar_atlasSame_trans hA₁ (hbk₁₃_indep q₀.1 q₀.2 r₀.1 hq₀W hSameR.1 (by rw [hSameREq]; exact hr₀W))
      (by rw [hSameREq]; exact hbk12S)
    exact ⟨q₀, hq₀S, hq₀Vtgt, hbk13S⟩
  have hbw₁₃ : ∀ p q, AtlasMapsTo C₃.O C₃.phi C₁.O C₁.phi Vtgt bk₁₃ q p →
      AtlasMapsTo C₁.O C₁.phi C₃.O C₃.phi Vsrc f₁₃ p q := by
    rintro p q ⟨q₀, hq₀S, ⟨hq₀W, j, hjIn, hjW⟩, hbk₁₃S⟩
    have hMid := hbk₁₃_indep q₀.1 q₀.2 j hq₀W hjIn hjW
    have hMap12 : AtlasMapsTo C₂.O C₂.phi C₁.O C₁.phi h₁₂.Vtgt h₁₂.fInv (j, atlasCoord C₂.phi (h₂₃.fInv q₀) j) p :=
      ⟨(j, atlasCoord C₂.phi (h₂₃.fInv q₀) j), ar_atlasSame_refl hA₂ ((hW₁₂.1 j).2 hjW), hjW,
        ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hMid) hbk₁₃S⟩
    obtain ⟨p₀, hp₀S, hp₀V, hf12S⟩ := hbw₁₂ _ _ hMap12
    have hMap23 : AtlasMapsTo C₃.O C₃.phi C₂.O C₂.phi h₂₃.Vtgt h₂₃.fInv q (j, atlasCoord C₂.phi (h₂₃.fInv q₀) j) :=
      ⟨q₀, hq₀S, hq₀W, ⟨hjIn, rfl⟩⟩
    obtain ⟨r₀, hr₀S, hr₀V, hf23S⟩ := hbw₂₃ _ _ hMap23
    have hSameR : AtlasSame C₂.O C₂.phi (h₁₂.f p₀) r₀ := ar_atlasSame_trans hA₂ hf12S hr₀S
    have hSameREq : atlasCoord C₂.phi (h₁₂.f (p₀.1, p₀.2)) r₀.1 = r₀.2 := hSameR.2
    have hp₀Vsrc : p₀.2 ∈ Vsrc p₀.1 := ⟨hp₀V, r₀.1, hSameR.1, by rw [hSameREq]; exact hr₀V⟩
    have hf13S := ar_atlasSame_trans hA₃ (hf₁₃_indep p₀.1 p₀.2 r₀.1 hp₀V hSameR.1 (by rw [hSameREq]; exact hr₀V))
      (by rw [hSameREq]; exact hf23S)
    exact ⟨p₀, hp₀S, hp₀Vsrc, hf13S⟩
  refine ⟨⟨h₂₃.base ∘ h₁₂.base, Vsrc, Vtgt, f₁₃, bk₁₃, unit₁₃, shift₁₃⟩,
    ⟨by rw [← hB₁₂0] at hB₂₃An; exact hB₂₃An.comp hB₁₂An,
     by simp only [Function.comp_apply, hB₁₂0, hB₂₃0],
     by have h1 : HasFDerivAt h₂₃.base (ContinuousLinearMap.id ℂ MPt) (h₁₂.base 0) := by rwa [hB₁₂0]
        simpa only [ContinuousLinearMap.id_comp] using h1.comp 0 hB₁₂D,
     hVsrcNbhd, hVtgtNbhd, hf₁₃Map, hbk₁₃Map, hfw₁₃, hbw₁₃, ?_, ?_, ?_, ?_⟩, rfl,
    fun i j y hyV hjIn hwV =>
      ⟨⟨hyV, j, hjIn, hwV⟩, hf₁₃_indep i y j hyV hjIn hwV, fun k hkIn =>
        ⟨(ar_atlasInChart_of_same hA₃ (ar_atlasSame_symm hA₃ (hf₁₃_indep i y j hyV hjIn hwV)) hkIn).1,
         (hus_indep i k y j hyV hjIn hwV hkIn).1, (hus_indep i k y j hyV hjIn hwV hkIn).2⟩⟩⟩
  · intro i k
    refine ⟨fun y ⟨⟨hy1, j, hjIn, hjV⟩, hkIn⟩ => ?_, fun y ⟨⟨hy1, j, hjIn, hjV⟩, hkIn⟩ => ?_⟩
    · have hAt1 := ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, y) hy1) hjIn
      have hk23 := (ar_atlasInChart_of_same hA₃ (hf₁₃_indep i y j hy1 hjIn hjV) hkIn).1
      have hAt2 := ar_atlasMap_inChart hA₃ (hf₂₃.2 (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j) hjV) hk23
      have hT : Tendsto (fun u => atlasCoord C₂.phi (h₁₂.f (i, u)) j) (𝓝 y) (𝓝 (atlasCoord C₂.phi (h₁₂.f (i, y)) j)) :=
        hAt1.2.continuousAt.tendsto
      have hEq : unit₁₃ i k =ᶠ[𝓝 y] fun u => h₂₃.unit j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j) * h₁₂.unit i j u := by
        filter_upwards [(hV₁₂.1 i).1.mem_nhds hy1, hAt1.1, hT.eventually ((hV₂₃.1 j).1.mem_nhds hjV), hT.eventually hAt2.1]
          with u h1 h2 h3 h4
        exact (hus_indep i k u j h1 h2 h3 h4).1
      have hOpen1 : IsOpen {u | u ∈ h₁₂.Vsrc i ∧ AtlasInChart C₂.O (h₁₂.f (i, u)) j} := by
        rw [isOpen_iff_mem_nhds]; intro u ⟨hu1, hu2⟩
        filter_upwards [(hV₁₂.1 i).1.mem_nhds hu1, (ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, u) hu1) hu2).1] with v hv1 hv2; exact ⟨hv1, hv2⟩
      have hOpen2 : IsOpen {w | w ∈ h₂₃.Vsrc j ∧ AtlasInChart C₃.O (h₂₃.f (j, w)) k} := by
        rw [isOpen_iff_mem_nhds]; intro w ⟨hw1, hw2⟩
        filter_upwards [(hV₂₃.1 j).1.mem_nhds hw1, (ar_atlasMap_inChart hA₃ (hf₂₃.2 (j, w) hw1) hw2).1] with v hv1 hv2; exact ⟨hv1, hv2⟩
      have hu1D : DifferentiableAt ℂ (h₁₂.unit i j) y := ((hDiff₁₂ i j).1 y ⟨hy1, hjIn⟩).differentiableAt (hOpen1.mem_nhds ⟨hy1, hjIn⟩)
      have hu2D : DifferentiableAt ℂ (fun u => h₂₃.unit j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j)) y := by
        have h1 : DifferentiableAt ℂ (h₂₃.unit j k) (atlasCoord C₂.phi (h₁₂.f (i, y)) j) :=
          ((hDiff₂₃ j k).1 _ ⟨hjV, hk23⟩).differentiableAt (hOpen2.mem_nhds ⟨hjV, hk23⟩)
        simpa only [Function.comp_def] using h1.comp y hAt1.2
      exact ((hu2D.mul hu1D).congr_of_eventuallyEq hEq).differentiableWithinAt
    · have hAt1 := ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, y) hy1) hjIn
      have hk23 := (ar_atlasInChart_of_same hA₃ (hf₁₃_indep i y j hy1 hjIn hjV) hkIn).1
      have hAt2 := ar_atlasMap_inChart hA₃ (hf₂₃.2 (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j) hjV) hk23
      have hT : Tendsto (fun u => atlasCoord C₂.phi (h₁₂.f (i, u)) j) (𝓝 y) (𝓝 (atlasCoord C₂.phi (h₁₂.f (i, y)) j)) :=
        hAt1.2.continuousAt.tendsto
      have hEq : shift₁₃ i k =ᶠ[𝓝 y] fun u =>
          (h₂₃.unit j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j))⁻¹ * h₁₂.shift i j u +
          h₂₃.shift j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j) := by
        filter_upwards [(hV₁₂.1 i).1.mem_nhds hy1, hAt1.1, hT.eventually ((hV₂₃.1 j).1.mem_nhds hjV), hT.eventually hAt2.1]
          with u h1 h2 h3 h4
        exact (hus_indep i k u j h1 h2 h3 h4).2
      have hOpen1 : IsOpen {u | u ∈ h₁₂.Vsrc i ∧ AtlasInChart C₂.O (h₁₂.f (i, u)) j} := by
        rw [isOpen_iff_mem_nhds]; intro u ⟨hu1, hu2⟩
        filter_upwards [(hV₁₂.1 i).1.mem_nhds hu1, (ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, u) hu1) hu2).1] with v hv1 hv2; exact ⟨hv1, hv2⟩
      have hOpen2 : IsOpen {w | w ∈ h₂₃.Vsrc j ∧ AtlasInChart C₃.O (h₂₃.f (j, w)) k} := by
        rw [isOpen_iff_mem_nhds]; intro w ⟨hw1, hw2⟩
        filter_upwards [(hV₂₃.1 j).1.mem_nhds hw1, (ar_atlasMap_inChart hA₃ (hf₂₃.2 (j, w) hw1) hw2).1] with v hv1 hv2; exact ⟨hv1, hv2⟩
      have hs1D : DifferentiableAt ℂ (h₁₂.shift i j) y := ((hDiff₁₂ i j).2 y ⟨hy1, hjIn⟩).differentiableAt (hOpen1.mem_nhds ⟨hy1, hjIn⟩)
      have hu2D : DifferentiableAt ℂ (fun u => h₂₃.unit j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j)) y := by
        have h1 : DifferentiableAt ℂ (h₂₃.unit j k) (atlasCoord C₂.phi (h₁₂.f (i, y)) j) :=
          ((hDiff₂₃ j k).1 _ ⟨hjV, hk23⟩).differentiableAt (hOpen2.mem_nhds ⟨hjV, hk23⟩)
        simpa only [Function.comp_def] using h1.comp y hAt1.2
      have hs2D : DifferentiableAt ℂ (fun u => h₂₃.shift j k (atlasCoord C₂.phi (h₁₂.f (i, u)) j)) y := by
        have h1 : DifferentiableAt ℂ (h₂₃.shift j k) (atlasCoord C₂.phi (h₁₂.f (i, y)) j) :=
          ((hDiff₂₃ j k).2 _ ⟨hjV, hk23⟩).differentiableAt (hOpen2.mem_nhds ⟨hjV, hk23⟩)
        simpa only [Function.comp_def] using h1.comp y hAt1.2
      exact ((((hu2D.inv (hCon₂₃ j _ k hjV hk23).1).mul hs1D).add hs2D).congr_of_eventuallyEq hEq).differentiableWithinAt
  · intro i y k ⟨hy1, j, hjIn, hjV⟩ hkIn
    have hMid := hf₁₃_indep i y j hy1 hjIn hjV
    have hk23 := ar_atlasInChart_of_same hA₃ hMid hkIn
    dsimp only
    rw [(hus_indep i k y j hy1 hjIn hjV hk23.1).1]
    refine ⟨mul_ne_zero (hCon₂₃ j _ k hjV hk23.1).1 (hCon₁₂ i y j hy1 hjIn).1, fun v => ?_⟩
    have hAt1 := ar_atlasMap_inChart hA₂ (hf₁₂.2 (i, y) hy1) hjIn
    have hAt2 := ar_atlasMap_inChart hA₃ (hf₂₃.2 (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j) hjV) hk23.1
    have hT : Tendsto (fun u => atlasCoord C₂.phi (h₁₂.f (i, u)) j) (𝓝 y) (𝓝 (atlasCoord C₂.phi (h₁₂.f (i, y)) j)) :=
      hAt1.2.continuousAt.tendsto
    have hEq : (fun u => atlasCoord C₃.phi (f₁₃ (i, u)) k) =ᶠ[𝓝 y]
        fun u => atlasCoord C₃.phi (h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f (i, u)) j)) k := by
      filter_upwards [(hV₁₂.1 i).1.mem_nhds hy1, hAt1.1, hT.eventually ((hV₂₃.1 j).1.mem_nhds hjV), hT.eventually hAt2.1]
        with u h1 h2 h3 h4
      exact (ar_atlasInChart_of_same hA₃ (ar_atlasSame_symm hA₃ (hf₁₃_indep i u j h1 h2 h3)) h4).2
    have hFD : HasFDerivAt (fun u => atlasCoord C₃.phi (h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f (i, u)) j)) k)
        ((fderiv ℂ (fun w => atlasCoord C₃.phi (h₂₃.f (j, w)) k) (atlasCoord C₂.phi (h₁₂.f (i, y)) j)).comp
          (fderiv ℂ (fun u => atlasCoord C₂.phi (h₁₂.f (i, u)) j) y)) y := by
      simpa only [Function.comp_def] using hAt2.2.hasFDerivAt.comp y hAt1.2.hasFDerivAt
    rw [hEq.fderiv_eq, hFD.fderiv, ContinuousLinearMap.comp_apply, ← hk23.2,
      (hCon₂₃ j _ k hjV hk23.1).2, (hCon₁₂ i y j hy1 hjIn).2, mul_assoc]
  · intro i i₂ k k₂ y y₂ ⟨hy1, j, hjIn, hjV⟩ ⟨hy2, j₂, hj₂In, hj₂V⟩ hS hkIn hk₂In z'
    have hMid1 := hf₁₃_indep i y j hy1 hjIn hjV
    have hMid2 := hf₁₃_indep i₂ y₂ j₂ hy2 hj₂In hj₂V
    have hk23 := ar_atlasInChart_of_same hA₃ hMid1 hkIn
    have hk₂23 := ar_atlasInChart_of_same hA₃ hMid2 hk₂In
    dsimp only
    rw [(hus_indep i k y j hy1 hjIn hjV hk23.1).1, (hus_indep i k y j hy1 hjIn hjV hk23.1).2,
        (hus_indep i₂ k₂ y₂ j₂ hy2 hj₂In hj₂V hk₂23.1).1, (hus_indep i₂ k₂ y₂ j₂ hy2 hj₂In hj₂V hk₂23.1).2]
    have hf12S := hf₁₂.1 (i, y) (i₂, y₂) hy1 hy2 hS
    have hMidJ : AtlasSame C₂.O C₂.phi (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j)
        (j₂, atlasCoord C₂.phi (h₁₂.f (i₂, y₂)) j₂) :=
      ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hjIn, rfl⟩) (ar_atlasSame_trans hA₂ hf12S ⟨hj₂In, rfl⟩)
    have hc1 := hCoc₁₂ i i₂ j j₂ y y₂ hy1 hy2 hS hjIn hj₂In
    have hc2 := hCoc₂₃ j j₂ k k₂ _ _ hjV hj₂V hMidJ hk23.1 hk₂23.1
    have hz'Eq : atlasCoord C₃.phi (h₂₃.f (j, atlasCoord C₂.phi (h₁₂.f (i, y)) j)) k = z' := hk23.2
    rw [hz'Eq] at hc2
    refine ⟨?_, ?_⟩
    · calc (h₂₃.unit j₂ k₂ _ * h₁₂.unit i₂ j₂ y₂) * C₁.c i i₂ y
          = h₂₃.unit j₂ k₂ _ * (h₁₂.unit i₂ j₂ y₂ * C₁.c i i₂ y) := by ring
        _ = h₂₃.unit j₂ k₂ _ * (C₂.c j j₂ _ * h₁₂.unit i j y) := by rw [hc1.1]
        _ = (h₂₃.unit j₂ k₂ _ * C₂.c j j₂ _) * h₁₂.unit i j y := by ring
        _ = C₃.c k k₂ z' * (h₂₃.unit j k _ * h₁₂.unit i j y) := by rw [hc2.1]; ring
    · calc (h₂₃.unit j₂ k₂ _ * h₁₂.unit i₂ j₂ y₂)⁻¹ * C₁.a i i₂ y +
            ((h₂₃.unit j₂ k₂ _)⁻¹ * h₁₂.shift i₂ j₂ y₂ + h₂₃.shift j₂ k₂ _)
          = (h₂₃.unit j₂ k₂ _)⁻¹ * ((h₁₂.unit i₂ j₂ y₂)⁻¹ * C₁.a i i₂ y + h₁₂.shift i₂ j₂ y₂) + h₂₃.shift j₂ k₂ _ := by
              rw [mul_inv]; ring
        _ = (h₂₃.unit j₂ k₂ _)⁻¹ * ((C₂.c j j₂ _)⁻¹ * h₁₂.shift i j y + C₂.a j j₂ _) + h₂₃.shift j₂ k₂ _ := by rw [hc1.2]
        _ = (h₂₃.unit j₂ k₂ _ * C₂.c j j₂ _)⁻¹ * h₁₂.shift i j y +
            ((h₂₃.unit j₂ k₂ _)⁻¹ * C₂.a j j₂ _ + h₂₃.shift j₂ k₂ _) := by rw [mul_inv]; ring
        _ = (C₃.c k k₂ z' * h₂₃.unit j k _)⁻¹ * h₁₂.shift i j y +
            ((C₃.c k k₂ z')⁻¹ * h₂₃.shift j k _ + C₃.a k k₂ z') := by rw [hc2.1, hc2.2]
        _ = (C₃.c k k₂ z')⁻¹ * ((h₂₃.unit j k _)⁻¹ * h₁₂.shift i j y + h₂₃.shift j k _) + C₃.a k k₂ z' := by
            rw [mul_inv]; ring
  · have hBT : Tendsto h₁₂.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by simpa only [hB₁₂0] using hB₁₂An.continuousAt.tendsto
    have hInV23 := ar_sky_in_nbhd hObj₂.1 hV₂₃
    filter_upwards [hSky₁₂, hBT.eventually hSky₂₃, hBT.eventually hInV23] with x ⟨r₁, r₂, hr₁⟩ ⟨s₁, s₂, hr₂⟩ hV23x
    refine ⟨fun a z => s₁ (r₁ a z).1 (r₁ a z).2, fun b z => s₂ (r₂ b z).1 (r₂ b z).2, fun a b z => ?_⟩
    let a₁ := (r₁ a z.1).1; let b₁ := (r₂ b z.2).1; let z₁ := ((r₁ a z.1).2, (r₂ b z.2).2)
    let a₂ := (s₁ a₁ z₁.1).1; let b₂ := (s₂ b₁ z₁.2).1; let z₂ := ((s₁ a₁ z₁.1).2, (s₂ b₁ z₁.2).2)
    obtain ⟨p₀, hp₀S, hp₀V, hfp₀⟩ := (hr₁ a b z).1
    obtain ⟨q₀, hq₀S, hq₀V, hfq₀⟩ := (hr₂ a₁ b₁ z₁).1
    have hMidS := ar_atlasSame_trans hA₂ hfp₀ hq₀S
    have hMidEq : atlasCoord C₂.phi (h₁₂.f (p₀.1, p₀.2)) q₀.1 = q₀.2 := hMidS.2
    have hp₀Vsrc : p₀.2 ∈ Vsrc p₀.1 := ⟨hp₀V, q₀.1, hMidS.1, by rw [hMidEq]; exact hq₀V⟩
    have hf13S := ar_atlasSame_trans hA₃ (hf₁₃_indep p₀.1 p₀.2 q₀.1 hp₀V hMidS.1 (by rw [hMidEq]; exact hq₀V))
      (by rw [hMidEq]; exact hfq₀)
    refine ⟨⟨p₀, hp₀S, hp₀Vsrc, hf13S⟩, fun i k hiX hyVsrc hkF hkQ => ?_⟩
    let y := atlasCoord C₁.phi (C₁.Q x a b z) i
    obtain ⟨hyV12, j, hjIn, hjV23⟩ := hyVsrc
    have hMid := hf₁₃_indep i y j hyV12 hjIn hjV23
    have hk23 := ar_atlasInChart_of_same hA₃ hMid hkF
    dsimp only
    rw [(hus_indep i k y j hyV12 hjIn hjV23 hk23.1).1, (hus_indep i k y j hyV12 hjIn hjV23 hk23.1).2]
    have hQ2S : AtlasSame C₂.O C₂.phi (h₁₂.f (i, y)) (C₂.Q (h₁₂.base x) a₁ b₁ z₁) :=
      ar_atlasSame_trans hA₂ (hf₁₂.1 (i, y) p₀ hyV12 hp₀V (ar_atlasSame_trans hA₁
        (ar_atlasSame_symm hA₁ (⟨hiX, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x a b z) (i, y))) hp₀S)) hfp₀
    have hjQ2 := ar_atlasInChart_of_same hA₂ hQ2S hjIn
    have hTau12 := (hr₁ a b z).2 i j hiX hyV12 hjIn hjQ2.1
    have hTau23 := (hr₂ a₁ b₁ z₁).2 j k hjQ2.1 (by rw [hjQ2.2]; exact hjV23)
      (by rw [hjQ2.2]; exact hk23.1) hkQ
    rw [hjQ2.2] at hTau23
    dsimp only [Function.comp_def, a₁, b₁, z₁] at hTau23 ⊢
    rw [hTau23, hTau12, mul_inv]; ring

private lemma ar_inv_comparison
    (hOsg : T_holo_osgood)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂)
    {h₁₂ : CalibratedAffineHom ι κ} (hc₁₂ : IsCalibratedAffineComparison C₁ C₂ h₁₂) :
    ∃ h₂₁ : CalibratedAffineHom κ ι,
      IsCalibratedAffineComparison C₂ C₁ h₂₁ ∧
      (fun x => h₂₁.base (h₁₂.base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
      (fun y => h₁₂.base (h₂₁.base y)) =ᶠ[𝓝 (0 : MPt)] id ∧
      (h₁₂.base = id → h₂₁.base = id) ∧
      h₂₁.Vsrc = h₁₂.Vtgt ∧ h₂₁.Vtgt = h₁₂.Vsrc ∧
      h₂₁.f = h₁₂.fInv ∧ h₂₁.fInv = h₁₂.f ∧
      (∀ (i : ι) (j : κ) (y : Fin 5 → ℂ),
        y ∈ h₁₂.Vsrc i → AtlasInChart C₂.O (h₁₂.f (i, y)) j →
        let y' := atlasCoord C₂.phi (h₁₂.f (i, y)) j
        y' ∈ h₁₂.Vtgt j →
        AtlasSame C₁.O C₁.phi (h₂₁.f (j, y')) (i, y) ∧
        h₂₁.unit j i y' * h₁₂.unit i j y = 1 ∧
        (h₂₁.unit j i y')⁻¹ * h₁₂.shift i j y + h₂₁.shift j i y' = 0) := by
  classical
  have hA₁ := hObj₁.1.1; have hA₂ := hObj₂.1.1
  have hLB₁ := hObj₁.1.2.1.1; have hLB₂ := hObj₂.1.2.1.1
  have hTor₁ := hObj₁.2.2.2.1; have hTor₂ := hObj₂.2.2.2.1
  have hSur := ar_comp_sky_surj hOsg hObj₁ hObj₂ hc₁₂
  obtain ⟨hBAn, hB0, hBD, hV, hW, hf, hbk, hfw, hbw, hDiff, hCon, hCoc, hSky⟩ := hc₁₂
  -- Local analytic inverse `baseInv` of `h₁₂.base` (exact `id` when `h₁₂.base = id`)
  have hBaseInv : ∃ baseInv : MPt → MPt,
      AnalyticAt ℂ baseInv 0 ∧ baseInv 0 = 0 ∧ HasFDerivAt baseInv (ContinuousLinearMap.id ℂ MPt) 0 ∧
      (fun x => baseInv (h₁₂.base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
      (fun y => h₁₂.base (baseInv y)) =ᶠ[𝓝 (0 : MPt)] id ∧
      (h₁₂.base = id → baseInv = id) := by
    by_cases hid : h₁₂.base = id
    · refine ⟨id, analyticAt_id, rfl, hasFDerivAt_id 0, ?_, ?_, fun _ => rfl⟩
      · rw [hid]; exact EventuallyEq.rfl
      · rw [hid]; exact EventuallyEq.rfl
    · have hC2 : ContDiffAt ℂ 2 h₁₂.base 0 := (hBAn.contDiffAt).of_le le_top
      have hStrict : HasStrictFDerivAt h₁₂.base (ContinuousLinearEquiv.refl ℂ MPt : MPt →L[ℂ] MPt) 0 :=
        (hC2.hasStrictFDerivAt (by decide)).congr_fderiv hBD.fderiv
      let e := hStrict.toOpenPartialHomeomorph h₁₂.base
      have h0Src : (0 : MPt) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
      have heEq : ∀ x, e x = h₁₂.base x := fun _ => rfl
      have h0Tgt : (0 : MPt) ∈ e.target := by rw [← hB0, ← heEq 0]; exact e.map_source h0Src
      have hSymm0 : e.symm 0 = 0 := by have h := e.left_inv h0Src; rwa [heEq 0, hB0] at h
      have hSymmC2 : ContDiffAt ℂ 2 e.symm 0 := by
        have h := e.contDiffAt_symm h0Tgt (by rw [hSymm0]; exact hStrict.hasFDerivAt) (by rw [hSymm0]; exact hC2)
        exact h
      have hSymmAn : AnalyticAt ℂ e.symm 0 := by
        obtain ⟨U, hUsub, hUopen, h0U⟩ := _root_.mem_nhds_iff.mp (hSymmC2.eventually (by decide))
        have hCoord : ∀ p : FixedTangent.Index, AnalyticAt ℂ (fun x => e.symm x p) 0 := fun p =>
          hOsg MPt U (fun x => e.symm x p) hUopen
            (fun u hu => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : FixedTangent.Index => ℂ) p).differentiableAt.comp_differentiableWithinAt u
              ((show ContDiffAt ℂ 2 e.symm u from hUsub hu).differentiableAt (by decide)).differentiableWithinAt)
            0 h0U
        have hDec : (e.symm : MPt → MPt) = fun x => ∑ p : FixedTangent.Index, e.symm x p • Pi.single p (1 : ℂ) := by
          funext x p; simp [Finset.sum_apply, Pi.single_apply]
        rw [hDec]
        exact Finset.analyticAt_fun_sum Finset.univ fun p _ => (hCoord p).smul analyticAt_const
      have hSymmD : HasFDerivAt e.symm (ContinuousLinearMap.id ℂ MPt) 0 := by
        have hLeft : (fun x => e.symm (h₁₂.base x)) =ᶠ[𝓝 (0 : MPt)] id :=
          Filter.eventually_of_mem (e.open_source.mem_nhds h0Src) fun x hx => e.left_inv hx
        have hComp : HasFDerivAt (fun x => e.symm (h₁₂.base x)) ((fderiv ℂ e.symm 0).comp (ContinuousLinearMap.id ℂ MPt)) 0 := by
          have h1 : HasFDerivAt e.symm (fderiv ℂ e.symm 0) (h₁₂.base 0) := by rw [hB0]; exact hSymmAn.differentiableAt.hasFDerivAt
          simpa only [Function.comp_def] using h1.comp 0 hBD
        have hEq := (hComp.congr_of_eventuallyEq hLeft.symm).unique (hasFDerivAt_id 0)
        rw [ContinuousLinearMap.comp_id] at hEq
        rw [← hEq]; exact hSymmAn.differentiableAt.hasFDerivAt
      exact ⟨e.symm, hSymmAn, hSymm0, hSymmD,
        Filter.eventually_of_mem (e.open_source.mem_nhds h0Src) fun x hx => e.left_inv hx,
        Filter.eventually_of_mem (e.open_target.mem_nhds h0Tgt) fun y hy => e.right_inv hy,
        fun h => absurd h hid⟩
  obtain ⟨baseInv, hBIAn, hBI0, hBID, hLeft, hRight, hBIid⟩ := hBaseInv
  -- Inverse `unit` and `shift` via witness `p₁ ∈ h₁₂.Vsrc` with `AtlasSame (h₁₂.fInv (j, w)) p₁`
  have hWit : ∀ j w, w ∈ h₁₂.Vtgt j → ∃ p₁ : ι × (Fin 5 → ℂ),
      p₁.2 ∈ h₁₂.Vsrc p₁.1 ∧ AtlasSame C₁.O C₁.phi (h₁₂.fInv (j, w)) p₁ ∧
      AtlasSame C₂.O C₂.phi (h₁₂.f p₁) (j, w) := by
    intro j w hwW
    obtain ⟨i0, hi0Ev, _⟩ := hbk.2 (j, w) hwW
    have hMap : AtlasMapsTo C₂.O C₂.phi C₁.O C₁.phi h₁₂.Vtgt h₁₂.fInv (j, w) (h₁₂.fInv (j, w)) :=
      ⟨(j, w), ar_atlasSame_refl hA₂ ((hW.1 j).2 hwW), hwW,
        ar_atlasSame_refl hA₁ ((hA₁.2.1 _ _).2 hi0Ev.self_of_nhds)⟩
    obtain ⟨p₁, hp₁S, hp₁V, hfp₁⟩ := hbw _ _ hMap
    exact ⟨p₁, hp₁V, hp₁S, hfp₁⟩
  let unitInv : κ → ι → (Fin 5 → ℂ) → ℂ := fun j i w =>
    if h : ∃ p₁ : ι × (Fin 5 → ℂ), p₁.2 ∈ h₁₂.Vsrc p₁.1 ∧ AtlasSame C₁.O C₁.phi (h₁₂.fInv (j, w)) p₁
    then let p₁ := Classical.choose h; C₁.c p₁.1 i p₁.2 * (h₁₂.unit p₁.1 j p₁.2)⁻¹
    else 1
  let shiftInv : κ → ι → (Fin 5 → ℂ) → ℂ := fun j i w =>
    if h : ∃ p₁ : ι × (Fin 5 → ℂ), p₁.2 ∈ h₁₂.Vsrc p₁.1 ∧ AtlasSame C₁.O C₁.phi (h₁₂.fInv (j, w)) p₁
    then let p₁ := Classical.choose h;
      -(C₁.c p₁.1 i p₁.2)⁻¹ * (h₁₂.unit p₁.1 j p₁.2 * h₁₂.shift p₁.1 j p₁.2) + C₁.a p₁.1 i p₁.2
    else 0
  have hus_indep : ∀ j i w (p₁ : ι × (Fin 5 → ℂ)), w ∈ h₁₂.Vtgt j →
      AtlasInChart C₁.O (h₁₂.fInv (j, w)) i →
      p₁.2 ∈ h₁₂.Vsrc p₁.1 → AtlasSame C₁.O C₁.phi (h₁₂.fInv (j, w)) p₁ →
      unitInv j i w = C₁.c p₁.1 i p₁.2 * (h₁₂.unit p₁.1 j p₁.2)⁻¹ ∧
      shiftInv j i w = -(C₁.c p₁.1 i p₁.2)⁻¹ * (h₁₂.unit p₁.1 j p₁.2 * h₁₂.shift p₁.1 j p₁.2) + C₁.a p₁.1 i p₁.2 := by
    intro j i w p₁ hwW hiIn hp₁V hp₁S
    have hEx : ∃ p : ι × (Fin 5 → ℂ), p.2 ∈ h₁₂.Vsrc p.1 ∧ AtlasSame C₁.O C₁.phi (h₁₂.fInv (j, w)) p := ⟨p₁, hp₁V, hp₁S⟩
    let p₀ := Classical.choose hEx
    have hp₀ := Classical.choose_spec hEx
    simp only [unitInv, shiftInv, dite_eq_left hEx]
    have hS01 : AtlasSame C₁.O C₁.phi p₀ p₁ := ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp₀.2) hp₁S
    obtain ⟨pW, hpWV, hpWS, hfpWS⟩ := hWit j w hwW
    have hf0S : AtlasSame C₂.O C₂.phi (h₁₂.f p₀) (j, w) :=
      ar_atlasSame_trans hA₂ (hf.1 p₀ pW hp₀.1 hpWV (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp₀.2) hpWS)) hfpWS
    have hf1S : AtlasSame C₂.O C₂.phi (h₁₂.f p₁) (j, w) :=
      ar_atlasSame_trans hA₂ (hf.1 p₁ pW hp₁V hpWV (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp₁S) hpWS)) hfpWS
    have hc := hCoc p₀.1 p₁.1 j j p₀.2 p₁.2 hp₀.1 hp₁V hS01 hf0S.1 hf1S.1
    have hf0Eq : atlasCoord C₂.phi (h₁₂.f p₀) j = w := hf0S.2
    have hC2jj : C₂.c j j (atlasCoord C₂.phi (h₁₂.f p₀) j) = 1 := hLB₂.2.1 j _ (by rw [hf0Eq]; exact (hW.1 j).2 hwW)
    have hA2jj : C₂.a j j (atlasCoord C₂.phi (h₁₂.f p₀) j) = 0 := hTor₂.2.1 j _ (by rw [hf0Eq]; exact (hW.1 j).2 hwW)
    dsimp only at hc
    rw [hC2jj, one_mul, inv_one, one_mul, hA2jj, add_zero] at hc
    have hi0 := (ar_atlasInChart_of_same hA₁ hp₀.2 hiIn).1
    have hi1 := (ar_atlasInChart_of_same hA₁ hp₁S hiIn).1
    have hC1coc := hLB₁.2.2 p₀.1 p₁.1 i p₀.2 hS01.1 (by rw [hS01.2]; exact hi1)
    have hA1coc := hTor₁.2.2 p₀.1 p₁.1 i p₀.2 hS01.1 (by rw [hS01.2]; exact hi1)
    rw [hS01.2] at hC1coc hA1coc
    have hc01Nz := ar_c_ne_zero hA₁ hLB₁ hS01.1
    have hc1iNz := ar_c_ne_zero hA₁ hLB₁ hi1
    have hu1Nz := (hCon p₁.1 p₁.2 j hp₁V hf1S.1).1
    refine ⟨?_, ?_⟩
    · change C₁.c p₀.1 i p₀.2 * (h₁₂.unit p₀.1 j p₀.2)⁻¹ = C₁.c p₁.1 i p₁.2 * (h₁₂.unit p₁.1 j p₁.2)⁻¹
      rw [← hC1coc, ← hc.1, mul_inv]; field_simp
    · change -(C₁.c p₀.1 i p₀.2)⁻¹ * (h₁₂.unit p₀.1 j p₀.2 * h₁₂.shift p₀.1 j p₀.2) + C₁.a p₀.1 i p₀.2 =
        -(C₁.c p₁.1 i p₁.2)⁻¹ * (h₁₂.unit p₁.1 j p₁.2 * h₁₂.shift p₁.1 j p₁.2) + C₁.a p₁.1 i p₁.2
      rw [hA1coc, ← hC1coc, mul_inv, ← hc.1, ← hc.2]; field_simp; ring
  refine ⟨⟨baseInv, h₁₂.Vtgt, h₁₂.Vsrc, h₁₂.fInv, h₁₂.f, unitInv, shiftInv⟩,
    ⟨hBIAn, hBI0, hBID, hW, hV, hbk, hf, fun p q h => hbw q p h, fun p q h => hfw q p h, ?_, ?_, ?_, ?_⟩,
    hLeft, hRight, hBIid, rfl, rfl, rfl, rfl, ?_⟩
  · intro j i
    refine ⟨fun w ⟨hwW, hiIn⟩ => ?_, fun w ⟨hwW, hiIn⟩ => ?_⟩
    · obtain ⟨p₁, hp₁V, hp₁S, hfp₁⟩ := hWit j w hwW
      have hp₁Eq : atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1 = p₁.2 := hp₁S.2
      have hAt := ar_atlasMap_inChart hA₁ (hbk.2 (j, w) hwW) hp₁S.1
      have hi1 := (ar_atlasInChart_of_same hA₁ hp₁S hiIn).1
      have hT : Tendsto (fun u => atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) (𝓝 w) (𝓝 p₁.2) := by
        rw [← hp₁Eq]; exact hAt.2.continuousAt.tendsto
      have hAtI := ar_atlasMap_inChart hA₁ (hbk.2 (j, w) hwW) hiIn
      have hEq : unitInv j i =ᶠ[𝓝 w] fun u =>
          C₁.c p₁.1 i (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) *
          (h₁₂.unit p₁.1 j (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1))⁻¹ := by
        filter_upwards [(hW.1 j).1.mem_nhds hwW, hAtI.1, hAt.1, hT.eventually ((hV.1 p₁.1).1.mem_nhds hp₁V)]
          with u h1 h2 h3 h4
        exact (hus_indep j i u (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) h1 h2 h4 ⟨h3, rfl⟩).1
      have hcD : DifferentiableAt ℂ (fun u => C₁.c p₁.1 i (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) w := by
        have h1 : DifferentiableAt ℂ (C₁.c p₁.1 i) (atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1) := by
          rw [hp₁Eq]; exact (hLB₁.1 p₁.1 i _ hi1).differentiableAt ((hA₁.2.1 p₁.1 i).1.mem_nhds hi1)
        simpa only [Function.comp_def] using h1.comp w hAt.2
      have huD : DifferentiableAt ℂ (fun u => h₁₂.unit p₁.1 j (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) w := by
        have hOpenU : IsOpen {y | y ∈ h₁₂.Vsrc p₁.1 ∧ AtlasInChart C₂.O (h₁₂.f (p₁.1, y)) j} := by
          rw [isOpen_iff_mem_nhds]; intro y ⟨hy1, hy2⟩
          filter_upwards [(hV.1 p₁.1).1.mem_nhds hy1, (ar_atlasMap_inChart hA₂ (hf.2 (p₁.1, y) hy1) hy2).1]
            with v hv1 hv2; exact ⟨hv1, hv2⟩
        have h1 : DifferentiableAt ℂ (h₁₂.unit p₁.1 j) (atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1) := by
          rw [hp₁Eq]; exact ((hDiff p₁.1 j).1 _ ⟨hp₁V, hfp₁.1⟩).differentiableAt (hOpenU.mem_nhds ⟨hp₁V, hfp₁.1⟩)
        simpa only [Function.comp_def] using h1.comp w hAt.2
      exact ((hcD.mul (huD.inv (by rw [hp₁Eq]; exact (hCon p₁.1 p₁.2 j hp₁V hfp₁.1).1))).congr_of_eventuallyEq hEq).differentiableWithinAt
    · obtain ⟨p₁, hp₁V, hp₁S, hfp₁⟩ := hWit j w hwW
      have hp₁Eq : atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1 = p₁.2 := hp₁S.2
      have hAt := ar_atlasMap_inChart hA₁ (hbk.2 (j, w) hwW) hp₁S.1
      have hi1 := (ar_atlasInChart_of_same hA₁ hp₁S hiIn).1
      have hT : Tendsto (fun u => atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) (𝓝 w) (𝓝 p₁.2) := by
        rw [← hp₁Eq]; exact hAt.2.continuousAt.tendsto
      have hAtI := ar_atlasMap_inChart hA₁ (hbk.2 (j, w) hwW) hiIn
      have hEq : shiftInv j i =ᶠ[𝓝 w] fun u =>
          -(C₁.c p₁.1 i (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1))⁻¹ *
            (h₁₂.unit p₁.1 j (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) *
             h₁₂.shift p₁.1 j (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) +
          C₁.a p₁.1 i (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) := by
        filter_upwards [(hW.1 j).1.mem_nhds hwW, hAtI.1, hAt.1, hT.eventually ((hV.1 p₁.1).1.mem_nhds hp₁V)]
          with u h1 h2 h3 h4
        exact (hus_indep j i u (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) h1 h2 h4 ⟨h3, rfl⟩).2
      have hcD : DifferentiableAt ℂ (fun u => C₁.c p₁.1 i (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) w := by
        have h1 : DifferentiableAt ℂ (C₁.c p₁.1 i) (atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1) := by
          rw [hp₁Eq]; exact (hLB₁.1 p₁.1 i _ hi1).differentiableAt ((hA₁.2.1 p₁.1 i).1.mem_nhds hi1)
        simpa only [Function.comp_def] using h1.comp w hAt.2
      have haD : DifferentiableAt ℂ (fun u => C₁.a p₁.1 i (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) w := by
        have h1 : DifferentiableAt ℂ (C₁.a p₁.1 i) (atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1) := by
          rw [hp₁Eq]; exact (hTor₁.1 p₁.1 i _ hi1).differentiableAt ((hA₁.2.1 p₁.1 i).1.mem_nhds hi1)
        simpa only [Function.comp_def] using h1.comp w hAt.2
      have hOpenU : IsOpen {y | y ∈ h₁₂.Vsrc p₁.1 ∧ AtlasInChart C₂.O (h₁₂.f (p₁.1, y)) j} := by
        rw [isOpen_iff_mem_nhds]; intro y ⟨hy1, hy2⟩
        filter_upwards [(hV.1 p₁.1).1.mem_nhds hy1, (ar_atlasMap_inChart hA₂ (hf.2 (p₁.1, y) hy1) hy2).1]
          with v hv1 hv2; exact ⟨hv1, hv2⟩
      have huD : DifferentiableAt ℂ (fun u => h₁₂.unit p₁.1 j (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) w := by
        have h1 : DifferentiableAt ℂ (h₁₂.unit p₁.1 j) (atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1) := by
          rw [hp₁Eq]; exact ((hDiff p₁.1 j).1 _ ⟨hp₁V, hfp₁.1⟩).differentiableAt (hOpenU.mem_nhds ⟨hp₁V, hfp₁.1⟩)
        simpa only [Function.comp_def] using h1.comp w hAt.2
      have hsD : DifferentiableAt ℂ (fun u => h₁₂.shift p₁.1 j (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) w := by
        have h1 : DifferentiableAt ℂ (h₁₂.shift p₁.1 j) (atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1) := by
          rw [hp₁Eq]; exact ((hDiff p₁.1 j).2 _ ⟨hp₁V, hfp₁.1⟩).differentiableAt (hOpenU.mem_nhds ⟨hp₁V, hfp₁.1⟩)
        simpa only [Function.comp_def] using h1.comp w hAt.2
      have hcNz : C₁.c p₁.1 i (atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1) ≠ 0 := by
        rw [hp₁Eq]; exact ar_c_ne_zero hA₁ hLB₁ hi1
      exact (((((hcD.inv hcNz).neg).mul (huD.mul hsD)).add haD).congr_of_eventuallyEq hEq).differentiableWithinAt
  · intro j w i hwW hiIn
    obtain ⟨p₁, hp₁V, hp₁S, hfp₁⟩ := hWit j w hwW
    have hp₁Eq : atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1 = p₁.2 := hp₁S.2
    have hi1 := ar_atlasInChart_of_same hA₁ hp₁S hiIn
    dsimp only
    rw [(hus_indep j i w p₁ hwW hiIn hp₁V hp₁S).1]
    have hc1Nz := ar_c_ne_zero hA₁ hLB₁ hi1.1
    have hu1Nz := (hCon p₁.1 p₁.2 j hp₁V hfp₁.1).1
    refine ⟨mul_ne_zero hc1Nz (inv_ne_zero hu1Nz), fun v => ?_⟩
    have hAt1 := ar_atlasMap_inChart hA₁ (hbk.2 (j, w) hwW) hp₁S.1
    have hAtI := ar_atlasMap_inChart hA₁ (hbk.2 (j, w) hwW) hiIn
    have hFAt := ar_atlasMap_inChart hA₂ (hf.2 p₁ hp₁V) hfp₁.1
    have hT : Tendsto (fun u => atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) (𝓝 w) (𝓝 p₁.2) := by
      rw [← hp₁Eq]; exact hAt1.2.continuousAt.tendsto
    -- `atlasCoord C₁.phi (h₁₂.fInv (j, u)) i = C₁.phi p₁.1 i (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)` near `w`
    have hEqI : (fun u => atlasCoord C₁.phi (h₁₂.fInv (j, u)) i) =ᶠ[𝓝 w]
        fun u => C₁.phi p₁.1 i (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) := by
      filter_upwards [hAtI.1, hAt1.1] with u h1 h2
      exact (ar_atlasCoord_overlap hA₁ h2 h1).2.symm
    have hφD : DifferentiableAt ℂ (C₁.phi p₁.1 i) p₁.2 :=
      (hA₁.2.2.2.1 p₁.1 i _ hi1.1).differentiableAt ((hA₁.2.1 p₁.1 i).1.mem_nhds hi1.1)
    have hFDI : HasFDerivAt (fun u => C₁.phi p₁.1 i (atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1))
        ((fderiv ℂ (C₁.phi p₁.1 i) p₁.2).comp (fderiv ℂ (fun u => atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) w)) w := by
      have h1 : HasFDerivAt (C₁.phi p₁.1 i) (fderiv ℂ (C₁.phi p₁.1 i) p₁.2) (atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1) := by
        rw [hp₁Eq]; exact hφD.hasFDerivAt
      simpa only [Function.comp_def] using h1.comp w hAt1.2.hasFDerivAt
    -- Also `atlasCoord C₂.phi (h₁₂.f (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) j = u` near `w`
    have hEqId : (fun u => atlasCoord C₂.phi (h₁₂.f (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) j) =ᶠ[𝓝 w] id := by
      filter_upwards [(hW.1 j).1.mem_nhds hwW, hAt1.1, hT.eventually ((hV.1 p₁.1).1.mem_nhds hp₁V), hT.eventually hFAt.1]
        with u h1 h2 h3 h4
      have hMap : AtlasMapsTo C₂.O C₂.phi C₁.O C₁.phi h₁₂.Vtgt h₁₂.fInv (j, u) (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) :=
        ⟨(j, u), ar_atlasSame_refl hA₂ ((hW.1 j).2 h1), h1, ⟨h2, rfl⟩⟩
      obtain ⟨r₀, hr₀S, hr₀V, hfr₀⟩ := hbw _ _ hMap
      have hfS := ar_atlasSame_trans hA₂ (hf.1 (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) r₀ h3 hr₀V hr₀S) hfr₀
      have hS2 := ar_atlasSame_trans hA₂
        (ar_atlasSame_symm hA₂ (⟨h4, rfl⟩ : AtlasSame C₂.O C₂.phi (h₁₂.f (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1))
          (j, atlasCoord C₂.phi (h₁₂.f (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) j))) hfS
      have hU : atlasCoord C₂.phi (h₁₂.f (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) j ∈ C₂.U j :=
        (hA₂.2.1 j _).2 (hA₂.2.2.2.2.1 _ j h4)
      have h2' : C₂.phi j j (atlasCoord C₂.phi (h₁₂.f (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) j) = u := hS2.2
      rwa [(hA₂.2.2.1 j).2 _ hU] at h2'
    have hFDId : HasFDerivAt (fun u => atlasCoord C₂.phi (h₁₂.f (p₁.1, atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1)) j)
        ((fderiv ℂ (fun y => atlasCoord C₂.phi (h₁₂.f (p₁.1, y)) j) p₁.2).comp
          (fderiv ℂ (fun u => atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) w)) w := by
      have h1 : HasFDerivAt (fun y => atlasCoord C₂.phi (h₁₂.f (p₁.1, y)) j)
          (fderiv ℂ (fun y => atlasCoord C₂.phi (h₁₂.f (p₁.1, y)) j) p₁.2) (atlasCoord C₁.phi (h₁₂.fInv (j, w)) p₁.1) := by
        rw [hp₁Eq]; exact hFAt.2.hasFDerivAt
      simpa only [Function.comp_def] using h1.comp w hAt1.2.hasFDerivAt
    have hIdD := (hFDId.congr_of_eventuallyEq hEqId.symm).unique (hasFDerivAt_id w)
    have hPull : h₁₂.unit p₁.1 j p₁.2 * C₁.alpha p₁.1 p₁.2 (fderiv ℂ (fun u => atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) w v) =
        C₂.alpha j w v := by
      have h1 := (hCon p₁.1 p₁.2 j hp₁V hfp₁.1).2 (fderiv ℂ (fun u => atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) w v)
      have hfp₁Eq : atlasCoord C₂.phi (h₁₂.f (p₁.1, p₁.2)) j = w := hfp₁.2
      rw [hfp₁Eq] at h1
      rw [← h1]
      have h2 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => C₂.alpha j w (L v)) hIdD
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h2
    have hEqCoord : atlasCoord C₁.phi (h₁₂.fInv (j, w)) i = C₁.phi p₁.1 i p₁.2 := hi1.2.symm
    rw [hEqI.fderiv_eq, hFDI.fderiv, ContinuousLinearMap.comp_apply, hEqCoord,
      hObj₁.1.2.1.2.2.2.2 p₁.1 i p₁.2 hi1.1]
    have h2 : C₁.alpha p₁.1 p₁.2 (fderiv ℂ (fun u => atlasCoord C₁.phi (h₁₂.fInv (j, u)) p₁.1) w v) =
        (h₁₂.unit p₁.1 j p₁.2)⁻¹ * C₂.alpha j w v := by
      rw [← hPull, ← mul_assoc, inv_mul_cancel₀ hu1Nz, one_mul]
    rw [h2, mul_assoc]
  · intro j j₂ i i₂ w w₂ hwW hw₂W hS hiIn hi₂In y'
    obtain ⟨p₁, hp₁V, hp₁S, hfp₁⟩ := hWit j w hwW
    have hbkS := hbk.1 (j, w) (j₂, w₂) hwW hw₂W hS
    have hp₁S2 := ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hbkS) hp₁S
    dsimp only
    rw [(hus_indep j i w p₁ hwW hiIn hp₁V hp₁S).1, (hus_indep j i w p₁ hwW hiIn hp₁V hp₁S).2,
        (hus_indep j₂ i₂ w₂ p₁ hw₂W hi₂In hp₁V hp₁S2).1, (hus_indep j₂ i₂ w₂ p₁ hw₂W hi₂In hp₁V hp₁S2).2]
    have hfp₂ := ar_atlasSame_trans hA₂ hfp₁ hS
    have hc := hCoc p₁.1 p₁.1 j j₂ p₁.2 p₁.2 hp₁V hp₁V (ar_atlasSame_refl hA₁ ((hV.1 p₁.1).2 hp₁V)) hfp₁.1 hfp₂.1
    have hfp₁Eq : atlasCoord C₂.phi (h₁₂.f (p₁.1, p₁.2)) j = w := hfp₁.2
    rw [hfp₁Eq] at hc
    have hC1pp : C₁.c p₁.1 p₁.1 p₁.2 = 1 := hLB₁.2.1 p₁.1 p₁.2 ((hV.1 p₁.1).2 hp₁V)
    have hA1pp : C₁.a p₁.1 p₁.1 p₁.2 = 0 := hTor₁.2.1 p₁.1 p₁.2 ((hV.1 p₁.1).2 hp₁V)
    rw [hC1pp, mul_one, hA1pp, mul_zero, zero_add] at hc
    have hi1 := ar_atlasInChart_of_same hA₁ hp₁S hiIn
    have hi2 := ar_atlasInChart_of_same hA₁ hp₁S2 hi₂In
    have hO1 := ar_atlasCoord_overlap hA₁ hi1.1 hi2.1
    have hy'Eq : C₁.phi p₁.1 i p₁.2 = y' := hi1.2
    dsimp only [atlasCoord] at hO1
    rw [hy'Eq] at hO1
    have hC1coc := hLB₁.2.2 p₁.1 i i₂ p₁.2 hi1.1 (by rw [hy'Eq]; exact hO1.1)
    have hA1coc := hTor₁.2.2 p₁.1 i i₂ p₁.2 hi1.1 (by rw [hy'Eq]; exact hO1.1)
    rw [hy'Eq] at hC1coc hA1coc
    have hc2Nz := ar_c_ne_zero hA₂ hLB₂ hS.1
    have hu1Nz := (hCon p₁.1 p₁.2 j hp₁V hfp₁.1).1
    have hc1pNz := ar_c_ne_zero hA₁ hLB₁ hi1.1
    have hc1iNz := ar_c_ne_zero hA₁ hLB₁ hO1.1
    dsimp only at hc hc2Nz
    refine ⟨?_, ?_⟩
    · rw [← hC1coc, hc.1]; field_simp [hc2Nz, hu1Nz, hc1pNz, hc1iNz]
    · rw [← hC1coc, hA1coc, hc.1, hc.2]; field_simp [hc2Nz, hu1Nz, hc1pNz, hc1iNz]; ring
  · have hBIT : Tendsto baseInv (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by simpa only [hBI0] using hBIAn.continuousAt.tendsto
    filter_upwards [hRight, hBIT.eventually hSky, hBIT.eventually hSur, hObj₂.1.2.2.2,
      hObj₂.2.2.2.2.1, hBIT.eventually hObj₁.2.2.2.2.1] with
      y hyR ⟨r₁, r₂, hr⟩ ⟨_, _, _, hsur'⟩ hSky2y hLift2y hLift1x
    have hEqR : h₁₂.base (baseInv y) = y := hyR
    rw [hEqR] at hr hsur'
    have hP1Inv1 : ∀ (a' : Bool) (z1' : ℂ), ∃ (a : Bool) (z1 : ℂ), P1Same (r₁ a z1).1 (r₁ a z1).2 a' z1' := by
      intro a' z1'
      obtain ⟨a, b, z, hMap⟩ := hsur' a' false (z1', 0)
      have hMap1 := (hr a b z).1
      obtain ⟨p1, hp1S, hp1V, hfp1⟩ := hMap
      obtain ⟨p2, hp2S, hp2V, hfp2⟩ := hMap1
      have hSameT := ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hfp2)
        (ar_atlasSame_trans hA₂ (hf.1 p2 p1 hp2V hp1V (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp2S) hp1S)) hfp1)
      exact ⟨a, z.1, (hSky2y.2.1.1 _ _ _ _ _ _ hSameT).1⟩
    have hP1Inv2 : ∀ (b' : Bool) (z2' : ℂ), ∃ (b : Bool) (z2 : ℂ), P1Same (r₂ b z2).1 (r₂ b z2).2 b' z2' := by
      intro b' z2'
      obtain ⟨a, b, z, hMap⟩ := hsur' false b' (0, z2')
      have hMap1 := (hr a b z).1
      obtain ⟨p1, hp1S, hp1V, hfp1⟩ := hMap
      obtain ⟨p2, hp2S, hp2V, hfp2⟩ := hMap1
      have hSameT := ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hfp2)
        (ar_atlasSame_trans hA₂ (hf.1 p2 p1 hp2V hp1V (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp2S) hp1S)) hfp1)
      exact ⟨b, z.2, (hSky2y.2.1.1 _ _ _ _ _ _ hSameT).2⟩
    let s₁ : Bool → ℂ → Bool × ℂ := fun a' z1' =>
      (Classical.choose (hP1Inv1 a' z1'), Classical.choose (Classical.choose_spec (hP1Inv1 a' z1')))
    let s₂ : Bool → ℂ → Bool × ℂ := fun b' z2' =>
      (Classical.choose (hP1Inv2 b' z2'), Classical.choose (Classical.choose_spec (hP1Inv2 b' z2')))
    refine ⟨s₁, s₂, fun a' b' z' => ?_⟩
    let a := (s₁ a' z'.1).1; let b := (s₂ b' z'.2).1; let z := ((s₁ a' z'.1).2, (s₂ b' z'.2).2)
    have hp1 : P1Same (r₁ a z.1).1 (r₁ a z.1).2 a' z'.1 := Classical.choose_spec (Classical.choose_spec (hP1Inv1 a' z'.1))
    have hp2 : P1Same (r₂ b z.2).1 (r₂ b z.2).2 b' z'.2 := Classical.choose_spec (Classical.choose_spec (hP1Inv2 b' z'.2))
    have hQ2Same := hSky2y.1 (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2) a' b' z' ⟨hp1, hp2⟩
    have hMap12 : AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h₁₂.Vsrc h₁₂.f (C₁.Q (baseInv y) a b z) (C₂.Q y a' b' z') := by
      obtain ⟨p₀, hp₀S, hp₀V, hfp₀⟩ := (hr a b z).1
      exact ⟨p₀, hp₀S, hp₀V, ar_atlasSame_trans hA₂ hfp₀ hQ2Same⟩
    refine ⟨hfw _ _ hMap12, fun j i hjQ hwW hiF hiQ => ?_⟩
    let w := atlasCoord C₂.phi (C₂.Q y a' b' z') j
    obtain ⟨p₁, hp₁V, hp₁S, hfp₁⟩ := hWit j w hwW
    have hQ1Same : AtlasSame C₁.O C₁.phi (C₁.Q (baseInv y) a b z) p₁ := by
      obtain ⟨q₀, hq₀S, hq₀W, hbkq₀⟩ := hfw _ _ hMap12
      have hSameQ := ar_atlasSame_trans hA₂
        (ar_atlasSame_symm hA₂ (⟨hjQ, rfl⟩ : AtlasSame C₂.O C₂.phi (C₂.Q y a' b' z') (j, w))) hq₀S
      exact ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hbkq₀)
        (ar_atlasSame_trans hA₁ (hbk.1 q₀ (j, w) hq₀W hwW (ar_atlasSame_symm hA₂ hSameQ)) hp₁S)
    have hjR := (ar_atlasInChart_of_same hA₂ (ar_atlasSame_symm hA₂ hQ2Same) hjQ).1
    have hQ1Eq : atlasCoord C₁.phi (C₁.Q (baseInv y) a b z) p₁.1 = p₁.2 := hQ1Same.2
    have hTau12 := (hr a b z).2 p₁.1 j hQ1Same.1 (by rw [hQ1Eq]; exact hp₁V)
      (by rw [hQ1Eq]; exact hfp₁.1) hjR
    rw [hQ1Eq] at hTau12
    have hTau2Eq := ar_p1p1_tau_eq hA₂ hSky2y hLift2y ⟨hp1, hp2⟩ hjR hjQ
    rw [hTau2Eq] at hTau12
    have hTau1tr := hLift1x.2.2.2.1 a b z p₁.1 i hQ1Same.1 hiQ
    rw [hQ1Eq] at hTau1tr
    rw [(hus_indep j i w p₁ hwW hiF hp₁V hp₁S).1, (hus_indep j i w p₁ hwW hiF hp₁V hp₁S).2]
    have hc1Nz := ar_c_ne_zero hA₁ hLB₁ (ar_atlasInChart_of_same hA₁ hp₁S hiF).1
    have hu1Nz := (hCon p₁.1 p₁.2 j hp₁V hfp₁.1).1
    have hT1 : C₁.tau (baseInv y) a b z p₁.1 = h₁₂.unit p₁.1 j p₁.2 * (C₂.tau y a' b' z' j - h₁₂.shift p₁.1 j p₁.2) := by
      have h1 : (h₁₂.unit p₁.1 j p₁.2)⁻¹ * C₁.tau (baseInv y) a b z p₁.1 =
          C₂.tau y a' b' z' j - h₁₂.shift p₁.1 j p₁.2 := by linear_combination -hTau12
      calc C₁.tau (baseInv y) a b z p₁.1
          = h₁₂.unit p₁.1 j p₁.2 * ((h₁₂.unit p₁.1 j p₁.2)⁻¹ * C₁.tau (baseInv y) a b z p₁.1) := by
              rw [← mul_assoc, mul_inv_cancel₀ hu1Nz, one_mul]
        _ = h₁₂.unit p₁.1 j p₁.2 * (C₂.tau y a' b' z' j - h₁₂.shift p₁.1 j p₁.2) := by rw [h1]
    rw [hTau1tr, hT1, mul_inv, inv_inv]
    ring
  · intro i j y hyV hjIn y' hy'W
    have hMap : AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h₁₂.Vsrc h₁₂.f (i, y) (j, y') :=
      ⟨(i, y), ar_atlasSame_refl hA₁ ((hV.1 i).2 hyV), hyV, ⟨hjIn, rfl⟩⟩
    obtain ⟨q₀, hq₀S, hq₀W, hbkq₀⟩ := hfw (i, y) (j, y') hMap
    have hSameInv : AtlasSame C₁.O C₁.phi (h₁₂.fInv (j, y')) (i, y) :=
      ar_atlasSame_trans hA₁ (hbk.1 (j, y') q₀ hy'W hq₀W hq₀S) hbkq₀
    have hus := hus_indep j i y' (i, y) hy'W hSameInv.1 hyV hSameInv
    have hc1 : C₁.c i i y = 1 := hLB₁.2.1 i y ((hV.1 i).2 hyV)
    have ha1 : C₁.a i i y = 0 := hTor₁.2.1 i y ((hV.1 i).2 hyV)
    have huNz : h₁₂.unit i j y ≠ 0 := (hCon i y j hyV hjIn).1
    refine ⟨hSameInv, ?_, ?_⟩
    · dsimp only; rw [hus.1, hc1, one_mul, inv_mul_cancel₀ huNz]
    · dsimp only; rw [hus.1, hus.2, hc1, ha1, one_mul, inv_one, inv_inv, add_zero]; ring

/-! ### 6. Clause 3: Full Faithfulness at the Fixed Mark on `ℭ_Λ` -/

private lemma ar_nullDir_corner (p q : FixedTangent.Index) :
    nullDir (decide (p.1 = 1), decide (p.2 = 1)) (0, 0) q = if q = p then 1 else 0 := by
  rcases p with ⟨p1, p2⟩
  unfold nullDir p1Spinor p1Hat
  have h1 : (if decide (p1 = 1) = true then (1 : FixedTangent.SpinIndex) else 0) = p1 := by
    fin_cases p1 <;> decide
  have h2 : (if decide (p2 = 1) = true then (1 : FixedTangent.SpinIndex) else 0) = p2 := by
    fin_cases p2 <;> decide
  dsimp only
  rw [h1, h2]
  by_cases hq : q = (p1, p2)
  · subst hq; simp
  · simp only [ite_eq_right_iff.mpr (fun h => absurd h hq)]
    by_cases hq1 : q.1 = p1
    · have hq2 : q.2 ≠ p2 := fun h => hq (Prod.ext hq1 h)
      simp [hq1, hq2]
    · simp [hq1]

private lemma ar_comp_to_isometry
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    (hSegre : T_4_3_sky_segre_frame)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂)
    {g₁ g₂ : MetricField} (hRec₁ : CalibratedAffineRecovers C₁ g₁) (hRec₂ : CalibratedAffineRecovers C₂ g₂)
    {h : CalibratedAffineHom ι κ} (hc : IsCalibratedAffineComparison C₁ C₂ h) :
    IsFixedMarkIsometryVia h.base g₁ g₂ := by
  have hA₁ := hObj₁.1.1; have hA₂ := hObj₂.1.1
  obtain ⟨hBAn, hB0, hBD, hV, hW, hf, _, _, _, _, hCon, _, hSky⟩ := hc
  refine ⟨hBAn, hB0, hBD, ?_⟩
  have hBT : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by simpa only [hB0] using hBAn.continuousAt.tendsto
  have hKod := ar_contact_kodaira_law hLift hChain hChart hObj₁.1 hObj₂.1 h.base h.Vsrc h.f
    hBAn hB0 hV hf (fun i y j hy hj => ⟨h.unit i j y, (hCon i y j hy hj).1, (hCon i y j hy hj).2⟩)
    (hSky.mono fun x ⟨r₁, r₂, hr⟩ => ⟨r₁, r₂, fun a b z => (hr a b z).1⟩)
  have hInV := ar_sky_in_nbhd hObj₁.1 hV
  have hInW := ar_sky_in_nbhd hObj₂.1 hW
  have hB2 := hBridge.2.1 ι C₁ hObj₁.1 hObj₁.2.2.2.2.1
  filter_upwards [hBAn.eventually_analyticAt, hObj₁.1.2.2.2, hBT.eventually hObj₂.1.2.2.2.eventually_nhds,
    hObj₁.2.2.2.2.1, hBT.eventually hObj₂.2.2.2.2.1.eventually_nhds,
    hRec₁.2, hBT.eventually hRec₂.2, hSky.eventually_nhds, hKod, hInV, hBT.eventually hInW, hB2,
    hChart ι C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q hObj₁.1,
    hBT.eventually (hChart κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hObj₂.1),
    hBT.eventually (hLift κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hObj₂.1)] with
    x hBx hSky1x hSky2Ev hLift1x hLift2Ev hRec1x hRec2x hSkyEv hKodx hVx hWx hB2x hCh1x hCh2x hLift2x
  -- For any sky point `(a, b, z)` at `x`, construct `v` with `metricPair (g₂ (h.base x)) (df v) (df u) = metricPair (g₁ x) v u = skyKod C₁ ... u`!
  have hCorner : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ (i : ι) (v : MPt),
      AtlasInChart C₁.O (C₁.Q x a b z) i ∧
      (∀ u : MPt, metricPair (g₁ x) v u = skyKod C₁.phi C₁.alpha C₁.Q x u a b z i) ∧
      (∀ u : MPt, metricPair (g₂ (h.base x)) (fderiv ℂ h.base x v) (fderiv ℂ h.base x u) = metricPair (g₁ x) v u) := by
    intro a b z
    obtain ⟨⟨i, y⟩, hpS, hyV⟩ := hVx a b z
    have hi : AtlasInChart C₁.O (C₁.Q x a b z) i := hpS.1
    have hyEq : atlasCoord C₁.phi (C₁.Q x a b z) i = y := hpS.2
    obtain ⟨r₁, r₂, hr⟩ := hSkyEv.self_of_nhds
    let a' := (r₁ a z.1).1; let b' := (r₂ b z.2).1; let z' := ((r₁ a z.1).2, (r₂ b z.2).2)
    obtain ⟨⟨j, w_j⟩, hqS, hwW⟩ := hWx a' b' z'
    have hj : AtlasInChart C₂.O (C₂.Q (h.base x) a' b' z') j := hqS.1
    have hwEq : atlasCoord C₂.phi (C₂.Q (h.base x) a' b' z') j = w_j := hqS.2
    have hfSame : AtlasSame C₂.O C₂.phi (h.f (i, y)) (C₂.Q (h.base x) a' b' z') := by
      obtain ⟨p₀, hp₀S, hp₀V, hfp₀⟩ := (hr a b z).1
      exact ar_atlasSame_trans hA₂ (hf.1 (i, y) p₀ hyV hp₀V (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hpS) hp₀S)) hfp₀
    have hjF := ar_atlasInChart_of_same hA₂ (ar_atlasSame_symm hA₂ hfSame) hj
    have hFVal : atlasCoord C₂.phi (h.f (i, y)) j = w_j := hjF.2.trans hwEq
    -- Local submersion chart `e₁` on `C₁` at `(x, z)`
    obtain ⟨_, _, e₁, he₁Src, he₁Eq, _, he₁SymmC2, _⟩ := hB2x a b z i hi
    let tau₀ := C₁.tau x a b z i
    have he₁0 : e₁ (x, z) = (y, tau₀) := by rw [he₁Eq]; exact Prod.ext hyEq rfl
    have he₁Tgt : (y, tau₀) ∈ e₁.target := by rw [← he₁0]; exact e₁.map_source he₁Src
    have he₁Symm0 : e₁.symm (y, tau₀) = (x, z) := by rw [← he₁0]; exact e₁.left_inv he₁Src
    have he₁SymmC2' : ContDiffAt ℂ 2 e₁.symm (y, tau₀) := by
      change ContDiffAt ℂ 2 e₁.symm (atlasCoord C₁.phi (C₁.Q x a b z) i, tau₀) at he₁SymmC2
      rwa [hyEq] at he₁SymmC2
    let γX : ℂ → MPt := fun t => (e₁.symm (y, t)).1
    let γZ : ℂ → ℂ × ℂ := fun t => (e₁.symm (y, t)).2
    have hγD : DifferentiableAt ℂ (fun t => e₁.symm (y, t)) tau₀ := by
      simpa only [Function.comp_def] using
        (he₁SymmC2'.differentiableAt (by decide)).comp tau₀ ((differentiableAt_const y).prodMk differentiableAt_id)
    have hγX0 : γX tau₀ = x := congrArg Prod.fst he₁Symm0
    have hγZ0 : γZ tau₀ = z := congrArg Prod.snd he₁Symm0
    let v : MPt := deriv γX tau₀; let w : ℂ × ℂ := deriv γZ tau₀
    have hpath1 : HasDerivAt (fun t => (γX t, γZ t)) (v, w) tau₀ := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have hEq : (ContinuousLinearMap.toSpanSingleton ℂ v).prod
          (ContinuousLinearMap.toSpanSingleton ℂ w) =
          ContinuousLinearMap.toSpanSingleton ℂ (v, w) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [← hEq]
      exact hγD.fst.hasDerivAt.hasFDerivAt.prodMk hγD.snd.hasDerivAt.hasFDerivAt
    have hT_symm : Tendsto (fun t => e₁.symm (y, t)) (𝓝 tau₀) (𝓝 (x, z)) := by
      rw [← he₁Symm0]; exact hγD.continuousAt.tendsto
    have hT_x : Tendsto γX (𝓝 tau₀) (𝓝 x) := continuousAt_fst.tendsto.comp hT_symm
    have hEv1 : ∀ᶠ t in 𝓝 tau₀,
        atlasCoord C₁.phi (C₁.Q (γX t) a b (γZ t)) i = y ∧ C₁.tau (γX t) a b (γZ t) i = t := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).tendsto.eventually (e₁.open_target.mem_nhds he₁Tgt)] with t ht
      have hR := e₁.right_inv ht; rw [he₁Eq] at hR
      exact ⟨congrArg Prod.fst hR, congrArg Prod.snd hR⟩
    have hker1 : fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q q.1 a b q.2) i) (x, z) (v, w) = 0 := by
      have hq1D : HasFDerivAt (fun q : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q q.1 a b q.2) i)
          (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q q.1 a b q.2) i) (x, z)) (γX tau₀, γZ tau₀) := by
        rw [hγX0, hγZ0]; exact ((hCh1x a b z i hi).2.differentiableAt (by decide)).hasFDerivAt
      have hc : HasDerivAt (fun t => atlasCoord C₁.phi (C₁.Q (γX t) a b (γZ t)) i)
          (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q q.1 a b q.2) i) (x, z) (v, w)) tau₀ := by
        simpa only [Function.comp_def] using hq1D.comp_hasDerivAt tau₀ hpath1
      exact hc.unique ((hasDerivAt_const tau₀ y).congr_of_eventuallyEq (hEv1.mono fun _ h => h.1))
    have hTh1 : fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₁.tau q.1 a b q.2 i) (x, z) (v, w) = 1 := by
      have ht1D : HasFDerivAt (fun q : MPt × (ℂ × ℂ) => C₁.tau q.1 a b q.2 i)
          (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₁.tau q.1 a b q.2 i) (x, z)) (γX tau₀, γZ tau₀) := by
        rw [hγX0, hγZ0]; exact (hLift1x.1 a b z i hi).hasFDerivAt
      have hc : HasDerivAt (fun t => C₁.tau (γX t) a b (γZ t) i)
          (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₁.tau q.1 a b q.2 i) (x, z) (v, w)) tau₀ := by
        simpa only [Function.comp_def] using ht1D.comp_hasDerivAt tau₀ hpath1
      exact hc.unique ((hasDerivAt_id tau₀).congr_of_eventuallyEq (hEv1.mono fun _ h => h.2))
    -- Lift to `C₂` via `hLift2x` at `(h.base x, w_j)`
    obtain ⟨L₂, hL₂0, hL₂D, hL₂Loc⟩ := hLift2x a' b' z' j hj
    rw [hwEq] at hL₂0 hL₂D hL₂Loc
    let γX2 : ℂ → MPt := fun t => h.base (γX t)
    let γZ2 : ℂ → ℂ × ℂ := fun t => L₂ (γX2 t, w_j)
    have hγX2D : HasDerivAt γX2 (fderiv ℂ h.base x v) tau₀ := by
      have h1 : HasFDerivAt h.base (fderiv ℂ h.base x) (γX tau₀) := by rw [hγX0]; exact hBx.differentiableAt.hasFDerivAt
      simpa only [Function.comp_def] using h1.comp_hasDerivAt tau₀ hγD.fst.hasDerivAt
    have hγZ2D : DifferentiableAt ℂ γZ2 tau₀ := by
      have h1 : DifferentiableAt ℂ L₂ (γX2 tau₀, w_j) := by change DifferentiableAt ℂ L₂ (h.base (γX tau₀), w_j); rw [hγX0]; exact hL₂D
      simpa only [Function.comp_def] using h1.comp tau₀ (hγX2D.differentiableAt.prodMk (differentiableAt_const w_j))
    let w' : ℂ × ℂ := deriv γZ2 tau₀
    have hγX2_0 : γX2 tau₀ = h.base x := by change h.base (γX tau₀) = h.base x; rw [hγX0]
    have hγZ2_0 : γZ2 tau₀ = z' := by change L₂ (h.base (γX tau₀), w_j) = z'; rw [hγX0]; exact hL₂0
    have hpath2 : HasDerivAt (fun t => (γX2 t, γZ2 t)) (fderiv ℂ h.base x v, w') tau₀ := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have hEq : (ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℂ h.base x v)).prod
          (ContinuousLinearMap.toSpanSingleton ℂ w') =
          ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℂ h.base x v, w') :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [← hEq]
      exact hγX2D.hasFDerivAt.prodMk hγZ2D.hasDerivAt.hasFDerivAt
    have hT_x2 : Tendsto γX2 (𝓝 tau₀) (𝓝 (h.base x)) := by rw [← hγX2_0]; exact hγX2D.continuousAt.tendsto
    have hEv2 : ∀ᶠ t in 𝓝 tau₀,
        atlasCoord C₂.phi (C₂.Q (γX2 t) a' b' (γZ2 t)) j = w_j ∧
        C₂.tau (γX2 t) a' b' (γZ2 t) j = (h.unit i j y)⁻¹ * t + h.shift i j y := by
      filter_upwards [hEv1, hT_symm.eventually (hCh1x a b z i hi).1, hT_x.eventually hSkyEv,
        (hT_x2.prodMk_nhds tendsto_const_nhds).eventually hL₂Loc,
        hT_x2.eventually hSky2Ev, hT_x2.eventually hLift2Ev] with t ht1 hiT ⟨r₁t, r₂t, hrt⟩ hL2t hSky2t hLift2t
      let a'' := (r₁t a (γZ t).1).1; let b'' := (r₂t b (γZ t).2).1; let z'' := ((r₁t a (γZ t).1).2, (r₂t b (γZ t).2).2)
      have hfS : AtlasSame C₂.O C₂.phi (h.f (i, y)) (C₂.Q (γX2 t) a'' b'' z'') := by
        obtain ⟨p₀, hp₀S, hp₀V, hfp₀⟩ := (hrt a b (γZ t)).1
        exact ar_atlasSame_trans hA₂ (hf.1 (i, y) p₀ hyV hp₀V
          (ar_atlasSame_trans hA₁
            (ar_atlasSame_symm hA₁ (⟨hiT, ht1.1⟩ : AtlasSame C₁.O C₁.phi (C₁.Q (γX t) a b (γZ t)) (i, y))) hp₀S)) hfp₀
      have hEx2 : ∃ a1 b1 z1, AtlasSame C₂.O C₂.phi (C₂.Q (γX2 t) a1 b1 z1) (j, w_j) :=
        ⟨a'', b'', z'', ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hfS)
          (⟨hjF.1, hFVal⟩ : AtlasSame C₂.O C₂.phi (h.f (i, y)) (j, w_j))⟩
      have hSm2 := hL2t hEx2
      have hSameQ2 := ar_atlasSame_trans hA₂ hSm2 (ar_atlasSame_trans hA₂
        (ar_atlasSame_symm hA₂ (⟨hjF.1, hFVal⟩ : AtlasSame C₂.O C₂.phi (h.f (i, y)) (j, w_j))) hfS)
      have hp1p1 := hSky2t.2.1.1 _ _ _ _ _ _ hSameQ2
      have hjQ2'' := ar_atlasInChart_of_same hA₂ hfS hjF.1
      have hTauEq := ar_p1p1_tau_eq hA₂ hSky2t hLift2t hp1p1 hSm2.1 hjQ2''.1
      have hTauLaw := (hrt a b (γZ t)).2 i j hiT (by rw [ht1.1]; exact hyV) (by rw [ht1.1]; exact hjF.1) hjQ2''.1
      rw [ht1.1, ht1.2] at hTauLaw
      exact ⟨hSm2.2, hTauEq.trans hTauLaw⟩
    have hker2 : fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q q.1 a' b' q.2) j) (h.base x, z')
        (fderiv ℂ h.base x v, w') = 0 := by
      have hq2D : HasFDerivAt (fun q : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q q.1 a' b' q.2) j)
          (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q q.1 a' b' q.2) j) (h.base x, z')) (γX2 tau₀, γZ2 tau₀) := by
        rw [hγX2_0, hγZ2_0]; exact ((hCh2x a' b' z' j hj).2.differentiableAt (by decide)).hasFDerivAt
      have hc : HasDerivAt (fun t => atlasCoord C₂.phi (C₂.Q (γX2 t) a' b' (γZ2 t)) j)
          (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q q.1 a' b' q.2) j) (h.base x, z') (fderiv ℂ h.base x v, w')) tau₀ := by
        simpa only [Function.comp_def] using hq2D.comp_hasDerivAt tau₀ hpath2
      exact hc.unique ((hasDerivAt_const tau₀ w_j).congr_of_eventuallyEq (hEv2.mono fun _ h => h.1))
    have hTh2 : fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 a' b' q.2 j) (h.base x, z')
        (fderiv ℂ h.base x v, w') = (h.unit i j y)⁻¹ := by
      have ht2D : HasFDerivAt (fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 a' b' q.2 j)
          (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 a' b' q.2 j) (h.base x, z')) (γX2 tau₀, γZ2 tau₀) := by
        rw [hγX2_0, hγZ2_0]; exact (hLift2Ev.self_of_nhds.1 a' b' z' j hj).hasFDerivAt
      have hc : HasDerivAt (fun t => C₂.tau (γX2 t) a' b' (γZ2 t) j)
          (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 a' b' q.2 j) (h.base x, z') (fderiv ℂ h.base x v, w')) tau₀ := by
        simpa only [Function.comp_def] using ht2D.comp_hasDerivAt tau₀ hpath2
      have hAffD : HasDerivAt (fun t => (h.unit i j y)⁻¹ * t + h.shift i j y) ((h.unit i j y)⁻¹ * 1) tau₀ :=
        ((hasDerivAt_id tau₀).const_mul (h.unit i j y)⁻¹).add_const (h.shift i j y)
      rw [mul_one] at hAffD
      exact hc.unique (hAffD.congr_of_eventuallyEq (hEv2.mono fun _ h => h.2))
    refine ⟨i, v, hi, fun u => ?_, fun u => ?_⟩
    · have h1 := hRec1x.2.2 a b z i hi v w hker1 u
      unfold affineVerticalPairing at h1
      rwa [hTh1, one_mul] at h1
    · have h1 := hRec1x.2.2 a b z i hi v w hker1 u
      have h2 := hRec2x.2.2 a' b' z' j hj (fderiv ℂ h.base x v) w' hker2 (fderiv ℂ h.base x u)
      have hK := hKodx a b z i j (h.unit i j y) hi (by rw [hyEq]; exact hyV) (by rw [hyEq]; exact hjF.1)
        (by rw [hyEq]; exact (hCon i y j hyV hjF.1).2) a' b' z' (by rw [hyEq]; exact hfSame) hj u
      unfold affineVerticalPairing at h1 h2
      rw [hTh1, one_mul] at h1
      rw [hTh2, hK, ← mul_assoc, inv_mul_cancel₀ (hCon i y j hyV hjF.1).1, one_mul] at h2
      exact h2.trans h1.symm
  -- Use `hSegre` to expand every `v : MPt` as a linear combination of the 4 corner vectors!
  obtain ⟨L, s, _, hsNz, hSegEq⟩ := hSegre ι C₁.O C₁.phi C₁.alpha C₁.c C₁.Q x hSky1x
  have hFour : ∀ p : FixedTangent.Index, ∃ (i : ι) (v : MPt),
      AtlasInChart C₁.O (C₁.Q x (decide (p.1 = 1)) (decide (p.2 = 1)) (0, 0)) i ∧
      (∀ u : MPt, metricPair (g₁ x) v u = skyKod C₁.phi C₁.alpha C₁.Q x u (decide (p.1 = 1)) (decide (p.2 = 1)) (0, 0) i) ∧
      (∀ u : MPt, metricPair (g₂ (h.base x)) (fderiv ℂ h.base x v) (fderiv ℂ h.base x u) = metricPair (g₁ x) v u) :=
    fun p => hCorner (decide (p.1 = 1)) (decide (p.2 = 1)) (0, 0)
  choose iP vP hiP hvP_kod hvP_iso using hFour
  have hAllIso : ∀ v u : MPt, metricPair (g₂ (h.base x)) (fderiv ℂ h.base x v) (fderiv ℂ h.base x u) = metricPair (g₁ x) v u := by
    intro v u
    let cP : FixedTangent.Index → ℂ := fun p =>
      metricPair (g₁ x) v (L (Pi.single p 1)) / s (decide (p.1 = 1)) (decide (p.2 = 1)) (0, 0) (iP p)
    have hvEq : v = ∑ p : FixedTangent.Index, cP p • vP p := by
      let d : MPt := v - ∑ p : FixedTangent.Index, cP p • vP p
      have hdOrth : ∀ q : FixedTangent.Index, metricPair (g₁ x) d (L (Pi.single q 1)) = 0 := by
        intro q
        have hLin : ∀ (a b : MPt) (w : MPt), metricPair (g₁ x) (a - b) w = metricPair (g₁ x) a w - metricPair (g₁ x) b w := by
          intro a b w; unfold metricPair; rw [sub_dotProduct]
        have hSum : ∀ (f : FixedTangent.Index → MPt) (w : MPt),
            metricPair (g₁ x) (∑ p, f p) w = ∑ p, metricPair (g₁ x) (f p) w := by
          intro f w; unfold metricPair; rw [sum_dotProduct]
        have hSmul : ∀ (c : ℂ) (a w : MPt), metricPair (g₁ x) (c • a) w = c * metricPair (g₁ x) a w := by
          intro c a w; unfold metricPair; rw [smul_dotProduct, smul_eq_mul]
        rw [hLin, hSum]
        have hTerm : ∀ p : FixedTangent.Index, metricPair (g₁ x) (cP p • vP p) (L (Pi.single q 1)) =
            if p = q then metricPair (g₁ x) v (L (Pi.single q 1)) else 0 := by
          intro p
          rw [hSmul, hvP_kod p, hSegEq (Pi.single q 1) _ _ _ _ (hiP p)]
          have hSumDir : (∑ r : FixedTangent.Index, nullDir (decide (p.1 = 1), decide (p.2 = 1)) (0, 0) r *
              Pi.single (M := fun _ : FixedTangent.Index => ℂ) q (1 : ℂ) r) =
              if q = p then 1 else 0 := by
            rw [Finset.sum_eq_single q]
            · simp [ar_nullDir_corner]
            · intro r _ hr; simp [Pi.single_eq_of_ne hr]
            · intro hq; exact absurd (Finset.mem_univ q) hq
          rw [hSumDir]
          by_cases hpq : p = q
          · subst hpq; simp only [ite_true, mul_one, cP]
            exact div_mul_cancel₀ _ (hsNz _ _ _ _ (hiP p))
          · have hqp : q ≠ p := Ne.symm hpq
            simp [hpq, hqp]
        simp_rw [hTerm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
      have hdAll : ∀ w : MPt, metricPair (g₁ x) d w = 0 := by
        intro w
        have hw : w = ∑ q : FixedTangent.Index, (L.symm w q) • L (Pi.single q 1) := by
          have h1 : L.symm w = ∑ q : FixedTangent.Index, (L.symm w q) • Pi.single q (1 : ℂ) := by
            ext r; simp [Finset.sum_apply, Pi.single_apply]
          calc w = L (L.symm w) := (L.apply_symm_apply w).symm
            _ = L (∑ q, (L.symm w q) • Pi.single q (1 : ℂ)) := congrArg L h1
            _ = ∑ q, (L.symm w q) • L (Pi.single q 1) := by rw [map_sum]; simp_rw [map_smul]
        rw [hw]; unfold metricPair
        rw [Matrix.mulVec_sum, dotProduct_sum]
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, show d ⬝ᵥ (g₁ x).mulVec (L (Pi.single q 1)) = 0 from hdOrth q, mul_zero]
      have htr : (g₁ x).transpose.mulVec d = 0 := by
        ext m
        have h1 : dotProduct d ((g₁ x).mulVec (Pi.single m 1)) = (g₁ x).transpose.mulVec d m := by
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_comm]
        rw [← h1]; exact hdAll (Pi.single m 1)
      have hmul := congrArg ((g₁ x).transpose)⁻¹.mulVec htr
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hRec1x.2.1)),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact sub_eq_zero.mp hmul
    rw [hvEq, map_sum]
    have hL1 : metricPair (g₂ (h.base x)) (∑ p, fderiv ℂ h.base x (cP p • vP p)) (fderiv ℂ h.base x u) =
        ∑ p, cP p * metricPair (g₂ (h.base x)) (fderiv ℂ h.base x (vP p)) (fderiv ℂ h.base x u) := by
      unfold metricPair; rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]
    have hL2 : metricPair (g₁ x) (∑ p, cP p • vP p) u = ∑ p, cP p * metricPair (g₁ x) (vP p) u := by
      unfold metricPair; rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun p _ => by rw [smul_dotProduct, smul_eq_mul]
    rw [hL1, hL2]
    exact Finset.sum_congr rfl fun p _ => by rw [hvP_iso p u]
  ext p q
  have h1 := hAllIso (Pi.single p 1) (Pi.single q 1)
  have hJac : ∀ v : MPt, (ActualNonlinearMetricPullback.jacobian h.base x).mulVec v = fderiv ℂ h.base x v := fun v => by
    simpa only [ActualNonlinearMetricPullback.jacobian, ContinuousLinearMap.coe_coe] using
      LinearMap.toMatrix'_mulVec (fderiv ℂ h.base x).toLinearMap v
  have hPB : ActualNonlinearMetricPullback.pullback h.base g₂ x p q =
      metricPair (g₂ (h.base x)) (fderiv ℂ h.base x (Pi.single p 1)) (fderiv ℂ h.base x (Pi.single q 1)) := by
    unfold ActualNonlinearMetricPullback.pullback metricPair
    rw [← hJac, ← hJac]
    have hLHS : ((ActualNonlinearMetricPullback.jacobian h.base x).transpose * g₂ (h.base x) *
        ActualNonlinearMetricPullback.jacobian h.base x) p q =
        dotProduct (Pi.single p (1 : ℂ)) (((ActualNonlinearMetricPullback.jacobian h.base x).transpose *
          g₂ (h.base x) * ActualNonlinearMetricPullback.jacobian h.base x).mulVec (Pi.single q 1)) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hLHS, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hRHS : g₁ x p q = metricPair (g₁ x) (Pi.single p 1) (Pi.single q 1) := by
    unfold metricPair; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hPB, hRHS, h1]

private lemma ar_isometry_to_comp
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hCanonLift : T_5_7_affine_canon_lift_v1)
    (hExists : T_4_2_b_ray_object_exists)
    (hRecog : T_4_3_ray_recognition)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (hOsg : T_holo_osgood)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂)
    {g₁ g₂ : MetricField} (hRec₁ : CalibratedAffineRecovers C₁ g₁) (hRec₂ : CalibratedAffineRecovers C₂ g₂)
    {F : MPt → MPt} (hIso : IsFixedMarkIsometryVia F g₁ g₂) :
    ∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C₁ C₂ h ∧ h.base =ᶠ[𝓝 (0 : MPt)] F := by
  have hE1 : IsMarkedEinsteinGerm Λ g₁ := (hProj.2.2.1.2.2 Λ ι C₁ hObj₁).2 g₁ hRec₁
  have hE2 : IsMarkedEinsteinGerm Λ g₂ := (hProj.2.2.1.2.2 Λ κ C₂ hObj₂).2 g₂ hRec₂
  obtain ⟨α₁, hFin₁, S₁, hS₁, hR₁, hCan₁⟩ := hExists Λ g₁ hE1
  obtain ⟨α₂, hFin₂, S₂, hS₂, hR₂, hCan₂⟩ := hExists Λ g₂ hE2
  obtain ⟨⟨Vcal₁, Tcal₁, hCal₁, hSat₁⟩, _⟩ := hCalCard.2.1 Λ α₁ hFin₁ S₁ hS₁
  obtain ⟨⟨Vcal₂, Tcal₂, hCal₂, hSat₂⟩, _⟩ := hCalCard.2.1 Λ α₂ hFin₂ S₂ hS₂
  rcases S₁ with ⟨U₁, O₁, φ₁, α₁f, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁⟩
  rcases S₂ with ⟨U₂, O₂, φ₂, α₂f, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂⟩
  obtain ⟨V₁', C₁', hV₁'sub, hSat₁', hU₁', hO₁', hφ₁', hα₁', hc₁', _, _, hQ₁0, hQ₁S, hObjC₁', hRecC₁', hG₁', _, hFr₁'⟩ :=
    hProj.2.2.2.1 Λ α₁ hFin₁ (U₁, O₁, φ₁, α₁f, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁) hS₁ g₁ hR₁ Vcal₁ Tcal₁ hCal₁ hSat₁
  obtain ⟨V₂', C₂', hV₂'sub, hSat₂', hU₂', hO₂', hφ₂', hα₂', hc₂', _, _, hQ₂0, hQ₂S, hObjC₂', hRecC₂', hG₂', _, hFr₂'⟩ :=
    hProj.2.2.2.1 Λ α₂ hFin₂ (U₂, O₂, φ₂, α₂f, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂) hS₂ g₂ hR₂ Vcal₂ Tcal₂ hCal₂ hSat₂
  obtain ⟨hRay, hRayComp, hRayBase⟩ :=
    ((hRecog Λ α₁ hFin₁ _ hS₁).2.2 α₂ hFin₂ _ hS₂ g₁ g₂ hR₁ hR₂).2.1 F hIso
  obtain ⟨hAff', hAffComp', hAffBase', _⟩ :=
    hProj.2.2.2.2 Λ α₁ α₂ hFin₁ hFin₂ _ _ hS₁ hS₂ Vcal₁ Tcal₁ Vcal₂ Tcal₂ C₁' C₂' hCal₁ hCal₂ hObjC₁' hObjC₂'
      (by rw [hU₁']; exact hV₁'sub) (by rw [hU₁']; exact hSat₁') (by rw [hU₁']; exact hO₁') hφ₁' hα₁' hc₁' hQ₁0 hQ₁S hG₁' hFr₁'
      (by rw [hU₂']; exact hV₂'sub) (by rw [hU₂']; exact hSat₂') (by rw [hU₂']; exact hO₂') hφ₂' hα₂' hc₂' hQ₂0 hQ₂S hG₂' hFr₂'
      hRay hRayComp
  obtain ⟨h₁, hc₁, hb₁⟩ := hCanonLift Λ ι C₁ hObj₁ g₁ hRec₁ α₁ hFin₁
    (U₁, O₁, φ₁, α₁f, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁) hS₁ hCan₁ C₁' hObjC₁' hRecC₁'
    (fun j => by rw [hU₁']; exact (hV₁'sub j).trans (hCal₁.1.1 j).2) (by rw [hU₁']; exact hSat₁')
    (by rw [hU₁']; exact hO₁') hφ₁' hα₁' hc₁' hQ₁0 hQ₁S
  obtain ⟨h₂, hc₂, hb₂⟩ := hCanonLift Λ κ C₂ hObj₂ g₂ hRec₂ α₂ hFin₂
    (U₂, O₂, φ₂, α₂f, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂) hS₂ hCan₂ C₂' hObjC₂' hRecC₂'
    (fun j => by rw [hU₂']; exact (hV₂'sub j).trans (hCal₂.1.1 j).2) (by rw [hU₂']; exact hSat₂')
    (by rw [hU₂']; exact hO₂') hφ₂' hα₂' hc₂' hQ₂0 hQ₂S
  obtain ⟨h₂Inv, hc₂Inv, _, _, hb₂Inv, _⟩ := ar_inv_comparison hOsg hObj₂ hObjC₂' hc₂
  have hb₂InvId : h₂Inv.base = id := hb₂Inv hb₂
  obtain ⟨hMid, hcMid, hbMid, _⟩ := ar_comp_comparison hOsg hObj₁ hObjC₁' hObjC₂' hc₁ hAffComp'
  obtain ⟨hTot, hcTot, hbTot, _⟩ := ar_comp_comparison hOsg hObj₁ hObjC₂' hObj₂ hcMid hc₂Inv
  refine ⟨hTot, hcTot, ?_⟩
  rw [hbTot, hb₂InvId, hbMid, hb₁, Function.id_comp, Function.comp_id, hAffBase']
  exact hRayBase

private lemma ar_germ_uniqueness
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    (hKodInj : T_4_3_projective_kodaira_injective)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂)
    {h₁ h₂ : CalibratedAffineHom ι κ}
    (hc₁ : IsCalibratedAffineComparison C₁ C₂ h₁) (hc₂ : IsCalibratedAffineComparison C₁ C₂ h₂)
    (hBaseEq : h₁.base =ᶠ[𝓝 (0 : MPt)] h₂.base) :
    CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂ := by
  classical
  have hA₁ := hObj₁.1.1; have hA₂ := hObj₂.1.1
  have hCon₁ := hObj₁.1.2.1
  obtain ⟨hB1An, hB10, hB1D, hV1, _, hf1, _, _, _, _, hConH1, _, hSky1⟩ := hc₁
  obtain ⟨hB2An, hB20, _, hV2, _, hf2, _, _, _, _, hConH2, _, hSky2⟩ := hc₂
  have hB1T : Tendsto h₁.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by simpa only [hB10] using hB1An.continuousAt.tendsto
  have hKod1 := ar_contact_kodaira_law hLift hChain hChart hObj₁.1 hObj₂.1 h₁.base h₁.Vsrc h₁.f
    hB1An hB10 hV1 hf1 (fun i y j hy hj => ⟨h₁.unit i j y, (hConH1 i y j hy hj).1, (hConH1 i y j hy hj).2⟩)
    (hSky1.mono fun x ⟨r₁, r₂, hr⟩ => ⟨r₁, r₂, fun a b z => (hr a b z).1⟩)
  have hKod2 := ar_contact_kodaira_law hLift hChain hChart hObj₁.1 hObj₂.1 h₂.base h₂.Vsrc h₂.f
    hB2An hB20 hV2 hf2 (fun i y j hy hj => ⟨h₂.unit i j y, (hConH2 i y j hy hj).1, (hConH2 i y j hy hj).2⟩)
    (hSky2.mono fun x ⟨r₁, r₂, hr⟩ => ⟨r₁, r₂, fun a b z => (hr a b z).1⟩)
  have hSurjB1 : ∀ᶠ x in 𝓝 (0 : MPt), Function.Surjective (fderiv ℂ h₁.base x) := by
    have hDetCont : ContinuousAt (fun x => (LinearMap.toMatrix' (fderiv ℂ h₁.base x).toLinearMap).det) 0 := by
      have hC1 : ContDiffAt ℂ 2 h₁.base 0 := hB1An.contDiffAt.of_le le_top
      have hFDCont : ContinuousAt (fderiv ℂ h₁.base) 0 := hC1.continuousAt_fderiv (by decide)
      let M : MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ :=
        fun x => LinearMap.toMatrix' (fderiv ℂ h₁.base x).toLinearMap
      have hEntryCont : ∀ i j : FixedTangent.Index, ContinuousAt (fun x => M x i j) 0 := by
        intro i j
        let evalIJ : (MPt →L[ℂ] MPt) →ₗ[ℂ] ℂ :=
          { toFun := fun L => LinearMap.toMatrix' L.toLinearMap i j
            map_add' := fun L₁ L₂ => by
              change LinearMap.toMatrix' (L₁.toLinearMap + L₂.toLinearMap) i j = _
              rw [map_add]; rfl
            map_smul' := fun c L => by
              change LinearMap.toMatrix' (c • L.toLinearMap) i j = c * LinearMap.toMatrix' L.toLinearMap i j
              rw [map_smul]; rfl }
        exact evalIJ.continuous_of_finiteDimensional.continuousAt.comp hFDCont
      have hSum : ∀ (s : Finset (Equiv.Perm FixedTangent.Index)) (f : Equiv.Perm FixedTangent.Index → MPt → ℂ),
          (∀ σ ∈ s, ContinuousAt (f σ) 0) → ContinuousAt (fun x => ∑ σ ∈ s, f σ x) 0 := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using continuousAt_const
        | @insert a s ha ih =>
          have hE : (fun x => ∑ σ ∈ insert a s, f σ x) = fun x => f a x + ∑ σ ∈ s, f σ x := by
            ext x; exact Finset.sum_insert ha
          rw [hE]
          exact (hf a (Finset.mem_insert_self a s)).add (ih fun σ hσ => hf σ (Finset.mem_insert_of_mem hσ))
      have hProd : ∀ (σ : Equiv.Perm FixedTangent.Index) (t : Finset FixedTangent.Index),
          ContinuousAt (fun x => ∏ i ∈ t, M x (σ i) i) 0 := by
        intro σ t
        induction t using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using continuousAt_const
        | @insert i t hi ih =>
          have hE : (fun x => ∏ j ∈ insert i t, M x (σ j) j) = fun x => M x (σ i) i * ∏ j ∈ t, M x (σ j) j := by
            ext x; exact Finset.prod_insert hi
          rw [hE]; exact (hEntryCont (σ i) i).mul ih
      have hEq : (fun x => (M x).det) =
          fun x => ∑ σ : Equiv.Perm FixedTangent.Index, (Equiv.Perm.sign σ : ℂ) * ∏ i : FixedTangent.Index, M x (σ i) i := by
        ext x; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Units.smul_def, zsmul_eq_mul]
      change ContinuousAt (fun x => (M x).det) 0
      rw [hEq]
      exact hSum Finset.univ _ fun σ _ => continuousAt_const.mul (hProd σ Finset.univ)
    have hDet0 : (LinearMap.toMatrix' (fderiv ℂ h₁.base 0).toLinearMap).det ≠ 0 := by
      rw [hB1D.fderiv]
      have h1 : LinearMap.toMatrix' (ContinuousLinearMap.id ℂ MPt).toLinearMap = (1 : Matrix FixedTangent.Index FixedTangent.Index ℂ) := by
        ext p q; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
      rw [h1, Matrix.det_one]; exact one_ne_zero
    filter_upwards [hDetCont.eventually_ne hDet0] with x hxDet v
    let M := LinearMap.toMatrix' (fderiv ℂ h₁.base x).toLinearMap
    refine ⟨M⁻¹.mulVec v, ?_⟩
    have hApp : ∀ u : MPt, fderiv ℂ h₁.base x u = M.mulVec u := fun u => by
      simpa only [M, ContinuousLinearMap.coe_coe] using (LinearMap.toMatrix'_mulVec (fderiv ℂ h₁.base x).toLinearMap u).symm
    rw [hApp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hxDet), Matrix.one_mulVec]
  have hGoodX : ∀ᶠ x in 𝓝 (0 : MPt),
      (h₁.base x = h₂.base x ∧ fderiv ℂ h₁.base x = fderiv ℂ h₂.base x ∧
        Function.Surjective (fderiv ℂ h₁.base x) ∧
        ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C₁.O (C₁.Q x a b z) i →
          (∀ᶠ y : MPt × (ℂ × ℂ) in 𝓝 (x, z), AtlasInChart C₁.O (C₁.Q y.1 a b y.2) i) ∧
          ContDiffAt ℂ 2 (fun y : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q y.1 a b y.2) i) (x, z)) ∧
      IsSkyAt C₁.O C₁.phi C₁.alpha C₁.c C₁.Q x ∧
      IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q (h₁.base x) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (i i' : ι), AtlasInChart C₁.O (C₁.Q x a b z) i → AtlasInChart C₁.O (C₁.Q x a b z) i' →
        C₁.tau x a b z i' = (C₁.c i i' (atlasCoord C₁.phi (C₁.Q x a b z) i))⁻¹ * C₁.tau x a b z i +
          C₁.a i i' (atlasCoord C₁.phi (C₁.Q x a b z) i)) ∧
      (∀ (a' b' : Bool) (z' : ℂ × ℂ) (j : κ), AtlasInChart C₂.O (C₂.Q (h₁.base x) a' b' z') j →
        DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 a' b' q.2 j) (h₁.base x, z')) ∧
      (∀ (b : Bool) (z : ℂ × ℂ) (j : κ), z.1 ≠ 0 →
        AtlasInChart C₂.O (C₂.Q (h₁.base x) false b z) j → AtlasInChart C₂.O (C₂.Q (h₁.base x) true b (z.1⁻¹, z.2)) j →
        C₂.tau (h₁.base x) false b z j = C₂.tau (h₁.base x) true b (z.1⁻¹, z.2) j) ∧
      (∀ (a : Bool) (z : ℂ × ℂ) (j : κ), z.2 ≠ 0 →
        AtlasInChart C₂.O (C₂.Q (h₁.base x) a false z) j → AtlasInChart C₂.O (C₂.Q (h₁.base x) a true (z.1, z.2⁻¹)) j →
        C₂.tau (h₁.base x) a false z j = C₂.tau (h₁.base x) a true (z.1, z.2⁻¹) j) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j1 j2 : κ),
        AtlasInChart C₂.O (C₂.Q (h₁.base x) ab1 ab2 z) j1 → AtlasInChart C₂.O (C₂.Q (h₁.base x) ab1 ab2 z) j2 →
        C₂.tau (h₁.base x) ab1 ab2 z j2 = (C₂.c j1 j2 (atlasCoord C₂.phi (C₂.Q (h₁.base x) ab1 ab2 z) j1))⁻¹ * C₂.tau (h₁.base x) ab1 ab2 z j1 +
          C₂.a j1 j2 (atlasCoord C₂.phi (C₂.Q (h₁.base x) ab1 ab2 z) j1)) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : κ), AtlasInChart C₂.O (C₂.Q (h₁.base x) ab1 ab2 z) j →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q y.1 ab1 ab2 y.2) j) (h₁.base x, z) (v, w) = 0 →
          (v, w) ≠ 0 →
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C₂.tau y.1 ab1 ab2 y.2 j) (h₁.base x, z) (v, w) ≠ 0) ∧
      (∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        let a' := (r₁ ab1 z.1).1; let b' := (r₂ ab2 z.2).1; let z' := ((r₁ ab1 z.1).2, (r₂ ab2 z.2).2)
        AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h₁.Vsrc h₁.f (C₁.Q x ab1 ab2 z) (C₂.Q (h₁.base x) a' b' z') ∧
        ∀ (i : ι) (j : κ), AtlasInChart C₁.O (C₁.Q x ab1 ab2 z) i →
          let y := atlasCoord C₁.phi (C₁.Q x ab1 ab2 z) i
          y ∈ h₁.Vsrc i → AtlasInChart C₂.O (h₁.f (i, y)) j →
          AtlasInChart C₂.O (C₂.Q (h₁.base x) a' b' z') j →
          C₂.tau (h₁.base x) a' b' z' j = (h₁.unit i j y)⁻¹ * C₁.tau x ab1 ab2 z i + h₁.shift i j y) ∧
      (∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        let a' := (r₁ ab1 z.1).1; let b' := (r₂ ab2 z.2).1; let z' := ((r₁ ab1 z.1).2, (r₂ ab2 z.2).2)
        AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h₂.Vsrc h₂.f (C₁.Q x ab1 ab2 z) (C₂.Q (h₂.base x) a' b' z') ∧
        ∀ (i : ι) (j : κ), AtlasInChart C₁.O (C₁.Q x ab1 ab2 z) i →
          let y := atlasCoord C₁.phi (C₁.Q x ab1 ab2 z) i
          y ∈ h₂.Vsrc i → AtlasInChart C₂.O (h₂.f (i, y)) j →
          AtlasInChart C₂.O (C₂.Q (h₂.base x) a' b' z') j →
          C₂.tau (h₂.base x) a' b' z' j = (h₂.unit i j y)⁻¹ * C₁.tau x ab1 ab2 z i + h₂.shift i j y) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι) (j : κ) (μ : ℂ),
        AtlasInChart C₁.O (C₁.Q x a b z) i →
        let y := atlasCoord C₁.phi (C₁.Q x a b z) i
        y ∈ h₁.Vsrc i → AtlasInChart C₂.O (h₁.f (i, y)) j →
        (∀ v, C₂.alpha j (atlasCoord C₂.phi (h₁.f (i, y)) j)
          (fderiv ℂ (fun u => atlasCoord C₂.phi (h₁.f (i, u)) j) y v) = μ * C₁.alpha i y v) →
        ∀ (a' b' : Bool) (w : ℂ × ℂ), AtlasSame C₂.O C₂.phi (h₁.f (i, y)) (C₂.Q (h₁.base x) a' b' w) →
          AtlasInChart C₂.O (C₂.Q (h₁.base x) a' b' w) j →
          ∀ v : MPt, skyKod C₂.phi C₂.alpha C₂.Q (h₁.base x) (fderiv ℂ h₁.base x v) a' b' w j =
            μ * skyKod C₁.phi C₁.alpha C₁.Q x v a b z i) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι) (j : κ) (μ : ℂ),
        AtlasInChart C₁.O (C₁.Q x a b z) i →
        let y := atlasCoord C₁.phi (C₁.Q x a b z) i
        y ∈ h₂.Vsrc i → AtlasInChart C₂.O (h₂.f (i, y)) j →
        (∀ v, C₂.alpha j (atlasCoord C₂.phi (h₂.f (i, y)) j)
          (fderiv ℂ (fun u => atlasCoord C₂.phi (h₂.f (i, u)) j) y v) = μ * C₁.alpha i y v) →
        ∀ (a' b' : Bool) (w : ℂ × ℂ), AtlasSame C₂.O C₂.phi (h₂.f (i, y)) (C₂.Q (h₂.base x) a' b' w) →
          AtlasInChart C₂.O (C₂.Q (h₂.base x) a' b' w) j →
          ∀ v : MPt, skyKod C₂.phi C₂.alpha C₂.Q (h₂.base x) (fderiv ℂ h₂.base x v) a' b' w j =
            μ * skyKod C₁.phi C₁.alpha C₁.Q x v a b z i) := by
    filter_upwards [hBaseEq, hBaseEq.eventually_nhds.mono fun _ h => Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) h, hSurjB1,
      hChart ι C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q hObj₁.1,
      hObj₁.1.2.2.2, hB1T.eventually hObj₂.1.2.2.2, hObj₁.2.2.2.2.1, hB1T.eventually hObj₂.2.2.2.2.1,
      hSky1, hSky2, hKod1, hKod2] with x h1 h2 hSur hCh h3 h4 h5 h6 h7 h8 h9 h10
    exact ⟨⟨h1, h2, hSur, hCh⟩, h3, h4, h5.2.2.2.1, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2, h7, h8, h9, h10⟩
  obtain ⟨Wx, hWxSub, hWxOpen, h0Wx⟩ := _root_.mem_nhds_iff.mp hGoodX
  -- Build open central-sky neighborhood `W` whose every point lies on a sky `C₁.Q x` with `x ∈ Wx` AND in both `h₁.Vsrc` and `h₂.Vsrc`!
  have hSubm : ∀ q : Bool × Bool × (ℂ × ℂ), ∃ (i₀ : ι) (y₀ : Fin 5 → ℂ) (r : ℝ), 0 < r ∧
      AtlasInChart C₁.O (C₁.Q 0 q.1 q.2.1 q.2.2) i₀ ∧ y₀ = atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) i₀ ∧
      ∀ y ∈ Metric.ball y₀ r, y ∈ h₁.Vsrc i₀ ∧ AtlasIn C₁.O C₁.phi h₂.Vsrc (i₀, y) ∧
        ∃ x ∈ Wx, ∃ z : ℂ × ℂ, AtlasInChart C₁.O (C₁.Q x q.1 q.2.1 z) i₀ ∧
          atlasCoord C₁.phi (C₁.Q x q.1 q.2.1 z) i₀ = y := by
    intro q
    obtain ⟨⟨i₀, y₀⟩, hp₁S, hy₀V1⟩ := hV1.2 (C₁.Q 0 q.1 q.2.1 q.2.2) ⟨q.1, q.2.1, q.2.2, rfl⟩
    obtain ⟨⟨i₂, y₂⟩, hp₂S, hy₂V2⟩ := hV2.2 (C₁.Q 0 q.1 q.2.1 q.2.2) ⟨q.1, q.2.1, q.2.2, rfl⟩
    have hSame12 := ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp₁S) hp₂S
    obtain ⟨_, _, e₁, he₁Src, he₁Eq, _, he₁SymmC2, _⟩ :=
      (hBridge.2.1 ι C₁ hObj₁.1 hObj₁.2.2.2.2.1).self_of_nhds q.1 q.2.1 q.2.2 i₀ hp₁S.1
    let tau₀ := C₁.tau 0 q.1 q.2.1 q.2.2 i₀
    have hp₁Eq : atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) i₀ = y₀ := hp₁S.2
    have he₁0 : e₁ (0, q.2.2) = (y₀, tau₀) := by rw [he₁Eq]; exact Prod.ext hp₁Eq rfl
    have he₁Tgt : (y₀, tau₀) ∈ e₁.target := by rw [← he₁0]; exact e₁.map_source he₁Src
    have he₁Symm0 : e₁.symm (y₀, tau₀) = (0, q.2.2) := by rw [← he₁0]; exact e₁.left_inv he₁Src
    have he₁SymmC2' : ContDiffAt ℂ 2 e₁.symm (y₀, tau₀) := by
      change ContDiffAt ℂ 2 e₁.symm (atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) i₀, tau₀) at he₁SymmC2
      rwa [hp₁Eq] at he₁SymmC2
    have hT_e : Tendsto (fun y => e₁.symm (y, tau₀)) (𝓝 y₀) (𝓝 ((0 : MPt), q.2.2)) := by
      rw [← he₁Symm0]
      exact (ContinuousAt.comp (g := e₁.symm) (f := fun y : Fin 5 → ℂ => (y, tau₀))
        he₁SymmC2'.continuousAt (continuousAt_id.prodMk continuousAt_const)).tendsto
    have hO12 := (hA₁.2.1 i₀ i₂).1.mem_nhds hSame12.1
    have hφ12C : ContinuousAt (C₁.phi i₀ i₂) y₀ := ((hA₁.2.2.2.1 i₀ i₂ y₀ hSame12.1).differentiableAt hO12).continuousAt
    have hEvY : ∀ᶠ y in 𝓝 y₀, y ∈ h₁.Vsrc i₀ ∧ AtlasInChart C₁.O (i₀, y) i₂ ∧ C₁.phi i₀ i₂ y ∈ h₂.Vsrc i₂ ∧
        (y, tau₀) ∈ e₁.target ∧ (e₁.symm (y, tau₀)).1 ∈ Wx ∧
        AtlasInChart C₁.O (C₁.Q (e₁.symm (y, tau₀)).1 q.1 q.2.1 (e₁.symm (y, tau₀)).2) i₀ := by
      filter_upwards [(hV1.1 i₀).1.mem_nhds hy₀V1, hO12,
        hφ12C.tendsto.eventually (by rw [hSame12.2]; exact (hV2.1 i₂).1.mem_nhds hy₂V2),
        (continuousAt_id.prodMk continuousAt_const).tendsto.eventually (e₁.open_target.mem_nhds he₁Tgt),
        (continuousAt_fst.tendsto.comp hT_e).eventually (hWxOpen.mem_nhds h0Wx),
        hT_e.eventually ((hChart ι C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q hObj₁.1).self_of_nhds q.1 q.2.1 q.2.2 i₀ hp₁S.1).1]
        with y h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hEvY
    refine ⟨i₀, y₀, r, hr, hp₁S.1, hp₁S.2.symm, fun y hy => ?_⟩
    have hY := hBall hy
    have hRinv := e₁.right_inv hY.2.2.2.1; rw [he₁Eq] at hRinv
    exact ⟨hY.1, ⟨(i₂, C₁.phi i₀ i₂ y), ⟨hY.2.1, rfl⟩, hY.2.2.1⟩,
      (e₁.symm (y, tau₀)).1, hY.2.2.2.2.1, (e₁.symm (y, tau₀)).2, hY.2.2.2.2.2, congrArg Prod.fst hRinv⟩
  choose iOf yOf rOf hrOf using hSubm
  let W : ι → Set (Fin 5 → ℂ) := fun i =>
    {y | y ∈ C₁.U i ∧ ∃ q : Bool × Bool × (ℂ × ℂ),
      AtlasInChart C₁.O (i, y) (iOf q) ∧ C₁.phi i (iOf q) y ∈ Metric.ball (yOf q) (rOf q)}
  have hWOpen : ∀ i, IsOpen (W i) := by
    intro i; rw [isOpen_iff_mem_nhds]; intro y ⟨hyU, q, hiq, hMem⟩
    have hO := (hA₁.2.1 i (iOf q)).1.mem_nhds hiq
    have hC : ContinuousAt (C₁.phi i (iOf q)) y := ((hA₁.2.2.2.1 i (iOf q) y hiq).differentiableAt hO).continuousAt
    filter_upwards [(hA₁.1 i).mem_nhds hyU, hO, hC.tendsto.eventually (Metric.isOpen_ball.mem_nhds hMem)]
      with u h1 h2 h3; exact ⟨h1, q, h2, h3⟩
  have hWNbhd : IsAtlasNbhd C₁.U C₁.O C₁.phi W {p | ∃ a b z, p = C₁.Q 0 a b z} := by
    refine ⟨fun i => ⟨hWOpen i, fun _ hy => hy.1⟩, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    let q : Bool × Bool × (ℂ × ℂ) := (a, b, z)
    have hq := hrOf q
    have hyU : yOf q ∈ C₁.U (iOf q) := (hV1.1 (iOf q)).2 (hq.2.2.2 (yOf q) (Metric.mem_ball_self hq.1)).1
    refine ⟨(iOf q, yOf q), ⟨hq.2.1, hq.2.2.1.symm⟩, hyU, q,
      by change yOf q ∈ C₁.O (iOf q) (iOf q); rw [(hA₁.2.2.1 (iOf q)).1]; exact hyU,
      by rw [(hA₁.2.2.1 (iOf q)).2 _ hyU]; exact Metric.mem_ball_self hq.1⟩
  have hWProp : ∀ p : ι × (Fin 5 → ℂ), AtlasIn C₁.O C₁.phi W p →
      AtlasIn C₁.O C₁.phi h₁.Vsrc p ∧ AtlasIn C₁.O C₁.phi h₂.Vsrc p ∧
      ∃ x ∈ Wx, ∃ (a b : Bool) (z : ℂ × ℂ), AtlasSame C₁.O C₁.phi p (C₁.Q x a b z) := by
    rintro p ⟨⟨i, y⟩, hpS, _, q, hiq, hMem⟩
    have hY := (hrOf q).2.2.2 _ hMem
    have hSp0 : AtlasSame C₁.O C₁.phi p (iOf q, C₁.phi i (iOf q) y) := ar_atlasSame_trans hA₁ hpS ⟨hiq, rfl⟩
    obtain ⟨r₂, hr₂S, hr₂V2⟩ := hY.2.1
    obtain ⟨x, hxW, z, hiX, hyX⟩ := hY.2.2
    exact ⟨⟨(iOf q, C₁.phi i (iOf q) y), hSp0, hY.1⟩, ⟨r₂, ar_atlasSame_trans hA₁ hSp0 hr₂S, hr₂V2⟩,
      x, hxW, q.1, q.2.1, z, ar_atlasSame_trans hA₁ hSp0
        (ar_atlasSame_symm hA₁ (⟨hiX, hyX⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x q.1 q.2.1 z) (iOf q, C₁.phi i (iOf q) y)))⟩
  -- Key: on `W`, `h₁.f` and `h₂.f` agree (same atlas point in `C₂`)!
  have hfEqOnW : ∀ (p₁ p₂ : ι × (Fin 5 → ℂ)), p₁.2 ∈ h₁.Vsrc p₁.1 → p₂.2 ∈ h₂.Vsrc p₂.1 →
      AtlasIn C₁.O C₁.phi W p₁ → AtlasSame C₁.O C₁.phi p₁ p₂ →
      AtlasSame C₂.O C₂.phi (h₁.f p₁) (h₂.f p₂) := by
    intro p₁ p₂ hp₁V hp₂V hp₁W hS12
    obtain ⟨_, _, x, hxW, a, b, z, hSameQ⟩ := hWProp p₁ hp₁W
    have hX := hWxSub hxW
    have hBaseX : h₁.base x = h₂.base x := hX.1.1
    have hFDX : fderiv ℂ h₁.base x = fderiv ℂ h₂.base x := hX.1.2.1
    have hSurX : Function.Surjective (fderiv ℂ h₁.base x) := hX.1.2.2.1
    have hChX := hX.1.2.2.2
    obtain ⟨r₁, r₂, hr1⟩ := hX.2.2.2.2.2.2.2.2.2.1
    obtain ⟨s₁, s₂, hr2⟩ := hX.2.2.2.2.2.2.2.2.2.2.1
    let a1' := (r₁ a z.1).1; let b1' := (r₂ b z.2).1; let z1' := ((r₁ a z.1).2, (r₂ b z.2).2)
    let a2' := (s₁ a z.1).1; let b2' := (s₂ b z.2).1; let z2' := ((s₁ a z.1).2, (s₂ b z.2).2)
    have hIm1 : AtlasSame C₂.O C₂.phi (h₁.f p₁) (C₂.Q (h₁.base x) a1' b1' z1') := by
      obtain ⟨r, hrS, hrV, hfr⟩ := (hr1 a b z).1
      exact ar_atlasSame_trans hA₂ (hf1.1 p₁ r hp₁V hrV (ar_atlasSame_trans hA₁ hSameQ hrS)) hfr
    have hIm2 : AtlasSame C₂.O C₂.phi (h₂.f p₂) (C₂.Q (h₁.base x) a2' b2' z2') := by
      obtain ⟨r, hrS, hrV, hfr⟩ := (hr2 a b z).1
      rw [← hBaseX] at hfr
      exact ar_atlasSame_trans hA₂ (hf2.1 p₂ r hp₂V hrV (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hS12) (ar_atlasSame_trans hA₁ hSameQ hrS))) hfr
    obtain ⟨j₁, hj₁⟩ := hf1.2 p₁ hp₁V
    obtain ⟨j₂, hj₂⟩ := hf2.2 p₂ hp₂V
    have hj₁Q := (ar_atlasInChart_of_same hA₂ hIm1 hj₁.1.self_of_nhds).1
    have hj₂Q := (ar_atlasInChart_of_same hA₂ hIm2 hj₂.1.self_of_nhds).1
    have hQ1S := ar_atlasSame_symm hA₁ hSameQ
    have hQ2S := ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hSameQ) hS12
    have hQ1Eq : atlasCoord C₁.phi (C₁.Q x a b z) p₁.1 = p₁.2 := hQ1S.2
    have hQ2Eq : atlasCoord C₁.phi (C₁.Q x a b z) p₂.1 = p₂.2 := hQ2S.2
    have hK1 := hX.2.2.2.2.2.2.2.2.2.2.2.1 a b z p₁.1 j₁ (h₁.unit p₁.1 j₁ p₁.2) hQ1S.1
      (by rw [hQ1Eq]; exact hp₁V) (by rw [hQ1Eq]; exact hj₁.1.self_of_nhds)
      (by rw [hQ1Eq]; exact (hConH1 p₁.1 p₁.2 j₁ hp₁V hj₁.1.self_of_nhds).2) a1' b1' z1'
      (by rw [hQ1Eq]; exact hIm1) hj₁Q
    have hK2 := hX.2.2.2.2.2.2.2.2.2.2.2.2 a b z p₂.1 j₂ (h₂.unit p₂.1 j₂ p₂.2) hQ2S.1
      (by rw [hQ2Eq]; exact hp₂V) (by rw [hQ2Eq]; exact hj₂.1.self_of_nhds)
      (by rw [hQ2Eq]; exact (hConH2 p₂.1 p₂.2 j₂ hp₂V hj₂.1.self_of_nhds).2) a2' b2' z2'
      (by rw [hQ2Eq, ← hBaseX]; exact hIm2) (by rw [← hBaseX]; exact hj₂Q)
    rw [← hBaseX, ← hFDX] at hK2
    have hSky1Ch : ∀ v : MPt, skyKod C₁.phi C₁.alpha C₁.Q x v a b z p₂.1 =
        C₁.c p₁.1 p₂.1 p₁.2 * skyKod C₁.phi C₁.alpha C₁.Q x v a b z p₁.1 := by
      intro v
      have hInj : DifferentiableAt ℂ (fun u : MPt => (u, z)) x := (hasFDerivAt_prodMk_left x z).differentiableAt
      have hCh1 := hChX a b z p₁.1 hQ1S.1
      have hCh2 := hChX a b z p₂.1 hQ2S.1
      have hq1D : DifferentiableAt ℂ (fun u => atlasCoord C₁.phi (C₁.Q u a b z) p₁.1) x := by
        simpa only [Function.comp_def] using (hCh1.2.differentiableAt (by decide)).comp x hInj
      have hφD : DifferentiableAt ℂ (C₁.phi p₁.1 p₂.1) p₁.2 :=
        (hA₁.2.2.2.1 p₁.1 p₂.1 p₁.2 hS12.1).differentiableAt ((hA₁.2.1 p₁.1 p₂.1).1.mem_nhds hS12.1)
      have hEv : (fun u => atlasCoord C₁.phi (C₁.Q u a b z) p₂.1) =ᶠ[𝓝 x]
          fun u => C₁.phi p₁.1 p₂.1 (atlasCoord C₁.phi (C₁.Q u a b z) p₁.1) := by
        filter_upwards [hInj.continuousAt.tendsto.eventually hCh1.1, hInj.continuousAt.tendsto.eventually hCh2.1]
          with u h1 h2
        exact (ar_atlasCoord_overlap hA₁ h1 h2).2.symm
      have hFD : HasFDerivAt (fun u => C₁.phi p₁.1 p₂.1 (atlasCoord C₁.phi (C₁.Q u a b z) p₁.1))
          ((fderiv ℂ (C₁.phi p₁.1 p₂.1) p₁.2).comp (fderiv ℂ (fun u => atlasCoord C₁.phi (C₁.Q u a b z) p₁.1) x)) x := by
        have h1 : HasFDerivAt (C₁.phi p₁.1 p₂.1) (fderiv ℂ (C₁.phi p₁.1 p₂.1) p₁.2) (atlasCoord C₁.phi (C₁.Q x a b z) p₁.1) := by
          rw [hQ1Eq]; exact hφD.hasFDerivAt
        simpa only [Function.comp_def] using h1.comp x hq1D.hasFDerivAt
      unfold skyKod
      rw [hEv.fderiv_eq, hFD.fderiv, ContinuousLinearMap.comp_apply, hQ2Eq, ← hS12.2,
        hCon₁.2.2.2.2 p₁.1 p₂.1 p₁.2 hS12.1, hQ1Eq]
    let μ : ℂ := h₁.unit p₁.1 j₁ p₁.2 * (h₂.unit p₂.1 j₂ p₂.2 * C₁.c p₁.1 p₂.1 p₁.2)⁻¹
    have hμEq : ∀ v : MPt, skyKod C₂.phi C₂.alpha C₂.Q (h₁.base x) v a1' b1' z1' j₁ =
        μ * skyKod C₂.phi C₂.alpha C₂.Q (h₁.base x) v a2' b2' z2' j₂ := by
      intro v
      obtain ⟨u, rfl⟩ := hSurX v
      rw [hK1 u, hK2 u, hSky1Ch u]
      have hNz1 : h₂.unit p₂.1 j₂ p₂.2 ≠ 0 := (hConH2 p₂.1 p₂.2 j₂ hp₂V hj₂.1.self_of_nhds).1
      have hNz2 : C₁.c p₁.1 p₂.1 p₁.2 ≠ 0 := ar_c_ne_zero hA₁ hCon₁.1 hS12.1
      dsimp only [μ]
      field_simp
    have hSameQ2 := hKodInj κ C₂.O C₂.phi C₂.alpha C₂.c C₂.Q (h₁.base x) hX.2.2.1
      a1' b1' z1' a2' b2' z2' j₁ j₂ hj₁Q hj₂Q μ hμEq
    exact ar_atlasSame_trans hA₂ hIm1 (ar_atlasSame_trans hA₂ hSameQ2 (ar_atlasSame_symm hA₂ hIm2))
  refine ⟨hBaseEq, W, hWNbhd, fun p hp => ⟨(hWProp p hp).1, (hWProp p hp).2.1⟩, ?_, ?_⟩
  · intro p q hpW
    constructor
    · rintro ⟨p₁, hp₁S, hp₁V1, hfp₁⟩
      have hp₁W : AtlasIn C₁.O C₁.phi W p₁ := by
        obtain ⟨r, hrS, hrW⟩ := hpW; exact ⟨r, ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp₁S) hrS, hrW⟩
      obtain ⟨p₂, hp₂S, hp₂V2⟩ := (hWProp p₁ hp₁W).2.1
      have hSameF := hfEqOnW p₁ p₂ hp₁V1 hp₂V2 hp₁W hp₂S
      exact ⟨p₂, ar_atlasSame_trans hA₁ hp₁S hp₂S, hp₂V2, ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hSameF) hfp₁⟩
    · rintro ⟨p₂, hp₂S, hp₂V2, hfp₂⟩
      have hp₂W : AtlasIn C₁.O C₁.phi W p₂ := by
        obtain ⟨r, hrS, hrW⟩ := hpW; exact ⟨r, ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp₂S) hrS, hrW⟩
      obtain ⟨p₁, hp₁S, hp₁V1⟩ := (hWProp p₂ hp₂W).1
      have hp₁W : AtlasIn C₁.O C₁.phi W p₁ := by
        obtain ⟨r, hrS, hrW⟩ := hp₂W; exact ⟨r, ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp₁S) hrS, hrW⟩
      have hSameF := hfEqOnW p₁ p₂ hp₁V1 hp₂V2 hp₁W (ar_atlasSame_symm hA₁ hp₁S)
      exact ⟨p₁, ar_atlasSame_trans hA₁ hp₂S hp₁S, hp₁V1, ar_atlasSame_trans hA₂ hSameF hfp₂⟩
  · intro i i₂ j y y₂ hyV1 hy₂V2 hyW hS12 hj1 hj2
    -- First `h₂.unit i₂ j y₂ * C₁.c i i₂ y = h₁.unit i j y` by differentiating `h₁.f (i, u) = h₂.f (i₂, C₁.phi i i₂ u)` near `y`!
    have hUnitEq : h₂.unit i₂ j y₂ * C₁.c i i₂ y = h₁.unit i j y := by
      have hφD : DifferentiableAt ℂ (C₁.phi i i₂) y :=
        (hA₁.2.2.2.1 i i₂ y hS12.1).differentiableAt ((hA₁.2.1 i i₂).1.mem_nhds hS12.1)
      have hF1 := ar_atlasMap_inChart hA₂ (hf1.2 (i, y) hyV1) hj1
      have hF2 := ar_atlasMap_inChart hA₂ (hf2.2 (i₂, y₂) hy₂V2) hj2
      have hS12Eq : C₁.phi i i₂ y = y₂ := hS12.2
      have hT : Tendsto (C₁.phi i i₂) (𝓝 y) (𝓝 y₂) := by rw [← hS12Eq]; exact hφD.continuousAt.tendsto
      obtain ⟨⟨iw, yw⟩, hpwS, hywW⟩ := hyW
      have hOw := (hA₁.2.1 i iw).1.mem_nhds hpwS.1
      have hφwC : ContinuousAt (C₁.phi i iw) y := ((hA₁.2.2.2.1 i iw y hpwS.1).differentiableAt hOw).continuousAt
      have hEvEq : (fun u => atlasCoord C₂.phi (h₂.f (i₂, C₁.phi i i₂ u)) j) =ᶠ[𝓝 y]
          fun u => atlasCoord C₂.phi (h₁.f (i, u)) j := by
        filter_upwards [(hV1.1 i).1.mem_nhds hyV1, (hA₁.2.1 i i₂).1.mem_nhds hS12.1,
          hT.eventually ((hV2.1 i₂).1.mem_nhds hy₂V2), hF1.1, hT.eventually hF2.1,
          hOw, hφwC.tendsto.eventually (by rw [hpwS.2]; exact (hWOpen iw).mem_nhds hywW)]
          with u h1 h2 h3 h4 h5 h6 h7
        have hSameF := hfEqOnW (i, u) (i₂, C₁.phi i i₂ u) h1 h3 ⟨(iw, C₁.phi i iw u), ⟨h6, rfl⟩, h7⟩ ⟨h2, rfl⟩
        exact (ar_atlasInChart_of_same hA₂ hSameF h4).2
      have hLHS : HasFDerivAt (fun u => atlasCoord C₂.phi (h₂.f (i₂, C₁.phi i i₂ u)) j)
          ((fderiv ℂ (fun u => atlasCoord C₂.phi (h₂.f (i₂, u)) j) y₂).comp (fderiv ℂ (C₁.phi i i₂) y)) y := by
        have h1 : HasFDerivAt (fun u => atlasCoord C₂.phi (h₂.f (i₂, u)) j)
            (fderiv ℂ (fun u => atlasCoord C₂.phi (h₂.f (i₂, u)) j) y₂) (C₁.phi i i₂ y) := by
          rw [hS12.2]; exact hF2.2.hasFDerivAt
        simpa only [Function.comp_def] using h1.comp y hφD.hasFDerivAt
      have hEqD := (hLHS.congr_of_eventuallyEq hEvEq.symm).unique hF1.2.hasFDerivAt
      have hαNe : C₁.alpha i y ≠ 0 := hCon₁.2.2.1 i y ((hV1.1 i).2 hyV1)
      obtain ⟨v, hv⟩ : ∃ v : Fin 5 → ℂ, C₁.alpha i y v ≠ 0 := by
        by_contra! h0; exact hαNe (ContinuousLinearMap.ext fun v => h0 v)
      have hSameF0 := hfEqOnW (i, y) (i₂, y₂) hyV1 hy₂V2 ⟨(iw, yw), hpwS, hywW⟩ hS12
      have hjEq : atlasCoord C₂.phi (h₂.f (i₂, y₂)) j = atlasCoord C₂.phi (h₁.f (i, y)) j :=
        (ar_atlasInChart_of_same hA₂ hSameF0 hj1).2
      have hApp := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => C₂.alpha j (atlasCoord C₂.phi (h₁.f (i, y)) j) (L v)) hEqD
      simp only [ContinuousLinearMap.comp_apply] at hApp
      have hL1 : C₂.alpha j (atlasCoord C₂.phi (h₁.f (i, y)) j)
          (fderiv ℂ (fun u => atlasCoord C₂.phi (h₂.f (i₂, u)) j) y₂ (fderiv ℂ (C₁.phi i i₂) y v)) =
          h₂.unit i₂ j y₂ * C₁.alpha i₂ y₂ (fderiv ℂ (C₁.phi i i₂) y v) := by
        rw [← hjEq]; exact (hConH2 i₂ y₂ j hy₂V2 hj2).2 _
      have hL2 : C₁.alpha i₂ y₂ (fderiv ℂ (C₁.phi i i₂) y v) = C₁.c i i₂ y * C₁.alpha i y v := by
        rw [← hS12Eq]; exact hCon₁.2.2.2.2 i i₂ y hS12.1 v
      have hR1 : C₂.alpha j (atlasCoord C₂.phi (h₁.f (i, y)) j)
          (fderiv ℂ (fun u => atlasCoord C₂.phi (h₁.f (i, u)) j) y v) =
          h₁.unit i j y * C₁.alpha i y v := (hConH1 i y j hyV1 hj1).2 v
      rw [hL1, hL2, hR1] at hApp
      have hMul : (h₂.unit i₂ j y₂ * C₁.c i i₂ y) * C₁.alpha i y v = h₁.unit i j y * C₁.alpha i y v := by
        linear_combination hApp
      exact mul_right_cancel₀ hv hMul
    refine ⟨hUnitEq, ?_⟩
    -- Second: `(h₂.unit i₂ j y₂)⁻¹ * C₁.a i i₂ y + h₂.shift i₂ j y₂ = h₁.shift i j y` via witness sky `x ∈ Wx`!
    obtain ⟨_, _, x, hxW, a, b, z, hSameQ⟩ := hWProp (i, y) hyW
    have hX := hWxSub hxW
    have hBaseX : h₁.base x = h₂.base x := hX.1.1
    obtain ⟨r₁, r₂, hr1⟩ := hX.2.2.2.2.2.2.2.2.2.1
    obtain ⟨s₁, s₂, hr2⟩ := hX.2.2.2.2.2.2.2.2.2.2.1
    let a1' := (r₁ a z.1).1; let b1' := (r₂ b z.2).1; let z1' := ((r₁ a z.1).2, (r₂ b z.2).2)
    let a2' := (s₁ a z.1).1; let b2' := (s₂ b z.2).1; let z2' := ((s₁ a z.1).2, (s₂ b z.2).2)
    have hQ1S := ar_atlasSame_symm hA₁ hSameQ
    have hQ2S := ar_atlasSame_trans hA₁ hQ1S hS12
    have hQ1Eq : atlasCoord C₁.phi (C₁.Q x a b z) i = y := hQ1S.2
    have hQ2Eq : atlasCoord C₁.phi (C₁.Q x a b z) i₂ = y₂ := hQ2S.2
    have hIm1 : AtlasSame C₂.O C₂.phi (h₁.f (i, y)) (C₂.Q (h₁.base x) a1' b1' z1') := by
      obtain ⟨r, hrS, hrV, hfr⟩ := (hr1 a b z).1
      exact ar_atlasSame_trans hA₂ (hf1.1 (i, y) r hyV1 hrV (ar_atlasSame_trans hA₁ hSameQ hrS)) hfr
    have hIm2 : AtlasSame C₂.O C₂.phi (h₂.f (i₂, y₂)) (C₂.Q (h₁.base x) a2' b2' z2') := by
      obtain ⟨r, hrS, hrV, hfr⟩ := (hr2 a b z).1
      rw [← hBaseX] at hfr
      exact ar_atlasSame_trans hA₂ (hf2.1 (i₂, y₂) r hy₂V2 hrV (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hS12) (ar_atlasSame_trans hA₁ hSameQ hrS))) hfr
    have hjQ1 := (ar_atlasInChart_of_same hA₂ hIm1 hj1).1
    have hjQ2 := (ar_atlasInChart_of_same hA₂ hIm2 hj2).1
    have hTau1 := (hr1 a b z).2 i j hQ1S.1 (by rw [hQ1Eq]; exact hyV1) (by rw [hQ1Eq]; exact hj1) hjQ1
    have hTau2 := (hr2 a b z).2 i₂ j hQ2S.1 (by rw [hQ2Eq]; exact hy₂V2) (by rw [hQ2Eq]; exact hj2) (by rw [← hBaseX]; exact hjQ2)
    rw [hQ1Eq] at hTau1
    rw [hQ2Eq, ← hBaseX] at hTau2
    have hSameQ2 := ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hIm1)
      (ar_atlasSame_trans hA₂ (hfEqOnW (i, y) (i₂, y₂) hyV1 hy₂V2 hyW hS12) hIm2)
    have hp1p1 := hX.2.2.1.2.1.1 _ _ _ _ _ _ hSameQ2
    have hTau2Eq := ar_p1p1_tau_eq hA₂ hX.2.2.1
      ⟨hX.2.2.2.2.1, hX.2.2.2.2.2.1, hX.2.2.2.2.2.2.1, hX.2.2.2.2.2.2.2.1, hX.2.2.2.2.2.2.2.2.1⟩
      hp1p1 hjQ1 hjQ2
    have hTau1tr := hX.2.2.2.1 a b z i i₂ hQ1S.1 hQ2S.1
    rw [hQ1Eq] at hTau1tr
    rw [hTau1tr] at hTau2
    rw [← hTau2Eq] at hTau2
    rw [← hUnitEq, mul_inv] at hTau1
    linear_combination hTau1 - hTau2

/-! ### 7. Clause 4: Equivalence Relation Properties of `CalibratedAffineComparisonGermEq` -/

private lemma ar_germ_eq_equiv
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂) :
    (∀ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C₁ C₂ h →
      CalibratedAffineComparisonGermEq C₁ C₂ h h) ∧
    (∀ h₁ h₂ : CalibratedAffineHom ι κ,
      IsCalibratedAffineComparison C₁ C₂ h₁ → IsCalibratedAffineComparison C₁ C₂ h₂ →
      CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂ → CalibratedAffineComparisonGermEq C₁ C₂ h₂ h₁) ∧
    (∀ h₁ h₂ h₃ : CalibratedAffineHom ι κ,
      IsCalibratedAffineComparison C₁ C₂ h₁ → IsCalibratedAffineComparison C₁ C₂ h₂ →
      IsCalibratedAffineComparison C₁ C₂ h₃ →
      CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂ →
      CalibratedAffineComparisonGermEq C₁ C₂ h₂ h₃ →
      CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₃) := by
  have hA₁ := hObj₁.1.1; have hA₂ := hObj₂.1.1
  have hLB₁ := hObj₁.1.2.1.1; have hLB₂ := hObj₂.1.2.1.1
  have hTor₁ := hObj₁.2.2.2.1; have hTor₂ := hObj₂.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro h hc
    refine ⟨EventuallyEq.rfl, h.Vsrc, hc.2.2.2.1, fun _ hp => ⟨hp, hp⟩, fun _ _ _ => Iff.rfl, ?_⟩
    intro i i₂ j y y₂ hy hy₂ _ hS hj hj₂
    have hc0 := hc.2.2.2.2.2.2.2.2.2.2.2.1 i i₂ j j y y₂ hy hy₂ hS hj hj₂
    have hy'U : atlasCoord C₂.phi (h.f (i, y)) j ∈ C₂.U j := (hA₂.2.1 j _).2 (hA₂.2.2.2.2.1 _ j hj)
    dsimp only at hc0
    rw [hLB₂.2.1 j _ hy'U, one_mul, inv_one, one_mul, hTor₂.2.1 j _ hy'U, add_zero] at hc0
    exact hc0
  · intro h₁ h₂ hc₁ hc₂ ⟨hBase, W, hWNbhd, hWin, hMap, hUS⟩
    refine ⟨hBase.symm, W, hWNbhd, fun p hp => (hWin p hp).symm, fun p q hp => (hMap p q hp).symm, ?_⟩
    intro i i₂ j y y₂ hyV2 hy₂V1 hyW hS12 hj2 hj1
    have hS21 := ar_atlasSame_symm hA₁ hS12
    have hy₂W : AtlasIn C₁.O C₁.phi W (i₂, y₂) := by
      obtain ⟨r, hrS, hrW⟩ := hyW; exact ⟨r, ar_atlasSame_trans hA₁ hS21 hrS, hrW⟩
    have h1 := hUS i₂ i j y₂ y hy₂V1 hyV2 hy₂W hS21 hj1 hj2
    have hS12Eq : C₁.phi i i₂ y = y₂ := hS12.2
    have hcInv : C₁.c i i₂ y * C₁.c i₂ i y₂ = 1 := by
      have h := hLB₁.2.2 i i₂ i y hS12.1 (by rw [hS12Eq]; exact hS21.1)
      rw [hLB₁.2.1 i y ((hc₂.2.2.2.1.1 i).2 hyV2), hS12Eq] at h
      rw [mul_comm]; exact h
    have huEq : h₁.unit i₂ j y₂ * C₁.c i i₂ y = h₂.unit i j y := by
      rw [← h1.1, mul_assoc, mul_comm (C₁.c i₂ i y₂), hcInv, mul_one]
    refine ⟨huEq, ?_⟩
    have hc21 : (C₁.c i₂ i y₂)⁻¹ = C₁.c i i₂ y := by
      have hc21Nz := ar_c_ne_zero hA₁ hLB₁ hS21.1
      calc (C₁.c i₂ i y₂)⁻¹ = (C₁.c i₂ i y₂)⁻¹ * 1 := (mul_one _).symm
        _ = (C₁.c i₂ i y₂)⁻¹ * (C₁.c i₂ i y₂ * C₁.c i i₂ y) := by rw [mul_comm (C₁.c i₂ i y₂), hcInv]
        _ = C₁.c i i₂ y := by rw [← mul_assoc, inv_mul_cancel₀ hc21Nz, one_mul]
    have ha0 : C₁.a i₂ i y₂ + C₁.c i i₂ y * C₁.a i i₂ y = 0 := by
      have h := hTor₁.2.2 i i₂ i y hS12.1 (by rw [hS12Eq]; exact hS21.1)
      rw [hTor₁.2.1 i y ((hc₂.2.2.2.1.1 i).2 hyV2), hS12Eq, hc21] at h
      exact h.symm
    have hA1 : (h₁.unit i₂ j y₂)⁻¹ * C₁.a i i₂ y = -((h₂.unit i j y)⁻¹ * C₁.a i₂ i y₂) := by
      rw [← huEq, mul_inv]
      have hAeq : C₁.a i₂ i y₂ = -(C₁.c i i₂ y * C₁.a i i₂ y) := by linear_combination ha0
      rw [hAeq]
      have hc12Nz := ar_c_ne_zero hA₁ hLB₁ hS12.1
      field_simp
    linear_combination hA1 - h1.2
  · intro h₁ h₂ h₃ hc₁ hc₂ hc₃ ⟨hB12, W12, hW12, hIn12, hM12, hUS12⟩ ⟨hB23, W23, hW23, hIn23, hM23, hUS23⟩
    let W : ι → Set (Fin 5 → ℂ) := fun i => {y | y ∈ W12 i ∧ AtlasIn C₁.O C₁.phi W23 (i, y)}
    have hWOpen : ∀ i, IsOpen (W i) := by
      intro i; rw [isOpen_iff_mem_nhds]; intro y ⟨hy1, ⟨i₂, y₂⟩, hS, hy₂⟩
      have hO := (hA₁.2.1 i i₂).1.mem_nhds hS.1
      have hC : ContinuousAt (C₁.phi i i₂) y := ((hA₁.2.2.2.1 i i₂ y hS.1).differentiableAt hO).continuousAt
      filter_upwards [(hW12.1 i).1.mem_nhds hy1, hO, hC.tendsto.eventually (by rw [hS.2]; exact (hW23.1 i₂).1.mem_nhds hy₂)]
        with u h1 h2 h3; exact ⟨h1, (i₂, C₁.phi i i₂ u), ⟨h2, rfl⟩, h3⟩
    have hWNbhd : IsAtlasNbhd C₁.U C₁.O C₁.phi W {p | ∃ a b z, p = C₁.Q 0 a b z} := by
      refine ⟨fun i => ⟨hWOpen i, fun _ hy => (hW12.1 i).2 hy.1⟩, ?_⟩
      rintro p ⟨a, b, z, rfl⟩
      obtain ⟨p₁, hp₁S, hp₁W⟩ := hW12.2 (C₁.Q 0 a b z) ⟨a, b, z, rfl⟩
      obtain ⟨p₂, hp₂S, hp₂W⟩ := hW23.2 (C₁.Q 0 a b z) ⟨a, b, z, rfl⟩
      exact ⟨p₁, hp₁S, hp₁W, p₂, ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp₁S) hp₂S, hp₂W⟩
    have hInBoth : ∀ p, AtlasIn C₁.O C₁.phi W p → AtlasIn C₁.O C₁.phi W12 p ∧ AtlasIn C₁.O C₁.phi W23 p := by
      rintro p ⟨r, hrS, hr1, s, hsS, hs2⟩
      exact ⟨⟨r, hrS, hr1⟩, ⟨s, ar_atlasSame_trans hA₁ hrS hsS, hs2⟩⟩
    refine ⟨hB12.trans hB23, W, hWNbhd,
      fun p hp => ⟨(hIn12 p (hInBoth p hp).1).1, (hIn23 p (hInBoth p hp).2).2⟩,
      fun p q hp => (hM12 p q (hInBoth p hp).1).trans (hM23 p q (hInBoth p hp).2), ?_⟩
    intro i i₃ j y y₃ hyV1 hy₃V3 hyW hS13 hj1 hj3
    obtain ⟨⟨i₂, y₂⟩, hS12, hy₂V2⟩ := (hIn12 (i, y) (hInBoth _ hyW).1).2
    have hS23 := ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hS12) hS13
    have hj2 : AtlasInChart C₂.O (h₂.f (i₂, y₂)) j := by
      have hMap1 : AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h₁.Vsrc h₁.f (i, y) (j, atlasCoord C₂.phi (h₁.f (i, y)) j) :=
        ⟨(i, y), ar_atlasSame_refl hA₁ ((hc₁.2.2.2.1.1 i).2 hyV1), hyV1, ⟨hj1, rfl⟩⟩
      obtain ⟨r, hrS, hrV2, hfr⟩ := (hM12 (i, y) _ (hInBoth _ hyW).1).mp hMap1
      have hSameF := ar_atlasSame_trans hA₂ (hc₂.2.2.2.2.2.1.1 (i₂, y₂) r hy₂V2 hrV2 (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hS12) hrS)) hfr
      exact hSameF.1
    have hy₂W23 : AtlasIn C₁.O C₁.phi W23 (i₂, y₂) := by
      obtain ⟨r, hrS, hrW⟩ := (hInBoth _ hyW).2; exact ⟨r, ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hS12) hrS, hrW⟩
    have h1 := hUS12 i i₂ j y y₂ hyV1 hy₂V2 (hInBoth _ hyW).1 hS12 hj1 hj2
    have h2 := hUS23 i₂ i₃ j y₂ y₃ hy₂V2 hy₃V3 hy₂W23 hS23 hj2 hj3
    have hS12Eq : C₁.phi i i₂ y = y₂ := hS12.2
    have hC1coc := hLB₁.2.2 i i₂ i₃ y hS12.1 (by rw [hS12Eq]; exact hS23.1)
    have hA1coc := hTor₁.2.2 i i₂ i₃ y hS12.1 (by rw [hS12Eq]; exact hS23.1)
    rw [hS12Eq] at hC1coc hA1coc
    refine ⟨?_, ?_⟩
    · rw [← hC1coc, ← mul_assoc, h2.1, h1.1]
    · rw [hA1coc, mul_add, ← mul_assoc, ← mul_inv, h2.1]; linear_combination h1.2 + h2.2


theorem S_5_7_affine_recognition_v1_v2
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hCanonLift : T_5_7_affine_canon_lift_v1)
    (hExists : T_4_2_b_ray_object_exists)
    (hRecog : T_4_3_ray_recognition)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    (hKodInj : T_4_3_projective_kodaira_injective)
    (hSegre : T_4_3_sky_segre_frame)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (hOsg : T_holo_osgood) :
    T_5_7_affine_recognition_v1 := by
  refine ⟨hCanonLift, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro Λ ι C hObj
    exact ar_id_comparison hObj
  · intro Λ ι κ μ C₁ C₂ C₃ hObj₁ hObj₂ hObj₃ h₁₂ h₂₃ hc₁₂ hc₂₃
    exact ar_comp_comparison hOsg hObj₁ hObj₂ hObj₃ hc₁₂ hc₂₃
  · intro Λ ι κ C₁ C₂ hObj₁ hObj₂ h₁₂ hc₁₂
    exact ar_inv_comparison hOsg hObj₁ hObj₂ hc₁₂
  · intro Λ ι κ C₁ C₂ hObj₁ hObj₂ g₁ g₂ hRec₁ hRec₂
    exact ⟨fun h hc => ar_comp_to_isometry hBridge hLift hChain hChart hSegre hObj₁ hObj₂ hRec₁ hRec₂ hc,
      fun F hIso => ar_isometry_to_comp hProj hCanonLift hExists hRecog hCalCard hOsg hObj₁ hObj₂ hRec₁ hRec₂ hIso,
      fun h₁ h₂ hc₁ hc₂ hBeq => ar_germ_uniqueness hBridge hLift hChain hChart hKodInj hObj₁ hObj₂ hc₁ hc₂ hBeq⟩
  · intro Λ ι κ C₁ C₂ hObj₁ hObj₂
    exact ar_germ_eq_equiv hObj₁ hObj₂

end ProjectiveTwistorEinsteinGerms.Cards

end
