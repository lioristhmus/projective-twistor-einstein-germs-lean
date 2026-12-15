module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_canon_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_canon_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_contact_scalars
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compared_kodaira_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Proof of `T_5_7_affine_canon_lift_v1`

Lifts canonical contact recognition (`T_5_7_affine_canon_contact_v1`) to a global calibrated affine
comparison over `id` via local submersion fiber integration and compact gluing over the central sky.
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


private lemma ar_open_angular_lift
    (hLift : T_4_3_incidence_angular_lift)
    (hChart : T_4_3_sky_coord_chart)
    {ι : Type} {C : CalibratedAffineTuple ι}
    (hSky : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    {a₀ b₀ : Bool} {z₀ : ℂ × ℂ} {i₀ : ι}
    (hi₀ : AtlasInChart C.O (C.Q 0 a₀ b₀ z₀) i₀) :
    let y₀ := atlasCoord C.phi (C.Q 0 a₀ b₀ z₀) i₀
    ∃ (L : MPt × (Fin 5 → ℂ) → ℂ × ℂ) (U_L : Set (MPt × (Fin 5 → ℂ))),
      IsOpen U_L ∧ ((0 : MPt), y₀) ∈ U_L ∧ L (0, y₀) = z₀ ∧
      DifferentiableOn ℂ L U_L ∧
      ∀ p ∈ U_L, (∃ a b z, AtlasSame C.O C.phi (C.Q p.1 a b z) (i₀, p.2)) →
        AtlasSame C.O C.phi (C.Q p.1 a₀ b₀ (L p)) (i₀, p.2) := by
  let y₀ := atlasCoord C.phi (C.Q 0 a₀ b₀ z₀) i₀
  obtain ⟨L₀, hL₀0, hL₀D, hL₀Loc⟩ :=
    (hLift ι C.U C.O C.phi C.alpha C.c C.Q hSky).self_of_nhds a₀ b₀ z₀ i₀ hi₀
  obtain ⟨hqChart, hqC2⟩ := (hChart ι C.U C.O C.phi C.alpha C.c C.Q hSky).self_of_nhds a₀ b₀ z₀ i₀ hi₀
  let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun p => atlasCoord C.phi (C.Q p.1 a₀ b₀ p.2) i₀
  have hq0 : q (0, z₀) = y₀ := rfl
  have hqDiff : DifferentiableAt ℂ q (0, z₀) := hqC2.differentiableAt (by decide)
  have hinjZ : Function.Injective (fderiv ℂ (fun z => q (0, z)) z₀) :=
    hSky.2.2.2.self_of_nhds.2.1.2 a₀ b₀ z₀ i₀ hi₀
  obtain ⟨π_lin, hπ_lin⟩ := LinearMap.exists_leftInverse_of_injective
    (fderiv ℂ (fun z => q (0, z)) z₀).toLinearMap (LinearMap.ker_eq_bot.mpr hinjZ)
  let π : (Fin 5 → ℂ) →L[ℂ] (ℂ × ℂ) := π_lin.toContinuousLinearMap
  have hπ : ∀ w, π (fderiv ℂ (fun z => q (0, z)) z₀ w) = w := fun w => LinearMap.congr_fun hπ_lin w
  let G : MPt × (ℂ × ℂ) → MPt × (ℂ × ℂ) := fun p => (p.1, π (q p))
  have hGC2 : ContDiffAt ℂ 2 G (0, z₀) :=
    (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).contDiff.contDiffAt.prodMk (π.contDiff.contDiffAt.comp (0, z₀) hqC2)
  let M : (MPt × (ℂ × ℂ)) →L[ℂ] (MPt × (ℂ × ℂ)) :=
    (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).prod (π.comp (fderiv ℂ q (0, z₀)))
  have hGd : HasFDerivAt G M (0, z₀) :=
    hasFDerivAt_fst.prodMk (π.hasFDerivAt.comp (0, z₀) hqDiff.hasFDerivAt)
  have hMinj : Function.Injective M := by
    intro u v huv
    have h0 : M (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h1 : (u - v).1 = 0 := congrArg Prod.fst h0
    have hslice : HasFDerivAt (fun z => q (0, z))
        ((fderiv ℂ q (0, z₀)).comp (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ))) z₀ := by
      simpa only [Function.comp_def] using hqDiff.hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right (𝕜 := ℂ) (0 : MPt) z₀)
    have h2 : (u - v).2 = 0 := by
      have hm2 : π (fderiv ℂ q (0, z₀) (0, (u - v).2)) = 0 := by
        have h := congrArg Prod.snd h0
        change π (fderiv ℂ q (0, z₀) (u - v)) = 0 at h
        rwa [show u - v = (0, (u - v).2) from Prod.ext h1 rfl] at h
      rw [← hπ (u - v).2, hslice.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      exact hm2
    exact sub_eq_zero.mp (Prod.ext h1 h2)
  let eL_lin : (MPt × (ℂ × ℂ)) ≃L[ℂ] (MPt × (ℂ × ℂ)) :=
    (LinearEquiv.ofBijective M.toLinearMap
      ⟨hMinj, LinearMap.injective_iff_surjective.mp hMinj⟩).toContinuousLinearEquiv
  have hGd' : HasFDerivAt G (eL_lin : (MPt × (ℂ × ℂ)) →L[ℂ] (MPt × (ℂ × ℂ))) (0, z₀) := by
    have hcoe : (eL_lin : (MPt × (ℂ × ℂ)) →L[ℂ] (MPt × (ℂ × ℂ))) = M := ContinuousLinearMap.ext fun _ => rfl
    rw [hcoe]; exact hGd
  have hGstrict := hGC2.hasStrictFDerivAt' hGd' (by decide)
  let eL := hGstrict.toOpenPartialHomeomorph G
  have hsrc : ((0 : MPt), z₀) ∈ eL.source := hGstrict.mem_toOpenPartialHomeomorph_source
  have hsymmC2 : ContDiffAt ℂ 2 eL.symm (0, π y₀) := by
    change ContDiffAt ℂ 2 eL.symm (eL (0, z₀))
    apply eL.contDiffAt_symm (f₀' := eL_lin) (eL.map_source hsrc) <;> rw [eL.left_inv hsrc]
    · exact hGd'
    · exact hGC2
  let L : MPt × (Fin 5 → ℂ) → ℂ × ℂ := fun p => (eL.symm (p.1, π p.2)).2
  have hL0 : L (0, y₀) = z₀ := by
    change (eL.symm (eL (0, z₀))).2 = z₀; rw [eL.left_inv hsrc]
  have hMapC : ContinuousAt (fun p : MPt × (Fin 5 → ℂ) => (p.1, π p.2)) (0, y₀) :=
    continuousAt_fst.prodMk (π.continuous.continuousAt.comp continuousAt_snd)
  have hLC2 : ContDiffAt ℂ 2 L (0, y₀) :=
    (hsymmC2.comp (0, y₀) ((ContinuousLinearMap.fst ℂ MPt (Fin 5 → ℂ)).contDiff.contDiffAt.prodMk
      (π.contDiff.contDiffAt.comp (0, y₀) (ContinuousLinearMap.snd ℂ MPt (Fin 5 → ℂ)).contDiff.contDiffAt))).snd
  have hT_L0 : Tendsto (fun p : MPt × (Fin 5 → ℂ) => (p.1, L₀ p)) (𝓝 (0, y₀)) (𝓝 (0, z₀)) := by
    rw [← hL₀0]; exact (continuousAt_fst.prodMk hL₀D.continuousAt).tendsto
  have hEv : ∀ᶠ p in 𝓝 ((0 : MPt), y₀), DifferentiableAt ℂ L p ∧
      (p.1, L₀ p) ∈ eL.source ∧
      ((∃ a b z, AtlasSame C.O C.phi (C.Q p.1 a b z) (i₀, p.2)) →
        AtlasSame C.O C.phi (C.Q p.1 a₀ b₀ (L₀ p)) (i₀, p.2)) := by
    filter_upwards [hLC2.eventually (by decide), hT_L0.eventually (eL.open_source.mem_nhds hsrc), hL₀Loc]
      with p h1 h2 h3
    exact ⟨h1.differentiableAt (by decide), h2, h3⟩
  obtain ⟨U_L, hUsub, hUopen, h0U⟩ := _root_.mem_nhds_iff.mp hEv
  refine ⟨L, U_L, hUopen, h0U, hL0, fun p hp => (hUsub hp).1.differentiableWithinAt, fun p hp hex => ?_⟩
  have hSm := (hUsub hp).2.2 hex
  have hEqL : L p = L₀ p := by
    have hqEq : q (p.1, L₀ p) = p.2 := hSm.2
    have hGeq : eL (p.1, L₀ p) = (p.1, π p.2) := by change (p.1, π (q (p.1, L₀ p))) = (p.1, π p.2); rw [hqEq]
    change (eL.symm (p.1, π p.2)).2 = L₀ p
    rw [← hGeq, eL.left_inv (hUsub hp).2.1]
  rwa [hEqL]

private structure ARShiftPatch (ι κ : Type) where
  i₀ : ι
  j₀ : κ
  y₀ : Fin 5 → ℂ
  a₀' : Bool
  b₀' : Bool
  z₀' : ℂ × ℂ
  e' : OpenPartialHomeomorph (MPt × (ℂ × ℂ)) ((Fin 5 → ℂ) × ℂ)
  w₀ : Fin 5 → ℂ
  tau₀' : ℂ
  δ : ℝ
  ε : ℝ
  s_loc : (Fin 5 → ℂ) → ℂ

private structure ARCovPt where
  k : Bool × Bool × (ℂ × ℂ)
  Wx : Set MPt
  Uz : Set (ℂ × ℂ)

set_option maxHeartbeats 400000 in
private lemma ar_local_shift_patch
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂)
    {g : MetricField} (hRec₁ : CalibratedAffineRecovers C₁ g) (hRec₂ : CalibratedAffineRecovers C₂ g)
    {V₁ : ι → Set (Fin 5 → ℂ)} {W₁ : κ → Set (Fin 5 → ℂ)}
    {f₁ : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)} {bk₁ : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)}
    {u₁ : ι → κ → (Fin 5 → ℂ) → ℂ}
    (hV₁ : IsAtlasNbhd C₁.U C₁.O C₁.phi V₁ {p | ∃ a b z, p = C₁.Q 0 a b z})
    (hW₁ : IsAtlasNbhd C₂.U C₂.O C₂.phi W₁ {q | ∃ a b z, q = C₂.Q 0 a b z})
    (hf₁ : IsAtlasMapOn C₁.O C₁.phi C₂.O C₂.phi V₁ f₁)
    (hbk₁ : IsAtlasMapOn C₂.O C₂.phi C₁.O C₁.phi W₁ bk₁)
    (hinv₁ : ∀ p q, AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ p q ↔
      AtlasMapsTo C₂.O C₂.phi C₁.O C₁.phi W₁ bk₁ q p)
    (hu₁D : ∀ i j, DifferentiableOn ℂ (u₁ i j) {y | y ∈ V₁ i ∧ AtlasInChart C₂.O (f₁ (i, y)) j})
    (hu₁ : ∀ i y j, y ∈ V₁ i → AtlasInChart C₂.O (f₁ (i, y)) j →
      u₁ i j y ≠ 0 ∧ ∀ v, C₂.alpha j (atlasCoord C₂.phi (f₁ (i, y)) j)
        (fderiv ℂ (fun u => atlasCoord C₂.phi (f₁ (i, u)) j) y v) = u₁ i j y * C₁.alpha i y v)
    (hSky₁₂ : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ,
      (∀ a b z, AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q x a b z)
        (C₂.Q x (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) ∧
      (∀ (d : Bool × Bool) (w : ℂ × ℂ), ∃ a b z,
        AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q x a b z) (C₂.Q x d.1 d.2 w)))
    (a₀ b₀ : Bool) (z₀ : ℂ × ℂ) :
    ∃ P : ARShiftPatch ι κ,
      0 < P.δ ∧ 0 < P.ε ∧
      AtlasInChart C₁.O (C₁.Q 0 a₀ b₀ z₀) P.i₀ ∧ P.y₀ = atlasCoord C₁.phi (C₁.Q 0 a₀ b₀ z₀) P.i₀ ∧
      AtlasInChart C₂.O (C₂.Q 0 P.a₀' P.b₀' P.z₀') P.j₀ ∧ P.w₀ = atlasCoord C₂.phi (C₂.Q 0 P.a₀' P.b₀' P.z₀') P.j₀ ∧
      P.tau₀' = C₂.tau 0 P.a₀' P.b₀' P.z₀' P.j₀ ∧
      (0, P.z₀') ∈ P.e'.source ∧
      (∀ p, P.e' p = (atlasCoord C₂.phi (C₂.Q p.1 P.a₀' P.b₀' p.2) P.j₀, C₂.tau p.1 P.a₀' P.b₀' p.2 P.j₀)) ∧
      (Metric.ball P.w₀ P.δ ×ˢ Metric.ball P.tau₀' P.δ ⊆ P.e'.target) ∧
      ContDiffOn ℂ 2 P.e'.symm (Metric.ball P.w₀ P.δ ×ˢ Metric.ball P.tau₀' P.δ) ∧
      (∀ y ∈ Metric.ball P.y₀ (2 * P.ε), y ∈ V₁ P.i₀ ∧ AtlasInChart C₂.O (f₁ (P.i₀, y)) P.j₀ ∧
        atlasCoord C₂.phi (f₁ (P.i₀, y)) P.j₀ ∈ Metric.ball P.w₀ P.δ) ∧
      DifferentiableOn ℂ P.s_loc (Metric.ball P.y₀ (2 * P.ε)) ∧
      (∀ y ∈ Metric.ball P.y₀ (2 * P.ε), ∀ t ∈ Metric.ball P.tau₀' P.δ,
        let w := atlasCoord C₂.phi (f₁ (P.i₀, y)) P.j₀
        let x := (P.e'.symm (w, t)).1
        let z' := (P.e'.symm (w, t)).2
        AtlasInChart C₂.O (C₂.Q x P.a₀' P.b₀' z') P.j₀ ∧
        atlasCoord C₂.phi (C₂.Q x P.a₀' P.b₀' z') P.j₀ = w ∧
        C₂.tau x P.a₀' P.b₀' z' P.j₀ = t ∧
        ∃ (a b : Bool) (z : ℂ × ℂ),
          AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ ∧
          atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ = y ∧
          AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q x a b z) (C₂.Q x P.a₀' P.b₀' z') ∧
          t = (u₁ P.i₀ P.j₀ y)⁻¹ * C₁.tau x a b z P.i₀ + P.s_loc y) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
        AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ →
        let y := atlasCoord C₁.phi (C₁.Q x a b z) P.i₀
        y ∈ Metric.ball P.y₀ (2 * P.ε) →
        AtlasSame C₂.O C₂.phi (f₁ (P.i₀, y)) (C₂.Q x a' b' z') →
        AtlasInChart C₂.O (C₂.Q x a' b' z') P.j₀ →
        C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ →
        C₂.tau x a' b' z' P.j₀ = (u₁ P.i₀ P.j₀ y)⁻¹ * C₁.tau x a b z P.i₀ + P.s_loc y) ∧
      ((∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
        AtlasInChart C₁.O (C₁.Q 0 a b z) P.i₀ →
        atlasCoord C₁.phi (C₁.Q 0 a b z) P.i₀ ∈ Metric.closedBall P.y₀ P.ε →
        AtlasSame C₂.O C₂.phi (f₁ (P.i₀, atlasCoord C₁.phi (C₁.Q 0 a b z) P.i₀)) (C₂.Q 0 a' b' z') →
        AtlasInChart C₂.O (C₂.Q 0 a' b' z') P.j₀ →
        C₂.tau 0 a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ) ∧
        atlasCoord C₂.phi (f₁ (P.i₀, P.y₀)) P.j₀ = P.w₀) := by
  have hA₁ := hObj₁.1.1; have hA₂ := hObj₂.1.1
  have hLift₁ := hObj₁.2.2.2.2.1; have hLift₂ := hObj₂.2.2.2.2.1
  obtain ⟨⟨i₀, y₀⟩, hp₀Same, hy₀V₁⟩ := hV₁.2 (C₁.Q 0 a₀ b₀ z₀) ⟨a₀, b₀, z₀, rfl⟩
  have hi₀ : AtlasInChart C₁.O (C₁.Q 0 a₀ b₀ z₀) i₀ := hp₀Same.1
  have hy₀Eq : y₀ = atlasCoord C₁.phi (C₁.Q 0 a₀ b₀ z₀) i₀ := hp₀Same.2.symm
  obtain ⟨r₁0, r₂0, hr0, _⟩ := hSky₁₂.self_of_nhds
  let a₀' := (r₁0 a₀ z₀.1).1; let b₀' := (r₂0 b₀ z₀.2).1
  let z₀' := ((r₁0 a₀ z₀.1).2, (r₂0 b₀ z₀.2).2)
  obtain ⟨⟨j₀, w₀⟩, hq₀Same, hw₀W₁⟩ := hW₁.2 (C₂.Q 0 a₀' b₀' z₀') ⟨a₀', b₀', z₀', rfl⟩
  have hj₀ : AtlasInChart C₂.O (C₂.Q 0 a₀' b₀' z₀') j₀ := hq₀Same.1
  have hw₀Eq : w₀ = atlasCoord C₂.phi (C₂.Q 0 a₀' b₀' z₀') j₀ := hq₀Same.2.symm
  have hf₀Same : AtlasSame C₂.O C₂.phi (f₁ (i₀, y₀)) (C₂.Q 0 a₀' b₀' z₀') := by
    obtain ⟨p, hpS, hpV, hfp⟩ := hr0 a₀ b₀ z₀
    exact ar_atlasSame_trans hA₂ (hf₁.1 _ _ hy₀V₁ hpV (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp₀Same) hpS)) hfp
  have hfj₀ : AtlasInChart C₂.O (f₁ (i₀, y₀)) j₀ := (ar_atlasInChart_of_same hA₂ (ar_atlasSame_symm hA₂ hf₀Same) hj₀).1
  have hfw₀ : atlasCoord C₂.phi (f₁ (i₀, y₀)) j₀ = w₀ := by
    rw [(ar_atlasInChart_of_same hA₂ (ar_atlasSame_symm hA₂ hf₀Same) hj₀).2, hw₀Eq]
  let tau₀' : ℂ := C₂.tau 0 a₀' b₀' z₀' j₀
  obtain ⟨_, _, e', he'Src, he'Eq, _, he'SymmC2, _⟩ := (hBridge.2.1 κ C₂ hObj₂.1 hLift₂).self_of_nhds a₀' b₀' z₀' j₀ hj₀
  have he'0 : e' (0, z₀') = (w₀, tau₀') := by rw [he'Eq, hw₀Eq]
  have he'Tgt0 : (w₀, tau₀') ∈ e'.target := by rw [← he'0]; exact e'.map_source he'Src
  have he'Symm0 : e'.symm (w₀, tau₀') = (0, z₀') := by rw [← he'0]; exact e'.left_inv he'Src
  have he'SymmC2' : ContDiffAt ℂ 2 e'.symm (w₀, tau₀') := by
    change ContDiffAt ℂ 2 e'.symm (atlasCoord C₂.phi (C₂.Q 0 a₀' b₀' z₀') j₀, tau₀') at he'SymmC2
    rwa [← hw₀Eq] at he'SymmC2
  -- Open holomorphic angular lifts `L₁` on `C₁` and `L₂` on `C₂`
  obtain ⟨L₁, U_L₁, hUL₁Open, h0UL₁, hL₁0, hL₁D, hL₁Spec⟩ := ar_open_angular_lift hLift hChart hObj₁.1 hi₀
  rw [← hy₀Eq] at h0UL₁ hL₁0
  obtain ⟨L₂, U_L₂, hUL₂Open, h0UL₂, hL₂0, hL₂D, hL₂Spec⟩ := ar_open_angular_lift hLift hChart hObj₂.1 hj₀
  rw [← hw₀Eq] at h0UL₂ hL₂0
  -- Contact-Kodaira comparison law near `0`
  have hKod := ar_contact_kodaira_law hLift hChain hChart hObj₁.1 hObj₂.1 id V₁ f₁ analyticAt_id rfl hV₁ hf₁
    (fun i y j hy hj => ⟨u₁ i j y, (hu₁ i y j hy hj).1, (hu₁ i y j hy hj).2⟩)
    (hSky₁₂.mono fun x ⟨r₁, r₂, h1, _⟩ => ⟨r₁, r₂, h1⟩)
  let F : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C₂.phi (f₁ (i₀, y)) j₀
  have hFAt := ar_atlasMap_inChart hA₂ (hf₁.2 (i₀, y₀) hy₀V₁) hfj₀
  have hbk₀Same : AtlasSame C₁.O C₁.phi (bk₁ (j₀, w₀)) (i₀, y₀) := by
    have hm := (hinv₁ (i₀, y₀) (j₀, w₀)).mp ⟨(i₀, y₀), ar_atlasSame_refl hA₁ ((hV₁.1 i₀).2 hy₀V₁), hy₀V₁, ⟨hfj₀, hfw₀⟩⟩
    obtain ⟨q, hqS, hqW, hbkq⟩ := hm
    exact ar_atlasSame_trans hA₁ (hbk₁.1 _ _ hw₀W₁ hqW hqS) hbkq
  let FInv : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun w => atlasCoord C₁.phi (bk₁ (j₀, w)) i₀
  have hFInvAt := ar_atlasMap_inChart hA₁ (hbk₁.2 (j₀, w₀) hw₀W₁) hbk₀Same.1
  have hFInv0 : FInv w₀ = y₀ := hbk₀Same.2
  have hFFInv : ∀ᶠ w in 𝓝 w₀, w ∈ W₁ j₀ ∧ AtlasInChart C₁.O (bk₁ (j₀, w)) i₀ ∧
      FInv w ∈ V₁ i₀ ∧ AtlasInChart C₂.O (f₁ (i₀, FInv w)) j₀ ∧ F (FInv w) = w := by
    have hTInv : Tendsto FInv (𝓝 w₀) (𝓝 y₀) := by rw [← hFInv0]; exact hFInvAt.2.continuousAt.tendsto
    filter_upwards [(hW₁.1 j₀).1.mem_nhds hw₀W₁, hFInvAt.1,
      hTInv.eventually ((hV₁.1 i₀).1.mem_nhds hy₀V₁), hTInv.eventually hFAt.1] with w hwW hInI hVI hInJ
    refine ⟨hwW, hInI, hVI, hInJ, ?_⟩
    have hm := (hinv₁ (i₀, FInv w) (j₀, w)).mpr ⟨(j₀, w), ar_atlasSame_refl hA₂ ((hW₁.1 j₀).2 hwW), hwW, ⟨hInI, rfl⟩⟩
    obtain ⟨p, hpS, hpV, hfp⟩ := hm
    have hSame := ar_atlasSame_trans hA₂ (hf₁.1 (i₀, FInv w) p hVI hpV hpS) hfp
    have h1 := ar_atlasSame_trans hA₂
      (ar_atlasSame_symm hA₂ (⟨hInJ, rfl⟩ : AtlasSame C₂.O C₂.phi (f₁ (i₀, FInv w)) (j₀, F (FInv w)))) hSame
    have hU : F (FInv w) ∈ C₂.U j₀ := (hA₂.2.1 j₀ _).2 (hA₂.2.2.2.2.1 _ j₀ hInJ)
    have h2 := h1.2; rwa [(hA₂.2.2.1 j₀).2 _ hU] at h2
  have hChart₁0 := (hChart ι C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q hObj₁.1).self_of_nhds a₀ b₀ z₀ i₀ hi₀
  have hChart₂0 := (hChart κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hObj₂.1).self_of_nhds a₀' b₀' z₀' j₀ hj₀
  have hT_symm : Tendsto e'.symm (𝓝 (w₀, tau₀')) (𝓝 (0, z₀')) := by
    rw [← he'Symm0]; exact he'SymmC2'.continuousAt.tendsto
  have hT_x : Tendsto (fun p : (Fin 5 → ℂ) × ℂ => (e'.symm p).1) (𝓝 (w₀, tau₀')) (𝓝 (0 : MPt)) :=
    continuousAt_fst.tendsto.comp hT_symm
  have hT_pair1 : Tendsto (fun p : (Fin 5 → ℂ) × ℂ => ((e'.symm p).1, FInv p.1)) (𝓝 (w₀, tau₀')) (𝓝 ((0 : MPt), y₀)) :=
    hT_x.prodMk_nhds ((by rw [← hFInv0]; exact hFInvAt.2.continuousAt.tendsto : Tendsto FInv (𝓝 w₀) (𝓝 y₀)).comp continuousAt_fst.tendsto)
  have hL₁_cont0 : ContinuousAt L₁ (0, y₀) := (hL₁D _ h0UL₁).differentiableAt (hUL₁Open.mem_nhds h0UL₁) |>.continuousAt
  have hT_xz1 : Tendsto (fun p : (Fin 5 → ℂ) × ℂ => ((e'.symm p).1, L₁ ((e'.symm p).1, FInv p.1))) (𝓝 (w₀, tau₀')) (𝓝 ((0 : MPt), z₀)) :=
    hT_x.prodMk_nhds ((by rw [← hL₁0]; exact hL₁_cont0.tendsto : Tendsto L₁ (𝓝 ((0 : MPt), y₀)) (𝓝 z₀)).comp hT_pair1)
  have hBoxEv : ∀ᶠ p : (Fin 5 → ℂ) × ℂ in 𝓝 (w₀, tau₀'),
      p ∈ e'.target ∧ ContDiffAt ℂ 2 e'.symm p ∧
      (p.1 ∈ W₁ j₀ ∧ AtlasInChart C₁.O (bk₁ (j₀, p.1)) i₀ ∧ FInv p.1 ∈ V₁ i₀ ∧
        AtlasInChart C₂.O (f₁ (i₀, FInv p.1)) j₀ ∧ F (FInv p.1) = p.1) ∧
      ((e'.symm p).1, FInv p.1) ∈ U_L₁ ∧
      AtlasInChart C₂.O (C₂.Q (e'.symm p).1 a₀' b₀' (e'.symm p).2) j₀ ∧
      ContDiffAt ℂ 2 (fun q : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q q.1 a₀' b₀' q.2) j₀) (e'.symm p) ∧
      AtlasInChart C₁.O (C₁.Q (e'.symm p).1 a₀ b₀ (L₁ ((e'.symm p).1, FInv p.1))) i₀ ∧
      ContDiffAt ℂ 2 (fun q : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q q.1 a₀ b₀ q.2) i₀)
        ((e'.symm p).1, L₁ ((e'.symm p).1, FInv p.1)) ∧
      IsSkyAt C₁.O C₁.phi C₁.alpha C₁.c C₁.Q (e'.symm p).1 ∧
      IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q (e'.symm p).1 ∧
      (∀ ab1 ab2 z i, AtlasInChart C₁.O (C₁.Q (e'.symm p).1 ab1 ab2 z) i →
        DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => C₁.tau q.1 ab1 ab2 q.2 i) ((e'.symm p).1, z)) ∧
      (∀ ab1 ab2 z j, AtlasInChart C₂.O (C₂.Q (e'.symm p).1 ab1 ab2 z) j →
        DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 ab1 ab2 q.2 j) ((e'.symm p).1, z)) ∧
      ((g (e'.symm p).1).det ≠ 0 ∧
        ∀ ab1 ab2 z i, AtlasInChart C₁.O (C₁.Q (e'.symm p).1 ab1 ab2 z) i →
          ∀ v w, fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q q.1 ab1 ab2 q.2) i) ((e'.symm p).1, z) (v, w) = 0 →
            ∀ u, metricPair (g (e'.symm p).1) v u = affineVerticalPairing C₁ (e'.symm p).1 ab1 ab2 z i v w u) ∧
      (∀ ab1 ab2 z j, AtlasInChart C₂.O (C₂.Q (e'.symm p).1 ab1 ab2 z) j →
          ∀ v w, fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q q.1 ab1 ab2 q.2) j) ((e'.symm p).1, z) (v, w) = 0 →
            ∀ u, metricPair (g (e'.symm p).1) v u = affineVerticalPairing C₂ (e'.symm p).1 ab1 ab2 z j v w u) ∧
      (∃ r₁ r₂ : Bool → ℂ → Bool × ℂ,
        (∀ a b z, AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q (e'.symm p).1 a b z)
          (C₂.Q (e'.symm p).1 (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) ∧
        (∀ (d : Bool × Bool) (w : ℂ × ℂ), ∃ a b z,
          AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q (e'.symm p).1 a b z) (C₂.Q (e'.symm p).1 d.1 d.2 w))) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι) (j : κ) (μ : ℂ),
        AtlasInChart C₁.O (C₁.Q (e'.symm p).1 a b z) i →
        let y := atlasCoord C₁.phi (C₁.Q (e'.symm p).1 a b z) i
        y ∈ V₁ i → AtlasInChart C₂.O (f₁ (i, y)) j →
        (∀ v, C₂.alpha j (atlasCoord C₂.phi (f₁ (i, y)) j)
          (fderiv ℂ (fun u => atlasCoord C₂.phi (f₁ (i, u)) j) y v) = μ * C₁.alpha i y v) →
        ∀ (a' b' : Bool) (w : ℂ × ℂ),
          AtlasSame C₂.O C₂.phi (f₁ (i, y)) (C₂.Q (e'.symm p).1 a' b' w) →
          AtlasInChart C₂.O (C₂.Q (e'.symm p).1 a' b' w) j →
          ∀ v : MPt, skyKod C₂.phi C₂.alpha C₂.Q (e'.symm p).1 (fderiv ℂ id (e'.symm p).1 v) a' b' w j =
            μ * skyKod C₁.phi C₁.alpha C₁.Q (e'.symm p).1 v a b z i) := by
    filter_upwards [e'.open_target.mem_nhds he'Tgt0, he'SymmC2'.eventually (by decide),
      continuousAt_fst.tendsto.eventually hFFInv, hT_pair1.eventually (hUL₁Open.mem_nhds h0UL₁),
      hT_symm.eventually hChart₂0.1, hT_symm.eventually (hChart₂0.2.eventually (by decide)),
      hT_xz1.eventually hChart₁0.1, hT_xz1.eventually (hChart₁0.2.eventually (by decide)),
      hT_x.eventually hObj₁.1.2.2.2, hT_x.eventually hObj₂.1.2.2.2,
      hT_x.eventually hLift₁, hT_x.eventually hLift₂,
      hT_x.eventually hRec₁.2, hT_x.eventually hRec₂.2,
      hT_x.eventually hSky₁₂, hT_x.eventually hKod]
      with p h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11.1, h12.1, ⟨h13.2.1, h13.2.2⟩, h14.2.2, h15, h16⟩
  obtain ⟨δ, hδ, hBallBox⟩ := Metric.mem_nhds_iff.mp hBoxEv
  have hProdBall : ∀ w ∈ Metric.ball w₀ δ, ∀ t ∈ Metric.ball tau₀' δ, (w, t) ∈ Metric.ball (w₀, tau₀') δ := by
    intro w hw t ht; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hw, ht⟩
  -- Pick `ε > 0` so `y ∈ ball y₀ (2 * ε)` stays in `V₁ i₀`, `F y ∈ ball w₀ δ`, `FInv (F y) = y`, AND central sky `tau` stays in `ball tau₀' δ`
  have hTau2_0 : ContinuousAt (fun w : Fin 5 → ℂ => C₂.tau 0 a₀' b₀' (L₂ (0, w)) j₀) w₀ := by
    have hL2c : ContinuousAt (fun w : Fin 5 → ℂ => ((0 : MPt), L₂ (0, w))) w₀ :=
      continuousAt_const.prodMk (((hL₂D _ h0UL₂).differentiableAt (hUL₂Open.mem_nhds h0UL₂)).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id))
    have hTauD : DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 a₀' b₀' q.2 j₀) (0, L₂ (0, w₀)) := by
      rw [hL₂0]; exact hLift₂.self_of_nhds.1 a₀' b₀' z₀' j₀ hj₀
    exact ContinuousAt.comp (g := fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 a₀' b₀' q.2 j₀)
      (f := fun w : Fin 5 → ℂ => ((0 : MPt), L₂ (0, w))) hTauD.continuousAt hL2c
  have hTF : Tendsto F (𝓝 y₀) (𝓝 w₀) := by rw [← hfw₀]; exact hFAt.2.continuousAt.tendsto
  have hT_xFy : Tendsto (fun q : MPt × (Fin 5 → ℂ) => (q.1, F q.2)) (𝓝 ((0 : MPt), y₀)) (𝓝 ((0 : MPt), w₀)) :=
    continuousAt_fst.tendsto.prodMk_nhds (hTF.comp continuousAt_snd.tendsto)
  have hL₂_cont0 : ContinuousAt L₂ (0, w₀) :=
    (hL₂D _ h0UL₂).differentiableAt (hUL₂Open.mem_nhds h0UL₂) |>.continuousAt
  have hT_xL2 : Tendsto (fun q : MPt × (Fin 5 → ℂ) => (q.1, L₂ (q.1, F q.2))) (𝓝 ((0 : MPt), y₀)) (𝓝 ((0 : MPt), z₀')) :=
    continuousAt_fst.tendsto.prodMk_nhds ((by rw [← hL₂0]; exact hL₂_cont0.tendsto : Tendsto L₂ (𝓝 ((0 : MPt), w₀)) (𝓝 z₀')).comp hT_xFy)
  have hXYEv : ∀ᶠ q : MPt × (Fin 5 → ℂ) in 𝓝 ((0 : MPt), y₀),
      (q.1, F q.2) ∈ U_L₂ ∧ (q.1, L₂ (q.1, F q.2)) ∈ e'.source := by
    filter_upwards [hT_xFy.eventually (hUL₂Open.mem_nhds h0UL₂),
      hT_xL2.eventually (e'.open_source.mem_nhds he'Src)] with q h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨rXY, hrXY, hBallXY⟩ := Metric.mem_nhds_iff.mp hXYEv
  have hYEv : ∀ᶠ y in 𝓝 y₀, y ∈ V₁ i₀ ∧ AtlasInChart C₂.O (f₁ (i₀, y)) j₀ ∧
      F y ∈ Metric.ball w₀ δ ∧ FInv (F y) = y ∧
      C₂.tau 0 a₀' b₀' (L₂ (0, F y)) j₀ ∈ Metric.ball tau₀' δ := by
    filter_upwards [(hV₁.1 i₀).1.mem_nhds hy₀V₁, hFAt.1,
      hTF.eventually (Metric.ball_mem_nhds w₀ hδ), hTF.eventually hFFInv,
      (hTau2_0.tendsto.comp hTF).eventually
        (show Metric.ball tau₀' δ ∈ 𝓝 (C₂.tau 0 a₀' b₀' (L₂ (0, w₀)) j₀) by
          rw [hL₂0]; exact Metric.ball_mem_nhds tau₀' hδ)]
      with y h1 h2 h3 h4 h5
    refine ⟨h1, h2, h3, ?_, h5⟩
    have hm := (hinv₁ (i₀, y) (j₀, F y)).mp ⟨(i₀, y), ar_atlasSame_refl hA₁ ((hV₁.1 i₀).2 h1), h1, ⟨h2, rfl⟩⟩
    obtain ⟨q, hqS, hqW, hbkq⟩ := hm
    have hSame := ar_atlasSame_trans hA₁ (hbk₁.1 _ _ h4.1 hqW hqS) hbkq
    have hI := ar_atlasSame_trans hA₁
      (ar_atlasSame_symm hA₁ (⟨h4.2.1, rfl⟩ : AtlasSame C₁.O C₁.phi (bk₁ (j₀, F y)) (i₀, FInv (F y)))) hSame
    have hU2 : FInv (F y) ∈ C₁.U i₀ := (hV₁.1 i₀).2 h4.2.2.1
    have h2' := hI.2; rwa [(hA₁.2.2.1 i₀).2 _ hU2] at h2'
  obtain ⟨rY0, hrY0, hBallY0⟩ := Metric.mem_nhds_iff.mp hYEv
  let rY : ℝ := min rY0 rXY
  have hrY : 0 < rY := lt_min hrY0 hrXY
  have hBallY : ∀ {y}, y ∈ Metric.ball y₀ rY → y ∈ V₁ i₀ ∧ AtlasInChart C₂.O (f₁ (i₀, y)) j₀ ∧
      F y ∈ Metric.ball w₀ δ ∧ FInv (F y) = y ∧
      C₂.tau 0 a₀' b₀' (L₂ (0, F y)) j₀ ∈ Metric.ball tau₀' δ :=
    fun hy => hBallY0 (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_left rY0 rXY)))
  have hXY_of : ∀ x ∈ Metric.ball (0 : MPt) rXY, ∀ y ∈ Metric.ball y₀ rY,
      (x, F y) ∈ U_L₂ ∧ (x, L₂ (x, F y)) ∈ e'.source := by
    intro x hx y hy
    have hMem : (x, y) ∈ Metric.ball ((0 : MPt), y₀) rXY := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hx, lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right rY0 rXY)⟩
    exact hBallXY hMem
  let ε : ℝ := rY / 2
  have hε : 0 < ε := half_pos hrY
  have h2ε : 2 * ε = rY := mul_div_cancel₀ rY two_ne_zero
  -- Define `s_loc y := tau₀' - (u₁ i₀ j₀ y)⁻¹ * C₁.tau x_anc a₀ b₀ (L₁ (x_anc, y)) i₀`
  let xAnc : (Fin 5 → ℂ) → MPt := fun y => (e'.symm (F y, tau₀')).1
  let s_loc : (Fin 5 → ℂ) → ℂ := fun y => tau₀' - (u₁ i₀ j₀ y)⁻¹ * C₁.tau (xAnc y) a₀ b₀ (L₁ (xAnc y, y)) i₀
  have hs_locD : DifferentiableOn ℂ s_loc (Metric.ball y₀ (2 * ε)) := by
    intro y hy
    have hY := hBallY (by rwa [← h2ε])
    have hBox := hBallBox (hProdBall _ hY.2.2.1 _ (Metric.mem_ball_self hδ))
    have hF_d : DifferentiableAt ℂ F y := (ar_atlasMap_inChart hA₂ (hf₁.2 (i₀, y) hY.1) hY.2.1).2
    have hAnc_d : DifferentiableAt ℂ xAnc y :=
      ((hBox.2.1.differentiableAt (by decide)).comp y (hF_d.prodMk (differentiableAt_const tau₀'))).fst
    have hL1_d : DifferentiableAt ℂ (fun y' => L₁ (xAnc y', y')) y := by
      have h1 : DifferentiableAt ℂ L₁ (xAnc y, y) := by
        have hM := hBox.2.2.2.1; rw [hY.2.2.2.1] at hM
        exact (hL₁D _ hM).differentiableAt (hUL₁Open.mem_nhds hM)
      exact DifferentiableAt.comp (g := L₁) (f := fun y' : Fin 5 → ℂ => (xAnc y', y')) y h1
        (hAnc_d.prodMk differentiableAt_id)
    have hTau1_d : DifferentiableAt ℂ (fun y' => C₁.tau (xAnc y') a₀ b₀ (L₁ (xAnc y', y')) i₀) y := by
      have hIn := hBox.2.2.2.2.2.2.1; rw [hY.2.2.2.1] at hIn
      have h1 : DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => C₁.tau q.1 a₀ b₀ q.2 i₀) (xAnc y, L₁ (xAnc y, y)) :=
        hBox.2.2.2.2.2.2.2.2.2.2.1 a₀ b₀ (L₁ (xAnc y, y)) i₀ hIn
      simpa only [Function.comp_def] using h1.comp y (hAnc_d.prodMk hL1_d)
    have hu_d : DifferentiableAt ℂ (u₁ i₀ j₀) y := by
      have hOpenU : IsOpen {u | u ∈ V₁ i₀ ∧ AtlasInChart C₂.O (f₁ (i₀, u)) j₀} := by
        rw [isOpen_iff_mem_nhds]; intro u ⟨hu1, hu2⟩
        have hAt := ar_atlasMap_inChart hA₂ (hf₁.2 (i₀, u) hu1) hu2
        filter_upwards [(hV₁.1 i₀).1.mem_nhds hu1, hAt.1] with v hv1 hv2; exact ⟨hv1, hv2⟩
      exact (hu₁D i₀ j₀ y ⟨hY.1, hY.2.1⟩).differentiableAt (hOpenU.mem_nhds ⟨hY.1, hY.2.1⟩)
    exact ((differentiableAt_const tau₀').sub ((hu_d.inv (hu₁ i₀ y j₀ hY.1 hY.2.1).1).mul hTau1_d)).differentiableWithinAt
  -- Key fiber constancy: for `y ∈ ball y₀ (2 * ε)` and `t ∈ ball tau₀' δ`, `t = (u₁ i₀ j₀ y)⁻¹ * C₁.tau + s_loc y`!
  have hFiberConst : ∀ y ∈ Metric.ball y₀ (2 * ε), ∀ t ∈ Metric.ball tau₀' δ,
      let w := F y
      let x := (e'.symm (w, t)).1
      let z' := (e'.symm (w, t)).2
      AtlasInChart C₂.O (C₂.Q x a₀' b₀' z') j₀ ∧ atlasCoord C₂.phi (C₂.Q x a₀' b₀' z') j₀ = w ∧
      C₂.tau x a₀' b₀' z' j₀ = t ∧
      AtlasInChart C₁.O (C₁.Q x a₀ b₀ (L₁ (x, y))) i₀ ∧
      atlasCoord C₁.phi (C₁.Q x a₀ b₀ (L₁ (x, y))) i₀ = y ∧
      AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q x a₀ b₀ (L₁ (x, y))) (C₂.Q x a₀' b₀' z') ∧
      t = (u₁ i₀ j₀ y)⁻¹ * C₁.tau x a₀ b₀ (L₁ (x, y)) i₀ + s_loc y := by
    intro y hy
    have hY := hBallY (by rwa [← h2ε])
    let w := F y
    let γX : ℂ → MPt := fun t => (e'.symm (w, t)).1
    let γZ' : ℂ → ℂ × ℂ := fun t => (e'.symm (w, t)).2
    let γZ : ℂ → ℂ × ℂ := fun t => L₁ (γX t, y)
    let Φ : ℂ → ℂ := fun t => t - (u₁ i₀ j₀ y)⁻¹ * C₁.tau (γX t) a₀ b₀ (γZ t) i₀
    have hPtInfo : ∀ t ∈ Metric.ball tau₀' δ,
        AtlasInChart C₂.O (C₂.Q (γX t) a₀' b₀' (γZ' t)) j₀ ∧
        atlasCoord C₂.phi (C₂.Q (γX t) a₀' b₀' (γZ' t)) j₀ = w ∧
        C₂.tau (γX t) a₀' b₀' (γZ' t) j₀ = t ∧
        AtlasInChart C₁.O (C₁.Q (γX t) a₀ b₀ (γZ t)) i₀ ∧
        atlasCoord C₁.phi (C₁.Q (γX t) a₀ b₀ (γZ t)) i₀ = y ∧
        AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q (γX t) a₀ b₀ (γZ t)) (C₂.Q (γX t) a₀' b₀' (γZ' t)) := by
      intro t ht
      have hBox := hBallBox (hProdBall w hY.2.2.1 t ht)
      have hRinv : e' (e'.symm (w, t)) = (w, t) := e'.right_inv hBox.1
      rw [he'Eq] at hRinv
      have hq2Eq : atlasCoord C₂.phi (C₂.Q (γX t) a₀' b₀' (γZ' t)) j₀ = w := congrArg Prod.fst hRinv
      have htau2Eq : C₂.tau (γX t) a₀' b₀' (γZ' t) j₀ = t := congrArg Prod.snd hRinv
      obtain ⟨r₁x, r₂x, _, hsurx⟩ := hBox.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      obtain ⟨ax, bx, zx, hMapX⟩ := hsurx (a₀', b₀') (γZ' t)
      have hIn1 : ∃ a b z, AtlasSame C₁.O C₁.phi (C₁.Q (γX t) a b z) (i₀, y) := by
        have hbkM := (hinv₁ _ _).mp hMapX
        obtain ⟨q, hqS, hqW, hbkq⟩ := hbkM
        have hqSameW : AtlasSame C₂.O C₂.phi (j₀, w) q :=
          ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hBox.2.2.2.2.1, hq2Eq⟩) hqS
        have hbkEq := ar_atlasSame_trans hA₁ (hbk₁.1 (j₀, w) q hBox.2.2.1.1 hqW hqSameW) hbkq
        have h1 := ar_atlasSame_trans hA₁
          (ar_atlasSame_symm hA₁ (⟨hBox.2.2.1.2.1, hY.2.2.2.1⟩ : AtlasSame C₁.O C₁.phi (bk₁ (j₀, w)) (i₀, y))) hbkEq
        exact ⟨ax, bx, zx, ar_atlasSame_symm hA₁ h1⟩
      have hL1m := hBox.2.2.2.1; rw [hY.2.2.2.1] at hL1m
      have hSm1 : AtlasSame C₁.O C₁.phi (C₁.Q (γX t) a₀ b₀ (γZ t)) (i₀, y) := hL₁Spec _ hL1m hIn1
      have hMap1 : AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q (γX t) a₀ b₀ (γZ t)) (C₂.Q (γX t) a₀' b₀' (γZ' t)) :=
        ⟨(i₀, y), hSm1, hY.1,
          ar_atlasSame_trans hA₂
            (⟨hY.2.1, rfl⟩ : AtlasSame C₂.O C₂.phi (f₁ (i₀, y)) (j₀, w))
            (ar_atlasSame_symm hA₂ (⟨hBox.2.2.2.2.1, hq2Eq⟩ : AtlasSame C₂.O C₂.phi (C₂.Q (γX t) a₀' b₀' (γZ' t)) (j₀, w)))⟩
      exact ⟨hBox.2.2.2.2.1, hq2Eq, htau2Eq, hSm1.1, hSm1.2, hMap1⟩
    have hΦdiff : DifferentiableOn ℂ Φ (Metric.ball tau₀' δ) := by
      intro t ht
      have hBox := hBallBox (hProdBall w hY.2.2.1 t ht)
      have hPt := hPtInfo t ht
      have heD : DifferentiableAt ℂ (fun s => e'.symm (w, s)) t := by
        simpa only [Function.comp_def] using
          (hBox.2.1.differentiableAt (by decide)).comp t ((differentiableAt_const w).prodMk differentiableAt_id)
      have hL1d : DifferentiableAt ℂ γZ t := by
        have hM := hBox.2.2.2.1; rw [hY.2.2.2.1] at hM
        have h1 := (hL₁D _ hM).differentiableAt (hUL₁Open.mem_nhds hM)
        simpa only [Function.comp_def] using h1.comp t (heD.fst.prodMk (differentiableAt_const y))
      have hT1d : DifferentiableAt ℂ (fun s => C₁.tau (γX s) a₀ b₀ (γZ s) i₀) t := by
        have h1 := hBox.2.2.2.2.2.2.2.2.2.2.1 a₀ b₀ (γZ t) i₀ hPt.2.2.2.1
        simpa only [Function.comp_def] using h1.comp t (heD.fst.prodMk hL1d)
      exact (differentiableAt_id.sub ((differentiableAt_const _).mul hT1d)).differentiableWithinAt
    have hΦzero : ∀ t ∈ Metric.ball tau₀' δ, deriv Φ t = 0 := by
      intro t ht
      have hBox := hBallBox (hProdBall w hY.2.2.1 t ht)
      have hPt := hPtInfo t ht
      have heD : DifferentiableAt ℂ (fun s => e'.symm (w, s)) t := by
        simpa only [Function.comp_def] using
          (hBox.2.1.differentiableAt (by decide)).comp t ((differentiableAt_const w).prodMk differentiableAt_id)
      have hL1d : DifferentiableAt ℂ γZ t := by
        have hM := hBox.2.2.2.1; rw [hY.2.2.2.1] at hM
        have h1 := (hL₁D _ hM).differentiableAt (hUL₁Open.mem_nhds hM)
        simpa only [Function.comp_def] using h1.comp t (heD.fst.prodMk (differentiableAt_const y))
      let v : MPt := deriv γX t; let w' : ℂ × ℂ := deriv γZ' t; let w₁ : ℂ × ℂ := deriv γZ t
      have hpath2 : HasDerivAt (fun s => (γX s, γZ' s)) (v, w') t := by
        rw [hasDerivAt_iff_hasFDerivAt]
        have hEq : (ContinuousLinearMap.toSpanSingleton ℂ v).prod
            (ContinuousLinearMap.toSpanSingleton ℂ w') =
            ContinuousLinearMap.toSpanSingleton ℂ (v, w') :=
          ContinuousLinearMap.ext fun _ => rfl
        rw [← hEq]
        exact heD.fst.hasDerivAt.hasFDerivAt.prodMk heD.snd.hasDerivAt.hasFDerivAt
      have hpath1 : HasDerivAt (fun s => (γX s, γZ s)) (v, w₁) t := by
        rw [hasDerivAt_iff_hasFDerivAt]
        have hEq : (ContinuousLinearMap.toSpanSingleton ℂ v).prod
            (ContinuousLinearMap.toSpanSingleton ℂ w₁) =
            ContinuousLinearMap.toSpanSingleton ℂ (v, w₁) :=
          ContinuousLinearMap.ext fun _ => rfl
        rw [← hEq]
        exact heD.fst.hasDerivAt.hasFDerivAt.prodMk hL1d.hasDerivAt.hasFDerivAt
      -- `(v, w') ∈ ker dq₂` and `d(tau₂)(v, w') = 1`
      have hker2 : fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q q.1 a₀' b₀' q.2) j₀) (γX t, γZ' t) (v, w') = 0 := by
        have hc : HasDerivAt (fun s => atlasCoord C₂.phi (C₂.Q (γX s) a₀' b₀' (γZ' s)) j₀)
            (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q q.1 a₀' b₀' q.2) j₀) (γX t, γZ' t) (v, w')) t := by
          simpa only [Function.comp_def] using (hBox.2.2.2.2.2.1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hpath2
        have hconst : HasDerivAt (fun s => atlasCoord C₂.phi (C₂.Q (γX s) a₀' b₀' (γZ' s)) j₀) 0 t :=
          (hasDerivAt_const t w).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs => (hPtInfo s hs).2.1)
        exact hc.unique hconst
      have hTh2 : fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 a₀' b₀' q.2 j₀) (γX t, γZ' t) (v, w') = 1 := by
        have hc : HasDerivAt (fun s => C₂.tau (γX s) a₀' b₀' (γZ' s) j₀)
            (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 a₀' b₀' q.2 j₀) (γX t, γZ' t) (v, w')) t := by
          simpa only [Function.comp_def] using
            (hBox.2.2.2.2.2.2.2.2.2.2.2.1 a₀' b₀' (γZ' t) j₀ hPt.1).hasFDerivAt.comp_hasDerivAt t hpath2
        have hid : HasDerivAt (fun s => C₂.tau (γX s) a₀' b₀' (γZ' s) j₀) 1 t :=
          (hasDerivAt_id t).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs => (hPtInfo s hs).2.2.1)
        exact hc.unique hid
      -- `(v, w₁) ∈ ker dq₁`
      have hker1 : fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q q.1 a₀ b₀ q.2) i₀) (γX t, γZ t) (v, w₁) = 0 := by
        have hq1D : DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q q.1 a₀ b₀ q.2) i₀) (γX t, γZ t) := by
          have h := hBox.2.2.2.2.2.2.2.1; rw [hY.2.2.2.1] at h; exact h.differentiableAt (by decide)
        have hc : HasDerivAt (fun s => atlasCoord C₁.phi (C₁.Q (γX s) a₀ b₀ (γZ s)) i₀)
            (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q q.1 a₀ b₀ q.2) i₀) (γX t, γZ t) (v, w₁)) t := by
          simpa only [Function.comp_def] using hq1D.hasFDerivAt.comp_hasDerivAt t hpath1
        have hconst : HasDerivAt (fun s => atlasCoord C₁.phi (C₁.Q (γX s) a₀ b₀ (γZ s)) i₀) 0 t :=
          (hasDerivAt_const t y).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs => (hPtInfo s hs).2.2.2.2.1)
        exact hc.unique hconst
      have hT1_deriv : HasDerivAt (fun s => C₁.tau (γX s) a₀ b₀ (γZ s) i₀)
          (fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₁.tau q.1 a₀ b₀ q.2 i₀) (γX t, γZ t) (v, w₁)) t := by
        simpa only [Function.comp_def] using
          (hBox.2.2.2.2.2.2.2.2.2.2.1 a₀ b₀ (γZ t) i₀ hPt.2.2.2.1).hasFDerivAt.comp_hasDerivAt t hpath1
      -- Compare `Θ₁` and `Θ₂ = 1` via `g` recovery + `hKod`!
      have hv_ne : v ≠ 0 := by
        intro hv0
        have h0 : fderiv ℂ (fun z' => atlasCoord C₂.phi (C₂.Q (γX t) a₀' b₀' z') j₀) (γZ' t) w' = 0 := by
          have hs : HasFDerivAt (fun z' => atlasCoord C₂.phi (C₂.Q (γX t) a₀' b₀' z') j₀)
              ((fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q q.1 a₀' b₀' q.2) j₀) (γX t, γZ' t)).comp
                (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ))) (γZ' t) := by
            simpa only [Function.comp_def] using (hBox.2.2.2.2.2.1.differentiableAt (by decide)).hasFDerivAt.comp
              (γZ' t) (hasFDerivAt_prodMk_right (𝕜 := ℂ) (γX t) (γZ' t))
          rw [hs.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]; rwa [hv0] at hker2
        have hw'0 : w' = 0 := hBox.2.2.2.2.2.2.2.2.2.1.2.1.2 a₀' b₀' (γZ' t) j₀ hPt.1 (by rwa [map_zero])
        rw [hv0, hw'0, show ((0 : MPt), (0 : ℂ × ℂ)) = 0 from rfl, map_zero] at hTh2
        exact zero_ne_one hTh2
      have hdet := hBox.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      obtain ⟨u, hu⟩ : ∃ u : MPt, metricPair (g (γX t)) v u ≠ 0 := by
        by_contra! hzero
        have htr : (g (γX t)).transpose.mulVec v = 0 := by
          ext m
          have h1 : dotProduct v ((g (γX t)).mulVec (Pi.single m 1)) = (g (γX t)).transpose.mulVec v m := by
            simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_comm]
          rw [← h1]; exact hzero (Pi.single m 1)
        have hmul := congrArg ((g (γX t)).transpose)⁻¹.mulVec htr
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hdet)),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
        exact hv_ne hmul
      have hP1 := hBox.2.2.2.2.2.2.2.2.2.2.2.2.1.2 a₀ b₀ (γZ t) i₀ hPt.2.2.2.1 v w₁ hker1 u
      have hP2 := hBox.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a₀' b₀' (γZ' t) j₀ hPt.1 v w' hker2 u
      have hK := hBox.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a₀ b₀ (γZ t) i₀ j₀ (u₁ i₀ j₀ y) hPt.2.2.2.1
        (by rw [hPt.2.2.2.2.1]; exact hY.1) (by rw [hPt.2.2.2.2.1]; exact hY.2.1)
        (by rw [hPt.2.2.2.2.1]; exact (hu₁ i₀ y j₀ hY.1 hY.2.1).2) a₀' b₀' (γZ' t)
        (by
          rw [hPt.2.2.2.2.1]
          exact ar_atlasSame_trans hA₂
            (⟨hY.2.1, rfl⟩ : AtlasSame C₂.O C₂.phi (f₁ (i₀, y)) (j₀, w))
            (ar_atlasSame_symm hA₂ (⟨hPt.1, hPt.2.1⟩ : AtlasSame C₂.O C₂.phi (C₂.Q (γX t) a₀' b₀' (γZ' t)) (j₀, w))))
        hPt.1 u
      rw [fderiv_id, ContinuousLinearMap.id_apply] at hK
      unfold affineVerticalPairing at hP1 hP2
      rw [hTh2, one_mul, hK] at hP2
      have hSky1Ne : skyKod C₁.phi C₁.alpha C₁.Q (γX t) u a₀ b₀ (γZ t) i₀ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hP1; exact hu hP1
      have hTh1Eq : fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₁.tau q.1 a₀ b₀ q.2 i₀) (γX t, γZ t) (v, w₁) = u₁ i₀ j₀ y := by
        have hEq : fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₁.tau q.1 a₀ b₀ q.2 i₀) (γX t, γZ t) (v, w₁) *
            skyKod C₁.phi C₁.alpha C₁.Q (γX t) u a₀ b₀ (γZ t) i₀ =
            u₁ i₀ j₀ y * skyKod C₁.phi C₁.alpha C₁.Q (γX t) u a₀ b₀ (γZ t) i₀ :=
          hP1.symm.trans hP2
        exact mul_right_cancel₀ hSky1Ne hEq
      have hΦd : HasDerivAt Φ
          (1 - (u₁ i₀ j₀ y)⁻¹ * fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C₁.tau q.1 a₀ b₀ q.2 i₀) (γX t, γZ t) (v, w₁)) t :=
        (hasDerivAt_id t).sub (hT1_deriv.const_mul _)
      rw [hΦd.deriv, hTh1Eq, inv_mul_cancel₀ (hu₁ i₀ y j₀ hY.1 hY.2.1).1, sub_self]
    intro t ht
    have hConst : Φ t = Φ tau₀' :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball tau₀' δ).isPreconnected
        hΦdiff hΦzero ht (Metric.mem_ball_self hδ)
    have hPt := hPtInfo t ht
    refine ⟨hPt.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2.1, hPt.2.2.2.2.1, hPt.2.2.2.2.2, ?_⟩
    change t - (u₁ i₀ j₀ y)⁻¹ * C₁.tau (γX t) a₀ b₀ (γZ t) i₀ = s_loc y at hConst
    linear_combination hConst
  -- Assemble all conclusions!
  refine ⟨⟨i₀, j₀, y₀, a₀', b₀', z₀', e', w₀, tau₀', δ, ε, s_loc⟩, hδ, hε,
    hi₀, hy₀Eq, hj₀, hw₀Eq, rfl, he'Src, he'Eq,
    fun p hp => (hBallBox (hProdBall p.1 hp.1 p.2 hp.2)).1,
    fun p hp => (hBallBox (hProdBall p.1 hp.1 p.2 hp.2)).2.1.contDiffWithinAt,
    fun y hy => let hY := hBallY (by rwa [← h2ε]); ⟨hY.1, hY.2.1, hY.2.2.1⟩,
    hs_locD,
    fun y hy t ht => let hF := hFiberConst y hy t ht;
      ⟨hF.1, hF.2.1, hF.2.2.1, a₀, b₀, L₁ ((e'.symm (F y, t)).1, y), hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2⟩,
    ?_, ?_⟩
  · -- Near `x = 0`, any sky point landing in `ball y₀ (2 * ε)` and `ball tau₀' δ` obeys `s_loc`!
    filter_upwards [Metric.ball_mem_nhds (0 : MPt) hrXY, hObj₁.1.2.2.2, hObj₂.1.2.2.2, hLift₁, hLift₂] with
      x hxBall hSky1x hSky2x hLift1x hLift2x a b a' b' z z' hiX y hy hIm hJ hTauMem
    have hyrY : y ∈ Metric.ball y₀ rY := by rwa [← h2ε]
    have hY := hBallY hyrY
    have hXY := hXY_of x hxBall y hyrY
    have hSm2 : AtlasSame C₂.O C₂.phi (C₂.Q x a₀' b₀' (L₂ (x, F y))) (j₀, F y) :=
      hL₂Spec _ hXY.1 ⟨a', b', z', ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hIm) ⟨hY.2.1, rfl⟩⟩
    have hSameQ2 := ar_atlasSame_trans hA₂ hSm2 (ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hY.2.1, rfl⟩) hIm)
    have hp1p1_2 := hSky2x.2.1.1 _ _ _ _ _ _ hSameQ2
    have hTau2Eq := ar_p1p1_tau_eq hA₂ hSky2x hLift2x hp1p1_2 hSm2.1 hJ
    have he'Val : e' (x, L₂ (x, F y)) = (F y, C₂.tau x a' b' z' j₀) := by
      rw [he'Eq]; exact Prod.ext hSm2.2 hTau2Eq
    have hSymmEq : e'.symm (F y, C₂.tau x a' b' z' j₀) = (x, L₂ (x, F y)) := by
      rw [← he'Val]; exact e'.left_inv hXY.2
    have hF := hFiberConst y hy (C₂.tau x a' b' z' j₀) hTauMem
    have hxEq : (e'.symm (F y, C₂.tau x a' b' z' j₀)).1 = x := congrArg Prod.fst hSymmEq
    dsimp only at hF
    rw [hxEq] at hF
    have hSameQ1 : AtlasSame C₁.O C₁.phi (C₁.Q x a₀ b₀ (L₁ (x, y))) (C₁.Q x a b z) :=
      ar_atlasSame_trans hA₁
        (⟨hF.2.2.2.1, hF.2.2.2.2.1⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x a₀ b₀ (L₁ (x, y))) (i₀, y))
        (ar_atlasSame_symm hA₁ (⟨hiX, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x a b z) (i₀, y)))
    have hp1p1_1 := hSky1x.2.1.1 _ _ _ _ _ _ hSameQ1
    have hTau1Eq := ar_p1p1_tau_eq hA₁ hSky1x hLift1x hp1p1_1 hF.2.2.2.1 hiX
    rw [hTau1Eq] at hF
    exact hF.2.2.2.2.2.2
  · -- Central sky points in `closedBall y₀ ε` land in `ball tau₀' δ`, plus `F y₀ = w₀`!
    refine ⟨?_, hfw₀⟩
    intro a b a' b' z z' hi0 hy0 hIm hJ
    have hyBall : atlasCoord C₁.phi (C₁.Q 0 a b z) i₀ ∈ Metric.ball y₀ rY := by
      have h1 : dist (atlasCoord C₁.phi (C₁.Q 0 a b z) i₀) y₀ ≤ ε := Metric.mem_closedBall.mp hy0
      exact Metric.mem_ball.mpr (lt_of_le_of_lt h1 (by linarith))
    have hY := hBallY hyBall
    have hXY0 := hXY_of 0 (Metric.mem_ball_self hrXY) _ hyBall
    have hSm2 : AtlasSame C₂.O C₂.phi (C₂.Q 0 a₀' b₀' (L₂ (0, F (atlasCoord C₁.phi (C₁.Q 0 a b z) i₀))))
        (j₀, F (atlasCoord C₁.phi (C₁.Q 0 a b z) i₀)) :=
      hL₂Spec _ hXY0.1 ⟨a', b', z', ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hIm) ⟨hY.2.1, rfl⟩⟩
    have hSameQ2 := ar_atlasSame_trans hA₂ hSm2 (ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hY.2.1, rfl⟩) hIm)
    have hp1p1 := hObj₂.1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ hSameQ2
    have hTauEq := ar_p1p1_tau_eq hA₂ hObj₂.1.2.2.2.self_of_nhds hLift₂.self_of_nhds hp1p1 hSm2.1 hJ
    rw [← hTauEq]
    exact hY.2.2.2.2

private lemma ar_unit_cocycle
    {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hA₁ : IsHoloAtlas 5 C₁.U C₁.O C₁.phi) (hCon₁ : IsHoloContact C₁.U C₁.O C₁.phi C₁.alpha C₁.c)
    (hA₂ : IsHoloAtlas 5 C₂.U C₂.O C₂.phi) (hCon₂ : IsHoloContact C₂.U C₂.O C₂.phi C₂.alpha C₂.c)
    {V₁ : ι → Set (Fin 5 → ℂ)} {f₁ : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)}
    (hV₁ : ∀ i, IsOpen (V₁ i) ∧ V₁ i ⊆ C₁.U i)
    (hf₁ : IsAtlasMapOn C₁.O C₁.phi C₂.O C₂.phi V₁ f₁)
    {u₁ : ι → κ → (Fin 5 → ℂ) → ℂ}
    (hu₁ : ∀ i y j, y ∈ V₁ i → AtlasInChart C₂.O (f₁ (i, y)) j →
      ∀ v, C₂.alpha j (atlasCoord C₂.phi (f₁ (i, y)) j)
        (fderiv ℂ (fun u => atlasCoord C₂.phi (f₁ (i, u)) j) y v) = u₁ i j y * C₁.alpha i y v)
    {i i₂ : ι} {j j₂ : κ} {y y₂ : Fin 5 → ℂ}
    (hy : y ∈ V₁ i) (hy₂ : y₂ ∈ V₁ i₂)
    (hSame : AtlasSame C₁.O C₁.phi (i, y) (i₂, y₂))
    (hj : AtlasInChart C₂.O (f₁ (i, y)) j) (hj₂ : AtlasInChart C₂.O (f₁ (i₂, y₂)) j₂) :
    u₁ i₂ j₂ y₂ * C₁.c i i₂ y = C₂.c j j₂ (atlasCoord C₂.phi (f₁ (i, y)) j) * u₁ i j y := by
  have hyO : y ∈ C₁.O i i₂ := hSame.1
  have hyEq : C₁.phi i i₂ y = y₂ := hSame.2
  have hfSame : AtlasSame C₂.O C₂.phi (f₁ (i, y)) (f₁ (i₂, y₂)) := hf₁.1 (i, y) (i₂, y₂) hy hy₂ hSame
  have hj₂At := ar_atlasInChart_of_same hA₂ (ar_atlasSame_symm hA₂ hfSame) hj₂
  have hO₂ := ar_atlasCoord_overlap hA₂ hj hj₂At.1
  let y' := atlasCoord C₂.phi (f₁ (i, y)) j
  have hF₁ := ar_atlasMap_inChart hA₂ (hf₁.2 (i, y) hy) hj
  have hF₂ := ar_atlasMap_inChart hA₂ (hf₁.2 (i₂, y₂) hy₂) hj₂
  have hφ₁D : DifferentiableAt ℂ (C₁.phi i i₂) y := (hA₁.2.2.2.1 i i₂ y hyO).differentiableAt ((hA₁.2.1 i i₂).1.mem_nhds hyO)
  have hφ₂D : DifferentiableAt ℂ (C₂.phi j j₂) y' := (hA₂.2.2.2.1 j j₂ y' hO₂.1).differentiableAt ((hA₂.2.1 j j₂).1.mem_nhds hO₂.1)
  have hEvEq : (fun u => atlasCoord C₂.phi (f₁ (i₂, C₁.phi i i₂ u)) j₂) =ᶠ[𝓝 y]
      fun u => C₂.phi j j₂ (atlasCoord C₂.phi (f₁ (i, u)) j) := by
    have hT1 : Tendsto (C₁.phi i i₂) (𝓝 y) (𝓝 y₂) := by rw [← hyEq]; exact hφ₁D.continuousAt.tendsto
    filter_upwards [(hV₁ i).1.mem_nhds hy, (hA₁.2.1 i i₂).1.mem_nhds hyO,
      hT1.eventually ((hV₁ i₂).1.mem_nhds hy₂), hF₁.1, hT1.eventually hF₂.1,
      hF₁.2.continuousAt.preimage_mem_nhds ((hA₂.2.1 j j₂).1.mem_nhds hO₂.1)] with u h1 h2 h3 h4 h5 h6
    have hs := hf₁.1 (i, u) (i₂, C₁.phi i i₂ u) h1 h3 ⟨h2, rfl⟩
    have hj2u := ar_atlasInChart_of_same hA₂ (ar_atlasSame_symm hA₂ hs) h5
    exact hj2u.2.symm.trans (ar_atlasCoord_overlap hA₂ h4 hj2u.1).2.symm
  have hLHS : HasFDerivAt (fun u => atlasCoord C₂.phi (f₁ (i₂, C₁.phi i i₂ u)) j₂)
      ((fderiv ℂ (fun u => atlasCoord C₂.phi (f₁ (i₂, u)) j₂) y₂).comp (fderiv ℂ (C₁.phi i i₂) y)) y := by
    have h1 : HasFDerivAt (fun u => atlasCoord C₂.phi (f₁ (i₂, u)) j₂)
        (fderiv ℂ (fun u => atlasCoord C₂.phi (f₁ (i₂, u)) j₂) y₂) (C₁.phi i i₂ y) := by
      rw [hyEq]; exact hF₂.2.hasFDerivAt
    simpa only [Function.comp_def] using h1.comp y hφ₁D.hasFDerivAt
  have hRHS : HasFDerivAt (fun u => C₂.phi j j₂ (atlasCoord C₂.phi (f₁ (i, u)) j))
      ((fderiv ℂ (C₂.phi j j₂) y').comp (fderiv ℂ (fun u => atlasCoord C₂.phi (f₁ (i, u)) j) y)) y := by
    simpa only [Function.comp_def] using hφ₂D.hasFDerivAt.comp y hF₁.2.hasFDerivAt
  have hEqD := (hLHS.congr_of_eventuallyEq hEvEq.symm).unique hRHS
  have hαNe : C₁.alpha i y ≠ 0 := hCon₁.2.2.1 i y ((hV₁ i).2 hy)
  obtain ⟨v, hv⟩ : ∃ v : Fin 5 → ℂ, C₁.alpha i y v ≠ 0 := by
    by_contra! h0; exact hαNe (ContinuousLinearMap.ext fun v => h0 v)
  have hApp := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) => C₂.alpha j₂ (C₂.phi j j₂ y') (L v)) hEqD
  simp only [ContinuousLinearMap.comp_apply] at hApp
  have hy2' : C₂.phi j j₂ y' = atlasCoord C₂.phi (f₁ (i₂, y₂)) j₂ := hO₂.2.trans hj₂At.2
  have hL1 : C₂.alpha j₂ (C₂.phi j j₂ y') (fderiv ℂ (fun u => atlasCoord C₂.phi (f₁ (i₂, u)) j₂) y₂ (fderiv ℂ (C₁.phi i i₂) y v)) =
      u₁ i₂ j₂ y₂ * C₁.alpha i₂ y₂ (fderiv ℂ (C₁.phi i i₂) y v) := by
    rw [hy2']; exact hu₁ i₂ y₂ j₂ hy₂ hj₂ _
  have hL2 : C₁.alpha i₂ y₂ (fderiv ℂ (C₁.phi i i₂) y v) = C₁.c i i₂ y * C₁.alpha i y v := by
    rw [← hyEq]; exact hCon₁.2.2.2.2 i i₂ y hyO v
  have hR1 : C₂.alpha j₂ (C₂.phi j j₂ y') (fderiv ℂ (C₂.phi j j₂) y' (fderiv ℂ (fun u => atlasCoord C₂.phi (f₁ (i, u)) j) y v)) =
      C₂.c j j₂ y' * (u₁ i j y * C₁.alpha i y v) := by
    rw [hCon₂.2.2.2.2 j j₂ y' hO₂.1, hu₁ i y j hy hj v]
  rw [hL1, hL2, hR1] at hApp
  have hMul : (u₁ i₂ j₂ y₂ * C₁.c i i₂ y) * C₁.alpha i y v = (C₂.c j j₂ y' * u₁ i j y) * C₁.alpha i y v := by
    linear_combination hApp
  exact mul_right_cancel₀ hv hMul

private lemma ar_c_inv {ι : Type} {U O φ c}
    (hAt : IsHoloAtlas (ι := ι) 5 U O φ) (hLB : IsHoloLineBundle U O φ c)
    {i j : ι} {y : Fin 5 → ℂ} (hy : y ∈ O i j) :
    c j i (φ i j y) * c i j y = 1 := by
  have hji := hAt.2.2.2.2.1 i j hy
  have h := hLB.2.2 i j i y hy hji
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h
  exact h

private lemma ar_sTrans_of_tau
    {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hA₁ : IsHoloAtlas 5 C₁.U C₁.O C₁.phi) (hLB₁ : IsHoloLineBundle C₁.U C₁.O C₁.phi C₁.c)
    (hA₂ : IsHoloAtlas 5 C₂.U C₂.O C₂.phi) (hLB₂ : IsHoloLineBundle C₂.U C₂.O C₂.phi C₂.c)
    {u₁ : ι → κ → (Fin 5 → ℂ) → ℂ}
    {i i₀ : ι} {j j₀ : κ} {t₁ t₁₀ t₂ t₂₀ s₀ : ℂ}
    {yV y₀V wV w₀V : Fin 5 → ℂ}
    (hyO : yV ∈ C₁.O i i₀) (hwO : w₀V ∈ C₂.O j₀ j) (hwEq : C₂.phi j₀ j w₀V = wV)
    (_huNz : u₁ i j yV ≠ 0) (_hu₀Nz : u₁ i₀ j₀ y₀V ≠ 0)
    (huCoc : u₁ i₀ j₀ y₀V * C₁.c i i₀ yV = C₂.c j j₀ wV * u₁ i j yV)
    (ht1 : t₁₀ = (C₁.c i i₀ yV)⁻¹ * t₁ + C₁.a i i₀ yV)
    (ht2 : t₂ = (C₂.c j₀ j w₀V)⁻¹ * t₂₀ + C₂.a j₀ j w₀V)
    (hLoc : t₂₀ = (u₁ i₀ j₀ y₀V)⁻¹ * t₁₀ + s₀) :
    t₂ = (u₁ i j yV)⁻¹ * t₁ +
      ((C₂.c j₀ j w₀V)⁻¹ * ((u₁ i₀ j₀ y₀V)⁻¹ * C₁.a i i₀ yV + s₀) + C₂.a j₀ j w₀V) := by
  have _hc1 : C₁.c i i₀ yV ≠ 0 := ar_c_ne_zero hA₁ hLB₁ hyO
  have _hc2 : C₂.c j₀ j w₀V ≠ 0 := ar_c_ne_zero hA₂ hLB₂ hwO
  have hc2inv : C₂.c j j₀ wV * C₂.c j₀ j w₀V = 1 := by
    rw [← hwEq]; exact ar_c_inv hA₂ hLB₂ hwO
  have hCoeff : (C₂.c j₀ j w₀V)⁻¹ * (u₁ i₀ j₀ y₀V)⁻¹ * (C₁.c i i₀ yV)⁻¹ = (u₁ i j yV)⁻¹ := by
    have h1 : C₂.c j₀ j w₀V * (u₁ i₀ j₀ y₀V * C₁.c i i₀ yV) = u₁ i j yV := by
      rw [huCoc, ← mul_assoc, mul_comm (C₂.c j₀ j w₀V), hc2inv, one_mul]
    rw [← h1, mul_inv, mul_inv, mul_assoc]
  rw [ht2, hLoc, ht1]
  have hExp : (C₂.c j₀ j w₀V)⁻¹ * ((u₁ i₀ j₀ y₀V)⁻¹ * ((C₁.c i i₀ yV)⁻¹ * t₁ + C₁.a i i₀ yV) + s₀) + C₂.a j₀ j w₀V =
      ((C₂.c j₀ j w₀V)⁻¹ * (u₁ i₀ j₀ y₀V)⁻¹ * (C₁.c i i₀ yV)⁻¹) * t₁ +
      ((C₂.c j₀ j w₀V)⁻¹ * ((u₁ i₀ j₀ y₀V)⁻¹ * C₁.a i i₀ yV + s₀) + C₂.a j₀ j w₀V) := by ring
  rw [hExp, hCoeff]

private lemma ar_sTrans_cocycle
    {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hA₁ : IsHoloAtlas 5 C₁.U C₁.O C₁.phi) (hLB₁ : IsHoloLineBundle C₁.U C₁.O C₁.phi C₁.c)
    (hTor₁ : IsCalibratedAffineTorsor C₁.U C₁.O C₁.phi C₁.c C₁.a)
    (hA₂ : IsHoloAtlas 5 C₂.U C₂.O C₂.phi) (hLB₂ : IsHoloLineBundle C₂.U C₂.O C₂.phi C₂.c)
    (hTor₂ : IsCalibratedAffineTorsor C₂.U C₂.O C₂.phi C₂.c C₂.a)
    {u₁ : ι → κ → (Fin 5 → ℂ) → ℂ}
    {i i₂ i₀ : ι} {j j₂ j₀ : κ} {y y₂ y₀ w w₂ w₀ : Fin 5 → ℂ} {s₀ : ℂ}
    (hy12 : y ∈ C₁.O i i₂) (hy12Eq : C₁.phi i i₂ y = y₂)
    (hy20 : y₂ ∈ C₁.O i₂ i₀) (_hy20Eq : C₁.phi i₂ i₀ y₂ = y₀)
    (hw0j : w₀ ∈ C₂.O j₀ j) (hw0jEq : C₂.phi j₀ j w₀ = w)
    (hwjj2 : w ∈ C₂.O j j₂) (hwjj2Eq : C₂.phi j j₂ w = w₂)
    (_hu₂Nz : u₁ i₂ j₂ y₂ ≠ 0) (_hu₀Nz : u₁ i₀ j₀ y₀ ≠ 0)
    (huCoc₂ : u₁ i₀ j₀ y₀ * C₁.c i₂ i₀ y₂ = C₂.c j₂ j₀ w₂ * u₁ i₂ j₂ y₂) :
    let s1 := (C₂.c j₀ j w₀)⁻¹ * ((u₁ i₀ j₀ y₀)⁻¹ * C₁.a i i₀ y + s₀) + C₂.a j₀ j w₀
    let s2 := (C₂.c j₀ j₂ w₀)⁻¹ * ((u₁ i₀ j₀ y₀)⁻¹ * C₁.a i₂ i₀ y₂ + s₀) + C₂.a j₀ j₂ w₀
    (u₁ i₂ j₂ y₂)⁻¹ * C₁.a i i₂ y + s2 = (C₂.c j j₂ w)⁻¹ * s1 + C₂.a j j₂ w := by
  have hy20' : C₁.phi i i₂ y ∈ C₁.O i₂ i₀ := by rwa [hy12Eq]
  have hwjj2' : C₂.phi j₀ j w₀ ∈ C₂.O j j₂ := by rwa [hw0jEq]
  have ha1 : C₁.a i i₀ y = C₁.a i₂ i₀ y₂ + (C₁.c i₂ i₀ y₂)⁻¹ * C₁.a i i₂ y := by
    have h := hTor₁.2.2 i i₂ i₀ y hy12 hy20'; rwa [hy12Eq] at h
  have hc2_coc : C₂.c j₀ j₂ w₀ = C₂.c j j₂ w * C₂.c j₀ j w₀ := by
    have h := hLB₂.2.2 j₀ j j₂ w₀ hw0j hwjj2'; rw [hw0jEq] at h; exact h.symm
  have ha2 : C₂.a j₀ j₂ w₀ = C₂.a j j₂ w + (C₂.c j j₂ w)⁻¹ * C₂.a j₀ j w₀ := by
    have h := hTor₂.2.2 j₀ j j₂ w₀ hw0j hwjj2'; rwa [hw0jEq] at h
  have hw0j2 := hA₂.2.2.2.2.2.2.1 j₀ j j₂ w₀ hw0j hwjj2'
  have hc2inv : C₂.c j₂ j₀ w₂ * C₂.c j₀ j₂ w₀ = 1 := by
    rw [← hwjj2Eq, ← hw0jEq, hw0j2.2]; exact ar_c_inv hA₂ hLB₂ hw0j2.1
  have hc1_20 : C₁.c i₂ i₀ y₂ ≠ 0 := ar_c_ne_zero hA₁ hLB₁ hy20
  have hc2_0j2 : C₂.c j₀ j₂ w₀ ≠ 0 := ar_c_ne_zero hA₂ hLB₂ hw0j2.1
  have hCoeff : (C₂.c j₀ j₂ w₀)⁻¹ * (u₁ i₀ j₀ y₀)⁻¹ * (C₁.c i₂ i₀ y₂)⁻¹ = (u₁ i₂ j₂ y₂)⁻¹ := by
    have h1 : C₂.c j₀ j₂ w₀ * (u₁ i₀ j₀ y₀ * C₁.c i₂ i₀ y₂) = u₁ i₂ j₂ y₂ := by
      rw [huCoc₂, ← mul_assoc, mul_comm (C₂.c j₀ j₂ w₀), hc2inv, one_mul]
    rw [← h1, mul_inv, mul_inv, mul_assoc]
  dsimp only
  rw [ha1, ha2, hc2_coc, mul_inv]
  have h1 : (C₂.c j j₂ w)⁻¹ * ((C₂.c j₀ j w₀)⁻¹ * ((u₁ i₀ j₀ y₀)⁻¹ *
      (C₁.a i₂ i₀ y₂ + (C₁.c i₂ i₀ y₂)⁻¹ * C₁.a i i₂ y) + s₀) + C₂.a j₀ j w₀) + C₂.a j j₂ w =
      ((C₂.c j j₂ w)⁻¹ * (C₂.c j₀ j w₀)⁻¹ * (u₁ i₀ j₀ y₀)⁻¹ * (C₁.c i₂ i₀ y₂)⁻¹) * C₁.a i i₂ y +
      (((C₂.c j j₂ w)⁻¹ * (C₂.c j₀ j w₀)⁻¹) * ((u₁ i₀ j₀ y₀)⁻¹ * C₁.a i₂ i₀ y₂ + s₀) +
        (C₂.a j j₂ w + (C₂.c j j₂ w)⁻¹ * C₂.a j₀ j w₀)) := by ring
  rw [h1]
  have h2 : (C₂.c j j₂ w)⁻¹ * (C₂.c j₀ j w₀)⁻¹ = (C₂.c j₀ j₂ w₀)⁻¹ := by rw [hc2_coc, mul_inv]
  rw [h2, hCoeff]

private lemma ar_lift_contact_to_affine
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    {Λ : ℂ} {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hObj₁ : IsCalibratedAffineObject Λ C₁) (hObj₂ : IsCalibratedAffineObject Λ C₂)
    {g : MetricField} (hRec₁ : CalibratedAffineRecovers C₁ g) (hRec₂ : CalibratedAffineRecovers C₂ g)
    {V₁ : ι → Set (Fin 5 → ℂ)} {W₁ : κ → Set (Fin 5 → ℂ)}
    {f₁ : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)} {bk₁ : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)}
    (hV₁ : IsAtlasNbhd C₁.U C₁.O C₁.phi V₁ {p | ∃ a b z, p = C₁.Q 0 a b z})
    (hW₁ : IsAtlasNbhd C₂.U C₂.O C₂.phi W₁ {q | ∃ a b z, q = C₂.Q 0 a b z})
    (hf₁ : IsAtlasMapOn C₁.O C₁.phi C₂.O C₂.phi V₁ f₁)
    (hbk₁ : IsAtlasMapOn C₂.O C₂.phi C₁.O C₁.phi W₁ bk₁)
    (hinv₁ : ∀ p q, AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ p q ↔ AtlasMapsTo C₂.O C₂.phi C₁.O C₁.phi W₁ bk₁ q p)
    (u₁ : ι → κ → (Fin 5 → ℂ) → ℂ)
    (hu₁D : ∀ i j, DifferentiableOn ℂ (u₁ i j) {y | y ∈ V₁ i ∧ AtlasInChart C₂.O (f₁ (i, y)) j})
    (hu₁ : ∀ i y j, y ∈ V₁ i → AtlasInChart C₂.O (f₁ (i, y)) j →
      u₁ i j y ≠ 0 ∧ ∀ v, C₂.alpha j (atlasCoord C₂.phi (f₁ (i, y)) j)
        (fderiv ℂ (fun u => atlasCoord C₂.phi (f₁ (i, u)) j) y v) = u₁ i j y * C₁.alpha i y v)
    (hSky₁₂ : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ,
      (∀ a b z, AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q x a b z)
        (C₂.Q x (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) ∧
      (∀ (d : Bool × Bool) (w : ℂ × ℂ), ∃ a b z,
        AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q x a b z) (C₂.Q x d.1 d.2 w))) :
    ∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C₁ C₂ h ∧ h.base = id := by
  classical
  have hA₁ := hObj₁.1.1; have hA₂ := hObj₂.1.1
  have hCon₁ := hObj₁.1.2.1; have hCon₂ := hObj₂.1.2.1
  have hLB₁ := hCon₁.1; have hLB₂ := hCon₂.1
  have hTor₁ := hObj₁.2.2.2.1; have hTor₂ := hObj₂.2.2.2.1
  have hLift₁ := hObj₁.2.2.2.2.1; have hLift₂ := hObj₂.2.2.2.2.1
  have huCoc : ∀ {i i₂ : ι} {j j₂ : κ} {y y₂ : Fin 5 → ℂ},
      y ∈ V₁ i → y₂ ∈ V₁ i₂ → AtlasSame C₁.O C₁.phi (i, y) (i₂, y₂) →
      AtlasInChart C₂.O (f₁ (i, y)) j → AtlasInChart C₂.O (f₁ (i₂, y₂)) j₂ →
      u₁ i₂ j₂ y₂ * C₁.c i i₂ y = C₂.c j j₂ (atlasCoord C₂.phi (f₁ (i, y)) j) * u₁ i j y :=
    fun hy hy₂ hS hj hj₂ =>
      ar_unit_cocycle hA₁ hCon₁ hA₂ hCon₂ hV₁.1 hf₁ (fun i y j hy hj => (hu₁ i y j hy hj).2) hy hy₂ hS hj hj₂
  -- 1. Extract a local shift patch at every central sky point `(a, b, z)` (depth-1 Classical.choose!)
  let mkPatch : Bool × Bool × (ℂ × ℂ) → ARShiftPatch ι κ := fun q =>
    Classical.choose (ar_local_shift_patch hBridge hLift hChain hChart hObj₁ hObj₂ hRec₁ hRec₂
      hV₁ hW₁ hf₁ hbk₁ hinv₁ hu₁D hu₁ hSky₁₂ q.1 q.2.1 q.2.2)
  have hPatchSpec : ∀ q : Bool × Bool × (ℂ × ℂ),
      let P := mkPatch q
      0 < P.δ ∧ 0 < P.ε ∧
      AtlasInChart C₁.O (C₁.Q 0 q.1 q.2.1 q.2.2) P.i₀ ∧ P.y₀ = atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) P.i₀ ∧
      AtlasInChart C₂.O (C₂.Q 0 P.a₀' P.b₀' P.z₀') P.j₀ ∧ P.w₀ = atlasCoord C₂.phi (C₂.Q 0 P.a₀' P.b₀' P.z₀') P.j₀ ∧
      P.tau₀' = C₂.tau 0 P.a₀' P.b₀' P.z₀' P.j₀ ∧
      (0, P.z₀') ∈ P.e'.source ∧
      (∀ p, P.e' p = (atlasCoord C₂.phi (C₂.Q p.1 P.a₀' P.b₀' p.2) P.j₀, C₂.tau p.1 P.a₀' P.b₀' p.2 P.j₀)) ∧
      (Metric.ball P.w₀ P.δ ×ˢ Metric.ball P.tau₀' P.δ ⊆ P.e'.target) ∧
      ContDiffOn ℂ 2 P.e'.symm (Metric.ball P.w₀ P.δ ×ˢ Metric.ball P.tau₀' P.δ) ∧
      (∀ y ∈ Metric.ball P.y₀ (2 * P.ε), y ∈ V₁ P.i₀ ∧ AtlasInChart C₂.O (f₁ (P.i₀, y)) P.j₀ ∧
        atlasCoord C₂.phi (f₁ (P.i₀, y)) P.j₀ ∈ Metric.ball P.w₀ P.δ) ∧
      DifferentiableOn ℂ P.s_loc (Metric.ball P.y₀ (2 * P.ε)) ∧
      (∀ y ∈ Metric.ball P.y₀ (2 * P.ε), ∀ t ∈ Metric.ball P.tau₀' P.δ,
        let w := atlasCoord C₂.phi (f₁ (P.i₀, y)) P.j₀
        let x := (P.e'.symm (w, t)).1
        let z' := (P.e'.symm (w, t)).2
        AtlasInChart C₂.O (C₂.Q x P.a₀' P.b₀' z') P.j₀ ∧
        atlasCoord C₂.phi (C₂.Q x P.a₀' P.b₀' z') P.j₀ = w ∧
        C₂.tau x P.a₀' P.b₀' z' P.j₀ = t ∧
        ∃ (a b : Bool) (z : ℂ × ℂ),
          AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ ∧
          atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ = y ∧
          AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V₁ f₁ (C₁.Q x a b z) (C₂.Q x P.a₀' P.b₀' z') ∧
          t = (u₁ P.i₀ P.j₀ y)⁻¹ * C₁.tau x a b z P.i₀ + P.s_loc y) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
        AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ →
        let y := atlasCoord C₁.phi (C₁.Q x a b z) P.i₀
        y ∈ Metric.ball P.y₀ (2 * P.ε) →
        AtlasSame C₂.O C₂.phi (f₁ (P.i₀, y)) (C₂.Q x a' b' z') →
        AtlasInChart C₂.O (C₂.Q x a' b' z') P.j₀ →
        C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ →
        C₂.tau x a' b' z' P.j₀ = (u₁ P.i₀ P.j₀ y)⁻¹ * C₁.tau x a b z P.i₀ + P.s_loc y) ∧
      ((∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
        AtlasInChart C₁.O (C₁.Q 0 a b z) P.i₀ →
        atlasCoord C₁.phi (C₁.Q 0 a b z) P.i₀ ∈ Metric.closedBall P.y₀ P.ε →
        AtlasSame C₂.O C₂.phi (f₁ (P.i₀, atlasCoord C₁.phi (C₁.Q 0 a b z) P.i₀)) (C₂.Q 0 a' b' z') →
        AtlasInChart C₂.O (C₂.Q 0 a' b' z') P.j₀ →
        C₂.tau 0 a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ) ∧
        atlasCoord C₂.phi (f₁ (P.i₀, P.y₀)) P.j₀ = P.w₀) := fun q =>
    Classical.choose_spec (ar_local_shift_patch hBridge hLift hChain hChart hObj₁ hObj₂ hRec₁ hRec₂
      hV₁ hW₁ hf₁ hbk₁ hinv₁ hu₁D hu₁ hSky₁₂ q.1 q.2.1 q.2.2)
  -- 2. Cover the compact central sky `C₁.Q 0` with finitely many patches `S_pat` (half-radii `ε / 2`)
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨W_hol1, hW_hol1, hHol1⟩ := hObj₁.1.2.2.1
  have hFinAB : ∀ (a b : Bool), ∃ s : Finset (ℂ × ℂ), ∀ z ∈ K, ∃ z₀ ∈ s,
      let P := mkPatch (a, b, z₀)
      AtlasInChart C₁.O (C₁.Q 0 a b z) P.i₀ ∧ atlasCoord C₁.phi (C₁.Q 0 a b z) P.i₀ ∈ Metric.ball P.y₀ (P.ε / 2) := by
    intro a b
    let U_z : (ℂ × ℂ) → Set (ℂ × ℂ) := fun z₀ =>
      let P := mkPatch (a, b, z₀)
      {z | AtlasInChart C₁.O (C₁.Q 0 a b z) P.i₀ ∧ atlasCoord C₁.phi (C₁.Q 0 a b z) P.i₀ ∈ Metric.ball P.y₀ (P.ε / 2)}
    have hOpenU : ∀ z₀, IsOpen (U_z z₀) := by
      intro z₀
      rw [isOpen_iff_mem_nhds]
      intro z ⟨hIn, hMem⟩
      obtain ⟨k, hk⟩ := hHol1 a b (0, z) ⟨mem_of_mem_nhds hW_hol1, Set.mem_univ _⟩
      have hAt := ar_atlasHolAt_inChart hA₁ hk hIn
      have hT : Tendsto (fun w : ℂ × ℂ => ((0 : MPt), w)) (𝓝 z) (𝓝 ((0 : MPt), z)) :=
        continuousAt_const.prodMk continuousAt_id |>.tendsto
      filter_upwards [hT.eventually hAt.1,
        (hAt.2.continuousAt.tendsto.comp hT).eventually (Metric.isOpen_ball.mem_nhds hMem)] with w hw1 hw2
      exact ⟨hw1, hw2⟩
    have hCov : K ⊆ ⋃ z₀ : ℂ × ℂ, U_z z₀ := fun z _ => Set.mem_iUnion.mpr ⟨z, by
      have hP := hPatchSpec (a, b, z)
      refine ⟨hP.2.2.1, ?_⟩
      rw [← hP.2.2.2.1]; exact Metric.mem_ball_self (half_pos hP.2.1)⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover U_z hOpenU hCov
    exact ⟨s, fun z hz => by simpa only [U_z, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hs hz⟩
  choose sAB hsAB using hFinAB
  let S_pat : Finset (Bool × Bool × (ℂ × ℂ)) :=
    (Finset.univ : Finset (Bool × Bool)).biUnion fun ab => (sAB ab.1 ab.2).image fun z₀ => (ab.1, ab.2, z₀)
  have hPatCov : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ k ∈ S_pat,
      let P := mkPatch k
      AtlasInChart C₁.O (C₁.Q 0 a b z) P.i₀ ∧ atlasCoord C₁.phi (C₁.Q 0 a b z) P.i₀ ∈ Metric.ball P.y₀ (P.ε / 2) := by
    intro a b z
    obtain ⟨a₁, w₁, hp1, hw1⟩ := ar_p1_unit_disk a z.1
    obtain ⟨b₁, w₂, hp2, hw2⟩ := ar_p1_unit_disk b z.2
    obtain ⟨z₀, hz₀s, hIn, hMem⟩ := hsAB a₁ b₁ (w₁, w₂) ⟨hw1, hw2⟩
    have hSame := hObj₁.1.2.2.2.self_of_nhds.1 a₁ b₁ (w₁, w₂) a b z
      ⟨match hp1 with
        | Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩
        | Or.inr ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, by dsimp only; rw [h3]; exact inv_ne_zero h2, by dsimp only; rw [h3, inv_inv]⟩,
       match hp2 with
        | Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩
        | Or.inr ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, by dsimp only; rw [h3]; exact inv_ne_zero h2, by dsimp only; rw [h3, inv_inv]⟩⟩
    have hIn' := ar_atlasInChart_of_same hA₁ hSame hIn
    refine ⟨(a₁, b₁, z₀), Finset.mem_biUnion.mpr ⟨(a₁, b₁), Finset.mem_univ _, Finset.mem_image.mpr ⟨z₀, hz₀s, rfl⟩⟩,
      hIn'.1, by rw [hIn'.2]; exact hMem⟩
  -- 3. Common `x` neighborhood `W_all` where ALL patches in `S_pat` satisfy `hNear`
  have hW_all_mem : ∀ᶠ x in 𝓝 (0 : MPt),
      IsSkyAt C₁.O C₁.phi C₁.alpha C₁.c C₁.Q x ∧
      IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
        AtlasInChart C₁.O (C₁.Q x ab1 ab2 z) i → AtlasInChart C₁.O (C₁.Q x ab1 ab2 z) j →
        C₁.tau x ab1 ab2 z j = (C₁.c i j (atlasCoord C₁.phi (C₁.Q x ab1 ab2 z) i))⁻¹ * C₁.tau x ab1 ab2 z i +
          C₁.a i j (atlasCoord C₁.phi (C₁.Q x ab1 ab2 z) i)) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j1 j2 : κ),
        AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) j1 → AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) j2 →
        C₂.tau x ab1 ab2 z j2 = (C₂.c j1 j2 (atlasCoord C₂.phi (C₂.Q x ab1 ab2 z) j1))⁻¹ * C₂.tau x ab1 ab2 z j1 +
          C₂.a j1 j2 (atlasCoord C₂.phi (C₂.Q x ab1 ab2 z) j1)) ∧
      ∀ k ∈ S_pat, let P := mkPatch k
        ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
          AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ →
          let y := atlasCoord C₁.phi (C₁.Q x a b z) P.i₀
          y ∈ Metric.ball P.y₀ (2 * P.ε) →
          AtlasSame C₂.O C₂.phi (f₁ (P.i₀, y)) (C₂.Q x a' b' z') →
          AtlasInChart C₂.O (C₂.Q x a' b' z') P.j₀ →
          C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ →
          C₂.tau x a' b' z' P.j₀ = (u₁ P.i₀ P.j₀ y)⁻¹ * C₁.tau x a b z P.i₀ + P.s_loc y := by
    have hFinNear : ∀ᶠ x in 𝓝 (0 : MPt), ∀ k ∈ S_pat, let P := mkPatch k
        ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
          AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ →
          let y := atlasCoord C₁.phi (C₁.Q x a b z) P.i₀
          y ∈ Metric.ball P.y₀ (2 * P.ε) →
          AtlasSame C₂.O C₂.phi (f₁ (P.i₀, y)) (C₂.Q x a' b' z') →
          AtlasInChart C₂.O (C₂.Q x a' b' z') P.j₀ →
          C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ →
          C₂.tau x a' b' z' P.j₀ = (u₁ P.i₀ P.j₀ y)⁻¹ * C₁.tau x a b z P.i₀ + P.s_loc y := by
      rw [Filter.eventually_all_finset]
      intro k _
      exact (hPatchSpec k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    filter_upwards [hObj₁.1.2.2.2, hObj₂.1.2.2.2, hLift₁, hLift₂, hFinNear] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3.2.2.2.1, h4.2.2.2.1, h5⟩
  -- 4. Define the transported shift formula `sTrans k i j y`
  let sTrans : Bool × Bool × (ℂ × ℂ) → ι → κ → (Fin 5 → ℂ) → ℂ := fun k i j y =>
    let P := mkPatch k
    let yk := C₁.phi i P.i₀ y
    let wk := atlasCoord C₂.phi (f₁ (P.i₀, yk)) P.j₀
    (C₂.c P.j₀ j wk)⁻¹ * ((u₁ P.i₀ P.j₀ yk)⁻¹ * C₁.a i P.i₀ y + P.s_loc yk) + C₂.a P.j₀ j wk
  -- Helper: if `k ∈ S_pat` covers `(i, y)` and a sky at `x` satisfying `hW_all` passes through `(i, y)` with `tau ∈ ball P.tau₀' P.δ`,
  -- then `C₂.tau x a' b' z' j = (u₁ i j y)⁻¹ * C₁.tau x a b z i + sTrans k i j y`
  have hsTrans_from_sky : ∀ {k} (_ : k ∈ S_pat) {x a b a' b' z z' i j},
      (IsSkyAt C₁.O C₁.phi C₁.alpha C₁.c C₁.Q x ∧
       IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x ∧
       (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i1 i2 : ι),
         AtlasInChart C₁.O (C₁.Q x ab1 ab2 z) i1 → AtlasInChart C₁.O (C₁.Q x ab1 ab2 z) i2 →
         C₁.tau x ab1 ab2 z i2 = (C₁.c i1 i2 (atlasCoord C₁.phi (C₁.Q x ab1 ab2 z) i1))⁻¹ * C₁.tau x ab1 ab2 z i1 +
           C₁.a i1 i2 (atlasCoord C₁.phi (C₁.Q x ab1 ab2 z) i1)) ∧
       (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j1 j2 : κ),
         AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) j1 → AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) j2 →
         C₂.tau x ab1 ab2 z j2 = (C₂.c j1 j2 (atlasCoord C₂.phi (C₂.Q x ab1 ab2 z) j1))⁻¹ * C₂.tau x ab1 ab2 z j1 +
           C₂.a j1 j2 (atlasCoord C₂.phi (C₂.Q x ab1 ab2 z) j1)) ∧
       ∀ k' ∈ S_pat, let P := mkPatch k'
         ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
           AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ →
           let y := atlasCoord C₁.phi (C₁.Q x a b z) P.i₀
           y ∈ Metric.ball P.y₀ (2 * P.ε) →
           AtlasSame C₂.O C₂.phi (f₁ (P.i₀, y)) (C₂.Q x a' b' z') →
           AtlasInChart C₂.O (C₂.Q x a' b' z') P.j₀ →
           C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ →
           C₂.tau x a' b' z' P.j₀ = (u₁ P.i₀ P.j₀ y)⁻¹ * C₁.tau x a b z P.i₀ + P.s_loc y) →
      AtlasInChart C₁.O (C₁.Q x a b z) i →
      let y := atlasCoord C₁.phi (C₁.Q x a b z) i
      y ∈ V₁ i → AtlasInChart C₂.O (f₁ (i, y)) j →
      AtlasSame C₂.O C₂.phi (f₁ (i, y)) (C₂.Q x a' b' z') →
      AtlasInChart C₂.O (C₂.Q x a' b' z') j →
      let P := mkPatch k
      AtlasInChart C₁.O (i, y) P.i₀ →
      C₁.phi i P.i₀ y ∈ Metric.ball P.y₀ (2 * P.ε) →
      C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ →
      C₂.tau x a' b' z' j = (u₁ i j y)⁻¹ * C₁.tau x a b z i + sTrans k i j y := by
    intro k hk x a b a' b' z z' i j hWx hiX y hyV hjF hIm hjQ P hyPk hyBall hTauMem
    have hP := hPatchSpec k
    have hykSpec := hP.2.2.2.2.2.2.2.2.2.2.2.1 _ hyBall
    have hSameIK : AtlasSame C₁.O C₁.phi (C₁.Q x a b z) (P.i₀, C₁.phi i P.i₀ y) :=
      ar_atlasSame_trans hA₁ (⟨hiX, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x a b z) (i, y)) ⟨hyPk, rfl⟩
    have hfSameIK : AtlasSame C₂.O C₂.phi (f₁ (i, y)) (f₁ (P.i₀, C₁.phi i P.i₀ y)) :=
      hf₁.1 (i, y) (P.i₀, C₁.phi i P.i₀ y) hyV hykSpec.1 ⟨hyPk, rfl⟩
    have hImK : AtlasSame C₂.O C₂.phi (f₁ (P.i₀, C₁.phi i P.i₀ y)) (C₂.Q x a' b' z') :=
      ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hfSameIK) hIm
    have hjKQ := ar_atlasInChart_of_same hA₂ hImK hykSpec.2.1
    have hSameIKEq : atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ = C₁.phi i P.i₀ y := hSameIK.2
    have hLoc := hWx.2.2.2.2 k hk a b a' b' z z' hSameIK.1 (by rwa [hSameIKEq])
      (by rwa [hSameIKEq]) hjKQ.1 hTauMem
    rw [hSameIKEq] at hLoc
    have hTau1 := hWx.2.2.1 a b z i P.i₀ hiX hSameIK.1
    have hTau2 := hWx.2.2.2.1 a' b' z' P.j₀ j hjKQ.1 hjQ
    rw [hjKQ.2] at hTau2
    have hO2 := ar_atlasCoord_overlap hA₂ hjKQ.1 hjQ
    have hQ2j : atlasCoord C₂.phi (C₂.Q x a' b' z') j = atlasCoord C₂.phi (f₁ (i, y)) j :=
      (ar_atlasInChart_of_same hA₂ hIm hjF).2
    rw [hjKQ.2, hQ2j] at hO2
    exact ar_sTrans_of_tau hA₁ hLB₁ hA₂ hLB₂ hyPk hO2.1 hO2.2
      (hu₁ i y j hyV hjF).1 (hu₁ P.i₀ (C₁.phi i P.i₀ y) P.j₀ hykSpec.1 hykSpec.2.1).1
      (huCoc hyV hykSpec.1 ⟨hyPk, rfl⟩ hjF hykSpec.2.1) hTau1 hTau2 hLoc
  -- 5. Around each central sky point `q = (a₀, b₀, z₀)`, shrink a ball `r_q > 0` in chart `(mkPatch q).i₀`
  --    so EVERY `(i, yI)` landing in it is covered by some `k₀ ∈ S_pat` AND all patches in `S_pat` covering it give equal `sTrans`!
  have hPointShrink : ∀ q : Bool × Bool × (ℂ × ℂ),
      ∃ (r : ℝ), 0 < r ∧
        let Pq := mkPatch q
        Metric.ball Pq.y₀ r ⊆ Metric.ball Pq.y₀ (2 * Pq.ε) ∧
        ∀ y ∈ Metric.ball Pq.y₀ r,
          (∃ k₀ ∈ S_pat, let P₀ := mkPatch k₀
            AtlasInChart C₁.O (Pq.i₀, y) P₀.i₀ ∧ C₁.phi Pq.i₀ P₀.i₀ y ∈ Metric.ball P₀.y₀ (P₀.ε / 2)) ∧
          ∀ (i : ι) (j : κ) (yI : Fin 5 → ℂ), yI ∈ V₁ i → AtlasSame C₁.O C₁.phi (i, yI) (Pq.i₀, y) →
            AtlasInChart C₂.O (f₁ (i, yI)) j →
            ∀ k₁ ∈ S_pat, ∀ k₂ ∈ S_pat,
              let P₁ := mkPatch k₁; let P₂ := mkPatch k₂
              AtlasInChart C₁.O (i, yI) P₁.i₀ → C₁.phi i P₁.i₀ yI ∈ Metric.ball P₁.y₀ (P₁.ε / 2) →
              AtlasInChart C₁.O (i, yI) P₂.i₀ → C₁.phi i P₂.i₀ yI ∈ Metric.ball P₂.y₀ (P₂.ε / 2) →
              sTrans k₁ i j yI = sTrans k₂ i j yI := by
    intro q
    let Pq := mkPatch q
    have hPq := hPatchSpec q
    obtain ⟨k₀, hk₀S, hi₀q, hyqBall0⟩ := hPatCov q.1 q.2.1 q.2.2
    let P₀ := mkPatch k₀
    have hyqSpec := hPq.2.2.2.2.2.2.2.2.2.2.2.1 Pq.y₀ (Metric.mem_ball_self (by linarith [hPq.2.1]))
    have hqSamePq : AtlasSame C₁.O C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) (Pq.i₀, Pq.y₀) :=
      ⟨hPq.2.2.1, hPq.2.2.2.1.symm⟩
    have hqIn0 : AtlasSame C₁.O C₁.phi (Pq.i₀, Pq.y₀) (P₀.i₀, atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) P₀.i₀) :=
      ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hqSamePq)
        (⟨hi₀q, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) (P₀.i₀, atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) P₀.i₀))
    have hInP0Ev : ∀ᶠ y in 𝓝 Pq.y₀,
        AtlasInChart C₁.O (Pq.i₀, y) P₀.i₀ ∧ C₁.phi Pq.i₀ P₀.i₀ y ∈ Metric.ball P₀.y₀ (P₀.ε / 2) := by
      have hO := (hA₁.2.1 Pq.i₀ P₀.i₀).1.mem_nhds hqIn0.1
      have hC : ContinuousAt (C₁.phi Pq.i₀ P₀.i₀) Pq.y₀ :=
        ((hA₁.2.2.2.1 Pq.i₀ P₀.i₀ _ hqIn0.1).differentiableAt hO).continuousAt
      filter_upwards [hO, hC.tendsto.eventually (by rw [hqIn0.2]; exact Metric.isOpen_ball.mem_nhds hyqBall0)]
        with y h1 h2; exact ⟨h1, h2⟩
    let inSq : Bool × Bool × (ℂ × ℂ) → Prop := fun k =>
      let P := mkPatch k
      AtlasInChart C₁.O (C₁.Q 0 q.1 q.2.1 q.2.2) P.i₀ ∧
      atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) P.i₀ ∈ Metric.closedBall P.y₀ (P.ε / 2)
    have hAvoid : ∀ k ∈ S_pat, ¬ inSq k → ∀ᶠ y in 𝓝 Pq.y₀,
        let P := mkPatch k
        ¬ (AtlasInChart C₁.O (Pq.i₀, y) P.i₀ ∧ C₁.phi Pq.i₀ P.i₀ y ∈ Metric.ball P.y₀ (P.ε / 2)) := by
      intro k _ hkNot
      let P := mkPatch k
      have hP := hPatchSpec k
      by_contra hNotEv
      have hInf : ∀ n : ℕ, ∃ y ∈ Metric.ball Pq.y₀ (1 / ((n : ℝ) + 1)),
          AtlasInChart C₁.O (Pq.i₀, y) P.i₀ ∧ C₁.phi Pq.i₀ P.i₀ y ∈ Metric.ball P.y₀ (P.ε / 2) := by
        intro n
        by_contra hAll; push Not at hAll
        exact hNotEv (Filter.eventually_of_mem (Metric.ball_mem_nhds Pq.y₀ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
          fun y hy ⟨h1, h2⟩ => hAll y hy h1 h2)
      choose yn hynBall hynIn hynMem using hInf
      have hynLim : Tendsto yn atTop (𝓝 Pq.y₀) := by
        rw [Metric.tendsto_atTop]; intro η hη
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
        refine ⟨N, fun n hn => lt_trans (Metric.mem_ball.mp (hynBall n)) (lt_of_le_of_lt ?_ hN)⟩
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hznCB : ∀ n, C₁.phi Pq.i₀ P.i₀ (yn n) ∈ Metric.closedBall P.y₀ (P.ε / 2) :=
        fun n => Metric.ball_subset_closedBall (hynMem n)
      obtain ⟨zStar, hzStarCB, σ, hσMono, hzLim⟩ := (isCompact_closedBall P.y₀ (P.ε / 2)).tendsto_subseq hznCB
      have hzStarU : zStar ∈ C₁.U P.i₀ :=
        (hV₁.1 P.i₀).2 (hP.2.2.2.2.2.2.2.2.2.2.2.1 zStar (Metric.mem_ball.mpr (lt_of_le_of_lt
          (Metric.mem_closedBall.mp hzStarCB) (by linarith [hP.2.1])))).1
      have hyqU : Pq.y₀ ∈ C₁.U Pq.i₀ := (hV₁.1 Pq.i₀).2 hyqSpec.1
      have hLim := ar_atlasSame_limit hA₁
        (p := fun n => (Pq.i₀, yn (σ n))) (p₀ := (Pq.i₀, Pq.y₀))
        (q := fun n => (P.i₀, C₁.phi Pq.i₀ P.i₀ (yn (σ n)))) (q₀ := (P.i₀, zStar))
        (i := Pq.i₀) (j := P.i₀)
        (Eventually.of_forall fun n => by
          change yn (σ n) ∈ C₁.O Pq.i₀ Pq.i₀
          rw [(hA₁.2.2.1 Pq.i₀).1]; exact (hA₁.2.1 Pq.i₀ P.i₀).2 (hynIn (σ n)))
        (by change Pq.y₀ ∈ C₁.O Pq.i₀ Pq.i₀; rw [(hA₁.2.2.1 Pq.i₀).1]; exact hyqU)
        (by
          have hEq : (fun n => atlasCoord C₁.phi (Pq.i₀, yn (σ n)) Pq.i₀) = fun n => yn (σ n) :=
            funext fun n => (hA₁.2.2.1 Pq.i₀).2 _ ((hA₁.2.1 Pq.i₀ P.i₀).2 (hynIn (σ n)))
          rw [hEq, show atlasCoord C₁.phi (Pq.i₀, Pq.y₀) Pq.i₀ = Pq.y₀ from (hA₁.2.2.1 Pq.i₀).2 _ hyqU]
          exact hynLim.comp hσMono.tendsto_atTop)
        (Eventually.of_forall fun n => by
          change C₁.phi Pq.i₀ P.i₀ (yn (σ n)) ∈ C₁.O P.i₀ P.i₀
          rw [(hA₁.2.2.1 P.i₀).1]
          exact (hV₁.1 P.i₀).2 (hP.2.2.2.2.2.2.2.2.2.2.2.1 _ (Metric.mem_ball.mpr (lt_trans
            (Metric.mem_ball.mp (hynMem (σ n))) (by linarith [hP.2.1])))).1)
        (by change zStar ∈ C₁.O P.i₀ P.i₀; rw [(hA₁.2.2.1 P.i₀).1]; exact hzStarU)
        (by
          have hEq : (fun n => atlasCoord C₁.phi (P.i₀, C₁.phi Pq.i₀ P.i₀ (yn (σ n))) P.i₀) =
              fun n => C₁.phi Pq.i₀ P.i₀ (yn (σ n)) :=
            funext fun n => (hA₁.2.2.1 P.i₀).2 _ ((hV₁.1 P.i₀).2 (hP.2.2.2.2.2.2.2.2.2.2.2.1 _
              (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp (hynMem (σ n))) (by linarith [hP.2.1])))).1)
          rw [hEq, show atlasCoord C₁.phi (P.i₀, zStar) P.i₀ = zStar from (hA₁.2.2.1 P.i₀).2 _ hzStarU]
          exact hzLim)
        (Eventually.of_forall fun n => ⟨hynIn (σ n), rfl⟩)
      have hSameQ := ar_atlasSame_trans hA₁ hqSamePq hLim
      have hSameQEq : atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) P.i₀ = zStar := hSameQ.2
      exact hkNot ⟨hSameQ.1, by rw [hSameQEq]; exact hzStarCB⟩
    -- Step 5b: Witness path `γq y := Pq.e'.symm (Fq y, Pq.tau₀')` satisfies `γq Pq.y₀ = (0, Pq.z₀')`!
    let Fq : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C₂.phi (f₁ (Pq.i₀, y)) Pq.j₀
    let γq : (Fin 5 → ℂ) → MPt × (ℂ × ℂ) := fun y => Pq.e'.symm (Fq y, Pq.tau₀')
    have hFqAt := ar_atlasMap_inChart hA₂ (hf₁.2 (Pq.i₀, Pq.y₀) hyqSpec.1) hyqSpec.2.1
    have heq0 : Pq.e' (0, Pq.z₀') = (Pq.w₀, Pq.tau₀') := by
      rw [hPq.2.2.2.2.2.2.2.2.1]; exact Prod.ext hPq.2.2.2.2.2.1.symm hPq.2.2.2.2.2.2.1.symm
    have hFq0 : Fq Pq.y₀ = Pq.w₀ := hPq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hγq0 : γq Pq.y₀ = (0, Pq.z₀') := by
      change Pq.e'.symm (Fq Pq.y₀, Pq.tau₀') = (0, Pq.z₀')
      rw [hFq0, ← heq0]; exact Pq.e'.left_inv hPq.2.2.2.2.2.2.2.1
    have hInTgt : (Pq.w₀, Pq.tau₀') ∈ Metric.ball Pq.w₀ Pq.δ ×ˢ Metric.ball Pq.tau₀' Pq.δ :=
      ⟨Metric.mem_ball_self hPq.1, Metric.mem_ball_self hPq.1⟩
    have hγqCont : ContinuousAt γq Pq.y₀ := by
      have h1 : ContinuousAt Pq.e'.symm (Fq Pq.y₀, Pq.tau₀') := by
        rw [hFq0]
        exact (hPq.2.2.2.2.2.2.2.2.2.2.1 _ hInTgt).continuousWithinAt.continuousAt
          ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hInTgt)
      exact ContinuousAt.comp (g := Pq.e'.symm) (f := fun y => (Fq y, Pq.tau₀')) h1
        (hFqAt.2.continuousAt.prodMk continuousAt_const)
    have hγqT : Tendsto γq (𝓝 Pq.y₀) (𝓝 ((0 : MPt), Pq.z₀')) := by rw [← hγq0]; exact hγqCont.tendsto
    have hActTau : ∀ k ∈ S_pat, inSq k → ∀ᶠ y in 𝓝 Pq.y₀,
        let P := mkPatch k
        C₂.tau (γq y).1 Pq.a₀' Pq.b₀' (γq y).2 P.j₀ ∈ Metric.ball P.tau₀' P.δ := by
      intro k _ hkIn
      let P := mkPatch k
      have hP := hPatchSpec k
      have hykSpec := hP.2.2.2.2.2.2.2.2.2.2.2.1 _ (Metric.mem_ball.mpr (lt_of_le_of_lt
        (Metric.mem_closedBall.mp hkIn.2) (by linarith [hP.2.1])))
      have hfSameK : AtlasSame C₂.O C₂.phi (f₁ (P.i₀, atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) P.i₀))
          (C₂.Q 0 Pq.a₀' Pq.b₀' Pq.z₀') := by
        have hSame1 : AtlasSame C₁.O C₁.phi (P.i₀, atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) P.i₀) (Pq.i₀, Pq.y₀) :=
          ar_atlasSame_trans hA₁
            (ar_atlasSame_symm hA₁ (⟨hkIn.1, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) (P.i₀, atlasCoord C₁.phi (C₁.Q 0 q.1 q.2.1 q.2.2) P.i₀)))
            hqSamePq
        have hSame2 : AtlasSame C₂.O C₂.phi (f₁ (Pq.i₀, Pq.y₀)) (C₂.Q 0 Pq.a₀' Pq.b₀' Pq.z₀') :=
          ar_atlasSame_trans hA₂
            (⟨hyqSpec.2.1, hFq0⟩ : AtlasSame C₂.O C₂.phi (f₁ (Pq.i₀, Pq.y₀)) (Pq.j₀, Pq.w₀))
            (ar_atlasSame_symm hA₂ (⟨hPq.2.2.2.2.1, hPq.2.2.2.2.2.1.symm⟩ : AtlasSame C₂.O C₂.phi (C₂.Q 0 Pq.a₀' Pq.b₀' Pq.z₀') (Pq.j₀, Pq.w₀)))
        exact ar_atlasSame_trans hA₂ (hf₁.1 _ _ hykSpec.1 hyqSpec.1 hSame1) hSame2
      have hjKQ0 := ar_atlasInChart_of_same hA₂ hfSameK hykSpec.2.1
      have hTau0Mem : C₂.tau 0 Pq.a₀' Pq.b₀' Pq.z₀' P.j₀ ∈ Metric.ball P.tau₀' P.δ :=
        hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q.1 q.2.1 Pq.a₀' Pq.b₀' q.2.2 Pq.z₀' hkIn.1
          (Metric.mem_closedBall.mpr (le_trans (Metric.mem_closedBall.mp hkIn.2) (by linarith [hP.2.1])))
          hfSameK hjKQ0.1
      have hTauCont : ContinuousAt (fun p : MPt × (ℂ × ℂ) => C₂.tau p.1 Pq.a₀' Pq.b₀' p.2 P.j₀) (0, Pq.z₀') :=
        (hLift₂.self_of_nhds.1 Pq.a₀' Pq.b₀' Pq.z₀' P.j₀ hjKQ0.1).continuousAt
      exact (hTauCont.tendsto.comp hγqT).eventually (Metric.isOpen_ball.mem_nhds hTau0Mem)
    have hAllEv : ∀ᶠ y in 𝓝 Pq.y₀,
        y ∈ Metric.ball Pq.y₀ (2 * Pq.ε) ∧
        (AtlasInChart C₁.O (Pq.i₀, y) P₀.i₀ ∧ C₁.phi Pq.i₀ P₀.i₀ y ∈ Metric.ball P₀.y₀ (P₀.ε / 2)) ∧
        (IsSkyAt C₁.O C₁.phi C₁.alpha C₁.c C₁.Q (γq y).1 ∧
         IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q (γq y).1 ∧
         (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i1 i2 : ι),
           AtlasInChart C₁.O (C₁.Q (γq y).1 ab1 ab2 z) i1 → AtlasInChart C₁.O (C₁.Q (γq y).1 ab1 ab2 z) i2 →
           C₁.tau (γq y).1 ab1 ab2 z i2 = (C₁.c i1 i2 (atlasCoord C₁.phi (C₁.Q (γq y).1 ab1 ab2 z) i1))⁻¹ * C₁.tau (γq y).1 ab1 ab2 z i1 +
             C₁.a i1 i2 (atlasCoord C₁.phi (C₁.Q (γq y).1 ab1 ab2 z) i1)) ∧
         (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j1 j2 : κ),
           AtlasInChart C₂.O (C₂.Q (γq y).1 ab1 ab2 z) j1 → AtlasInChart C₂.O (C₂.Q (γq y).1 ab1 ab2 z) j2 →
           C₂.tau (γq y).1 ab1 ab2 z j2 = (C₂.c j1 j2 (atlasCoord C₂.phi (C₂.Q (γq y).1 ab1 ab2 z) j1))⁻¹ * C₂.tau (γq y).1 ab1 ab2 z j1 +
             C₂.a j1 j2 (atlasCoord C₂.phi (C₂.Q (γq y).1 ab1 ab2 z) j1)) ∧
         ∀ k' ∈ S_pat, let P := mkPatch k'
           ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
             AtlasInChart C₁.O (C₁.Q (γq y).1 a b z) P.i₀ →
             let y' := atlasCoord C₁.phi (C₁.Q (γq y).1 a b z) P.i₀
             y' ∈ Metric.ball P.y₀ (2 * P.ε) →
             AtlasSame C₂.O C₂.phi (f₁ (P.i₀, y')) (C₂.Q (γq y).1 a' b' z') →
             AtlasInChart C₂.O (C₂.Q (γq y).1 a' b' z') P.j₀ →
             C₂.tau (γq y).1 a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ →
             C₂.tau (γq y).1 a' b' z' P.j₀ = (u₁ P.i₀ P.j₀ y')⁻¹ * C₁.tau (γq y).1 a b z P.i₀ + P.s_loc y') ∧
        (∀ k ∈ S_pat, let P := mkPatch k
          (AtlasInChart C₁.O (Pq.i₀, y) P.i₀ ∧ C₁.phi Pq.i₀ P.i₀ y ∈ Metric.ball P.y₀ (P.ε / 2)) →
          C₂.tau (γq y).1 Pq.a₀' Pq.b₀' (γq y).2 P.j₀ ∈ Metric.ball P.tau₀' P.δ) := by
      have hPerK : ∀ᶠ y in 𝓝 Pq.y₀, ∀ k ∈ S_pat, let P := mkPatch k
          (AtlasInChart C₁.O (Pq.i₀, y) P.i₀ ∧ C₁.phi Pq.i₀ P.i₀ y ∈ Metric.ball P.y₀ (P.ε / 2)) →
          C₂.tau (γq y).1 Pq.a₀' Pq.b₀' (γq y).2 P.j₀ ∈ Metric.ball P.tau₀' P.δ := by
        rw [Filter.eventually_all_finset]
        intro k hk
        by_cases hkIn : inSq k
        · exact (hActTau k hk hkIn).mono fun _ h _ => h
        · exact (hAvoid k hk hkIn).mono fun _ h hContra => absurd hContra h
      filter_upwards [Metric.ball_mem_nhds Pq.y₀ (by linarith [hPq.2.1] : 0 < 2 * Pq.ε),
        hInP0Ev, (continuousAt_fst.tendsto.comp hγqT).eventually hW_all_mem, hPerK]
        with y h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨r, hr, hBallR⟩ := Metric.mem_nhds_iff.mp hAllEv
    refine ⟨r, hr, fun y hy => (hBallR hy).1, fun y hy => ⟨⟨k₀, hk₀S, (hBallR hy).2.1⟩, ?_⟩⟩
    intro i j yI hyIV hSameI hjF k₁ hk₁ k₂ hk₂ P₁ P₂ hiP₁ hyP₁ hiP₂ hyP₂
    have hY := hBallR hy
    have hFib := hPq.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y hY.1 Pq.tau₀' (Metric.mem_ball_self hPq.1)
    obtain ⟨hjQ2, hq2Eq, _, a_y, b_y, z_y, hi1_y, hy1Eq, _, _⟩ := hFib
    have hSameQ1I : AtlasSame C₁.O C₁.phi (C₁.Q (γq y).1 a_y b_y z_y) (i, yI) :=
      ar_atlasSame_trans hA₁
        (⟨hi1_y, hy1Eq⟩ : AtlasSame C₁.O C₁.phi (C₁.Q (γq y).1 a_y b_y z_y) (Pq.i₀, y))
        (ar_atlasSame_symm hA₁ hSameI)
    have hSameQ2I : AtlasSame C₂.O C₂.phi (f₁ (i, yI)) (C₂.Q (γq y).1 Pq.a₀' Pq.b₀' (γq y).2) := by
      have hYSpec := hPq.2.2.2.2.2.2.2.2.2.2.2.1 y hY.1
      have h1 := hf₁.1 (i, yI) (Pq.i₀, y) hyIV hYSpec.1 hSameI
      exact ar_atlasSame_trans hA₂ h1 (ar_atlasSame_trans hA₂
        (⟨hYSpec.2.1, rfl⟩ : AtlasSame C₂.O C₂.phi (f₁ (Pq.i₀, y)) (Pq.j₀, Fq y))
        (ar_atlasSame_symm hA₂ (⟨hjQ2, hq2Eq⟩ : AtlasSame C₂.O C₂.phi (C₂.Q (γq y).1 Pq.a₀' Pq.b₀' (γq y).2) (Pq.j₀, Fq y))))
    have hjQ2j := ar_atlasInChart_of_same hA₂ hSameQ2I hjF
    have hSameYP₁ : AtlasSame C₁.O C₁.phi (Pq.i₀, y) (P₁.i₀, C₁.phi i P₁.i₀ yI) :=
      ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hSameI) ⟨hiP₁, rfl⟩
    have hSameYP₂ : AtlasSame C₁.O C₁.phi (Pq.i₀, y) (P₂.i₀, C₁.phi i P₂.i₀ yI) :=
      ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hSameI) ⟨hiP₂, rfl⟩
    have hSameQ1IEq : atlasCoord C₁.phi (C₁.Q (γq y).1 a_y b_y z_y) i = yI := hSameQ1I.2
    have hTau1 := hsTrans_from_sky hk₁ hY.2.2.1 hSameQ1I.1 (by rwa [hSameQ1IEq]) (by rwa [hSameQ1IEq])
      (by rwa [hSameQ1IEq]) hjQ2j.1 (by rwa [hSameQ1IEq])
      (by rw [hSameQ1IEq]; exact Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hyP₁) (by linarith [(hPatchSpec k₁).2.1])))
      (hY.2.2.2 k₁ hk₁ ⟨hSameYP₁.1, by rw [hSameYP₁.2]; exact hyP₁⟩)
    have hTau2 := hsTrans_from_sky hk₂ hY.2.2.1 hSameQ1I.1 (by rwa [hSameQ1IEq]) (by rwa [hSameQ1IEq])
      (by rwa [hSameQ1IEq]) hjQ2j.1 (by rwa [hSameQ1IEq])
      (by rw [hSameQ1IEq]; exact Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hyP₂) (by linarith [(hPatchSpec k₂).2.1])))
      (hY.2.2.2 k₂ hk₂ ⟨hSameYP₂.1, by rw [hSameYP₂.2]; exact hyP₂⟩)
    rw [hSameQ1IEq] at hTau1 hTau2
    linear_combination hTau2 - hTau1
  choose rOf hrOf using hPointShrink
  -- 6. Build global `Vsrc`, `Vtgt`, `shift`, verify holomorphy, cocycle, and sky `tau` law!
  let Vsrc : ι → Set (Fin 5 → ℂ) := fun i =>
    {y | y ∈ V₁ i ∧ ∃ q : Bool × Bool × (ℂ × ℂ), let Pq := mkPatch q
      AtlasInChart C₁.O (i, y) Pq.i₀ ∧ C₁.phi i Pq.i₀ y ∈ Metric.ball Pq.y₀ (rOf q)}
  have hVsrcSub : ∀ i, Vsrc i ⊆ V₁ i := fun _ _ hy => hy.1
  have hVsrcOpen : ∀ i, IsOpen (Vsrc i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyV, q, hiq, hMem⟩
    let Pq := mkPatch q
    have hO := (hA₁.2.1 i Pq.i₀).1.mem_nhds hiq
    have hC : ContinuousAt (C₁.phi i Pq.i₀) y := ((hA₁.2.2.2.1 i Pq.i₀ y hiq).differentiableAt hO).continuousAt
    filter_upwards [(hV₁.1 i).1.mem_nhds hyV, hO, hC.tendsto.eventually (Metric.isOpen_ball.mem_nhds hMem)]
      with u h1 h2 h3
    exact ⟨h1, q, h2, h3⟩
  have hVsrcNbhd : IsAtlasNbhd C₁.U C₁.O C₁.phi Vsrc {p | ∃ a b z, p = C₁.Q 0 a b z} := by
    refine ⟨fun i => ⟨hVsrcOpen i, (hVsrcSub i).trans (hV₁.1 i).2⟩, ?_⟩
    rintro p ⟨a, b, z, rfl⟩
    let q : Bool × Bool × (ℂ × ℂ) := (a, b, z)
    let Pq := mkPatch q
    have hPq := hPatchSpec q
    refine ⟨(Pq.i₀, Pq.y₀), ⟨hPq.2.2.1, hPq.2.2.2.1.symm⟩,
      (hPq.2.2.2.2.2.2.2.2.2.2.2.1 Pq.y₀ (Metric.mem_ball_self (by linarith [hPq.2.1]))).1,
      q, ?_, ?_⟩
    · change Pq.y₀ ∈ C₁.O Pq.i₀ Pq.i₀
      rw [(hA₁.2.2.1 Pq.i₀).1]
      exact (hV₁.1 Pq.i₀).2 (hPq.2.2.2.2.2.2.2.2.2.2.2.1 Pq.y₀ (Metric.mem_ball_self (by linarith [hPq.2.1]))).1
    · rw [(hA₁.2.2.1 Pq.i₀).2 _ ((hV₁.1 Pq.i₀).2 (hPq.2.2.2.2.2.2.2.2.2.2.2.1 Pq.y₀ (Metric.mem_ball_self (by linarith [hPq.2.1]))).1)]
      exact Metric.mem_ball_self (hrOf q).1
  let Vtgt : κ → Set (Fin 5 → ℂ) := fun j =>
    {w | w ∈ W₁ j ∧ ∃ p : ι × (Fin 5 → ℂ), AtlasSame C₁.O C₁.phi (bk₁ (j, w)) p ∧ p.2 ∈ Vsrc p.1}
  have hVtgtSub : ∀ j, Vtgt j ⊆ W₁ j := fun _ _ hw => hw.1
  have hVtgtOpen : ∀ j, IsOpen (Vtgt j) := by
    intro j
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwW, p, hSame, hpV⟩
    have hAt := ar_atlasMap_inChart hA₁ (hbk₁.2 (j, w) hwW) hSame.1
    have hSameEq : atlasCoord C₁.phi (bk₁ (j, w)) p.1 = p.2 := hSame.2
    filter_upwards [(hW₁.1 j).1.mem_nhds hwW, hAt.1,
      hAt.2.continuousAt.tendsto.eventually (by rw [hSameEq]; exact (hVsrcOpen p.1).mem_nhds hpV)]
      with u h1 h2 h3
    exact ⟨h1, (p.1, atlasCoord C₁.phi (bk₁ (j, u)) p.1), ⟨h2, rfl⟩, h3⟩
  have hVtgtNbhd : IsAtlasNbhd C₂.U C₂.O C₂.phi Vtgt {q | ∃ a b z, q = C₂.Q 0 a b z} := by
    refine ⟨fun j => ⟨hVtgtOpen j, (hVtgtSub j).trans (hW₁.1 j).2⟩, ?_⟩
    rintro q ⟨a', b', z', rfl⟩
    obtain ⟨r₁0, r₂0, _, hsur0⟩ := hSky₁₂.self_of_nhds
    obtain ⟨a, b, z, hMap0⟩ := hsur0 (a', b') z'
    obtain ⟨q₀, hq₀Same, hq₀W⟩ := hW₁.2 (C₂.Q 0 a' b' z') ⟨a', b', z', rfl⟩
    obtain ⟨p₀, hp₀Same, hp₀Vsrc⟩ := hVsrcNbhd.2 (C₁.Q 0 a b z) ⟨a, b, z, rfl⟩
    have hbkM := (hinv₁ _ _).mp hMap0
    obtain ⟨q₁, hq₁Same, hq₁W, hbkq₁⟩ := hbkM
    have hbkSame := ar_atlasSame_trans hA₁ (hbk₁.1 q₀ q₁ hq₀W hq₁W (ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hq₀Same) hq₁Same))
      (ar_atlasSame_trans hA₁ hbkq₁ hp₀Same)
    exact ⟨q₀, hq₀Same, hq₀W, p₀, hbkSame, hp₀Vsrc⟩
  have hfVsrc : IsAtlasMapOn C₁.O C₁.phi C₂.O C₂.phi Vsrc f₁ :=
    ⟨fun p q hp hq hS => hf₁.1 p q (hVsrcSub _ hp) (hVsrcSub _ hq) hS,
     fun p hp => hf₁.2 p (hVsrcSub _ hp)⟩
  have hbkVtgt : IsAtlasMapOn C₂.O C₂.phi C₁.O C₁.phi Vtgt bk₁ :=
    ⟨fun p q hp hq hS => hbk₁.1 p q (hVtgtSub _ hp) (hVtgtSub _ hq) hS,
     fun p hp => hbk₁.2 p (hVtgtSub _ hp)⟩
  have hVsrcSat : ∀ p q : ι × (Fin 5 → ℂ), p.2 ∈ Vsrc p.1 → q.2 ∈ V₁ q.1 →
      AtlasSame C₁.O C₁.phi p q → q.2 ∈ Vsrc q.1 := by
    rintro ⟨i, y⟩ ⟨i', y'⟩ ⟨_, q₀, hiq, hMem⟩ hy'V hS
    have hS' := ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hS)
      (⟨hiq, rfl⟩ : AtlasSame C₁.O C₁.phi (i, y) ((mkPatch q₀).i₀, C₁.phi i (mkPatch q₀).i₀ y))
    exact ⟨hy'V, q₀, hS'.1, by rw [hS'.2]; exact hMem⟩
  have hinv_V : ∀ p q, AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi Vsrc f₁ p q ↔
      AtlasMapsTo C₂.O C₂.phi C₁.O C₁.phi Vtgt bk₁ q p := by
    intro p q
    constructor
    · rintro ⟨p₀, hp₀S, hp₀V, hfp₀⟩
      have h1 := (hinv₁ p q).mp ⟨p₀, hp₀S, hVsrcSub _ hp₀V, hfp₀⟩
      obtain ⟨q₀, hq₀S, hq₀W, hbkq₀⟩ := h1
      exact ⟨q₀, hq₀S, ⟨hq₀W, p₀, ar_atlasSame_trans hA₁ hbkq₀ hp₀S, hp₀V⟩, hbkq₀⟩
    · rintro ⟨q₀, hq₀S, ⟨hq₀W, p₁, hbkS, hp₁V⟩, hbkq₀⟩
      have h1 := (hinv₁ p q).mpr ⟨q₀, hq₀S, hq₀W, hbkq₀⟩
      obtain ⟨p₀, hp₀S, hp₀V1, hfp₀⟩ := h1
      have hSameP := ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hbkS) (ar_atlasSame_trans hA₁ hbkq₀ hp₀S)
      exact ⟨p₀, hp₀S, hVsrcSat p₁ p₀ hp₁V hp₀V1 hSameP, hfp₀⟩
  -- Define `shift i j y`
  let shift : ι → κ → (Fin 5 → ℂ) → ℂ := fun i j y =>
    if h : ∃ k ∈ S_pat, let P := mkPatch k
        AtlasInChart C₁.O (i, y) P.i₀ ∧ C₁.phi i P.i₀ y ∈ Metric.ball P.y₀ (P.ε / 2)
    then sTrans (Classical.choose h) i j y
    else 0
  have hShiftCov : ∀ i y, y ∈ Vsrc i →
      ∃ k ∈ S_pat, let P := mkPatch k
        AtlasInChart C₁.O (i, y) P.i₀ ∧ C₁.phi i P.i₀ y ∈ Metric.ball P.y₀ (P.ε / 2) := by
    intro i y ⟨_, q, hiq, hMem⟩
    obtain ⟨k₀, hk₀S, h1, h2⟩ := ((hrOf q).2.2 _ hMem).1
    have hS := ar_atlasSame_trans hA₁
      (⟨hiq, rfl⟩ : AtlasSame C₁.O C₁.phi (i, y) ((mkPatch q).i₀, C₁.phi i (mkPatch q).i₀ y))
      (⟨h1, rfl⟩ : AtlasSame C₁.O C₁.phi ((mkPatch q).i₀, C₁.phi i (mkPatch q).i₀ y)
        ((mkPatch k₀).i₀, C₁.phi (mkPatch q).i₀ (mkPatch k₀).i₀ (C₁.phi i (mkPatch q).i₀ y)))
    exact ⟨k₀, hk₀S, hS.1, by rw [hS.2]; exact h2⟩
  have hShiftEq : ∀ i j y, y ∈ Vsrc i → AtlasInChart C₂.O (f₁ (i, y)) j →
      ∀ k ∈ S_pat, let P := mkPatch k
        AtlasInChart C₁.O (i, y) P.i₀ → C₁.phi i P.i₀ y ∈ Metric.ball P.y₀ (P.ε / 2) →
        shift i j y = sTrans k i j y := by
    intro i j y hyVsrc hjF k hk P hiP hyP
    have hex : ∃ k' ∈ S_pat, let P' := mkPatch k'
        AtlasInChart C₁.O (i, y) P'.i₀ ∧ C₁.phi i P'.i₀ y ∈ Metric.ball P'.y₀ (P'.ε / 2) :=
      ⟨k, hk, hiP, hyP⟩
    have hDef : shift i j y = sTrans (Classical.choose hex) i j y := by
      unfold shift; rw [dite_eq_left hex]
    rw [hDef]
    obtain ⟨hyV1, q, hiq, hMem⟩ := hyVsrc
    obtain ⟨hk'S, hiP', hyP'⟩ := Classical.choose_spec hex
    exact ((hrOf q).2.2 _ hMem).2 i j y hyV1 ⟨hiq, rfl⟩ hjF _ hk'S k hk hiP' hyP' hiP hyP
  -- Holomorphy of `shift i j`
  have hShiftDiff : ∀ i j, DifferentiableOn ℂ (shift i j) {y | y ∈ Vsrc i ∧ AtlasInChart C₂.O (f₁ (i, y)) j} := by
    intro i j y ⟨hyV, hjF⟩
    obtain ⟨k, hkS, hiP, hyP⟩ := hShiftCov i y hyV
    let P := mkPatch k
    have hP := hPatchSpec k
    have hyBall2 : C₁.phi i P.i₀ y ∈ Metric.ball P.y₀ (2 * P.ε) :=
      Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hyP) (by linarith [hP.2.1]))
    have hykSpec := hP.2.2.2.2.2.2.2.2.2.2.2.1 _ hyBall2
    have hO1 := (hA₁.2.1 i P.i₀).1.mem_nhds hiP
    have hφ1D : DifferentiableAt ℂ (C₁.phi i P.i₀) y := (hA₁.2.2.2.1 i P.i₀ y hiP).differentiableAt hO1
    have hFj := ar_atlasMap_inChart hA₂ (hf₁.2 (i, y) hyV.1) hjF
    have hFjk := ar_atlasMap_inChart hA₂ (hf₁.2 (P.i₀, C₁.phi i P.i₀ y) hykSpec.1) hykSpec.2.1
    have hSameF : AtlasSame C₂.O C₂.phi (f₁ (i, y)) (f₁ (P.i₀, C₁.phi i P.i₀ y)) :=
      hf₁.1 _ _ hyV.1 hykSpec.1 ⟨hiP, rfl⟩
    have hjQ := ar_atlasInChart_of_same hA₂ hSameF hjF
    have hO2 := ar_atlasCoord_overlap hA₂ hykSpec.2.1 hjQ.1
    have hsEq : shift i j =ᶠ[𝓝 y] sTrans k i j := by
      filter_upwards [(hVsrcOpen i).mem_nhds hyV, hFj.1, hO1,
        hφ1D.continuousAt.tendsto.eventually (Metric.isOpen_ball.mem_nhds hyP)] with u h1 h2 h3 h4
      exact hShiftEq i j u h1 h2 k hkS h3 h4
    have hWkD : DifferentiableAt ℂ (fun u => atlasCoord C₂.phi (f₁ (P.i₀, C₁.phi i P.i₀ u)) P.j₀) y := by
      simpa only [Function.comp_def] using hFjk.2.comp y hφ1D
    have hc2D : DifferentiableAt ℂ (fun u => C₂.c P.j₀ j (atlasCoord C₂.phi (f₁ (P.i₀, C₁.phi i P.i₀ u)) P.j₀)) y := by
      have h1 : DifferentiableAt ℂ (C₂.c P.j₀ j) (atlasCoord C₂.phi (f₁ (P.i₀, C₁.phi i P.i₀ y)) P.j₀) :=
        (hLB₂.1 P.j₀ j _ hO2.1).differentiableAt ((hA₂.2.1 P.j₀ j).1.mem_nhds hO2.1)
      simpa only [Function.comp_def] using h1.comp y hWkD
    have ha2D : DifferentiableAt ℂ (fun u => C₂.a P.j₀ j (atlasCoord C₂.phi (f₁ (P.i₀, C₁.phi i P.i₀ u)) P.j₀)) y := by
      have h1 : DifferentiableAt ℂ (C₂.a P.j₀ j) (atlasCoord C₂.phi (f₁ (P.i₀, C₁.phi i P.i₀ y)) P.j₀) :=
        (hTor₂.1 P.j₀ j _ hO2.1).differentiableAt ((hA₂.2.1 P.j₀ j).1.mem_nhds hO2.1)
      simpa only [Function.comp_def] using h1.comp y hWkD
    have huD : DifferentiableAt ℂ (fun u => u₁ P.i₀ P.j₀ (C₁.phi i P.i₀ u)) y := by
      have hOpenU : IsOpen {u | u ∈ V₁ P.i₀ ∧ AtlasInChart C₂.O (f₁ (P.i₀, u)) P.j₀} := by
        rw [isOpen_iff_mem_nhds]; intro u ⟨hu1, hu2⟩
        have hAt := ar_atlasMap_inChart hA₂ (hf₁.2 (P.i₀, u) hu1) hu2
        filter_upwards [(hV₁.1 P.i₀).1.mem_nhds hu1, hAt.1] with v hv1 hv2; exact ⟨hv1, hv2⟩
      have h1 : DifferentiableAt ℂ (u₁ P.i₀ P.j₀) (C₁.phi i P.i₀ y) :=
        (hu₁D P.i₀ P.j₀ _ ⟨hykSpec.1, hykSpec.2.1⟩).differentiableAt (hOpenU.mem_nhds ⟨hykSpec.1, hykSpec.2.1⟩)
      simpa only [Function.comp_def] using h1.comp y hφ1D
    have ha1D : DifferentiableAt ℂ (C₁.a i P.i₀) y := (hTor₁.1 i P.i₀ y hiP).differentiableAt hO1
    have hslocD : DifferentiableAt ℂ (fun u => P.s_loc (C₁.phi i P.i₀ u)) y := by
      have h1 : DifferentiableAt ℂ P.s_loc (C₁.phi i P.i₀ y) :=
        (hP.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hyBall2).differentiableAt (Metric.isOpen_ball.mem_nhds hyBall2)
      simpa only [Function.comp_def] using h1.comp y hφ1D
    have hsTransD : DifferentiableAt ℂ (sTrans k i j) y :=
      ((hc2D.inv (ar_c_ne_zero hA₂ hLB₂ hO2.1)).mul
        (((huD.inv (hu₁ P.i₀ _ P.j₀ hykSpec.1 hykSpec.2.1).1).mul ha1D).add hslocD)).add ha2D
    exact (hsTransD.congr_of_eventuallyEq hsEq).differentiableWithinAt
  -- Cocycle for `(u₁, shift)`
  have hCoc : ∀ (i i₂ : ι) (j j₂ : κ) (y y₂ : Fin 5 → ℂ),
      y ∈ Vsrc i → y₂ ∈ Vsrc i₂ → AtlasSame C₁.O C₁.phi (i, y) (i₂, y₂) →
      AtlasInChart C₂.O (f₁ (i, y)) j → AtlasInChart C₂.O (f₁ (i₂, y₂)) j₂ →
      let y' := atlasCoord C₂.phi (f₁ (i, y)) j
      u₁ i₂ j₂ y₂ * C₁.c i i₂ y = C₂.c j j₂ y' * u₁ i j y ∧
      (u₁ i₂ j₂ y₂)⁻¹ * C₁.a i i₂ y + shift i₂ j₂ y₂ = (C₂.c j j₂ y')⁻¹ * shift i j y + C₂.a j j₂ y' := by
    intro i i₂ j j₂ y y₂ hyV hy₂V hS hjF hj₂F y'
    refine ⟨huCoc hyV.1 hy₂V.1 hS hjF hj₂F, ?_⟩
    obtain ⟨k, hkS, hiP, hyP⟩ := hShiftCov i y hyV
    let P := mkPatch k
    have hP := hPatchSpec k
    have hS2P := ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hS)
      (⟨hiP, rfl⟩ : AtlasSame C₁.O C₁.phi (i, y) (P.i₀, C₁.phi i P.i₀ y))
    rw [hShiftEq i j y hyV hjF k hkS hiP hyP,
        hShiftEq i₂ j₂ y₂ hy₂V hj₂F k hkS hS2P.1 (by rw [hS2P.2]; exact hyP)]
    have hykSpec := hP.2.2.2.2.2.2.2.2.2.2.2.1 _ (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hyP) (by linarith [hP.2.1])))
    have hfS1 := hf₁.1 (i, y) (P.i₀, C₁.phi i P.i₀ y) hyV.1 hykSpec.1 ⟨hiP, rfl⟩
    have hfS2 := hf₁.1 (i₂, y₂) (P.i₀, C₁.phi i P.i₀ y) hy₂V.1 hykSpec.1 ⟨hS2P.1, hS2P.2⟩
    have hjAtK := ar_atlasInChart_of_same hA₂ hfS1 hjF
    have hj₂AtK := ar_atlasInChart_of_same hA₂ hfS2 hj₂F
    have hO0j := ar_atlasCoord_overlap hA₂ hykSpec.2.1 hjAtK.1
    have hOjj₂ := ar_atlasCoord_overlap hA₂ hjAtK.1 hj₂AtK.1
    rw [hjAtK.2] at hO0j hOjj₂
    rw [hj₂AtK.2] at hOjj₂
    have hRes := ar_sTrans_cocycle hA₁ hLB₁ hTor₁ hA₂ hLB₂ hTor₂
      hS.1 hS.2 hS2P.1 hS2P.2 hO0j.1 hO0j.2 hOjj₂.1 hOjj₂.2
      (hu₁ i₂ y₂ j₂ hy₂V.1 hj₂F).1 (hu₁ P.i₀ _ P.j₀ hykSpec.1 hykSpec.2.1).1
      (huCoc hy₂V.1 hykSpec.1 ⟨hS2P.1, hS2P.2⟩ hj₂F hykSpec.2.1) (s₀ := P.s_loc (C₁.phi i P.i₀ y))
    have hEqPhi : C₁.phi i₂ P.i₀ y₂ = C₁.phi i P.i₀ y := hS2P.2
    simpa only [sTrans, hEqPhi, P] using hRes
  -- 7. Sky `tau` law for `∀ᶠ x in 𝓝 0` via compact cover of `K`!
  have hSkyTau : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      let a' := (r₁ ab1 z.1).1; let b' := (r₂ ab2 z.2).1; let z' := ((r₁ ab1 z.1).2, (r₂ ab2 z.2).2)
      AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi Vsrc f₁ (C₁.Q x ab1 ab2 z) (C₂.Q x a' b' z') ∧
      ∀ (i : ι) (j : κ), AtlasInChart C₁.O (C₁.Q x ab1 ab2 z) i →
        let y := atlasCoord C₁.phi (C₁.Q x ab1 ab2 z) i
        y ∈ Vsrc i → AtlasInChart C₂.O (f₁ (i, y)) j →
        AtlasInChart C₂.O (C₂.Q x a' b' z') j →
        C₂.tau x a' b' z' j = (u₁ i j y)⁻¹ * C₁.tau x ab1 ab2 z i + shift i j y := by
    -- For each `(a, b)` and `z₀ ∈ K`, find a product neighborhood `Bx × Bz` of `(0, z₀)` where a fixed `k ∈ S_pat` covers `C₁.Q x a b z` AND lands in `Vsrc`, `ball P.y₀ (P.ε/2)`, `ball P.tau₀' P.δ`!
    have hLocalCov : ∀ (a b : Bool), ∀ᶠ x in 𝓝 (0 : MPt), ∀ z ∈ K,
        ∃ k ∈ S_pat, let P := mkPatch k
          AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ ∧
          atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ ∈ Vsrc P.i₀ ∧
          atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ ∈ Metric.ball P.y₀ (P.ε / 2) ∧
          ∀ (a' b' : Bool) (z' : ℂ × ℂ),
            AtlasSame C₂.O C₂.phi (f₁ (P.i₀, atlasCoord C₁.phi (C₁.Q x a b z) P.i₀)) (C₂.Q x a' b' z') →
            AtlasInChart C₂.O (C₂.Q x a' b' z') P.j₀ →
            C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ := by
      intro a b
      have hPt : ∀ z₀ ∈ K, ∃ D : ARCovPt,
          D.k ∈ S_pat ∧ D.Wx ∈ 𝓝 (0 : MPt) ∧ IsOpen D.Uz ∧ z₀ ∈ D.Uz ∧
          ∀ x ∈ D.Wx, ∀ z ∈ D.Uz, let P := mkPatch D.k
            AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ ∧
            atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ ∈ Vsrc P.i₀ ∧
            atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ ∈ Metric.ball P.y₀ (P.ε / 2) ∧
            ∀ (a' b' : Bool) (z' : ℂ × ℂ),
              AtlasSame C₂.O C₂.phi (f₁ (P.i₀, atlasCoord C₁.phi (C₁.Q x a b z) P.i₀)) (C₂.Q x a' b' z') →
              AtlasInChart C₂.O (C₂.Q x a' b' z') P.j₀ →
              C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ := by
        intro z₀ _
        obtain ⟨k, hkS, hiK, hyBall⟩ := hPatCov a b z₀
        let P := mkPatch k
        have hP := hPatchSpec k
        let y₀ := atlasCoord C₁.phi (C₁.Q 0 a b z₀) P.i₀
        have hy₀Spec := hP.2.2.2.2.2.2.2.2.2.2.2.1 y₀ (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hyBall) (by linarith [hP.2.1])))
        have hy₀Vsrc : y₀ ∈ Vsrc P.i₀ := by
          obtain ⟨p₀, hp₀S, hp₀V⟩ := hVsrcNbhd.2 (C₁.Q 0 a b z₀) ⟨a, b, z₀, rfl⟩
          exact hVsrcSat p₀ (P.i₀, y₀) hp₀V hy₀Spec.1 (ar_atlasSame_trans hA₁ (ar_atlasSame_symm hA₁ hp₀S) ⟨hiK, rfl⟩)
        obtain ⟨r₁0, r₂0, hr0, _⟩ := hSky₁₂.self_of_nhds
        let a₀' := (r₁0 a z₀.1).1; let b₀' := (r₂0 b z₀.2).1; let z₀' := ((r₁0 a z₀.1).2, (r₂0 b z₀.2).2)
        have hf0Same : AtlasSame C₂.O C₂.phi (f₁ (P.i₀, y₀)) (C₂.Q 0 a₀' b₀' z₀') := by
          obtain ⟨p, hpS, hpV, hfp⟩ := hr0 a b z₀
          exact ar_atlasSame_trans hA₂
            (hf₁.1 _ _ hy₀Spec.1 hpV (ar_atlasSame_trans hA₁
              (ar_atlasSame_symm hA₁ (⟨hiK, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q 0 a b z₀) (P.i₀, y₀))) hpS)) hfp
        have hj₀ := ar_atlasInChart_of_same hA₂ hf0Same hy₀Spec.2.1
        have hTau0Mem : C₂.tau 0 a₀' b₀' z₀' P.j₀ ∈ Metric.ball P.tau₀' P.δ :=
          hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a b a₀' b₀' z₀ z₀' hiK
            (Metric.mem_closedBall.mpr (le_of_lt (lt_trans (Metric.mem_ball.mp hyBall) (by linarith [hP.2.1]))))
            hf0Same hj₀.1
        obtain ⟨L₂, U_L₂, hUL₂Open, h0UL₂, hL₂0, hL₂D, hL₂Spec⟩ := ar_open_angular_lift hLift hChart hObj₂.1 hj₀.1
        obtain ⟨k1, hk1⟩ := hHol1 a b (0, z₀) ⟨mem_of_mem_nhds hW_hol1, Set.mem_univ _⟩
        have hqAt := ar_atlasHolAt_inChart hA₁ hk1 hiK
        have hFAt := ar_atlasMap_inChart hA₂ (hf₁.2 (P.i₀, y₀) hy₀Spec.1) hy₀Spec.2.1
        let qC : MPt × (ℂ × ℂ) → Fin 5 → ℂ := fun p => atlasCoord C₁.phi (C₁.Q p.1 a b p.2) P.i₀
        let Fk : (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C₂.phi (f₁ (P.i₀, y)) P.j₀
        have hTq : Tendsto qC (𝓝 ((0 : MPt), z₀)) (𝓝 y₀) := hqAt.2.continuousAt.tendsto
        have hTFq : Tendsto (fun p : MPt × (ℂ × ℂ) => (p.1, Fk (qC p))) (𝓝 ((0 : MPt), z₀)) (𝓝 ((0 : MPt), Fk y₀)) :=
          continuousAt_fst.tendsto.prodMk_nhds (hFAt.2.continuousAt.tendsto.comp hTq)
        rw [hj₀.2] at h0UL₂ hL₂0
        have hL₂Cont : ContinuousAt L₂ (0, Fk y₀) := (hL₂D _ h0UL₂).differentiableAt (hUL₂Open.mem_nhds h0UL₂) |>.continuousAt
        have hTL2 : Tendsto (fun p : MPt × (ℂ × ℂ) => (p.1, L₂ (p.1, Fk (qC p)))) (𝓝 ((0 : MPt), z₀)) (𝓝 ((0 : MPt), z₀')) :=
          continuousAt_fst.tendsto.prodMk_nhds ((by rw [← hL₂0]; exact hL₂Cont.tendsto : Tendsto L₂ (𝓝 ((0 : MPt), Fk y₀)) (𝓝 z₀')).comp hTFq)
        have hTauCont : ContinuousAt (fun q : MPt × (ℂ × ℂ) => C₂.tau q.1 a₀' b₀' q.2 P.j₀) (0, z₀') :=
          (hLift₂.self_of_nhds.1 a₀' b₀' z₀' P.j₀ hj₀.1).continuousAt
        have hJoint : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 ((0 : MPt), z₀),
            AtlasInChart C₁.O (C₁.Q p.1 a b p.2) P.i₀ ∧ qC p ∈ Vsrc P.i₀ ∧ qC p ∈ Metric.ball P.y₀ (P.ε / 2) ∧
            AtlasInChart C₂.O (f₁ (P.i₀, qC p)) P.j₀ ∧ (p.1, Fk (qC p)) ∈ U_L₂ ∧
            C₂.tau p.1 a₀' b₀' (L₂ (p.1, Fk (qC p))) P.j₀ ∈ Metric.ball P.tau₀' P.δ ∧
            IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q p.1 ∧
            (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C₁.O (C₁.Q p.1 ab1 ab2 z) i →
              DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C₁.tau y.1 ab1 ab2 y.2 i) (p.1, z)) ∧
            (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : κ), AtlasInChart C₂.O (C₂.Q p.1 ab1 ab2 z) j →
              DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C₂.tau y.1 ab1 ab2 y.2 j) (p.1, z)) ∧
            (∀ (b : Bool) (z : ℂ × ℂ) (j : κ), z.1 ≠ 0 →
              AtlasInChart C₂.O (C₂.Q p.1 false b z) j → AtlasInChart C₂.O (C₂.Q p.1 true b (z.1⁻¹, z.2)) j →
              C₂.tau p.1 false b z j = C₂.tau p.1 true b (z.1⁻¹, z.2) j) ∧
            (∀ (a : Bool) (z : ℂ × ℂ) (j : κ), z.2 ≠ 0 →
              AtlasInChart C₂.O (C₂.Q p.1 a false z) j → AtlasInChart C₂.O (C₂.Q p.1 a true (z.1, z.2⁻¹)) j →
              C₂.tau p.1 a false z j = C₂.tau p.1 a true (z.1, z.2⁻¹) j) ∧
            (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j1 j2 : κ),
              AtlasInChart C₂.O (C₂.Q p.1 ab1 ab2 z) j1 → AtlasInChart C₂.O (C₂.Q p.1 ab1 ab2 z) j2 →
              C₂.tau p.1 ab1 ab2 z j2 = (C₂.c j1 j2 (atlasCoord C₂.phi (C₂.Q p.1 ab1 ab2 z) j1))⁻¹ * C₂.tau p.1 ab1 ab2 z j1 +
                C₂.a j1 j2 (atlasCoord C₂.phi (C₂.Q p.1 ab1 ab2 z) j1)) ∧
            (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : κ), AtlasInChart C₂.O (C₂.Q p.1 ab1 ab2 z) j →
              ∀ (v : MPt) (w : ℂ × ℂ),
                fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q y.1 ab1 ab2 y.2) j) (p.1, z) (v, w) = 0 →
                (v, w) ≠ 0 →
                fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C₂.tau y.1 ab1 ab2 y.2 j) (p.1, z) (v, w) ≠ 0) := by
          filter_upwards [hqAt.1, hTq.eventually ((hVsrcOpen P.i₀).mem_nhds hy₀Vsrc),
            hTq.eventually (Metric.isOpen_ball.mem_nhds hyBall), hTq.eventually hFAt.1,
            hTFq.eventually (hUL₂Open.mem_nhds h0UL₂),
            (hTauCont.tendsto.comp hTL2).eventually (Metric.isOpen_ball.mem_nhds hTau0Mem),
            continuousAt_fst.tendsto.eventually hObj₂.1.2.2.2,
            continuousAt_fst.tendsto.eventually hLift₁,
            continuousAt_fst.tendsto.eventually hLift₂]
            with p h1 h2 h3 h4 h5 h6 h7 h8 h9
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8.1, h9.1, h9.2.1, h9.2.2.1, h9.2.2.2.1, h9.2.2.2.2⟩
        rw [nhds_prod_eq, Filter.eventually_prod_iff] at hJoint
        obtain ⟨P_x, hPx, P_z, hPz, hProd⟩ := hJoint
        obtain ⟨Uz, hUzSub, hUzOpen, hz₀Uz⟩ := _root_.mem_nhds_iff.mp hPz
        refine ⟨⟨k, {x | P_x x}, Uz⟩, hkS, hPx, hUzOpen, hz₀Uz, fun x hx z hz => ?_⟩
        have hJ := hProd hx (hUzSub hz)
        refine ⟨hJ.1, hJ.2.1, hJ.2.2.1, fun a' b' z' hIm hjQ => ?_⟩
        have hSm2 := hL₂Spec (x, Fk (qC (x, z))) hJ.2.2.2.2.1
          ⟨a', b', z', ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ hIm) ⟨hJ.2.2.2.1, rfl⟩⟩
        have hSameQ2 := ar_atlasSame_trans hA₂ hSm2 (ar_atlasSame_trans hA₂ (ar_atlasSame_symm hA₂ ⟨hJ.2.2.2.1, rfl⟩) hIm)
        have hp1p1 := hJ.2.2.2.2.2.2.1.2.1.1 _ _ _ _ _ _ hSameQ2
        have hTauEq := ar_p1p1_tau_eq hA₂ hJ.2.2.2.2.2.2.1
          ⟨hJ.2.2.2.2.2.2.2.2.1, hJ.2.2.2.2.2.2.2.2.2.1, hJ.2.2.2.2.2.2.2.2.2.2.1,
           hJ.2.2.2.2.2.2.2.2.2.2.2.1, hJ.2.2.2.2.2.2.2.2.2.2.2.2⟩ hp1p1 hSm2.1 hjQ
        rw [← hTauEq]; exact hJ.2.2.2.2.2.1
      have hSub : ∃ s : Finset (ℂ × ℂ), ∃ (DF : (ℂ × ℂ) → ARCovPt),
          (∀ z₀ ∈ s, (DF z₀).k ∈ S_pat ∧ (DF z₀).Wx ∈ 𝓝 (0 : MPt) ∧
            ∀ x ∈ (DF z₀).Wx, ∀ z ∈ (DF z₀).Uz, let P := mkPatch (DF z₀).k
              AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ ∧
              atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ ∈ Vsrc P.i₀ ∧
              atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ ∈ Metric.ball P.y₀ (P.ε / 2) ∧
              ∀ (a' b' : Bool) (z' : ℂ × ℂ),
                AtlasSame C₂.O C₂.phi (f₁ (P.i₀, atlasCoord C₁.phi (C₁.Q x a b z) P.i₀)) (C₂.Q x a' b' z') →
                AtlasInChart C₂.O (C₂.Q x a' b' z') P.j₀ →
                C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ) ∧
          K ⊆ ⋃ z₀ ∈ s, (DF z₀).Uz := by
        let DF : (ℂ × ℂ) → ARCovPt := fun z₀ =>
          if h : z₀ ∈ K then Classical.choose (hPt z₀ h) else ⟨(false, false, (0, 0)), Set.univ, ∅⟩
        have hOpenU : ∀ z₀, IsOpen (DF z₀).Uz := by
          intro z₀; by_cases h : z₀ ∈ K
          · simp only [DF, dite_eq_left h]; exact (Classical.choose_spec (hPt z₀ h)).2.2.1
          · simp only [DF, dite_eq_right h]; exact isOpen_empty
        have hCov : K ⊆ ⋃ z₀, (DF z₀).Uz := fun z₀ hz₀ => Set.mem_iUnion.mpr ⟨z₀, by
          simp only [DF, dite_eq_left hz₀]; exact (Classical.choose_spec (hPt z₀ hz₀)).2.2.2.1⟩
        obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z₀ => (DF z₀).Uz) hOpenU hCov
        refine ⟨s.filter (· ∈ K), DF, fun z₀ hz₀ => ?_, fun z hz => ?_⟩
        · have hzK : z₀ ∈ K := (Finset.mem_filter.mp hz₀).2
          have hsp := Classical.choose_spec (hPt z₀ hzK)
          simp only [DF, dite_eq_left hzK]
          exact ⟨hsp.1, hsp.2.1, hsp.2.2.2.2⟩
        · obtain ⟨z₀, hz₀s, hzUz⟩ := Set.mem_iUnion₂.mp (hs hz)
          by_cases hzK : z₀ ∈ K
          · exact Set.mem_iUnion₂.mpr ⟨z₀, Finset.mem_filter.mpr ⟨hz₀s, hzK⟩, hzUz⟩
          · simp only [DF, dite_eq_right hzK] at hzUz; exact False.elim hzUz
      obtain ⟨s, DF, hsSpec, hsCov⟩ := hSub
      have hWxAll : ∀ᶠ x in 𝓝 (0 : MPt), ∀ z₀ ∈ s, x ∈ (DF z₀).Wx := by
        rw [Filter.eventually_all_finset]; exact fun z₀ hz₀ => (hsSpec z₀ hz₀).2.1
      filter_upwards [hWxAll] with x hx z hzK
      obtain ⟨z₀, hz₀s, hzUz⟩ := Set.mem_iUnion₂.mp (hsCov hzK)
      exact ⟨(DF z₀).k, (hsSpec z₀ hz₀s).1, (hsSpec z₀ hz₀s).2.2 x (hx z₀ hz₀s) z hzUz⟩
    have hCovAll : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        ∃ k ∈ S_pat, let P := mkPatch k
          AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ ∧
          atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ ∈ Vsrc P.i₀ ∧
          atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ ∈ Metric.ball P.y₀ (P.ε / 2) ∧
          ∀ (a' b' : Bool) (z' : ℂ × ℂ),
            AtlasSame C₂.O C₂.phi (f₁ (P.i₀, atlasCoord C₁.phi (C₁.Q x a b z) P.i₀)) (C₂.Q x a' b' z') →
            AtlasInChart C₂.O (C₂.Q x a' b' z') P.j₀ →
            C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ := by
      have h4 : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool), ∀ z ∈ K,
          ∃ k ∈ S_pat, let P := mkPatch k
            AtlasInChart C₁.O (C₁.Q x a b z) P.i₀ ∧
            atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ ∈ Vsrc P.i₀ ∧
            atlasCoord C₁.phi (C₁.Q x a b z) P.i₀ ∈ Metric.ball P.y₀ (P.ε / 2) ∧
            ∀ (a' b' : Bool) (z' : ℂ × ℂ),
              AtlasSame C₂.O C₂.phi (f₁ (P.i₀, atlasCoord C₁.phi (C₁.Q x a b z) P.i₀)) (C₂.Q x a' b' z') →
              AtlasInChart C₂.O (C₂.Q x a' b' z') P.j₀ →
              C₂.tau x a' b' z' P.j₀ ∈ Metric.ball P.tau₀' P.δ := by
        rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b; exact hLocalCov a b
      filter_upwards [hObj₁.1.2.2.2, h4] with x hSky1x hKcov a b z
      obtain ⟨a₁, w₁, hp1, hw1⟩ := ar_p1_unit_disk a z.1
      obtain ⟨b₁, w₂, hp2, hw2⟩ := ar_p1_unit_disk b z.2
      obtain ⟨k, hkS, hiK, hyV, hyB, hTauK⟩ := hKcov a₁ b₁ (w₁, w₂) ⟨hw1, hw2⟩
      have hSame := hSky1x.1 a₁ b₁ (w₁, w₂) a b z
        ⟨match hp1 with
          | Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩
          | Or.inr ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, by dsimp only; rw [h3]; exact inv_ne_zero h2, by dsimp only; rw [h3, inv_inv]⟩,
         match hp2 with
          | Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩
          | Or.inr ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, by dsimp only; rw [h3]; exact inv_ne_zero h2, by dsimp only; rw [h3, inv_inv]⟩⟩
      have hIn' := ar_atlasInChart_of_same hA₁ hSame hiK
      refine ⟨k, hkS, hIn'.1, by rw [hIn'.2]; exact hyV, by rw [hIn'.2]; exact hyB,
        fun a' b' z' hIm hjQ => hTauK a' b' z' (by rwa [← hIn'.2]) hjQ⟩
    filter_upwards [hW_all_mem, hSky₁₂, hCovAll] with x hWx ⟨r₁, r₂, hr, _⟩ hCovX
    refine ⟨r₁, r₂, fun a b z => ?_⟩
    let a' := (r₁ a z.1).1; let b' := (r₂ b z.2).1; let z' := ((r₁ a z.1).2, (r₂ b z.2).2)
    obtain ⟨k, hkS, hiK, hyKVsrc, hyKBall, hTauK⟩ := hCovX a b z
    let P := mkPatch k
    let yk := atlasCoord C₁.phi (C₁.Q x a b z) P.i₀
    have hImK : AtlasSame C₂.O C₂.phi (f₁ (P.i₀, yk)) (C₂.Q x a' b' z') := by
      obtain ⟨p₀, hp₀S, hp₀V, hfp₀⟩ := hr a b z
      exact ar_atlasSame_trans hA₂ (hf₁.1 _ _ hyKVsrc.1 hp₀V (ar_atlasSame_trans hA₁
        (ar_atlasSame_symm hA₁ (⟨hiK, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x a b z) (P.i₀, yk))) hp₀S)) hfp₀
    refine ⟨⟨(P.i₀, yk), ⟨hiK, rfl⟩, hyKVsrc, hImK⟩, fun i j hiX hyVsrc hjF hjQ => ?_⟩
    let y := atlasCoord C₁.phi (C₁.Q x a b z) i
    have hSameIK : AtlasSame C₁.O C₁.phi (i, y) (P.i₀, yk) :=
      ar_atlasSame_trans hA₁
        (ar_atlasSame_symm hA₁ (⟨hiX, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x a b z) (i, y)))
        (⟨hiK, rfl⟩ : AtlasSame C₁.O C₁.phi (C₁.Q x a b z) (P.i₀, yk))
    have hImI : AtlasSame C₂.O C₂.phi (f₁ (i, y)) (C₂.Q x a' b' z') :=
      ar_atlasSame_trans hA₂ (hf₁.1 _ _ hyVsrc.1 hyKVsrc.1 hSameIK) hImK
    have hykSpec := (hPatchSpec k).2.2.2.2.2.2.2.2.2.2.2.1 yk
      (Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hyKBall) (by linarith [(hPatchSpec k).2.1])))
    have hjKQ := ar_atlasInChart_of_same hA₂ hImK hykSpec.2.1
    have hEqS := hShiftEq i j y hyVsrc hjF k hkS hSameIK.1 (by rw [hSameIK.2]; exact hyKBall)
    rw [hEqS]
    exact hsTrans_from_sky hkS hWx hiX hyVsrc.1 hjF hImI hjQ hSameIK.1
      (by rw [hSameIK.2]; exact Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hyKBall) (by linarith [(hPatchSpec k).2.1])))
      (hTauK a' b' z' hImK hjKQ.1)
  -- 8. Assemble `h : CalibratedAffineHom ι κ`!
  refine ⟨⟨id, Vsrc, Vtgt, f₁, bk₁, u₁, shift⟩,
    ⟨analyticAt_id, rfl, hasFDerivAt_id 0, hVsrcNbhd, hVtgtNbhd, hfVsrc, hbkVtgt,
     fun p q h => (hinv_V p q).mp h, fun p q h => (hinv_V p q).mpr h,
     fun i j => ⟨(hu₁D i j).mono fun y ⟨h1, h2⟩ => ⟨hVsrcSub i h1, h2⟩, hShiftDiff i j⟩,
     fun i y j hy hj => hu₁ i y j (hVsrcSub i hy) hj,
     hCoc, hSkyTau⟩, rfl⟩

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

private lemma ar_canon_recognition_id
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hCanon : T_5_7_affine_canon_contact_v1)
    (hScalars : T_4_3_ray_contact_scalars)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {g : MetricField} (hRec : CalibratedAffineRecovers C g)
    {κ : Type} (_ : Fintype κ) {S' : RayTuple κ}
    (hS' : IsRayObjectT Λ S') (hCan : IsCanonicalRayOf Λ g S')
    {C' : CalibratedAffineTuple κ}
    (hObj' : IsCalibratedAffineObject Λ C') (hRec' : CalibratedAffineRecovers C' g) :
    match S' with
    | (U', O', phi', alpha', c', Q', _, _, _, _, _) =>
      (∀ j, C'.U j ⊆ U' j) →
      (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O' (Q' 0 ab1 ab2 z0) j →
        atlasCoord phi' (Q' 0 ab1 ab2 z0) j ∈ C'.U j) →
      C'.O = (fun i j => O' i j ∩ C'.U i ∩ (phi' i j) ⁻¹' C'.U j) →
      C'.phi = phi' → C'.alpha = alpha' → C'.c = c' →
      (∀ ab1 ab2 z, C'.Q 0 ab1 ab2 z = Q' 0 ab1 ab2 z) →
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O' phi' (C'.Q x ab1 ab2 z) (Q' x ab1 ab2 z)) →
      ∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C C' h ∧ h.base = id := by
  classical
  rcases S' with ⟨U', O', phi', alpha', c', Q', G', H', I', Y', T'⟩
  intro hUsub hQ0in hOeq hphieq halphaeq _hceq hQ0eq hQsame
  have hA := hObj.1.1; have hA' := hS'.1.1.1; have hAC' := hObj'.1.1
  obtain ⟨V₀, W₀, f₀, bk₀, hV₀, hW₀, hf₀, hbk₀, hinv₀, hCon₀, hSky₀⟩ :=
    hCanon Λ ι C hObj g hRec κ (U', O', phi', alpha', c', Q', G', H', I', Y', T') hS' hCan
  -- Helper lemmas relating `C'.O` / `O'`
  have hSameToO' : ∀ {p q}, AtlasSame C'.O C'.phi p q → AtlasSame O' phi' p q := by
    intro p q h; rw [hOeq] at h; rw [← hphieq]; exact ⟨h.1.1.1, h.2⟩
  have hSameToC' : ∀ {p q}, p.2 ∈ C'.U p.1 → q.2 ∈ C'.U q.1 → AtlasSame O' phi' p q → AtlasSame C'.O C'.phi p q := by
    intro p q hpU hqU h
    refine ⟨?_, by rw [hphieq]; exact h.2⟩
    rw [hOeq]; exact ⟨⟨h.1, hpU⟩, by show phi' p.1 q.1 p.2 ∈ C'.U q.1; rw [h.2]; exact hqU⟩
  let W₁ : κ → Set (Fin 5 → ℂ) := fun j => W₀ j ∩ C'.U j
  have hW₁Nbhd : IsAtlasNbhd C'.U C'.O C'.phi W₁ {q | ∃ a b z, q = C'.Q 0 a b z} := by
    refine ⟨fun j => ⟨(hW₀.1 j).1.inter (hAC'.1 j), Set.inter_subset_right⟩, ?_⟩
    rintro q ⟨a, b, z, rfl⟩
    obtain ⟨⟨j, w⟩, hqS, hwW₀⟩ := hW₀.2 (Q' 0 a b z) ⟨a, b, z, rfl⟩
    have hwC' : w ∈ C'.U j := by
      have h := hQ0in a b z j hqS.1
      have hEq : atlasCoord phi' (Q' 0 a b z) j = w := hqS.2
      rwa [← hEq]
    have hQ0U : (C'.Q 0 a b z).2 ∈ C'.U (C'.Q 0 a b z).1 :=
      (hAC'.2.1 _ _).2 (hObj'.1.2.2.2.self_of_nhds.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    refine ⟨(j, w), hSameToC' hQ0U hwC' (by rw [hQ0eq]; exact hqS), hwW₀, hwC'⟩
  let V₁ : ι → Set (Fin 5 → ℂ) := fun i =>
    {y | y ∈ V₀ i ∧ ∃ j : κ, AtlasInChart O' (f₀ (i, y)) j ∧ atlasCoord phi' (f₀ (i, y)) j ∈ W₁ j}
  let f₁ : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ) := fun p =>
    if h : ∃ j : κ, AtlasInChart O' (f₀ p) j ∧ atlasCoord phi' (f₀ p) j ∈ W₁ j
    then (Classical.choose h, atlasCoord phi' (f₀ p) (Classical.choose h))
    else f₀ p
  have hf₁Same0 : ∀ i y, y ∈ V₁ i → AtlasSame O' phi' (f₀ (i, y)) (f₁ (i, y)) ∧ (f₁ (i, y)).2 ∈ W₁ (f₁ (i, y)).1 := by
    intro i y ⟨_, hEx⟩
    have hsp := Classical.choose_spec hEx
    simp only [f₁, dite_eq_left hEx]
    exact ⟨⟨hsp.1, rfl⟩, hsp.2⟩
  have hV₁Nbhd : IsAtlasNbhd C.U C.O C.phi V₁ {p | ∃ a b z, p = C.Q 0 a b z} := by
    refine ⟨fun i => ⟨?_, fun y hy => (hV₀.1 i).2 hy.1⟩, ?_⟩
    · rw [isOpen_iff_mem_nhds]
      intro y ⟨hyV₀, j, hjIn, hjW₁⟩
      have hAt := ar_atlasMap_inChart hA' (hf₀.2 (i, y) hyV₀) hjIn
      filter_upwards [(hV₀.1 i).1.mem_nhds hyV₀, hAt.1,
        hAt.2.continuousAt.tendsto.eventually ((hW₁Nbhd.1 j).1.mem_nhds hjW₁)] with u h1 h2 h3
      exact ⟨h1, j, h2, h3⟩
    · rintro p ⟨a, b, z, rfl⟩
      obtain ⟨r₁0, r₂0, hr0, _⟩ := hSky₀.self_of_nhds
      obtain ⟨p₀, hp₀S, hp₀V₀, hfp₀⟩ := (hr0 a b z).1
      let a' := (r₁0 a z.1).1; let b' := (r₂0 b z.2).1; let z' := ((r₁0 a z.1).2, (r₂0 b z.2).2)
      obtain ⟨⟨j, w⟩, hqS, hwW₁⟩ := hW₁Nbhd.2 (C'.Q 0 a' b' z') ⟨a', b', z', rfl⟩
      have hqS' : AtlasSame O' phi' (Q' 0 a' b' z') (j, w) := by rw [← hQ0eq]; exact hSameToO' hqS
      have hS' := ar_atlasSame_trans hA' hfp₀ hqS'
      have hS'Eq : atlasCoord phi' (f₀ p₀) j = w := hS'.2
      exact ⟨p₀, hp₀S, hp₀V₀, j, hS'.1, by rw [hS'Eq]; exact hwW₁⟩
  have hf₁Map : IsAtlasMapOn C.O C.phi C'.O C'.phi V₁ f₁ := by
    refine ⟨fun p q hp hq hS => ?_, fun p hp => ?_⟩
    · have h1 := hf₁Same0 p.1 p.2 hp
      have h2 := hf₁Same0 q.1 q.2 hq
      have hS' := ar_atlasSame_trans hA' (ar_atlasSame_symm hA' h1.1) (ar_atlasSame_trans hA' (hf₀.1 p q hp.1 hq.1 hS) h2.1)
      exact hSameToC' h1.2.2 h2.2.2 hS'
    · obtain ⟨hS0, hW1⟩ := hf₁Same0 p.1 p.2 hp
      let j := (f₁ p).1
      have hAt := ar_atlasMap_inChart hA' (hf₀.2 p hp.1) hS0.1
      have hS0Eq : atlasCoord phi' (f₀ (p.1, p.2)) j = (f₁ p).2 := hS0.2
      refine ⟨j, ?_, ?_⟩
      · filter_upwards [(hV₁Nbhd.1 p.1).1.mem_nhds hp, hAt.1,
          hAt.2.continuousAt.tendsto.eventually
            (by change C'.U j ∈ 𝓝 (atlasCoord phi' (f₀ (p.1, p.2)) j); rw [hS0Eq]; exact (hAC'.1 j).mem_nhds hW1.2)] with u h1 h2 h3
        have hS1 := (hf₁Same0 p.1 u h1).1
        have hIn := ar_atlasInChart_of_same hA' hS1 h2
        rw [hOeq]; exact ⟨⟨hIn.1, (hf₁Same0 p.1 u h1).2.2⟩, by change atlasCoord phi' (f₁ (p.1, u)) j ∈ C'.U j; rw [hIn.2]; exact h3⟩
      · have hEq : (fun u => atlasCoord C'.phi (f₁ (p.1, u)) j) =ᶠ[𝓝 p.2] fun u => atlasCoord phi' (f₀ (p.1, u)) j := by
          filter_upwards [(hV₁Nbhd.1 p.1).1.mem_nhds hp, hAt.1] with u h1 h2
          rw [hphieq]; exact (ar_atlasInChart_of_same hA' (hf₁Same0 p.1 u h1).1 h2).2
        exact hAt.2.congr_of_eventuallyEq hEq
  have hbk₁Map : IsAtlasMapOn C'.O C'.phi C.O C.phi W₁ bk₀ :=
    ⟨fun p q hp hq hS => hbk₀.1 p q hp.1 hq.1 (hSameToO' hS), fun p hp => hbk₀.2 p hp.1⟩
  have hinv₁ : ∀ p q, AtlasMapsTo C.O C.phi C'.O C'.phi V₁ f₁ p q ↔
      AtlasMapsTo C'.O C'.phi C.O C.phi W₁ bk₀ q p := by
    intro p q
    constructor
    · rintro ⟨p₀, hp₀S, hp₀V₁, hf₁S⟩
      have h1 := hf₁Same0 p₀.1 p₀.2 hp₀V₁
      have hMap0 : AtlasMapsTo C.O C.phi O' phi' V₀ f₀ p (f₁ p₀) := ⟨p₀, hp₀S, hp₀V₁.1, h1.1⟩
      obtain ⟨q₀, hq₀S, hq₀W₀, hbkq₀⟩ := (hinv₀ p (f₁ p₀)).mp hMap0
      have hbkEq := ar_atlasSame_trans hA (hbk₀.1 (f₁ p₀) q₀ h1.2.1 hq₀W₀ hq₀S) hbkq₀
      exact ⟨f₁ p₀, ar_atlasSame_symm hAC' hf₁S, h1.2, hbkEq⟩
    · rintro ⟨q₀, hq₀S, hq₀W₁, hbkq₀⟩
      obtain ⟨p₀, hp₀S, hp₀V₀, hfp₀⟩ := (hinv₀ p q).mpr ⟨q₀, hSameToO' hq₀S, hq₀W₁.1, hbkq₀⟩
      have hfp₀S := ar_atlasSame_trans hA' hfp₀ (hSameToO' hq₀S)
      have hfp₀Eq : atlasCoord phi' (f₀ (p₀.1, p₀.2)) q₀.1 = q₀.2 := hfp₀S.2
      have hp₀V₁ : p₀.2 ∈ V₁ p₀.1 := ⟨hp₀V₀, q₀.1, hfp₀S.1, by rw [hfp₀Eq]; exact hq₀W₁⟩
      have h1 := hf₁Same0 p₀.1 p₀.2 hp₀V₁
      have hS' := ar_atlasSame_trans hA' (ar_atlasSame_symm hA' h1.1) hfp₀S
      exact ⟨p₀, hp₀S, hp₀V₁, ar_atlasSame_trans hAC' (hSameToC' h1.2.2 hq₀W₁.2 hS') (ar_atlasSame_symm hAC' hq₀S)⟩
  -- Contact pullback on `(V₁, f₁)`
  have hCon₁ : ∀ i y j, y ∈ V₁ i → AtlasInChart C'.O (f₁ (i, y)) j →
      ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, C'.alpha j (atlasCoord C'.phi (f₁ (i, y)) j)
        (fderiv ℂ (fun u => atlasCoord C'.phi (f₁ (i, u)) j) y v) = μ * C.alpha i y v := by
    intro i y j hyV₁ hjC'
    have h1 := hf₁Same0 i y hyV₁
    have hjO' : AtlasInChart O' (f₁ (i, y)) j := by rw [hOeq] at hjC'; exact hjC'.1.1
    have hjf₀ := ar_atlasInChart_of_same hA' (ar_atlasSame_symm hA' h1.1) hjO'
    obtain ⟨μ, hμNz, hμ⟩ := hCon₀ i y j hyV₁.1 hjf₀.1
    have hAt := ar_atlasMap_inChart hA' (hf₀.2 (i, y) hyV₁.1) hjf₀.1
    have hEq : (fun u => atlasCoord C'.phi (f₁ (i, u)) j) =ᶠ[𝓝 y] fun u => atlasCoord phi' (f₀ (i, u)) j := by
      filter_upwards [(hV₁Nbhd.1 i).1.mem_nhds hyV₁, hAt.1] with u hu1 hu2
      rw [hphieq]; exact (ar_atlasInChart_of_same hA' (hf₁Same0 i u hu1).1 hu2).2
    refine ⟨μ, hμNz, fun v => ?_⟩
    rw [hEq.fderiv_eq, halphaeq, hphieq, hjf₀.2.symm]
    exact hμ v
  -- Extract global holomorphic contact multipliers `u₁` via `hScalars`
  have hSc := hScalars ι κ C.U C.O C.phi C.alpha C.c C'.U C'.O C'.phi C'.alpha C'.c V₁ f₁
    hA hObj.1.2.1 hAC' hObj'.1.2.1 hV₁Nbhd.1 hf₁Map hCon₁
  let u₁ : ι → κ → (Fin 5 → ℂ) → ℂ := fun i j => Classical.choose (hSc i j).2
  have hu₁D : ∀ i j, DifferentiableOn ℂ (u₁ i j) {y | y ∈ V₁ i ∧ AtlasInChart C'.O (f₁ (i, y)) j} :=
    fun i j => (Classical.choose_spec (hSc i j).2).1
  have hu₁ : ∀ i y j, y ∈ V₁ i → AtlasInChart C'.O (f₁ (i, y)) j →
      u₁ i j y ≠ 0 ∧ ∀ v, C'.alpha j (atlasCoord C'.phi (f₁ (i, y)) j)
        (fderiv ℂ (fun u => atlasCoord C'.phi (f₁ (i, u)) j) y v) = u₁ i j y * C.alpha i y v :=
    fun i y j hy hj => (Classical.choose_spec (hSc i j).2).2.1 y ⟨hy, hj⟩
  -- Sky map transfer near `0`
  have hSky₁₂ : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ,
      (∀ a b z, AtlasMapsTo C.O C.phi C'.O C'.phi V₁ f₁ (C.Q x a b z)
        (C'.Q x (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) ∧
      (∀ (d : Bool × Bool) (w : ℂ × ℂ), ∃ a b z,
        AtlasMapsTo C.O C.phi C'.O C'.phi V₁ f₁ (C.Q x a b z) (C'.Q x d.1 d.2 w)) := by
    have hInW₁ := ar_sky_in_nbhd hObj'.1 hW₁Nbhd
    filter_upwards [hSky₀, hQsame, hInW₁] with x ⟨r₁, r₂, hr, hsur⟩ hQx hW₁x
    have hTransfer : ∀ (a b a' b' : Bool) (z z' : ℂ × ℂ),
        AtlasMapsTo O' phi' C.O C.phi W₀ bk₀ (Q' x a' b' z') (C.Q x a b z) →
        AtlasMapsTo C.O C.phi C'.O C'.phi V₁ f₁ (C.Q x a b z) (C'.Q x a' b' z') := by
      intro a b a' b' z z' ⟨q₀, hq₀S, hq₀W₀, hbkq₀⟩
      obtain ⟨q₁, hq₁S, hq₁W₁⟩ := hW₁x a' b' z'
      have hSame01 := ar_atlasSame_trans hA' (ar_atlasSame_symm hA' (hSameToO' hq₁S)) (ar_atlasSame_trans hA' (hQx a' b' z') hq₀S)
      have hbkEq := ar_atlasSame_trans hA (hbk₀.1 q₁ q₀ hq₁W₁.1 hq₀W₀ hSame01) hbkq₀
      exact (hinv₁ _ _).mpr ⟨q₁, hq₁S, hq₁W₁, hbkEq⟩
    refine ⟨r₁, r₂, fun a b z => hTransfer _ _ _ _ _ _ (hr a b z).2, fun d w => ?_⟩
    obtain ⟨a, b, z, _, _, hbkM⟩ := hsur d w
    exact ⟨a, b, z, hTransfer _ _ _ _ _ _ hbkM⟩
  exact ar_lift_contact_to_affine hBridge hLift hChain hChart hObj hObj' hRec hRec'
    hV₁Nbhd hW₁Nbhd hf₁Map hbk₁Map hinv₁ u₁ hu₁D hu₁ hSky₁₂


theorem S_5_7_affine_canon_lift_v1_v1
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hCanon : T_5_7_affine_canon_contact_v1)
    (hScalars : T_4_3_ray_contact_scalars)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart) :
    T_5_7_affine_canon_lift_v1 :=
  fun _ _ _ hObj _ hRec _ hFin _ hS' hCan _ hObj' hRec' =>
    ar_canon_recognition_id hBridge hCanon hScalars hLift hChain hChart
      hObj hRec hFin hS' hCan hObj' hRec'

end ProjectiveTwistorEinsteinGerms.Cards

end
