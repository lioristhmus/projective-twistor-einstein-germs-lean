module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_quotient_background_iso
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sequences

/-!
# Solution for `T_7_1_ordinary_quotient_background_iso`

Constructs the fixed-mark 3D biholomorphic comparison `(V', V, f', f)` and explicit calibrated
holomorphic line-bundle isomorphism `E'_cal` from any sufficiently small separated short alpha-leaf
quotient `Z(h)` to any independent ordinary object `W` (arbitrary index type `ι : Type`),
preserving `lam`, `aK`, `τ`, and `κ`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 1: Atlas, linear-map, connectedness, and local-biholomorphism helpers -/

private theorem qb_fin2_eq (A : SpinIndex) : A = 0 ∨ A = 1 :=
  match A with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private theorem qb_bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

private def qbToLp2CLM : Point →L[ℂ] EuclideanSpace ℂ Index :=
  ({ toFun := fun x => WithLp.toLp 2 x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] EuclideanSpace ℂ Index).toContinuousLinearMap

private theorem qb_norm_le_norm_toLp2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i)

private theorem qb_norm_alphaFree_le (a : Bool) (x : Point) : ‖alphaFree a x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun A => ?_)
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private def qbAlphaSectionLM (a : Bool) : (Fin 3 → ℂ) →ₗ[ℂ] (Point × ℂ) where
  toFun := alphaSection a
  map_add' z w := by
    cases a <;> apply Prod.ext
    · ext ⟨A, A'⟩; rcases qb_fin2_eq A with rfl | rfl <;> rcases qb_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]
    · ext ⟨A, A'⟩; rcases qb_fin2_eq A with rfl | rfl <;> rcases qb_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]
  map_smul' c z := by
    cases a <;> apply Prod.ext
    · ext ⟨A, A'⟩; rcases qb_fin2_eq A with rfl | rfl <;> rcases qb_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]
    · ext ⟨A, A'⟩; rcases qb_fin2_eq A with rfl | rfl <;> rcases qb_fin2_eq A' with rfl | rfl <;>
        simp [alphaSection, alphaMkPoint]
    · simp [alphaSection]

private def qbAlphaSectionCLM (a : Bool) : (Fin 3 → ℂ) →L[ℂ] (Point × ℂ) :=
  (qbAlphaSectionLM a).toContinuousLinearMap

private theorem qb_alphaSection_hasFDerivAt (a : Bool) (z : Fin 3 → ℂ) :
    HasFDerivAt (alphaSection a) (qbAlphaSectionCLM a) z :=
  (qbAlphaSectionCLM a).hasFDerivAt

private theorem qb_alphaSection_zero_z2 (a : Bool) (ζ : ℂ) :
    alphaSection a ![0, 0, ζ] = ((0 : Point), ζ) := by
  cases a <;> apply Prod.ext
  · ext ⟨A, A'⟩; rcases qb_fin2_eq A with rfl | rfl <;> rcases qb_fin2_eq A' with rfl | rfl <;>
      simp [alphaSection, alphaMkPoint]
  · simp [alphaSection]
  · ext ⟨A, A'⟩; rcases qb_fin2_eq A with rfl | rfl <;> rcases qb_fin2_eq A' with rfl | rfl <;>
      simp [alphaSection, alphaMkPoint]
  · simp [alphaSection]

private theorem qb_atlasSame_refl {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private theorem qb_atlasSame_symm {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2, hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1]⟩

private theorem qb_atlasSame_trans {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q r : ι × (Fin 3 → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  exact ⟨h1.1, by rw [← h1.2, hpq.2, hqr.2]⟩

private theorem qb_atlasSame_inChart {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)} {k : ι}
    (hsame : AtlasSame O φ p q) (hk : AtlasInChart O p k) :
    AtlasInChart O q k ∧ atlasCoord φ p k = atlasCoord φ q k := by
  have hsym := qb_atlasSame_symm hA hsame
  have hcoc := hA.2.2.2.2.2.2.1 q.1 p.1 k q.2 hsym.1 (hsym.2.symm ▸ hk)
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hsym.2, hcoc.2]⟩

private theorem qb_atlasSame_mem_U {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)}
    (h : AtlasSame O φ p q) : p.2 ∈ U p.1 ∧ q.2 ∈ U q.1 :=
  ⟨(hA.2.1 p.1 q.1).2 h.1, (hA.2.1 q.1 p.1).2 (qb_atlasSame_symm hA h).1⟩

private theorem qb_atlasInChart_mem_U {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {k : ι}
    (hk : AtlasInChart O p k) : atlasCoord φ p k ∈ U k :=
  (hA.2.1 k p.1).2 (hA.2.2.2.2.1 p.1 k hk)

private theorem qb_atlasInChart_transition {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 := hA.2.2.2.2.1 p.1 i hi
  have hback := hA.2.2.2.2.2.1 p.1 i p.2 hi
  have hcoc := hA.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 (by rwa [hback])
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hcoc.2, hback]⟩

private theorem qb_atlasInChart_same_coord {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (_hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i : ι}
    (hi : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) :=
  ⟨hi, rfl⟩

private theorem qb_lineBundle_ne_zero {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hL : IsHoloLineBundle U O φ lam)
    {i j : ι} {x : Fin 3 → ℂ} (hx : x ∈ O i j) : lam i j x ≠ 0 := by
  have hji : φ i j x ∈ O j i := hA.2.2.2.2.1 i j hx
  have hcoc := hL.2.2 i j i x hx hji
  rw [hL.2.1 i x ((hA.2.1 i j).2 hx)] at hcoc
  exact right_ne_zero_of_mul_eq_one hcoc

private theorem qb_isAtlasHolAt_change_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {f : E → ι × (Fin 3 → ℂ)} {y : E} {j i : ι}
    (hHol : IsAtlasHolAt O φ f y j) (hi : AtlasInChart O (f y) i) :
    IsAtlasHolAt O φ f y i := by
  have hj0 := hHol.1.self_of_nhds
  have htr := qb_atlasInChart_transition hA hj0 hi
  have hpre : ∀ᶠ y' in 𝓝 y, atlasCoord φ (f y') j ∈ O j i :=
    hHol.2.continuousAt.preimage_mem_nhds ((hA.2.1 j i).1.mem_nhds htr.1)
  have hi_ev : ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') i := by
    filter_upwards [hHol.1, hpre] with y' hy'j hy'ji
    exact (hA.2.2.2.2.2.2.1 (f y').1 j i (f y').2 hy'j hy'ji).1
  have hev : (fun y' => atlasCoord φ (f y') i) =ᶠ[𝓝 y]
      (fun y' => φ j i (atlasCoord φ (f y') j)) := by
    filter_upwards [hHol.1, hpre] with y' hy'j hy'ji
    exact (hA.2.2.2.2.2.2.1 (f y').1 j i (f y').2 hy'j hy'ji).2.symm
  have hd : DifferentiableAt ℂ (fun y' => φ j i (atlasCoord φ (f y') j)) y :=
    ((hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds htr.1)).comp y hHol.2
  exact ⟨hi_ev, hd.congr_of_eventuallyEq hev⟩

private theorem qb_sign_const_on_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : ℝ} (hR : 0 < R) {f : E → ℂ} {c : ℂ}
    (hCont : ContinuousOn f (ball (0 : E) R))
    (hsq : ∀ x ∈ ball (0 : E) R, f x ^ 2 = 1) (h0 : f 0 = c) :
    ∀ x ∈ ball (0 : E) R, f x = c := by
  have hc2 : c ^ 2 = 1 := h0 ▸ hsq 0 (mem_ball_self hR)
  have hcne : c ≠ -c := by
    intro h
    have hc0 : c = 0 := by linear_combination h / 2
    rw [hc0] at hc2; norm_num at hc2
  have hdich : ∀ x ∈ ball (0 : E) R, f x = c ∨ f x = -c := by
    intro x hx
    have hfac : (f x - c) * (f x + c) = 0 := by linear_combination hsq x hx - hc2
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  let U₁ : Set E := {x ∈ ball (0 : E) R | f x ≠ -c}
  let U₂ : Set E := {x ∈ ball (0 : E) R | f x ≠ c}
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcx : ContinuousAt f x := hCont.continuousAt (isOpen_ball.mem_nhds hx.1)
    exact Filter.inter_mem (isOpen_ball.mem_nhds hx.1)
      (hcx.preimage_mem_nhds (isOpen_ne.mem_nhds hx.2))
  have hU₂_open : IsOpen U₂ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hcx : ContinuousAt f x := hCont.continuousAt (isOpen_ball.mem_nhds hx.1)
    exact Filter.inter_mem (isOpen_ball.mem_nhds hx.1)
      (hcx.preimage_mem_nhds (isOpen_ne.mem_nhds hx.2))
  have hcov : ball (0 : E) R ⊆ U₁ ∪ U₂ := by
    intro x hx
    rcases hdich x hx with h1 | h2
    · exact Or.inl ⟨hx, h1 ▸ hcne⟩
    · exact Or.inr ⟨hx, h2 ▸ hcne.symm⟩
  have hdisj : (ball (0 : E) R ∩ (U₁ ∩ U₂)).Nonempty → False := by
    rintro ⟨x, hx, ⟨_, hne1⟩, ⟨_, hne2⟩⟩
    rcases hdich x hx with h1 | h2
    · exact hne2 h1
    · exact hne1 h2
  have hne1 : (ball (0 : E) R ∩ U₁).Nonempty := ⟨0, mem_ball_self hR, mem_ball_self hR, h0 ▸ hcne⟩
  have hpc : IsPreconnected (ball (0 : E) R) := (convex_ball (0 : E) R).isPreconnected
  have hempty2 : ¬ (ball (0 : E) R ∩ U₂).Nonempty := fun hne2 =>
    hdisj (hpc U₁ U₂ hU₁_open hU₂_open hcov hne1 hne2)
  intro x hx
  rcases hdich x hx with h1 | h2
  · exact h1
  · exact False.elim (hempty2 ⟨x, hx, hx, h2 ▸ hcne.symm⟩)

private theorem qb_leaf_const_atlasSame {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {R : ℝ} (hR : 0 < R)
    {F : (Fin 2 → ℂ) → ι × (Fin 3 → ℂ)}
    (hHol : IsAtlasHolOn O φ (ball (0 : Fin 2 → ℂ) R) F)
    (hD0 : ∀ lam ∈ ball (0 : Fin 2 → ℂ) R, ∀ i : ι, AtlasInChart O (F lam) i →
      fderiv ℂ (fun mu => atlasCoord φ (F mu) i) lam = 0) :
    ∀ lam ∈ ball (0 : Fin 2 → ℂ) R, AtlasSame O φ (F lam) (F 0) := by
  have hlocal : ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) R,
      ∃ ε > 0, ball lam₀ ε ⊆ ball (0 : Fin 2 → ℂ) R ∧
        ∀ mu ∈ ball lam₀ ε, AtlasSame O φ (F mu) (F lam₀) := by
    intro lam₀ hlam₀
    obtain ⟨i, hi_ev, _⟩ := hHol lam₀ hlam₀
    have hmem : ∀ᶠ mu in 𝓝 lam₀, mu ∈ ball (0 : Fin 2 → ℂ) R ∧ AtlasInChart O (F mu) i :=
      Filter.inter_mem (isOpen_ball.mem_nhds hlam₀) hi_ev
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨ε, hε, fun mu hmu => (hsub hmu).1, fun mu hmu => ?_⟩
    have hdiff : ∀ x ∈ ball lam₀ ε,
        HasFDerivAt (fun y : Fin 2 → ℂ => atlasCoord φ (F y) i)
          (0 : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ)) x := by
      intro x hx
      obtain ⟨j, hj⟩ := hHol x (hsub hx).1
      have hhi := qb_isAtlasHolAt_change_chart hA hj (hsub hx).2
      rw [← hD0 x (hsub hx).1 i (hsub hx).2]
      exact hhi.2.hasFDerivAt
    have hconst : atlasCoord φ (F mu) i = atlasCoord φ (F lam₀) i :=
      (convex_ball lam₀ ε).is_const_of_fderivWithin_eq_zero
        (fun x hx => ((hdiff x hx).restrictScalars ℝ).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [fderivWithin_of_isOpen isOpen_ball hx, ((hdiff x hx).restrictScalars ℝ).fderiv]; rfl)
        hmu (mem_ball_self hε)
    have h1 : AtlasSame O φ (F mu) (i, atlasCoord φ (F mu) i) :=
      qb_atlasInChart_same_coord hA (hsub hmu).2
    have h2 : AtlasSame O φ (F lam₀) (i, atlasCoord φ (F lam₀) i) :=
      qb_atlasInChart_same_coord hA (hsub (mem_ball_self hε)).2
    rw [hconst] at h1
    exact qb_atlasSame_trans hA h1 (qb_atlasSame_symm hA h2)
  let U₁ : Set (Fin 2 → ℂ) := {lam ∈ ball (0 : Fin 2 → ℂ) R | AtlasSame O φ (F lam) (F 0)}
  let U₂ : Set (Fin 2 → ℂ) := {lam ∈ ball (0 : Fin 2 → ℂ) R | ¬ AtlasSame O φ (F lam) (F 0)}
  have hU₁_open : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro lam₀ hlam₀
    obtain ⟨ε, hε, hsub, hloc⟩ := hlocal lam₀ hlam₀.1
    exact Filter.mem_of_superset (ball_mem_nhds lam₀ hε) fun mu hmu =>
      ⟨hsub hmu, qb_atlasSame_trans hA (hloc mu hmu) hlam₀.2⟩
  have hU₂_open : IsOpen U₂ := by
    rw [isOpen_iff_mem_nhds]
    intro lam₀ hlam₀
    obtain ⟨ε, hε, hsub, hloc⟩ := hlocal lam₀ hlam₀.1
    exact Filter.mem_of_superset (ball_mem_nhds lam₀ hε) fun mu hmu =>
      ⟨hsub hmu, fun hsame =>
        hlam₀.2 (qb_atlasSame_trans hA (qb_atlasSame_symm hA (hloc mu hmu)) hsame)⟩
  have hcov : ball (0 : Fin 2 → ℂ) R ⊆ U₁ ∪ U₂ := fun x hx => by
    by_cases h : AtlasSame O φ (F x) (F 0)
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have h0inU : (F 0).2 ∈ U (F 0).1 := by
    obtain ⟨i, hi_ev, _⟩ := hHol 0 (mem_ball_self hR)
    exact (hA.2.1 (F 0).1 i).2 hi_ev.self_of_nhds
  have hne1 : (ball (0 : Fin 2 → ℂ) R ∩ U₁).Nonempty :=
    ⟨0, mem_ball_self hR, mem_ball_self hR, qb_atlasSame_refl hA h0inU⟩
  have hpc : IsPreconnected (ball (0 : Fin 2 → ℂ) R) := (convex_ball (0 : Fin 2 → ℂ) R).isPreconnected
  have hempty2 : ¬ (ball (0 : Fin 2 → ℂ) R ∩ U₂).Nonempty := by
    intro hne2
    obtain ⟨x, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hpc U₁ U₂ hU₁_open hU₂_open hcov hne1 hne2
    exact h2 h1
  intro lam hlam
  by_contra hnot
  exact hempty2 ⟨lam, hlam, hlam, hnot⟩

private theorem qb_local_biholo {F : (Fin 3 → ℂ) → (Fin 3 → ℂ)} {z₀ : Fin 3 → ℂ}
    (hAn : AnalyticAt ℂ F z₀) (hdet : (transJac F z₀).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Fin 3 → ℂ) (Fin 3 → ℂ),
      z₀ ∈ e.source ∧ F z₀ ∈ e.target ∧
      (∀ z ∈ e.source, e z = F z) ∧
      DifferentiableAt ℂ e.symm (F z₀) := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := transJac F z₀
  have hUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let linEquiv : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    LinearEquiv.ofLinearMap (fderiv ℂ F z₀).toLinearMap (Matrix.toLin' M⁻¹)
      (LinearMap.ext fun v => by
        change (fderiv ℂ F z₀).toLinearMap (M⁻¹.mulVec v) = v
        rw [← LinearMap.toMatrix'_mulVec (fderiv ℂ F z₀).toLinearMap,
          show LinearMap.toMatrix' (fderiv ℂ F z₀).toLinearMap = M from rfl,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hUnit, Matrix.one_mulVec])
      (LinearMap.ext fun v => by
        change M⁻¹.mulVec ((fderiv ℂ F z₀).toLinearMap v) = v
        rw [← LinearMap.toMatrix'_mulVec (fderiv ℂ F z₀).toLinearMap,
          show LinearMap.toMatrix' (fderiv ℂ F z₀).toLinearMap = M from rfl,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hUnit, Matrix.one_mulVec])
  let dfEquiv : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) := linEquiv.toContinuousLinearEquiv
  have hEqCLM : (dfEquiv : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) = fderiv ℂ F z₀ :=
    ContinuousLinearMap.ext fun _ => rfl
  have hStrict : HasStrictFDerivAt F (dfEquiv : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) z₀ :=
    hEqCLM.symm ▸ hAn.hasStrictFDerivAt
  let e := hStrict.toOpenPartialHomeomorph F
  refine ⟨e, hStrict.mem_toOpenPartialHomeomorph_source,
    hStrict.image_mem_toOpenPartialHomeomorph_target, fun _ _ => rfl, ?_⟩
  exact hStrict.to_localInverse.hasFDerivAt.differentiableAt

/-! ### Part 2: 5×5 determinant and `alphaThreeForm` gauge-covariance lemma -/

private def qbIdxEquiv : Fin 4 ≃ Index where
  toFun := fun i => match i with
    | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  invFun := fun p => match p with
    | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 3
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl

private def qbAlphaVec5Inv (v : Fin 5 → ℂ) : Point × ℂ :=
  (fun idx => match idx with
    | (0, 0) => v 0 | (0, 1) => v 1 | (1, 0) => v 2 | (1, 1) => v 3,
   v 4)

private theorem qb_alphaVec5_basis_expand (W : Point × ℂ) :
    W = ∑ c : Fin 5, alphaVec5 W c • qbAlphaVec5Inv (Pi.single c (1 : ℂ)) := by
  rw [Fin.sum_univ_five]
  refine Prod.ext ?_ ?_
  · funext ⟨a, b⟩
    match a, b with
    | 0, 0 =>
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        qbAlphaVec5Inv, alphaVec5, Matrix.cons_val_zero, Pi.single_apply, Fin.isValue]
      norm_num
    | 0, 1 =>
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        qbAlphaVec5Inv, alphaVec5, Matrix.cons_val_one, Pi.single_apply, Fin.isValue]
      norm_num
    | 1, 0 =>
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        qbAlphaVec5Inv, alphaVec5, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.single_apply, Fin.isValue]
      norm_num
    | 1, 1 =>
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        qbAlphaVec5Inv, alphaVec5, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Pi.single_apply, Fin.isValue]
      norm_num
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, qbAlphaVec5Inv, alphaVec5,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Pi.single_apply, Fin.isValue]
    norm_num

private theorem qb_det_block22 (P Q : Matrix SpinIndex SpinIndex ℂ) :
    let M : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j =>
      match i, j with
      | 0, 0 => P 0 0 | 0, 1 => P 0 1 | 1, 0 => P 1 0 | 1, 1 => P 1 1
      | 2, 2 => Q 0 0 | 2, 3 => Q 0 1 | 3, 2 => Q 1 0 | 3, 3 => Q 1 1
      | _, _ => 0
    M.det = P.det * Q.det := by
  intro M
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h00 : M 0 0 = P 0 0 := rfl
  have h01 : M 0 1 = P 0 1 := rfl
  have h02 : M 0 2 = 0 := rfl
  have h03 : M 0 3 = 0 := rfl
  simp only [h00, h01, h02, h03, mul_zero, zero_mul, add_zero, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_mul, neg_one_mul]
  have h1 : M.submatrix Fin.succ (Fin.succAbove 0) =
      Matrix.of ![![P 1 1, 0, 0], ![0, Q 0 0, Q 0 1], ![0, Q 1 0, Q 1 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : M.submatrix Fin.succ (Fin.succAbove 1) =
      Matrix.of ![![P 1 0, 0, 0], ![0, Q 0 0, Q 0 1], ![0, Q 1 0, Q 1 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h1, h2, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem qb_det_productMatrix (A B : Matrix SpinIndex SpinIndex ℂ) :
    (SpinTransportProduct.productMatrix A B).det = A.det ^ 2 * B.det ^ 2 := by
  have hfac : SpinTransportProduct.productMatrix A B =
      SpinTransportProduct.productMatrix A 1 * SpinTransportProduct.productMatrix 1 B := by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    simp only [SpinTransportProduct.productMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.one_apply, Fin.isValue]
    rcases qb_fin2_eq a with rfl | rfl <;> rcases qb_fin2_eq a' with rfl | rfl <;>
      rcases qb_fin2_eq b with rfl | rfl <;> rcases qb_fin2_eq b' with rfl | rfl <;>
      simp
  rw [hfac, Matrix.det_mul]
  have h1B : (SpinTransportProduct.productMatrix 1 B).det = B.det ^ 2 := by
    rw [← Matrix.det_submatrix_equiv_self qbIdxEquiv]
    have heq : (SpinTransportProduct.productMatrix 1 B).submatrix qbIdxEquiv qbIdxEquiv =
        Matrix.of fun i j : Fin 4 =>
          match i, j with
          | 0, 0 => B 0 0 | 0, 1 => B 0 1 | 1, 0 => B 1 0 | 1, 1 => B 1 1
          | 2, 2 => B 0 0 | 2, 3 => B 0 1 | 3, 2 => B 1 0 | 3, 3 => B 1 1
          | _, _ => 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [SpinTransportProduct.productMatrix, qbIdxEquiv]
    rw [heq, qb_det_block22 B B]; ring
  have hA1 : (SpinTransportProduct.productMatrix A 1).det = A.det ^ 2 := by
    let eSwap : Fin 4 ≃ Index :=
      { toFun := fun i => match i with
          | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (1, 1)
        invFun := fun p => match p with
          | (0, 0) => 0 | (1, 0) => 1 | (0, 1) => 2 | (1, 1) => 3
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl }
    rw [← Matrix.det_submatrix_equiv_self eSwap]
    have heq : (SpinTransportProduct.productMatrix A 1).submatrix eSwap eSwap =
        Matrix.of fun i j : Fin 4 =>
          match i, j with
          | 0, 0 => A 0 0 | 0, 1 => A 0 1 | 1, 0 => A 1 0 | 1, 1 => A 1 1
          | 2, 2 => A 0 0 | 2, 3 => A 0 1 | 3, 2 => A 1 0 | 3, 3 => A 1 1
          | _, _ => 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [SpinTransportProduct.productMatrix, eSwap]
    rw [heq, qb_det_block22 A A]; ring
  rw [hA1, h1B]

private theorem qb_det5_col4 (M : Matrix (Fin 5) (Fin 5) ℂ) (c : ℂ)
    (h0 : M 0 4 = 0) (h1 : M 1 4 = 0) (h2 : M 2 4 = 0) (h3 : M 3 4 = 0) (h4 : M 4 4 = c) :
    M.det = c * (M.submatrix (Fin.succAbove 4) (Fin.succAbove 4)).det := by
  rw [Matrix.det_succ_column M 4, Fin.sum_univ_five]
  simp only [h0, h1, h2, h3, h4, mul_zero, zero_mul, zero_add]
  have hsign : (-1 : ℂ) ^ ((4 : Fin 5).val + (4 : Fin 5).val) = 1 := by norm_num
  rw [hsign, one_mul]

private theorem qb_det5_block23 (T : Matrix SpinIndex SpinIndex ℂ) :
    let S : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j =>
      match i, j with
      | 0, 0 => T 0 0 | 0, 1 => T 0 1 | 1, 0 => T 1 0 | 1, 1 => T 1 1
      | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
      | _, _ => 0
    S.det = T.det := by
  intro S
  rw [qb_det5_col4 S 1 rfl rfl rfl rfl rfl, one_mul]
  let S4 := S.submatrix (Fin.succAbove 4) (Fin.succAbove 4)
  change S4.det = T.det
  rw [Matrix.det_succ_row S4 3, Fin.sum_univ_four]
  have r30 : S4 3 0 = 0 := rfl
  have r31 : S4 3 1 = 0 := rfl
  have r32 : S4 3 2 = 0 := rfl
  have r33 : S4 3 3 = 1 := rfl
  simp only [r30, r31, r32, r33, mul_zero, zero_mul, zero_add, mul_one]
  have hsign : (-1 : ℂ) ^ ((3 : Fin 4).val + (3 : Fin 4).val) = 1 := by norm_num
  rw [hsign, one_mul]
  have h3 : S4.submatrix (Fin.succAbove 3) (Fin.succAbove 3) =
      Matrix.of ![![T 0 0, T 0 1, 0], ![T 1 0, T 1 1, 0], ![0, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [h3, Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem qb_alphaThreeForm_pullback
    {g h : MetricField} {E_W E_q : Point → Matrix Index Index ℂ}
    {χ : Point → Point} {A B : Point → Matrix SpinIndex SpinIndex ℂ}
    {a : Bool} {p : Point × ℂ}
    (hEW_det : (E_W (χ p.1)).det ≠ 0) (hEq_det : (E_q p.1).det ≠ 0)
    (hχ_diff : DifferentiableAt ℂ χ p.1)
    (hΦ_diff : DifferentiableAt ℂ (spinIncidenceLift χ B a) p)
    (hA_det : (A p.1).det = 1) (hB_det : (B p.1).det = 1)
    (hJac : ActualNonlinearMetricPullback.jacobian χ p.1 * E_q p.1 =
      E_W (χ p.1) * SpinTransportProduct.productMatrix (A p.1) (B p.1))
    (hμ_ne : spinMobiusMult (B p.1) a p.2 ≠ 0)
    (hMob_deriv : deriv (fun ζ => spinMobius (B p.1) a ζ) p.2 =
      (spinMobiusMult (B p.1) a p.2)⁻¹ ^ 2)
    (hL_law : ∀ C : SpinIndex,
      fderiv ℂ (spinIncidenceLift χ B a) p (alphaField h E_q a C p) =
        spinMobiusMult (B p.1) a p.2 •
          ∑ D : SpinIndex, A p.1 D C •
            alphaField g E_W a D (spinIncidenceLift χ B a p))
    (W₀ W₁ W₂ : Point × ℂ) :
    alphaThreeForm g E_W a (spinIncidenceLift χ B a p)
      (fderiv ℂ (spinIncidenceLift χ B a) p W₀)
      (fderiv ℂ (spinIncidenceLift χ B a) p W₁)
      (fderiv ℂ (spinIncidenceLift χ B a) p W₂) =
      (spinMobiusMult (B p.1) a p.2)⁻¹ ^ 4 * alphaThreeForm h E_q a p W₀ W₁ W₂ := by
  let Φ := spinIncidenceLift χ B a
  let μ := spinMobiusMult (B p.1) a p.2
  have hΦ_fst : ∀ W : Point × ℂ, (fderiv ℂ Φ p W).1 = fderiv ℂ χ p.1 W.1 := by
    intro W
    have hcomp : HasFDerivAt (fun q : Point × ℂ => (Φ q).1)
        ((fderiv ℂ χ p.1).comp (ContinuousLinearMap.fst ℂ Point ℂ)) p :=
      hχ_diff.hasFDerivAt.comp p hasFDerivAt_fst
    have hcomp2 : HasFDerivAt (fun q : Point × ℂ => (Φ q).1)
        ((ContinuousLinearMap.fst ℂ Point ℂ).comp (fderiv ℂ Φ p)) p :=
      hasFDerivAt_fst.comp p hΦ_diff.hasFDerivAt
    exact congrArg (fun L : Point × ℂ →L[ℂ] Point => L W) (hcomp2.unique hcomp)
  have hΦ_vert : fderiv ℂ Φ p ((0 : Point), (1 : ℂ)) = ((0 : Point), μ⁻¹ ^ 2) := by
    refine Prod.ext ?_ ?_
    · rw [hΦ_fst]; exact map_zero _
    · have hline : HasDerivAt (fun ζ : ℂ => (p.1, ζ)) ((0 : Point), (1 : ℂ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hcomp := (hasFDerivAt_snd.comp p hΦ_diff.hasFDerivAt).comp_hasDerivAt p.2 hline
      change HasDerivAt (fun ζ => spinMobius (B p.1) a ζ) (fderiv ℂ Φ p (0, 1)).2 p.2 at hcomp
      rw [← hcomp.deriv, hMob_deriv]
  let JΦ : Matrix (Fin 5) (Fin 5) ℂ :=
    Matrix.of fun r c => alphaVec5 (fderiv ℂ Φ p (qbAlphaVec5Inv (Pi.single c 1))) r
  have hJΦ_apply : ∀ (W : Point × ℂ) (r : Fin 5),
      alphaVec5 (fderiv ℂ Φ p W) r = ∑ c : Fin 5, alphaVec5 W c * JΦ r c := by
    intro W r
    have hlin : fderiv ℂ Φ p W =
        ∑ c : Fin 5, alphaVec5 W c • fderiv ℂ Φ p (qbAlphaVec5Inv (Pi.single c 1)) := by
      conv_lhs => rw [qb_alphaVec5_basis_expand W]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro c _; rw [map_smul]
    rw [hlin]
    have h5add : ∀ (V₁ V₂ : Point × ℂ), alphaVec5 (V₁ + V₂) r = alphaVec5 V₁ r + alphaVec5 V₂ r := by
      intro V₁ V₂; fin_cases r <;> rfl
    have h5smul : ∀ (c' : ℂ) (V : Point × ℂ), alphaVec5 (c' • V) r = c' * alphaVec5 V r := by
      intro c' V; fin_cases r <;> rfl
    have h5sum : ∀ (s : Finset (Fin 5)) (F : Fin 5 → Point × ℂ),
        alphaVec5 (∑ c ∈ s, F c) r = ∑ c ∈ s, alphaVec5 (F c) r := by
      intro s F
      induction s using Finset.induction_on with
      | empty => fin_cases r <;> rfl
      | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, h5add, ih]
    rw [h5sum]
    apply Finset.sum_congr rfl; intro c _
    rw [h5smul]; rfl
  have hJΦ_col4 : JΦ 0 4 = 0 ∧ JΦ 1 4 = 0 ∧ JΦ 2 4 = 0 ∧ JΦ 3 4 = 0 ∧ JΦ 4 4 = μ⁻¹ ^ 2 := by
    have hv4 : qbAlphaVec5Inv (Pi.single (4 : Fin 5) (1 : ℂ)) = ((0 : Point), (1 : ℂ)) := by
      refine Prod.ext ?_ (by simp [qbAlphaVec5Inv])
      funext ⟨x, y⟩; rcases qb_fin2_eq x with rfl | rfl <;> rcases qb_fin2_eq y with rfl | rfl <;>
        simp [qbAlphaVec5Inv]
    have hJ4 : ∀ r : Fin 5, JΦ r 4 = alphaVec5 ((0 : Point), μ⁻¹ ^ 2) r := fun r => by
      change alphaVec5 (fderiv ℂ Φ p (qbAlphaVec5Inv (Pi.single 4 1))) r = _
      rw [hv4, hΦ_vert]
    exact ⟨hJ4 0, hJ4 1, hJ4 2, hJ4 3, hJ4 4⟩
  have hJΦ_sub : JΦ.submatrix (Fin.succAbove 4) (Fin.succAbove 4) =
      (ActualNonlinearMetricPullback.jacobian χ p.1).submatrix qbIdxEquiv qbIdxEquiv := by
    ext r c
    have hvec_lt : ∀ (V : Point × ℂ) (k : Fin 4), alphaVec5 V (Fin.succAbove 4 k) = V.1 (qbIdxEquiv k) := by
      intro V k; fin_cases k <;> rfl
    have hinv_lt : ∀ (k : Fin 4),
        qbAlphaVec5Inv (Pi.single (Fin.succAbove 4 k) (1 : ℂ)) = (Pi.single (qbIdxEquiv k) (1 : ℂ), 0) := by
      intro k
      match k with
      | 0 =>
        have h0 : Fin.succAbove (4 : Fin 5) 0 = 0 := rfl
        rw [h0]
        refine Prod.ext ?_ (by simp [qbAlphaVec5Inv])
        funext ⟨x, y⟩; rcases qb_fin2_eq x with rfl | rfl <;> rcases qb_fin2_eq y with rfl | rfl <;>
          simp [qbAlphaVec5Inv, qbIdxEquiv]
      | 1 =>
        have h1 : Fin.succAbove (4 : Fin 5) 1 = 1 := rfl
        rw [h1]
        refine Prod.ext ?_ (by simp [qbAlphaVec5Inv])
        funext ⟨x, y⟩; rcases qb_fin2_eq x with rfl | rfl <;> rcases qb_fin2_eq y with rfl | rfl <;>
          simp [qbAlphaVec5Inv, qbIdxEquiv]
      | 2 =>
        have h2 : Fin.succAbove (4 : Fin 5) 2 = 2 := rfl
        rw [h2]
        refine Prod.ext ?_ (by simp [qbAlphaVec5Inv])
        funext ⟨x, y⟩; rcases qb_fin2_eq x with rfl | rfl <;> rcases qb_fin2_eq y with rfl | rfl <;>
          simp [qbAlphaVec5Inv, qbIdxEquiv]
      | 3 =>
        have h3 : Fin.succAbove (4 : Fin 5) 3 = 3 := rfl
        rw [h3]
        refine Prod.ext ?_ (by simp [qbAlphaVec5Inv])
        funext ⟨x, y⟩; rcases qb_fin2_eq x with rfl | rfl <;> rcases qb_fin2_eq y with rfl | rfl <;>
          simp [qbAlphaVec5Inv, qbIdxEquiv]
    change alphaVec5 (fderiv ℂ Φ p (qbAlphaVec5Inv (Pi.single (Fin.succAbove 4 c) 1))) (Fin.succAbove 4 r) =
      ActualNonlinearMetricPullback.jacobian χ p.1 (qbIdxEquiv r) (qbIdxEquiv c)
    rw [hvec_lt, hΦ_fst, hinv_lt]
    rfl
  have hJΦ_det : JΦ.det = μ⁻¹ ^ 2 * (ActualNonlinearMetricPullback.jacobian χ p.1).det := by
    rw [qb_det5_col4 JΦ (μ⁻¹ ^ 2) hJΦ_col4.1 hJΦ_col4.2.1 hJΦ_col4.2.2.1 hJΦ_col4.2.2.2.1 hJΦ_col4.2.2.2.2,
      hJΦ_sub, Matrix.det_submatrix_equiv_self]
  let M_h : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of ![
    alphaVec5 (alphaField h E_q a 0 p), alphaVec5 (alphaField h E_q a 1 p),
    alphaVec5 W₀, alphaVec5 W₁, alphaVec5 W₂]
  let M_g : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of ![
    alphaVec5 (alphaField g E_W a 0 (Φ p)), alphaVec5 (alphaField g E_W a 1 (Φ p)),
    alphaVec5 (fderiv ℂ Φ p W₀), alphaVec5 (fderiv ℂ Φ p W₁), alphaVec5 (fderiv ℂ Φ p W₂)]
  let T : Matrix SpinIndex SpinIndex ℂ := μ • (A p.1)ᵀ
  let S : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j =>
    match i, j with
    | 0, 0 => T 0 0 | 0, 1 => T 0 1 | 1, 0 => T 1 0 | 1, 1 => T 1 1
    | 2, 2 => 1 | 3, 3 => 1 | 4, 4 => 1
    | _, _ => 0
  have hS_det : S.det = μ ^ 2 := by
    rw [qb_det5_block23 T]
    change (μ • (A p.1)ᵀ).det = μ ^ 2
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, hA_det, mul_one]
  have hMatEq : M_h * JΦᵀ = S * M_g := by
    have hmul_row : ∀ (W : Point × ℂ) (k : Fin 5),
        ∑ c : Fin 5, alphaVec5 W c * JΦ k c = alphaVec5 (fderiv ℂ Φ p W) k :=
      fun W k => (hJΦ_apply W k).symm
    have hLrow : ∀ (C : SpinIndex) (k : Fin 5),
        alphaVec5 (fderiv ℂ Φ p (alphaField h E_q a C p)) k =
          T C 0 * alphaVec5 (alphaField g E_W a 0 (Φ p)) k +
          T C 1 * alphaVec5 (alphaField g E_W a 1 (Φ p)) k := by
      intro C k
      rw [hL_law C, Fin.sum_univ_two]
      have h5add : ∀ V₁ V₂ : Point × ℂ, alphaVec5 (V₁ + V₂) k = alphaVec5 V₁ k + alphaVec5 V₂ k := by
        intro V₁ V₂; fin_cases k <;> rfl
      have h5smul : ∀ c' V, alphaVec5 (c' • V) k = c' * alphaVec5 V k := by
        intro c' V; fin_cases k <;> rfl
      rw [h5smul, h5add, h5smul, h5smul]
      simp only [T, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]; ring
    ext r k
    match r with
    | 0 =>
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : (∑ c : Fin 5, M_h 0 c * JΦᵀ c k) = alphaVec5 (fderiv ℂ Φ p (alphaField h E_q a 0 p)) k :=
        hmul_row _ k
      rw [hL, hLrow 0 k, Fin.sum_univ_five]
      simp only [S, M_g, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero]
    | 1 =>
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : (∑ c : Fin 5, M_h 1 c * JΦᵀ c k) = alphaVec5 (fderiv ℂ Φ p (alphaField h E_q a 1 p)) k :=
        hmul_row _ k
      rw [hL, hLrow 1 k, Fin.sum_univ_five]
      simp only [S, M_g, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero]
    | 2 =>
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : (∑ c : Fin 5, M_h 2 c * JΦᵀ c k) = alphaVec5 (fderiv ℂ Φ p W₀) k :=
        hmul_row W₀ k
      rw [hL, Fin.sum_univ_five]
      simp only [S, M_g, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add, add_zero]
    | 3 =>
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : (∑ c : Fin 5, M_h 3 c * JΦᵀ c k) = alphaVec5 (fderiv ℂ Φ p W₁) k :=
        hmul_row W₁ k
      rw [hL, Fin.sum_univ_five]
      simp only [S, M_g, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, one_mul, zero_add, add_zero]
    | 4 =>
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hL : (∑ c : Fin 5, M_h 4 c * JΦᵀ c k) = alphaVec5 (fderiv ℂ Φ p W₂) k :=
        hmul_row W₂ k
      rw [hL, Fin.sum_univ_five]
      simp only [S, M_g, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, one_mul, zero_add]
  have hdet_eq : M_h.det * (μ⁻¹ ^ 2 * (ActualNonlinearMetricPullback.jacobian χ p.1).det) =
      μ ^ 2 * M_g.det := by
    have h1 := congrArg Matrix.det hMatEq
    rw [Matrix.det_mul, Matrix.det_transpose, hJΦ_det, Matrix.det_mul, hS_det] at h1
    exact h1
  have hJac_det : (ActualNonlinearMetricPullback.jacobian χ p.1).det * (E_q p.1).det =
      (E_W (χ p.1)).det := by
    have h1 := congrArg Matrix.det hJac
    rw [Matrix.det_mul, Matrix.det_mul, qb_det_productMatrix, hA_det, hB_det] at h1
    simpa only [one_pow, mul_one] using h1
  unfold alphaThreeForm
  change (if a then (-1 : ℂ) else 1) * ((E_W (χ p.1))⁻¹).det * M_g.det =
    μ⁻¹ ^ 4 * ((if a then (-1 : ℂ) else 1) * ((E_q p.1)⁻¹).det * M_h.det)
  rw [Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  have hMg : M_g.det = μ⁻¹ ^ 4 * (ActualNonlinearMetricPullback.jacobian χ p.1).det * M_h.det := by
    calc M_g.det = μ⁻¹ ^ 2 * (μ ^ 2 * M_g.det) := by
          rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hμ_ne), one_mul]
      _ = μ⁻¹ ^ 2 * (M_h.det * (μ⁻¹ ^ 2 * (ActualNonlinearMetricPullback.jacobian χ p.1).det)) := by
          rw [← hdet_eq]
      _ = μ⁻¹ ^ 4 * (ActualNonlinearMetricPullback.jacobian χ p.1).det * M_h.det := by ring
  rw [hMg]
  have hinv_jac : (E_W (χ p.1)).det⁻¹ * (ActualNonlinearMetricPullback.jacobian χ p.1).det =
      (E_q p.1).det⁻¹ := by
    field_simp [hEW_det, hEq_det]
    linear_combination hJac_det
  calc (if a then (-1 : ℂ) else 1) * (E_W (χ p.1)).det⁻¹ *
        (μ⁻¹ ^ 4 * (ActualNonlinearMetricPullback.jacobian χ p.1).det * M_h.det)
      = μ⁻¹ ^ 4 * ((if a then (-1 : ℂ) else 1) *
          ((E_W (χ p.1)).det⁻¹ * (ActualNonlinearMetricPullback.jacobian χ p.1).det) * M_h.det) := by ring
    _ = μ⁻¹ ^ 4 * ((if a then (-1 : ℂ) else 1) * (E_q p.1).det⁻¹ * M_h.det) := by rw [hinv_jac]

/-! ### Part 3: Main theorem proof -/

theorem S_7_1_ordinary_quotient_background_iso_v1
    (hOsgood : T_holo_osgood) :
    T_7_1_ordinary_quotient_background_iso := by
  intro ι U O φ ℓ lam aK τ κ r_W g E_W k_W h E_q r₁ χ A B R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q
    tFactor lam_q aK_q τ_q κ_q
    hAtlas hLamW hAKW_diff hτW_diff hr_W hHolW hEW_det hAtW hkW0 hkW_diff hPullW
    hr₁ hEq_det hχ_an hχ0 hχ_in hA0 hB0 hAB hLift_an hLift_laws hLift_swap
    hR₀pos hR₀r₁ hQuot hTF_diff hTF_base hLamQ hLamQ_slice hTauQ_desc hAKQ_desc hAKQ_ne hKappaQ_cal
  obtain ⟨hr_pos, h2r_R₀, hAtlasQ, _, _, _, ⟨rH, hr_rH, hrH_R₀, hHSpec⟩, hΓSpec, hOvlSpec,
    hEllQ_hol, hEllQ_in, hLineQ_props, hH0_spec, _, _, _⟩ := hQuot
  -- Core abbreviations
  let Φ : Bool → Point × ℂ → Point × ℂ := fun a => spinIncidenceLift χ B a
  let F_inc : Bool → Point × ℂ → ι × (Fin 3 → ℂ) := fun a p =>
    ℓ (χ p.1) a (spinMobius (B p.1) a p.2)
  let μ : Bool → Point × ℂ → ℂ := fun a p => spinMobiusMult (B p.1) a p.2
  let k_inc : Bool → ι → Point × ℂ → ℂ := fun a i p =>
    μ a p * k_W (χ p.1) a (spinMobius (B p.1) a p.2) i
  let f' : Bool × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ) := fun q => F_inc q.1 (alphaSection q.1 q.2)
  -- Basic helpers for `Φ`, `F_inc`, `k_inc` on `ball 0 r₁ × ball 0 4`
  have hF_inc_hol : ∀ a : Bool, IsAtlasHolOn O φ (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 4) (F_inc a) := by
    intro a p hp
    have hΦp : Φ a p ∈ ball (0 : Point) r_W ×ˢ Set.univ := ⟨hχ_in p.1 hp.1, Set.mem_univ _⟩
    obtain ⟨j, hj_in, hj_diff⟩ := hHolW a (Φ a p) hΦp
    have hΦ_an : AnalyticAt ℂ (Φ a) p := (hLift_an a).2.2 p hp
    exact ⟨j, hΦ_an.continuousAt.preimage_mem_nhds hj_in, hj_diff.comp p hΦ_an.differentiableAt⟩
  have hSec_in : ∀ (a : Bool) (z : Fin 3 → ℂ), z ∈ U_q a →
      (alphaSection a z).1 ∈ ball (0 : Point) r₁ ∧ (alphaSection a z).2 ∈ ball (0 : ℂ) 4 := by
    intro a z hz
    have h1 := (hHSpec a).2.1 z hz
    refine ⟨mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp h1.1).trans_le (hrH_R₀.trans hR₀r₁)),
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp h1.2).trans (by norm_num))⟩
  have hΓ_in : ∀ (a : Bool) (z : Fin 3 → ℂ), z ∈ U_q a →
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      (Γ_q a lam₀ z).1 ∈ ball (0 : Point) r₁ ∧ (Γ_q a lam₀ z).2 ∈ ball (0 : ℂ) 4 := by
    intro a z hz lam₀ hlam₀
    have h1 := (hΓSpec a).2.2.1 z hz lam₀ hlam₀
    refine ⟨mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp h1.1).trans_le hR₀r₁),
      mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp h1.2.1).trans (by norm_num))⟩
  -- Step A: Leaf-constancy `AtlasSame O φ (F_inc a (Γ_q a lam₀ z)) (f' (a, z))`
  have hLeaf_const : ∀ (a : Bool) (z : Fin 3 → ℂ), z ∈ U_q a →
      ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
      AtlasSame O φ (F_inc a (Γ_q a lam₀ z)) (f' (a, z)) := by
    intro a z hz
    have h0eq : F_inc a (Γ_q a 0 z) = f' (a, z) := by
      dsimp only [f']; rw [((hΓSpec a).2.1 z hz).1]
    rw [← h0eq]
    refine qb_leaf_const_atlasSame hAtlas (mul_pos (by norm_num) hr_pos) ?_ ?_
    · intro lam₀ hlam₀
      have hΓp := hΓ_in a z hz lam₀ hlam₀
      obtain ⟨j, hj_in, hj_diff⟩ := hF_inc_hol a (Γ_q a lam₀ z) hΓp
      have hΓ_diff : DifferentiableAt ℂ (fun mu => Γ_q a mu z) lam₀ :=
        ((hΓSpec a).2.2.1 z hz lam₀ hlam₀).2.2.2.differentiableAt
      exact ⟨j, hΓ_diff.continuousAt.preimage_mem_nhds hj_in,
        DifferentiableAt.comp lam₀ (g := fun p : Point × ℂ => atlasCoord φ (F_inc a p) j)
          (f := fun mu => Γ_q a mu z) hj_diff hΓ_diff⟩
    · intro lam₀ hlam₀ i hi
      let p := Γ_q a lam₀ z
      have hp := hΓ_in a z hz lam₀ hlam₀
      have hΓ_df := ((hΓSpec a).2.2.1 z hz lam₀ hlam₀).2.2.2
      have hΦ_diff : DifferentiableAt ℂ (Φ a) p := ((hLift_an a).2.2 p hp).differentiableAt
      have hHW_diff : DifferentiableAt ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (Φ a p) :=
        (qb_isAtlasHolAt_change_chart hAtlas (hHolW a (Φ a p) ⟨hχ_in p.1 hp.1, Set.mem_univ _⟩).choose_spec hi).2
      have hcomp := (hHW_diff.hasFDerivAt.comp p hΦ_diff.hasFDerivAt).comp lam₀ hΓ_df
      change fderiv ℂ (((fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) ∘ Φ a) ∘
        fun mu => Γ_q a mu z) lam₀ = 0
      rw [hcomp.fderiv]
      ext v
      simp only [ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        zero_apply, map_add, map_smul]
      have hker_norm : ∀ A' : SpinIndex,
          fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (Φ a p)
            (fderiv ℂ (Φ a) p (alphaFieldNorm h E_q a A' p)) = 0 := by
        intro A'
        unfold alphaFieldNorm
        rw [map_sum, map_sum]
        apply Finset.sum_eq_zero; intro C _
        rw [map_smul, map_smul, (hLift_laws a p hp.1 hp.2).2.2.2 C, map_smul, map_sum]
        have hzero : (∑ D : SpinIndex,
            fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (Φ a p)
              (A p.1 D C • alphaField g E_W a D (Φ a p))) = 0 := by
          apply Finset.sum_eq_zero; intro D _
          rw [map_smul, (hPullW a (Φ a p) i (hχ_in p.1 hp.1) hi).1 D, smul_zero]
        rw [hzero, smul_zero, smul_zero]
      rw [hker_norm 0, hker_norm 1, smul_zero, smul_zero, add_zero]
  have hHit_same : ∀ (a : Bool) (p : Point × ℂ),
      ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r → p.2 ∈ ball (0 : ℂ) 2 →
      H_q a p ∈ U_q a → AtlasSame O φ (F_inc a p) (f' (a, H_q a p)) := by
    intro a p hp1 hp2 hHU
    have hlam : alphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      mem_ball_zero_iff.mpr (((qb_norm_alphaFree_le a p.1).trans (qb_norm_le_norm_toLp2 p.1)).trans_lt
        (hp1.trans (by linarith)))
    have hΓp : Γ_q a (alphaFree a p.1) (H_q a p) = p := (hHSpec a).2.2.2.1 p hp1 hp2
    have hs := hLeaf_const a (H_q a p) hHU (alphaFree a p.1) hlam
    rwa [hΓp] at hs
  -- Step B: `f'` is an atlas map on all of `U_q`
  have hf'_map_U : IsAtlasMapOn O_q φ_q O φ U_q f' := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq₁ hq₂ hsame
      by_cases hch : q₁.1 = q₂.1
      · rcases q₁ with ⟨a, z₁⟩; rcases q₂ with ⟨b, z₂⟩
        dsimp only at hch; subst hch
        have hz : z₁ = z₂ := by
          have h1 := (hAtlasQ.2.2.1 a).2 z₁ hq₁
          exact h1.symm.trans hsame.2
        subst hz
        have hsec := hSec_in a z₁ hq₁
        obtain ⟨j, hj, _⟩ := hF_inc_hol a (alphaSection a z₁) hsec
        exact qb_atlasSame_refl hAtlas ((hAtlas.2.1 _ j).2 hj.self_of_nhds)
      · rcases q₁ with ⟨a, z₁⟩; rcases q₂ with ⟨b, z₂⟩
        dsimp only at hch
        have hb : b = !a := qb_bool_eq_not_of_ne hch
        subst hb
        have hz₁O : z₁ ∈ O_q a (!a) := hsame.1
        have hz₂_eq : z₂ = φ_q a (!a) z₁ := hsame.2.symm
        subst hz₂_eq
        obtain ⟨p, hp1, hp2, hpne, hp2inv, hHp1, hHp2⟩ := (hOvlSpec a z₁ hz₁O).2
        have hp_r₁ : p.1 ∈ ball (0 : Point) r₁ :=
          mem_ball_zero_iff.mpr (((qb_norm_le_norm_toLp2 p.1).trans_lt hp1).trans
            ((by linarith : r < R₀).trans_le hR₀r₁))
        have hp_b4 : p.2 ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hp2).trans (by norm_num))
        have hp_b4inv : p.2⁻¹ ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hp2inv).trans (by norm_num))
        have hs1 : AtlasSame O φ (f' (a, z₁)) (F_inc a p) :=
          qb_atlasSame_symm hAtlas (hHp1 ▸ hHit_same a p hp1 hp2 (hHp1.symm ▸ hq₁))
        have hs2 : AtlasSame O φ (F_inc (!a) (alphaChartSwap p)) (f' (!a, φ_q a (!a) z₁)) :=
          hHp2 ▸ hHit_same (!a) (alphaChartSwap p) hp1 hp2inv (hHp2.symm ▸ hq₂)
        have hsw : AtlasSame O φ (F_inc a p) (F_inc (!a) (alphaChartSwap p)) := by
          cases a
          · have hsp := hLift_swap p.1 p.2 hp_r₁ hp_b4 hpne hp_b4inv
            exact (hAtW (χ p.1) (hχ_in p.1 hp_r₁)).1.1 false (spinMobius (B p.1) false p.2)
              true (spinMobius (B p.1) true p.2⁻¹) (Or.inr ⟨by decide, hsp.1, hsp.2.1.symm⟩)
          · have hsp := hLift_swap p.1 p.2⁻¹ hp_r₁ hp_b4inv (inv_ne_zero hpne) (by rwa [inv_inv])
            rw [inv_inv] at hsp
            have hinv2 : (spinMobius (B p.1) true p.2)⁻¹ = spinMobius (B p.1) false p.2⁻¹ := by
              rw [← hsp.2.1, inv_inv]
            have hne2 : spinMobius (B p.1) true p.2 ≠ 0 := by
              rw [← hsp.2.1]; exact inv_ne_zero hsp.1
            exact (hAtW (χ p.1) (hχ_in p.1 hp_r₁)).1.1 true (spinMobius (B p.1) true p.2)
              false (spinMobius (B p.1) false p.2⁻¹) (Or.inr ⟨by decide, hne2, hinv2.symm⟩)
        exact qb_atlasSame_trans hAtlas (qb_atlasSame_trans hAtlas hs1 hsw) hs2
    · intro q hq
      obtain ⟨j, hj_in, hj_diff⟩ := hF_inc_hol q.1 (alphaSection q.1 q.2) (hSec_in q.1 q.2 hq)
      have hsec_df := qb_alphaSection_hasFDerivAt q.1 q.2
      exact ⟨j, hsec_df.continuousAt.preimage_mem_nhds hj_in,
        hj_diff.comp q.2 hsec_df.differentiableAt⟩
  -- Step C: Exact `τ` pullback and leaf-constancy of `tFactor * k_inc`
  have hTau_and_tFk : ∀ (a : Bool) (z : Fin 3 → ℂ) (i : ι), z ∈ U_q a →
      AtlasInChart O (f' (a, z)) i →
      (∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ v : Fin 3 → ℂ,
        (tFactor a lam₀ z * k_inc a i (Γ_q a lam₀ z)) ^ 2 *
          τ i (atlasCoord φ (f' (a, z)) i)
            (fderiv ℂ (fun w => atlasCoord φ (f' (a, w)) i) z v) =
          τ_q a z v) ∧
      (∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        tFactor a lam₀ z * k_inc a i (Γ_q a lam₀ z) = k_inc a i (alphaSection a z)) := by
    intro a z i hz hi
    have hmain : ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ v : Fin 3 → ℂ,
        (tFactor a lam₀ z * k_inc a i (Γ_q a lam₀ z)) ^ 2 *
          τ i (atlasCoord φ (f' (a, z)) i)
            (fderiv ℂ (fun w => atlasCoord φ (f' (a, w)) i) z v) =
          τ_q a z v := by
      intro lam₀ hlam₀ v
      let p := Γ_q a lam₀ z
      have hp := hΓ_in a z hz lam₀ hlam₀
      have hpH : p.1 ∈ ball (0 : Point) rH ∧ p.2 ∈ ball (0 : ℂ) 2 :=
        ⟨((hHSpec a).2.2.2.2 z hz lam₀ hlam₀).1, ((hHSpec a).2.2.2.2 z hz lam₀ hlam₀).2.1⟩
      have hsame_p : AtlasSame O φ (F_inc a p) (f' (a, z)) := hLeaf_const a z hz lam₀ hlam₀
      have hi_p : AtlasInChart O (F_inc a p) i ∧ atlasCoord φ (F_inc a p) i = atlasCoord φ (f' (a, z)) i := by
        have h := qb_atlasSame_inChart hAtlas (qb_atlasSame_symm hAtlas hsame_p) hi
        exact ⟨h.1, h.2.symm⟩
      have hΓz_diff : DifferentiableAt ℂ (fun w => Γ_q a lam₀ w) z := by
        have hAn := (hΓSpec a).1 (lam₀, z) ⟨hlam₀, hz⟩
        have hpair : DifferentiableAt ℂ (fun w : Fin 3 → ℂ => (lam₀, w)) z :=
          (differentiableAt_const lam₀).prodMk differentiableAt_id
        exact hAn.differentiableAt.comp z hpair
      let W : Point × ℂ := fderiv ℂ (fun w => Γ_q a lam₀ w) z v
      have hdHq : fderiv ℂ (H_q a) p W = v := by
        have hHq_diff : DifferentiableAt ℂ (H_q a) p := ((hHSpec a).1 p hpH).differentiableAt
        have hcomp := hHq_diff.hasFDerivAt.comp z hΓz_diff.hasFDerivAt
        have hev : (fun w => H_q a (Γ_q a lam₀ w)) =ᶠ[𝓝 z] (fun w => w) :=
          Filter.mem_of_superset ((hAtlasQ.1 a).mem_nhds hz) fun w hw =>
            ((hHSpec a).2.2.2.2 w hw lam₀ hlam₀).2.2
        have hfd : fderiv ℂ (fun w => H_q a (Γ_q a lam₀ w)) z = ContinuousLinearMap.id ℂ (Fin 3 → ℂ) :=
          hev.fderiv_eq.trans (hasFDerivAt_id z).fderiv
        have h1 := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L v) (hcomp.fderiv.symm.trans hfd)
        exact h1
      have hdF' : fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (Φ a p)
          (fderiv ℂ (Φ a) p W) = fderiv ℂ (fun w => atlasCoord φ (f' (a, w)) i) z v := by
        have hΦ_diff : DifferentiableAt ℂ (Φ a) p := ((hLift_an a).2.2 p hp).differentiableAt
        have hHW_diff : DifferentiableAt ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (Φ a p) :=
          (qb_isAtlasHolAt_change_chart hAtlas (hHolW a (Φ a p) ⟨hχ_in p.1 hp.1, Set.mem_univ _⟩).choose_spec hi_p.1).2
        have hcomp := (hHW_diff.hasFDerivAt.comp p hΦ_diff.hasFDerivAt).comp z hΓz_diff.hasFDerivAt
        have hf'_hol_i : IsAtlasHolAt O φ (fun w => f' (a, w)) z i :=
          qb_isAtlasHolAt_change_chart hAtlas (hf'_map_U.2 (a, z) hz).choose_spec hi
        have hev : (fun w => atlasCoord φ (ℓ (Φ a (Γ_q a lam₀ w)).1 a (Φ a (Γ_q a lam₀ w)).2) i) =ᶠ[𝓝 z]
            (fun w => atlasCoord φ (f' (a, w)) i) := by
          filter_upwards [(hAtlasQ.1 a).mem_nhds hz, hf'_hol_i.1] with w hw hwi
          exact (qb_atlasSame_inChart hAtlas (qb_atlasSame_symm hAtlas (hLeaf_const a w hw lam₀ hlam₀)) hwi).2.symm
        exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L v)
          (hcomp.fderiv.symm.trans hev.fderiv_eq)
      have hdesc := hTauQ_desc a z hz lam₀ hlam₀ W
      rw [hdHq] at hdesc
      have hi_p_coord : atlasCoord φ (ℓ (Φ a p).1 a (Φ a p).2) i = atlasCoord φ (f' (a, z)) i := hi_p.2
      rw [← hdesc, (hLift_laws a p hp.1 hp.2).2.2.1 W,
        ← (hPullW a (Φ a p) i (hχ_in p.1 hp.1) hi_p.1).2.1 (fderiv ℂ (Φ a) p W),
        hdF', hi_p_coord]
      dsimp only [k_inc, μ, Φ, spinIncidenceLift]; ring
    refine ⟨hmain, ?_⟩
    -- Compare `lam₀` with `0` using `qb_sign_const_on_ball`
    have hk0_ne : k_inc a i (alphaSection a z) ≠ 0 := by
      have hsec := hSec_in a z hz
      exact mul_ne_zero (hLift_laws a (alphaSection a z) hsec.1 hsec.2).1
        ((hAtW (χ (alphaSection a z).1) (hχ_in _ hsec.1)).2.2.2.2.1 a
          (spinMobius (B (alphaSection a z).1) a (alphaSection a z).2) i hi)
    have htau_ne : ∃ v : Fin 3 → ℂ, τ_q a z v ≠ 0 := by
      let W₀ : Point × ℂ := ((0 : Point), if a then (1 : ℂ) else -1)
      refine ⟨fderiv ℂ (H_q a) (alphaSection a z) W₀, ?_⟩
      have hdesc0 := hTauQ_desc a z hz 0 (mem_ball_self (mul_pos (by norm_num) hr_pos)) W₀
      rw [((hΓSpec a).2.1 z hz).1, (hTF_base a z hz).1] at hdesc0
      rw [← hdesc0]
      have hth : alphaThetaForm h E_q a (alphaSection a z) W₀ = 1 := by
        unfold alphaThetaForm primedSpinConnDir
        have hB0 : (∑ m : Index, (0 : Point) m • primedSpinConn h E_q (alphaSection a z).1 m) = 0 := by
          simp
        rw [show W₀.1 = 0 from rfl, hB0]
        have hq0 : alphaSpinQuad 0 a (alphaSection a z).2 = 0 := by simp [alphaSpinQuad]
        rw [hq0, add_zero]
        cases a <;> simp [W₀]
      rw [hth]; norm_num
    obtain ⟨v₀, hv₀⟩ := htau_ne
    have hsq_eq : ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        ((tFactor a lam₀ z * k_inc a i (Γ_q a lam₀ z)) / k_inc a i (alphaSection a z)) ^ 2 = 1 := by
      intro lam₀ hlam₀
      have h1 := hmain lam₀ hlam₀ v₀
      have h0 := hmain 0 (mem_ball_self (mul_pos (by norm_num) hr_pos)) v₀
      rw [((hΓSpec a).2.1 z hz).1, (hTF_base a z hz).1, one_mul] at h0
      have hτv_ne : τ i (atlasCoord φ (f' (a, z)) i)
          (fderiv ℂ (fun w => atlasCoord φ (f' (a, w)) i) z v₀) ≠ 0 := by
        intro hzero; rw [hzero, mul_zero] at h0; exact hv₀ h0.symm
      have h2 : (tFactor a lam₀ z * k_inc a i (Γ_q a lam₀ z)) ^ 2 = k_inc a i (alphaSection a z) ^ 2 :=
        mul_right_cancel₀ hτv_ne (h1.trans h0.symm)
      rw [div_pow, h2, div_self (pow_ne_zero 2 hk0_ne)]
    have hcont : ContinuousOn (fun lam₀ =>
        (tFactor a lam₀ z * k_inc a i (Γ_q a lam₀ z)) / k_inc a i (alphaSection a z))
        (ball (0 : Fin 2 → ℂ) (2 * r)) := by
      intro lam₀ hlam₀
      have hp := hΓ_in a z hz lam₀ hlam₀
      have hi_p : AtlasInChart O (F_inc a (Γ_q a lam₀ z)) i :=
        (qb_atlasSame_inChart hAtlas (qb_atlasSame_symm hAtlas (hLeaf_const a z hz lam₀ hlam₀)) hi).1
      have hΓ_c : ContinuousAt (fun mu => Γ_q a mu z) lam₀ :=
        ((hΓSpec a).2.2.1 z hz lam₀ hlam₀).2.2.2.continuousAt
      have hTF_c : ContinuousAt (fun mu => tFactor a mu z) lam₀ := by
        have h1 : DifferentiableAt ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2) (lam₀, z) :=
          (hTF_diff a).differentiableAt ((isOpen_ball.prod (hAtlasQ.1 a)).mem_nhds (Set.mk_mem_prod hlam₀ hz))
        exact ContinuousAt.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
          (f := fun mu => (mu, z)) h1.continuousAt (continuousAt_id.prodMk continuousAt_const)
      have hμ_c : ContinuousAt (fun mu => μ a (Γ_q a mu z)) lam₀ :=
        ContinuousAt.comp (g := μ a) (f := fun mu => Γ_q a mu z)
          ((hLift_an a).1 (Γ_q a lam₀ z) hp).continuousAt hΓ_c
      have hΦ_c : ContinuousAt (fun mu => Φ a (Γ_q a mu z)) lam₀ :=
        ContinuousAt.comp (g := Φ a) (f := fun mu => Γ_q a mu z)
          ((hLift_an a).2.2 (Γ_q a lam₀ z) hp).continuousAt hΓ_c
      have hkW_c : ContinuousAt (fun mu => k_W (Φ a (Γ_q a mu z)).1 a (Φ a (Γ_q a mu z)).2 i) lam₀ := by
        have hΦp : Φ a (Γ_q a lam₀ z) ∈ {q : Point × ℂ | q.1 ∈ ball (0 : Point) r_W ∧ AtlasInChart O (ℓ q.1 a q.2) i} :=
          ⟨hχ_in _ hp.1, hi_p⟩
        have hopen_dom : {q : Point × ℂ | q.1 ∈ ball (0 : Point) r_W ∧ AtlasInChart O (ℓ q.1 a q.2) i} ∈
            𝓝 (Φ a (Γ_q a lam₀ z)) := by
          have hhol_i := qb_isAtlasHolAt_change_chart hAtlas
            (hHolW a (Φ a (Γ_q a lam₀ z)) ⟨hΦp.1, Set.mem_univ _⟩).choose_spec hi_p
          exact Filter.inter_mem (continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds hΦp.1)) hhol_i.1
        exact ContinuousAt.comp (g := fun q : Point × ℂ => k_W q.1 a q.2 i)
          (f := fun mu => Φ a (Γ_q a mu z))
          ((hkW_diff a i).differentiableAt hopen_dom).continuousAt hΦ_c
      exact ((hTF_c.mul (hμ_c.mul hkW_c)).div_const _).continuousWithinAt
    have hval0 : (tFactor a 0 z * k_inc a i (Γ_q a 0 z)) / k_inc a i (alphaSection a z) = 1 := by
      rw [((hΓSpec a).2.1 z hz).1, (hTF_base a z hz).1, one_mul, div_self hk0_ne]
    intro lam₀ hlam₀
    have hratio := qb_sign_const_on_ball (mul_pos (by norm_num) hr_pos) hcont hsq_eq hval0 lam₀ hlam₀
    exact (div_eq_one_iff_eq hk0_ne).mp hratio
  -- Step D: Central calibration sign `s` and `κ_q a ζ a = s` on `‖ζ‖ < 4/3`
  have h0in : ‖(WithLp.toLp 2 (0 : Point) : EuclideanSpace ℂ Index)‖ < r := by
    change ‖(0 : EuclideanSpace ℂ Index)‖ < r; rw [norm_zero]; exact hr_pos
  let s : ℂ := κ_q false 0 false
  have hKappaQ_sq : ∀ (a : Bool) (ζ : ℂ), ‖ζ‖ < 4 / 3 → κ_q a ζ a ^ 2 = 1 := by
    intro a ζ hζ
    have hin := hEllQ_in 0 a ζ h0in hζ
    have hcal := hKappaQ_cal.2.2.2.2 a ζ a hin.2.1
    rw [hin.2.2] at hcal
    have hcv : curveVel φ_q (ℓ_q 0) a ζ a = fderiv ℂ (H_q a) (0, ζ) (0, 1) := by
      have hopen : IsOpen {η : ℂ | ‖η‖ < 4 / 3} := isOpen_lt continuous_norm continuous_const
      have hev : (fun η => atlasCoord φ_q (ℓ_q 0 a η) a) =ᶠ[𝓝 ζ] (fun η => H_q a (0, η)) :=
        Filter.mem_of_superset (hopen.mem_nhds hζ) fun η hη => (hEllQ_in 0 a η h0in hη).2.2
      have hH_diff : DifferentiableAt ℂ (H_q a) (0, ζ) :=
        ((hHSpec a).1 (0, ζ) ⟨mem_ball_self (hr_pos.trans hr_rH),
          mem_ball_zero_iff.mpr (hζ.trans (by norm_num))⟩).differentiableAt
      have hline : HasDerivAt (fun η : ℂ => (0, η)) ((0 : Point), (1 : ℂ)) ζ :=
        (hasDerivAt_const ζ (0 : Point)).prodMk (hasDerivAt_id ζ)
      exact hev.deriv_eq.trans (hH_diff.hasFDerivAt.comp_hasDerivAt ζ hline).deriv
    have hdesc := hTauQ_desc a (H_q a (0, ζ)) hin.1 0 (mem_ball_self (mul_pos (by norm_num) hr_pos)) (0, 1)
    have hsec0 : Γ_q a 0 (H_q a (0, ζ)) = (0, ζ) := by
      rw [((hΓSpec a).2.1 _ hin.1).1, (hH0_spec a ζ (mem_ball_zero_iff.mpr (hζ.trans (by norm_num)))).1,
        qb_alphaSection_zero_z2]
    rw [hsec0, (hTF_base a _ hin.1).1, one_pow, one_mul] at hdesc
    have hth : alphaThetaForm h E_q a (0, ζ) (0, 1) = if a then 1 else -1 := by
      unfold alphaThetaForm primedSpinConnDir
      have hB0 : (∑ m : Index, (0 : Point) m • primedSpinConn h E_q 0 m) = 0 := by simp
      rw [hB0]; simp [alphaSpinQuad]
    rw [hcv, ← hdesc, hth] at hcal
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcal; linear_combination -hcal
    · simp only [↓reduceIte] at hcal; linear_combination hcal
  have hs_sq : s ^ 2 = 1 := hKappaQ_sq false 0 (by norm_num)
  have hKappaQ_const : ∀ (a : Bool) (ζ : ℂ), ‖ζ‖ < 4 / 3 → κ_q a ζ a = s := by
    have hcont_a : ∀ a : Bool, ContinuousOn (fun ζ => κ_q a ζ a) (ball (0 : ℂ) (4 / 3)) := by
      intro a ζ hζ
      have hopen : IsOpen {η : ℂ | ‖η‖ < 4 / 3} := isOpen_lt continuous_norm continuous_const
      have hd := (hKappaQ_cal.1 a a).differentiableAt
        (Filter.mem_of_superset (hopen.mem_nhds (mem_ball_zero_iff.mp hζ))
          fun η hη => (hEllQ_in 0 a η h0in hη).2.1)
      exact hd.continuousAt.continuousWithinAt
    have hfalse : ∀ ζ : ℂ, ‖ζ‖ < 4 / 3 → κ_q false ζ false = s := fun ζ hζ =>
      qb_sign_const_on_ball (by norm_num : (0 : ℝ) < 4 / 3) (hcont_a false)
        (fun η hη => hKappaQ_sq false η (mem_ball_zero_iff.mp hη)) rfl ζ (mem_ball_zero_iff.mpr hζ)
    have htrue1 : κ_q true 1 true = s := by
      have hin_f := hEllQ_in 0 false 1 h0in (by norm_num)
      have hin_t := hEllQ_in 0 true 1 h0in (by norm_num)
      have hsame01 : AtlasSame O_q φ_q (ℓ_q 0 false 1) (ℓ_q 0 true 1) :=
        ((hLineQ_props 0 h0in).1 false 1 true 1).mp (Or.inr ⟨by decide, one_ne_zero, by simp⟩)
      have hin_tf := (qb_atlasSame_inChart hAtlasQ hsame01 hin_f.2.1).1
      have hcoord_tf : atlasCoord φ_q (ℓ_q 0 true 1) false = H_q false (0, 1) :=
        (qb_atlasSame_inChart hAtlasQ hsame01 hin_f.2.1).2.symm.trans hin_f.2.2
      have htw := hKappaQ_cal.2.2.1 1 false one_ne_zero hin_f.2.1 (by simpa only [inv_one] using hin_tf)
      simp only [inv_one, one_mul] at htw
      have htr := hKappaQ_cal.2.1 true 1 false true hin_tf hin_t.2.1
      rw [hcoord_tf, ← htw, hfalse 1 (by norm_num)] at htr
      have hO1 : H_q false (0, 1) ∈ O_q false true ∧ φ_q false true (H_q false (0, 1)) = H_q true (0, 1) := by
        have htr0 := qb_atlasInChart_transition hAtlasQ hin_tf hin_t.2.1
        rw [hcoord_tf, hin_t.2.2] at htr0; exact htr0
      have hlam1 : lam_q false true (H_q false (0, 1)) = 1 := by
        have hΓ0 : Γ_q false 0 (H_q false (0, 1)) = (0, 1) := by
          rw [((hΓSpec false).2.1 _ hin_f.1).1, (hH0_spec false 1 (by norm_num)).1,
            qb_alphaSection_zero_z2]
        have hls := hLamQ_slice false (H_q false (0, 1)) hO1.1 0
          (mem_ball_self (mul_pos (by norm_num) hr_pos)) (by rw [hΓ0]; exact h0in)
        simp only [Bool.not_false] at hls
        rw [hΓ0, hO1.2] at hls
        have haf : alphaFree true (0 : Point) = 0 := rfl
        rw [haf, (hTF_base true _ hin_t.1).1, (hTF_base false _ hin_f.1).1] at hls
        simpa using hls
      rw [hlam1, inv_one, one_mul] at htr; exact htr
    have htrue : ∀ ζ : ℂ, ‖ζ‖ < 4 / 3 → κ_q true ζ true = s := by
      have htrue0 : κ_q true 0 true = s := by
        have hc := qb_sign_const_on_ball (by norm_num : (0 : ℝ) < 4 / 3) (hcont_a true)
          (fun η hη => hKappaQ_sq true η (mem_ball_zero_iff.mp hη)) rfl 1 (by norm_num)
        exact hc.symm.trans htrue1
      intro ζ hζ
      exact qb_sign_const_on_ball (by norm_num : (0 : ℝ) < 4 / 3) (hcont_a true)
        (fun η hη => hKappaQ_sq true η (mem_ball_zero_iff.mp hη)) htrue0 ζ (mem_ball_zero_iff.mpr hζ)
    intro a ζ hζ
    cases a
    · exact hfalse ζ hζ
    · exact htrue ζ hζ
  -- Define `E'_cal`
  let E'_cal : Bool → ι → (Fin 3 → ℂ) → ℂ := fun a i z =>
    s * (k_inc a i (alphaSection a z))⁻¹
  have hE'_formula : ∀ a i z, E'_cal a i z =
      s * (spinMobiusMult (B (alphaSection a z).1) a (z 2) *
        k_W (χ (alphaSection a z).1) a (spinMobius (B (alphaSection a z).1) a (z 2)) i)⁻¹ :=
    fun a i z => by
      have hz2 : (alphaSection a z).2 = z 2 := by cases a <;> rfl
      dsimp only [E'_cal, k_inc, μ]; rw [hz2]
  have hf'_formula : ∀ a z, f' (a, z) =
      ℓ (χ (alphaSection a z).1) a (spinMobius (B (alphaSection a z).1) a (z 2)) :=
    fun a z => by
      have hz2 : (alphaSection a z).2 = z 2 := by cases a <;> rfl
      dsimp only [f', F_inc]; rw [hz2]
  have hE'_ne : ∀ (a : Bool) (i : ι) (z : Fin 3 → ℂ), z ∈ U_q a →
      AtlasInChart O (f' (a, z)) i → E'_cal a i z ≠ 0 := by
    intro a i z hz hi
    have hsec := hSec_in a z hz
    have hs_ne : s ≠ 0 := by intro hs0; rw [hs0] at hs_sq; norm_num at hs_sq
    refine mul_ne_zero hs_ne (inv_ne_zero (mul_ne_zero (hLift_laws a (alphaSection a z) hsec.1 hsec.2).1 ?_))
    exact (hAtW (χ (alphaSection a z).1) (hχ_in _ hsec.1)).2.2.2.2.1 a _ i hi
  -- Step E: Differentiability of `E'_cal` on `{z | z ∈ U_q a ∧ AtlasInChart O (f' (a, z)) i}`
  have hE'_diff : ∀ (a : Bool) (i : ι), DifferentiableOn ℂ (fun z => E'_cal a i z)
      {z | z ∈ U_q a ∧ AtlasInChart O (f' (a, z)) i} := by
    intro a i z ⟨hz, hi⟩
    have hsec := hSec_in a z hz
    have hsec_df : DifferentiableAt ℂ (alphaSection a) z := (qb_alphaSection_hasFDerivAt a z).differentiableAt
    have hμ_df : DifferentiableAt ℂ (fun w => μ a (alphaSection a w)) z :=
      ((hLift_an a).1 (alphaSection a z) hsec).differentiableAt.comp z hsec_df
    have hΦ_df : DifferentiableAt ℂ (fun w => Φ a (alphaSection a w)) z :=
      ((hLift_an a).2.2 (alphaSection a z) hsec).differentiableAt.comp z hsec_df
    have hdom_mem : {q : Point × ℂ | q.1 ∈ ball (0 : Point) r_W ∧ AtlasInChart O (ℓ q.1 a q.2) i} ∈
        𝓝 (Φ a (alphaSection a z)) := by
      have hhol_i := qb_isAtlasHolAt_change_chart hAtlas
        (hHolW a (Φ a (alphaSection a z)) ⟨hχ_in _ hsec.1, Set.mem_univ _⟩).choose_spec hi
      exact Filter.inter_mem (continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds (hχ_in _ hsec.1))) hhol_i.1
    have hkW_df : DifferentiableAt ℂ (fun w => k_W (Φ a (alphaSection a w)).1 a (Φ a (alphaSection a w)).2 i) z :=
      DifferentiableAt.comp z (g := fun q : Point × ℂ => k_W q.1 a q.2 i)
        (f := fun w => Φ a (alphaSection a w))
        ((hkW_diff a i).differentiableAt hdom_mem) hΦ_df
    have hk_ne : k_inc a i (alphaSection a z) ≠ 0 :=
      mul_ne_zero (hLift_laws a (alphaSection a z) hsec.1 hsec.2).1
        ((hAtW (χ (alphaSection a z).1) (hχ_in _ hsec.1)).2.2.2.2.1 a _ i hi)
    exact ((differentiableAt_const s).mul ((hμ_df.mul hkW_df).inv hk_ne)).differentiableWithinAt
  -- Step F: Transition law of `E'_cal` on all of `U_q`
  have hE'_trans : ∀ (a b : Bool) (i j : ι) (z z₂ : Fin 3 → ℂ), z ∈ U_q a → z₂ ∈ U_q b →
      AtlasSame O_q φ_q (a, z) (b, z₂) → AtlasInChart O (f' (a, z)) i →
      AtlasInChart O (f' (b, z₂)) j →
      E'_cal b j z₂ * lam_q a b z = lam i j (atlasCoord φ (f' (a, z)) i) * E'_cal a i z := by
    intro a b i j z z₂ hz hz₂ hsame hi hj
    by_cases hab : a = b
    · subst hab
      have hz_eq : z = z₂ := ((hAtlasQ.2.2.1 a).2 z hz).symm.trans hsame.2
      subst hz_eq
      have hlam1 : lam_q a a z = 1 := hLamQ.2.1 a z hz
      have hsec := hSec_in a z hz
      have hkj := (hAtW (χ (alphaSection a z).1) (hχ_in _ hsec.1)).2.2.1 a
        (spinMobius (B (alphaSection a z).1) a (alphaSection a z).2) i j hi hj
      have hlam_ne : lam i j (atlasCoord φ (f' (a, z)) i) ≠ 0 :=
        qb_lineBundle_ne_zero hAtlas hLamW (qb_atlasInChart_transition hAtlas hi hj).1
      rw [hlam1, mul_one]
      dsimp only [E'_cal, k_inc, f', F_inc]
      rw [hkj]
      have hμ_ne := (hLift_laws a (alphaSection a z) hsec.1 hsec.2).1
      have hkW_ne := (hAtW (χ (alphaSection a z).1) (hχ_in _ hsec.1)).2.2.2.2.1 a
        (spinMobius (B (alphaSection a z).1) a (alphaSection a z).2) i hi
      field_simp [hlam_ne, hμ_ne, hkW_ne]
    · have hb : b = !a := qb_bool_eq_not_of_ne hab
      subst hb
      have hzO : z ∈ O_q a (!a) := hsame.1
      have hz₂_eq : z₂ = φ_q a (!a) z := hsame.2.symm
      subst hz₂_eq
      obtain ⟨p, hp1, hp2, hpne, hp2inv, hHp1, hHp2⟩ := (hOvlSpec a z hzO).2
      have hp_r₁ : p.1 ∈ ball (0 : Point) r₁ :=
        mem_ball_zero_iff.mpr (((qb_norm_le_norm_toLp2 p.1).trans_lt hp1).trans
          ((by linarith : r < R₀).trans_le hR₀r₁))
      have hp_b4 : p.2 ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hp2).trans (by norm_num))
      have hp_b4inv : p.2⁻¹ ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hp2inv).trans (by norm_num))
      let lam₁ := alphaFree a p.1
      let lam₂ := alphaFree (!a) p.1
      have hlam₁ : lam₁ ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
        mem_ball_zero_iff.mpr (((qb_norm_alphaFree_le a p.1).trans (qb_norm_le_norm_toLp2 p.1)).trans_lt
          (hp1.trans (by linarith)))
      have hlam₂ : lam₂ ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
        mem_ball_zero_iff.mpr (((qb_norm_alphaFree_le (!a) p.1).trans (qb_norm_le_norm_toLp2 p.1)).trans_lt
          (hp1.trans (by linarith)))
      have hΓ₁ : Γ_q a lam₁ z = p := hHp1 ▸ (hHSpec a).2.2.2.1 p hp1 hp2
      have hΓ₂ : Γ_q (!a) lam₂ (φ_q a (!a) z) = alphaChartSwap p :=
        hHp2 ▸ (hHSpec (!a)).2.2.2.1 (alphaChartSwap p) hp1 hp2inv
      have hk1 := (hTau_and_tFk a z i hz hi).2 lam₁ hlam₁
      rw [hΓ₁] at hk1
      have hk2 := (hTau_and_tFk (!a) (φ_q a (!a) z) j hz₂ hj).2 lam₂ hlam₂
      rw [hΓ₂] at hk2
      have hlam_sl := hLamQ_slice a z hzO lam₁ hlam₁ (by rw [hΓ₁]; exact hp1)
      rw [hΓ₁] at hlam_sl
      have htf₁_ne : tFactor a lam₁ z ≠ 0 := (hTF_base a z hz).2 lam₁ hlam₁
      have htf₂_ne : tFactor (!a) lam₂ (φ_q a (!a) z) ≠ 0 := (hTF_base (!a) _ hz₂).2 lam₂ hlam₂
      have hi_p : AtlasInChart O (F_inc a p) i ∧ atlasCoord φ (F_inc a p) i = atlasCoord φ (f' (a, z)) i := by
        have h := qb_atlasSame_inChart hAtlas (qb_atlasSame_symm hAtlas (hΓ₁ ▸ hLeaf_const a z hz lam₁ hlam₁)) hi
        exact ⟨h.1, h.2.symm⟩
      have hj_p2 : AtlasInChart O (F_inc (!a) (alphaChartSwap p)) j :=
        (qb_atlasSame_inChart hAtlas (qb_atlasSame_symm hAtlas (hΓ₂ ▸ hLeaf_const (!a) _ hz₂ lam₂ hlam₂)) hj).1
      have hsame_fp : AtlasSame O φ (f' (a, z)) (f' (!a, φ_q a (!a) z)) := hf'_map_U.1 (a, z) (!a, φ_q a (!a) z) hz hz₂ hsame
      have hi_p2 : AtlasInChart O (F_inc (!a) (alphaChartSwap p)) i ∧
          atlasCoord φ (F_inc (!a) (alphaChartSwap p)) i = atlasCoord φ (f' (a, z)) i := by
        have h1 := qb_atlasSame_inChart hAtlas hsame_fp hi
        have h2 := qb_atlasSame_inChart hAtlas (qb_atlasSame_symm hAtlas (hΓ₂ ▸ hLeaf_const (!a) _ hz₂ lam₂ hlam₂)) h1.1
        exact ⟨h2.1, h2.2.symm.trans h1.2.symm⟩
      -- Swap relation `k_inc a i p = p.2 * k_inc (!a) i (alphaChartSwap p)`
      have hk_swap : k_inc a i p = p.2 * k_inc (!a) i (alphaChartSwap p) := by
        cases a
        · have hsp := hLift_swap p.1 p.2 hp_r₁ hp_b4 hpne hp_b4inv
          have hi_p2_t : AtlasInChart O (ℓ (χ p.1) true (spinMobius (B p.1) false p.2)⁻¹) i := by
            rw [hsp.2.1]; exact hi_p2.1
          have htw := (hAtW (χ p.1) (hχ_in p.1 hp_r₁)).2.2.2.1 (spinMobius (B p.1) false p.2) i
            hsp.1 hi_p.1 hi_p2_t
          rw [hsp.2.1] at htw
          dsimp only [k_inc, μ, alphaChartSwap]
          simp only [Bool.not_false]
          rw [htw]
          linear_combination k_W (χ p.1) true (spinMobius (B p.1) true p.2⁻¹) i * hsp.2.2
        · have hsp := hLift_swap p.1 p.2⁻¹ hp_r₁ hp_b4inv (inv_ne_zero hpne) (by rwa [inv_inv])
          rw [inv_inv] at hsp
          have hi_p_t : AtlasInChart O (ℓ (χ p.1) true (spinMobius (B p.1) false p.2⁻¹)⁻¹) i := by
            rw [hsp.2.1]; exact hi_p.1
          have htw := (hAtW (χ p.1) (hχ_in p.1 hp_r₁)).2.2.2.1 (spinMobius (B p.1) false p.2⁻¹) i
            hsp.1 hi_p2.1 hi_p_t
          rw [hsp.2.1] at htw
          dsimp only [k_inc, μ, alphaChartSwap]
          simp only [Bool.not_true]
          rw [htw]
          have hmul : spinMobiusMult (B p.1) true p.2 =
              p.2 * (spinMobiusMult (B p.1) false p.2⁻¹ * spinMobius (B p.1) false p.2⁻¹) := by
            calc
              spinMobiusMult (B p.1) true p.2
                  = p.2 * (p.2⁻¹ * spinMobiusMult (B p.1) true p.2) := by
                    rw [← mul_assoc, mul_inv_cancel₀ hpne, one_mul]
              _ = p.2 * (spinMobiusMult (B p.1) false p.2⁻¹ * spinMobius (B p.1) false p.2⁻¹) := by
                    rw [← hsp.2.2]
          rw [hmul]; ring
      -- Chart change in `W`: `k_inc (!a) j (alphaChartSwap p) = (lam i j (F'_i z))⁻¹ * k_inc (!a) i (alphaChartSwap p)`
      have hk_ch : k_inc (!a) j (alphaChartSwap p) =
          (lam i j (atlasCoord φ (f' (a, z)) i))⁻¹ * k_inc (!a) i (alphaChartSwap p) := by
        have hkj := (hAtW (χ p.1) (hχ_in p.1 hp_r₁)).2.2.1 (!a)
          (spinMobius (B p.1) (!a) p.2⁻¹) i j hi_p2.1 hj_p2
        have hi_p2_coord : atlasCoord φ (ℓ (χ p.1) (!a) (spinMobius (B p.1) (!a) p.2⁻¹)) i =
            atlasCoord φ (f' (a, z)) i := hi_p2.2
        rw [hi_p2_coord] at hkj
        dsimp only [k_inc, μ, alphaChartSwap]
        rw [hkj]; ring
      have hlam_ne : lam i j (atlasCoord φ (f' (a, z)) i) ≠ 0 := by
        have hj_a := (qb_atlasSame_inChart hAtlas (qb_atlasSame_symm hAtlas hsame_fp) hj).1
        exact qb_lineBundle_ne_zero hAtlas hLamW (qb_atlasInChart_transition hAtlas hi hj_a).1
      have hkip2_ne : k_inc (!a) i (alphaChartSwap p) ≠ 0 :=
        mul_ne_zero (hLift_laws (!a) (alphaChartSwap p) hp_r₁ hp_b4inv).1
          ((hAtW (χ p.1) (hχ_in p.1 hp_r₁)).2.2.2.2.1 (!a) _ i hi_p2.1)
      dsimp only [E'_cal]
      rw [← hk2, ← hk1, hlam_sl, hk_swap, hk_ch]
      field_simp [htf₁_ne, htf₂_ne, hpne, hlam_ne, hkip2_ne]
      rfl
  -- Step G: `τ`, `aK`, and `κ` preservation on all of `U_q`
  have hTau_pres : ∀ (a : Bool) (i : ι) (z : Fin 3 → ℂ), z ∈ U_q a →
      AtlasInChart O (f' (a, z)) i →
      ∀ w, τ i (atlasCoord φ (f' (a, z)) i)
        (fderiv ℂ (fun z' => atlasCoord φ (f' (a, z')) i) z w) =
        E'_cal a i z ^ 2 * τ_q a z w := by
    intro a i z hz hi w
    have h0 := (hTau_and_tFk a z i hz hi).1 0 (mem_ball_self (mul_pos (by norm_num) hr_pos)) w
    rw [((hΓSpec a).2.1 z hz).1, (hTF_base a z hz).1, one_mul] at h0
    have hsec := hSec_in a z hz
    have hki_ne : k_inc a i (alphaSection a z) ≠ 0 :=
      mul_ne_zero (hLift_laws a (alphaSection a z) hsec.1 hsec.2).1
        ((hAtW (χ (alphaSection a z).1) (hχ_in _ hsec.1)).2.2.2.2.1 a _ i hi)
    dsimp only [E'_cal]
    rw [mul_pow, hs_sq, one_mul, inv_pow, ← h0]
    field_simp [hki_ne]
  have hAK_pres : ∀ (a : Bool) (i : ι) (z : Fin 3 → ℂ), z ∈ U_q a →
      AtlasInChart O (f' (a, z)) i →
      aK i (atlasCoord φ (f' (a, z)) i) *
          (transJac (fun z' => atlasCoord φ (f' (a, z')) i) z).det =
        E'_cal a i z ^ 4 * aK_q a z := by
    intro a i z hz hi
    let p := alphaSection a z
    have hp := hSec_in a z hz
    have hpH := (hHSpec a).2.1 z hz
    let W0 := alphaSectionVec a 0
    let W1 := alphaSectionVec a 1
    let W2 := alphaSectionVec a 2
    have hHq_vec : ∀ j : Fin 3, fderiv ℂ (H_q a) p (alphaSectionVec a j) = Pi.single j 1 := by
      intro j
      have hHq_diff : DifferentiableAt ℂ (H_q a) p := ((hHSpec a).1 p hpH).differentiableAt
      have hcomp := hHq_diff.hasFDerivAt.comp z (qb_alphaSection_hasFDerivAt a z)
      have hev : (fun w => H_q a (alphaSection a w)) =ᶠ[𝓝 z] (fun w => w) :=
        Filter.mem_of_superset ((hAtlasQ.1 a).mem_nhds hz) fun w hw => ((hΓSpec a).2.1 w hw).2
      have hfd := hcomp.fderiv.symm.trans (hev.fderiv_eq.trans (hasFDerivAt_id z).fderiv)
      have h1 := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (Pi.single j 1)) hfd
      exact h1
    have hdet_Hq : (Matrix.of ![fderiv ℂ (H_q a) p W0, fderiv ℂ (H_q a) p W1, fderiv ℂ (H_q a) p W2]).det = 1 := by
      have hm : Matrix.of ![fderiv ℂ (H_q a) p W0, fderiv ℂ (H_q a) p W1, fderiv ℂ (H_q a) p W2] = 1 := by
        ext r c
        rw [hHq_vec 0, hHq_vec 1, hHq_vec 2]
        fin_cases r <;> fin_cases c <;> simp
      rw [hm, Matrix.det_one]
    have hdesc := hAKQ_desc a z hz 0 (mem_ball_self (mul_pos (by norm_num) hr_pos)) W0 W1 W2
    rw [((hΓSpec a).2.1 z hz).1, (hTF_base a z hz).1, one_pow, one_mul, hdet_Hq, mul_one] at hdesc
    have hF'_vec : ∀ j : Fin 3,
        fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (Φ a p) (fderiv ℂ (Φ a) p (alphaSectionVec a j)) =
          fderiv ℂ (fun w => atlasCoord φ (f' (a, w)) i) z (Pi.single j 1) := by
      intro j
      have hΦ_diff : DifferentiableAt ℂ (Φ a) p := ((hLift_an a).2.2 p hp).differentiableAt
      have hHW_diff : DifferentiableAt ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (Φ a p) :=
        (qb_isAtlasHolAt_change_chart hAtlas (hHolW a (Φ a p) ⟨hχ_in p.1 hp.1, Set.mem_univ _⟩).choose_spec hi).2
      have hcomp := (hHW_diff.hasFDerivAt.comp p hΦ_diff.hasFDerivAt).comp z (qb_alphaSection_hasFDerivAt a z)
      exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L (Pi.single j 1)) hcomp.fderiv.symm
    have hdet_F' : (Matrix.of ![
        fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (Φ a p) (fderiv ℂ (Φ a) p W0),
        fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (Φ a p) (fderiv ℂ (Φ a) p W1),
        fderiv ℂ (fun q : Point × ℂ => atlasCoord φ (ℓ q.1 a q.2) i) (Φ a p) (fderiv ℂ (Φ a) p W2)]).det =
        (transJac (fun w => atlasCoord φ (f' (a, w)) i) z).det := by
      rw [hF'_vec 0, hF'_vec 1, hF'_vec 2, ← Matrix.det_transpose]
      congr 1; ext r c
      fin_cases r <;> fin_cases c <;>
        simp [transJac, LinearMap.toMatrix'_apply, Matrix.transpose_apply]
    have hPull4 := (hPullW a (Φ a p) i (hχ_in p.1 hp.1) hi).2.2
      (fderiv ℂ (Φ a) p W0) (fderiv ℂ (Φ a) p W1) (fderiv ℂ (Φ a) p W2)
    rw [hdet_F'] at hPull4
    have h3pb := qb_alphaThreeForm_pullback
      (hEW_det (χ p.1) (hχ_in p.1 hp.1)) (hEq_det p.1 hp.1)
      (hχ_an p.1 hp.1).differentiableAt ((hLift_an a).2.2 p hp).differentiableAt
      (hAB p.1 hp.1).1 (hAB p.1 hp.1).2.1 (hAB p.1 hp.1).2.2
      (hLift_laws a p hp.1 hp.2).1 (hLift_laws a p hp.1 hp.2).2.1 (hLift_laws a p hp.1 hp.2).2.2.2
      W0 W1 W2
    rw [h3pb, hdesc] at hPull4
    have h4 : aK i (atlasCoord φ (f' (a, z)) i) *
        k_W (χ p.1) a (spinMobius (B p.1) a p.2) i ^ 4 *
        (transJac (fun z' => atlasCoord φ (f' (a, z')) i) z).det =
        (spinMobiusMult (B p.1) a p.2)⁻¹ ^ 4 * aK_q a z := hPull4
    have hkW_ne : k_W (χ p.1) a (spinMobius (B p.1) a p.2) i ≠ 0 :=
      (hAtW (χ p.1) (hχ_in p.1 hp.1)).2.2.2.2.1 a (Φ a p).2 i hi
    have hk4 : k_W (χ p.1) a (spinMobius (B p.1) a p.2) i ^ 4 ≠ 0 := pow_ne_zero 4 hkW_ne
    have hs4 : s ^ 4 = 1 := by linear_combination (s ^ 2 + 1) * hs_sq
    change aK i (atlasCoord φ (f' (a, z)) i) *
        (transJac (fun z' => atlasCoord φ (f' (a, z')) i) z).det =
      (s * (spinMobiusMult (B p.1) a p.2 *
        k_W (χ p.1) a (spinMobius (B p.1) a p.2) i)⁻¹) ^ 4 * aK_q a z
    rw [mul_pow, hs4, one_mul, inv_pow, mul_pow]
    calc aK i (atlasCoord φ (f' (a, z)) i) *
          (transJac (fun z' => atlasCoord φ (f' (a, z')) i) z).det
        = (aK i (atlasCoord φ (f' (a, z)) i) *
            k_W (χ p.1) a (spinMobius (B p.1) a p.2) i ^ 4 *
            (transJac (fun z' => atlasCoord φ (f' (a, z')) i) z).det) *
            (k_W (χ p.1) a (spinMobius (B p.1) a p.2) i ^ 4)⁻¹ := by
              have hcancel : k_W (χ p.1) a (spinMobius (B p.1) a p.2) i ^ 4 *
                  (k_W (χ p.1) a (spinMobius (B p.1) a p.2) i ^ 4)⁻¹ = 1 := mul_inv_cancel₀ hk4
              linear_combination -(aK i (atlasCoord φ (f' (a, z)) i) *
                (transJac (fun z' => atlasCoord φ (f' (a, z')) i) z).det) * hcancel
      _ = ((spinMobiusMult (B p.1) a p.2)⁻¹ ^ 4 * aK_q a z) *
            (k_W (χ p.1) a (spinMobius (B p.1) a p.2) i ^ 4)⁻¹ := by rw [h4]
      _ = (spinMobiusMult (B p.1) a p.2 ^ 4 * k_W (χ p.1) a (spinMobius (B p.1) a p.2) i ^ 4)⁻¹ *
            aK_q a z := by rw [inv_pow, mul_inv]; ring
  -- Step H: `κ` preservation along `ℓ_q 0`
  have hMob_id : ∀ (a : Bool) (ζ : ℂ), spinMobius (1 : Matrix SpinIndex SpinIndex ℂ) a ζ = ζ ∧
      spinMobiusMult (1 : Matrix SpinIndex SpinIndex ℂ) a ζ = 1 := by
    intro a ζ
    cases a <;> simp [spinMobius, spinMobiusMult]
  have hKappa_pres : ∀ a ζ (b : Bool) (i : ι), AtlasInChart O_q (ℓ_q 0 a ζ) b →
      atlasCoord φ_q (ℓ_q 0 a ζ) b ∈ U_q b →
      AtlasInChart O (f' (b, atlasCoord φ_q (ℓ_q 0 a ζ) b)) i →
      AtlasInChart O (ℓ 0 a ζ) i →
      κ_q a ζ b = E'_cal b i (atlasCoord φ_q (ℓ_q 0 a ζ) b) * κ a ζ i := by
    have hbase : ∀ (a : Bool) (ζ : ℂ) (i : ι), ‖ζ‖ < 4 / 3 →
        AtlasInChart O (ℓ 0 a ζ) i →
        κ_q a ζ a = E'_cal a i (atlasCoord φ_q (ℓ_q 0 a ζ) a) * κ a ζ i := by
      intro a ζ i hζ hi
      have hin := hEllQ_in 0 a ζ h0in hζ
      rw [hin.2.2, (hH0_spec a ζ (mem_ball_zero_iff.mpr (hζ.trans (by norm_num)))).1]
      dsimp only [E'_cal, k_inc, μ]
      rw [qb_alphaSection_zero_z2, hχ0, hB0, (hMob_id a ζ).1, (hMob_id a ζ).2, one_mul,
        hkW0 a ζ i hi, hKappaQ_const a ζ hζ]
      have hκ_ne : κ a ζ i ≠ 0 := by
        rw [← hkW0 a ζ i hi]; exact (hAtW 0 (mem_ball_self hr_W)).2.2.2.2.1 a ζ i hi
      field_simp [hκ_ne]
    have hany_b : ∀ (a : Bool) (ζ : ℂ) (b : Bool) (i : ι), ‖ζ‖ < 4 / 3 →
        AtlasInChart O_q (ℓ_q 0 a ζ) b →
        AtlasInChart O (ℓ 0 a ζ) i →
        κ_q a ζ b = E'_cal b i (atlasCoord φ_q (ℓ_q 0 a ζ) b) * κ a ζ i := by
      intro a ζ b i hζ hb hi
      have hin := hEllQ_in 0 a ζ h0in hζ
      have htr_k := hKappaQ_cal.2.1 a ζ a b hin.2.1 hb
      have hsame_ab : AtlasSame O_q φ_q (a, atlasCoord φ_q (ℓ_q 0 a ζ) a) (b, atlasCoord φ_q (ℓ_q 0 a ζ) b) :=
        qb_atlasInChart_transition hAtlasQ hin.2.1 hb
      have hf'_a : f' (a, atlasCoord φ_q (ℓ_q 0 a ζ) a) = ℓ 0 a ζ := by
        rw [hin.2.2, (hH0_spec a ζ (mem_ball_zero_iff.mpr (hζ.trans (by norm_num)))).1]
        dsimp only [f', F_inc]
        rw [qb_alphaSection_zero_z2, hχ0, hB0, (hMob_id a ζ).1]
      have hi_fa : AtlasInChart O (f' (a, atlasCoord φ_q (ℓ_q 0 a ζ) a)) i := by rwa [hf'_a]
      have hi_fb : AtlasInChart O (f' (b, atlasCoord φ_q (ℓ_q 0 a ζ) b)) i :=
        (qb_atlasSame_inChart hAtlas
          (hf'_map_U.1 _ _ (qb_atlasInChart_mem_U hAtlasQ hin.2.1) (qb_atlasInChart_mem_U hAtlasQ hb) hsame_ab)
          hi_fa).1
      have hEtr := hE'_trans a b i i _ _ (qb_atlasInChart_mem_U hAtlasQ hin.2.1)
        (qb_atlasInChart_mem_U hAtlasQ hb) hsame_ab hi_fa hi_fb
      have hlam_ii : lam i i (atlasCoord φ (f' (a, atlasCoord φ_q (ℓ_q 0 a ζ) a)) i) = 1 :=
        hLamW.2.1 i _ (qb_atlasInChart_mem_U hAtlas hi_fa)
      have hlam_q_ne : lam_q a b (atlasCoord φ_q (ℓ_q 0 a ζ) a) ≠ 0 :=
        qb_lineBundle_ne_zero hAtlasQ hLamQ hsame_ab.1
      rw [hlam_ii, one_mul] at hEtr
      rw [htr_k, hbase a ζ i hζ hi]
      field_simp [hlam_q_ne]
      linear_combination κ a ζ i * hEtr.symm
    intro a ζ b i hb _ _ hi
    by_cases hζ : ‖ζ‖ < 4 / 3
    · exact hany_b a ζ b i hζ hb hi
    · have hζ_ne : ζ ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hζ; linarith
      have hζinv : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hζ_ne) (by norm_num)]
        linarith
      have hsameQ : AtlasSame O_q φ_q (ℓ_q 0 a ζ) (ℓ_q 0 (!a) ζ⁻¹) :=
        ((hLineQ_props 0 h0in).1 a ζ (!a) ζ⁻¹).mp (Or.inr ⟨by cases a <;> decide, hζ_ne, rfl⟩)
      have hsameW : AtlasSame O φ (ℓ 0 a ζ) (ℓ 0 (!a) ζ⁻¹) :=
        (hAtW 0 (mem_ball_self hr_W)).1.1 a ζ (!a) ζ⁻¹ (Or.inr ⟨by cases a <;> decide, hζ_ne, rfl⟩)
      have hb' := qb_atlasSame_inChart hAtlasQ hsameQ hb
      have hi' := qb_atlasSame_inChart hAtlas hsameW hi
      have hrec := hany_b (!a) ζ⁻¹ b i hζinv hb'.1 hi'.1
      rw [← hb'.2] at hrec
      cases a
      · simp only [Bool.not_false] at hrec
        have htwQ := hKappaQ_cal.2.2.1 ζ b hζ_ne hb hb'.1
        have htwW : κ false ζ i = ζ * κ true ζ⁻¹ i := by
          rw [← hkW0 false ζ i hi, ← hkW0 true ζ⁻¹ i hi'.1]
          exact (hAtW 0 (mem_ball_self hr_W)).2.2.2.1 ζ i hζ_ne hi hi'.1
        rw [htwQ, htwW, hrec]; ring
      · simp only [Bool.not_true] at hrec
        have htwQ := hKappaQ_cal.2.2.1 ζ⁻¹ b (inv_ne_zero hζ_ne) hb'.1 (by rwa [inv_inv])
        have htwW : κ false ζ⁻¹ i = ζ⁻¹ * κ true ζ i := by
          rw [← hkW0 false ζ⁻¹ i hi'.1, ← hkW0 true ζ i hi]
          simpa only [inv_inv] using
            (hAtW 0 (mem_ball_self hr_W)).2.2.2.1 ζ⁻¹ i (inv_ne_zero hζ_ne) hi'.1 (by rwa [inv_inv])
        rw [inv_inv] at htwQ
        have h1 : κ_q true ζ b = ζ * κ_q false ζ⁻¹ b := by rw [htwQ]; field_simp [hζ_ne]
        have h2 : κ true ζ i = ζ * κ false ζ⁻¹ i := by rw [htwW]; field_simp [hζ_ne]
        rw [h1, h2, hrec]; ring
  -- Step I: Nonvanishing Jacobian of `f'` at every point of `U_q`
  have hf'_det_ne : ∀ (a : Bool) (z : Fin 3 → ℂ) (i : ι), z ∈ U_q a →
      AtlasInChart O (f' (a, z)) i →
      (transJac (fun z' => atlasCoord φ (f' (a, z')) i) z).det ≠ 0 := by
    intro a z i hz hi
    have hak := hAK_pres a i z hz hi
    have hRHS_ne : E'_cal a i z ^ 4 * aK_q a z ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 (hE'_ne a i z hz hi)) (hAKQ_ne a z hz)
    intro hdet0
    rw [hdet0, mul_zero] at hak
    exact hRHS_ne hak.symm
  -- Helper: local analyticity + local biholomorphism of `f' (a, ·)` in chart `i`
  have hf'_local_biholo : ∀ (a : Bool) (z₀ : Fin 3 → ℂ) (i : ι), z₀ ∈ U_q a →
      AtlasInChart O (f' (a, z₀)) i →
      ∃ e : OpenPartialHomeomorph (Fin 3 → ℂ) (Fin 3 → ℂ),
        z₀ ∈ e.source ∧ atlasCoord φ (f' (a, z₀)) i ∈ e.target ∧
        (∀ z ∈ e.source, z ∈ U_q a ∧ AtlasInChart O (f' (a, z)) i ∧
          e z = atlasCoord φ (f' (a, z)) i) ∧
        DifferentiableAt ℂ e.symm (atlasCoord φ (f' (a, z₀)) i) := by
    intro a z₀ i hz₀ hi₀
    have hhol_i := qb_isAtlasHolAt_change_chart hAtlas (hf'_map_U.2 (a, z₀) hz₀).choose_spec hi₀
    have hmem : ∀ᶠ z in 𝓝 z₀, z ∈ U_q a ∧ AtlasInChart O (f' (a, z)) i :=
      Filter.inter_mem ((hAtlasQ.1 a).mem_nhds hz₀) hhol_i.1
    obtain ⟨W₀, hW₀_sub, hW₀_open, hz₀W₀⟩ := _root_.mem_nhds_iff.mp hmem
    have hDiffOn : DifferentiableOn ℂ (fun z => atlasCoord φ (f' (a, z)) i) W₀ := fun z hz =>
      (qb_isAtlasHolAt_change_chart hAtlas (hf'_map_U.2 (a, z) (hW₀_sub hz).1).choose_spec
        (hW₀_sub hz).2).2.differentiableWithinAt
    have hAn : AnalyticAt ℂ (fun z => atlasCoord φ (f' (a, z)) i) z₀ :=
      AnalyticAt.pi fun c =>
        hOsgood (Fin 3 → ℂ) W₀ (fun z => atlasCoord φ (f' (a, z)) i c) hW₀_open
          (fun z hz => (differentiableWithinAt_pi.mp (hDiffOn z hz)) c) z₀ hz₀W₀
    obtain ⟨e₀, hz₀_src, hy₀_tgt, he₀_eq, he₀_symm⟩ := qb_local_biholo hAn (hf'_det_ne a z₀ i hz₀ hi₀)
    let e := e₀.restrOpen W₀ hW₀_open
    refine ⟨e, ⟨hz₀_src, hz₀W₀⟩, ?_, ?_, ?_⟩
    · have h1 : e₀.symm (atlasCoord φ (f' (a, z₀)) i) = z₀ := by
        rw [← he₀_eq z₀ hz₀_src]; exact e₀.left_inv hz₀_src
      exact ⟨hy₀_tgt, show e₀.symm (atlasCoord φ (f' (a, z₀)) i) ∈ W₀ by rwa [h1]⟩
    · intro z hz
      exact ⟨(hW₀_sub hz.2).1, (hW₀_sub hz.2).2, he₀_eq z hz.1⟩
    · exact he₀_symm
  -- Step J: Global injectivity on `V'_δ` via compactness + Hausdorffness of `IsHoloAtlas 3 U O φ`
  let Vbox : ℝ → Bool → Set (Fin 3 → ℂ) := fun δ a =>
    {z ∈ U_q a | ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ ‖z 2‖ < 6 / 5}
  have hVbox_nbhd : ∀ δ > 0, IsAtlasNbhd U_q O_q φ_q (Vbox δ) {q | ∃ a ζ, q = ℓ_q 0 a ζ} := by
    intro δ hδ
    refine ⟨fun a => ⟨?_, fun _ hz => hz.1⟩, ?_⟩
    · have h0 : IsOpen {z : Fin 3 → ℂ | ‖z 0‖ < δ} :=
        isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const
      have h1 : IsOpen {z : Fin 3 → ℂ | ‖z 1‖ < δ} :=
        isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const
      have h2 : IsOpen {z : Fin 3 → ℂ | ‖z 2‖ < 6 / 5} :=
        isOpen_lt (continuous_norm.comp (continuous_apply 2)) continuous_const
      exact (hAtlasQ.1 a).inter (h0.inter (h1.inter h2))
    · rintro _ ⟨a, ζ, rfl⟩
      by_cases hζ : ‖ζ‖ < 6 / 5
      · have hin := hEllQ_in 0 a ζ h0in (hζ.trans (by norm_num))
        have hz0 : H_q a (0, ζ) = ![0, 0, ζ] :=
          (hH0_spec a ζ (mem_ball_zero_iff.mpr (hζ.trans (by norm_num)))).1
        refine ⟨(a, H_q a (0, ζ)), ⟨hin.2.1, hin.2.2⟩, hin.1, ?_⟩
        rw [hz0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, norm_zero]
        exact ⟨hδ, hδ, hζ⟩
      · have hζ_ne : ζ ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hζ; linarith
        have hζinv : ‖ζ⁻¹‖ < 6 / 5 := by
          rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hζ_ne) (by norm_num)]; linarith
        have hin := hEllQ_in 0 (!a) ζ⁻¹ h0in (hζinv.trans (by norm_num))
        have hz0 : H_q (!a) (0, ζ⁻¹) = ![0, 0, ζ⁻¹] :=
          (hH0_spec (!a) ζ⁻¹ (mem_ball_zero_iff.mpr (hζinv.trans (by norm_num)))).1
        have hsame := ((hLineQ_props 0 h0in).1 a ζ (!a) ζ⁻¹).mp
          (Or.inr ⟨by cases a <;> decide, hζ_ne, rfl⟩)
        refine ⟨(!a, H_q (!a) (0, ζ⁻¹)), qb_atlasSame_trans hAtlasQ hsame ⟨hin.2.1, hin.2.2⟩, hin.1, ?_⟩
        rw [hz0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, norm_zero]
        exact ⟨hδ, hδ, hζinv⟩
  have hGlobInj : ∃ δ > 0, ∀ (a b : Bool) (z w : Fin 3 → ℂ),
      z ∈ Vbox δ a → w ∈ Vbox δ b →
      AtlasSame O φ (f' (a, z)) (f' (b, w)) → AtlasSame O_q φ_q (a, z) (b, w) := by
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ, ∃ (a b : Bool) (z w : Fin 3 → ℂ),
        z ∈ Vbox (1 / ((n : ℝ) + 1)) a ∧ w ∈ Vbox (1 / ((n : ℝ) + 1)) b ∧
        AtlasSame O φ (f' (a, z)) (f' (b, w)) ∧ ¬ AtlasSame O_q φ_q (a, z) (b, w) :=
      fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
    choose aSeq bSeq zSeq wSeq hzMem hwMem hSameW hNotSameQ using hex
    -- Compact set `K = (Bool × Bool) × closedBox × closedBox`
    let Kbox : Set (Fin 3 → ℂ) :=
      Set.pi Set.univ (fun k : Fin 3 => closedBall (0 : ℂ) (if k = 2 then (6 / 5 : ℝ) else 1))
    have hKbox_cpt : IsCompact Kbox := isCompact_univ_pi fun k => isCompact_closedBall _ _
    have hK_cpt : IsCompact ((Set.univ : Set (Bool × Bool)) ×ˢ (Kbox ×ˢ Kbox)) :=
      isCompact_univ.prod (hKbox_cpt.prod hKbox_cpt)
    let seq : ℕ → (Bool × Bool) × ((Fin 3 → ℂ) × (Fin 3 → ℂ)) :=
      fun n => ((aSeq n, bSeq n), (zSeq n, wSeq n))
    have hseq_mem : ∀ n, seq n ∈ (Set.univ : Set (Bool × Bool)) ×ˢ (Kbox ×ˢ Kbox) := by
      intro n
      refine ⟨Set.mem_univ _, ?_, ?_⟩
      · intro k _
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        match k with
        | 0 => simpa using ((hzMem n).2.1.le.trans h1)
        | 1 => simpa using ((hzMem n).2.2.1.le.trans h1)
        | 2 => simpa using (hzMem n).2.2.2.le
      · intro k _
        have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        match k with
        | 0 => simpa using ((hwMem n).2.1.le.trans h1)
        | 1 => simpa using ((hwMem n).2.2.1.le.trans h1)
        | 2 => simpa using (hwMem n).2.2.2.le
    obtain ⟨⟨⟨a₀, b₀⟩, ⟨z₀, w₀⟩⟩, hlim_mem, φsub, hφ_mono, hlim⟩ := hK_cpt.tendsto_subseq hseq_mem
    have ha_ev : ∀ᶠ k in atTop, aSeq (φsub k) = a₀ := by
      have h1 : Tendsto (fun k => aSeq (φsub k)) atTop (𝓝 a₀) :=
        (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hlim
      exact h1 ((discreteTopology_iff_isOpen_singleton.mp inferInstance a₀).mem_nhds rfl)
    have hb_ev : ∀ᶠ k in atTop, bSeq (φsub k) = b₀ := by
      have h1 : Tendsto (fun k => bSeq (φsub k)) atTop (𝓝 b₀) :=
        (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hlim
      exact h1 ((discreteTopology_iff_isOpen_singleton.mp inferInstance b₀).mem_nhds rfl)
    have hz_tend : Tendsto (fun k => zSeq (φsub k)) atTop (𝓝 z₀) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hw_tend : Tendsto (fun k => wSeq (φsub k)) atTop (𝓝 w₀) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hinv_tend : Tendsto (fun k : ℕ => (1 : ℝ) / ((φsub k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact h1.comp hφ_mono.tendsto_atTop
    have hcoord0 : ∀ (uSeq : ℕ → Fin 3 → ℂ) (u₀ : Fin 3 → ℂ),
        Tendsto (fun k => uSeq (φsub k)) atTop (𝓝 u₀) →
        (∀ n, ‖uSeq n 0‖ < 1 / ((n : ℝ) + 1) ∧ ‖uSeq n 1‖ < 1 / ((n : ℝ) + 1)) →
        u₀ = ![0, 0, u₀ 2] := by
      intro uSeq u₀ hu_tend hu_bd
      have hc0 : u₀ 0 = 0 := by
        have hcn : Continuous (fun v : Fin 3 → ℂ => ‖v 0‖) :=
          continuous_norm.comp (continuous_apply (0 : Fin 3))
        have ht : Tendsto (fun k => ‖uSeq (φsub k) 0‖) atTop (𝓝 ‖u₀ 0‖) :=
          hcn.continuousAt.tendsto.comp hu_tend
        have hle : ‖u₀ 0‖ ≤ 0 := le_of_tendsto_of_tendsto ht hinv_tend
          (Eventually.of_forall fun k => (hu_bd (φsub k)).1.le)
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hc1 : u₀ 1 = 0 := by
        have hcn : Continuous (fun v : Fin 3 → ℂ => ‖v 1‖) :=
          continuous_norm.comp (continuous_apply (1 : Fin 3))
        have ht : Tendsto (fun k => ‖uSeq (φsub k) 1‖) atTop (𝓝 ‖u₀ 1‖) :=
          hcn.continuousAt.tendsto.comp hu_tend
        have hle : ‖u₀ 1‖ ≤ 0 := le_of_tendsto_of_tendsto ht hinv_tend
          (Eventually.of_forall fun k => (hu_bd (φsub k)).2.le)
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      funext j; match j with | 0 => exact hc0 | 1 => exact hc1 | 2 => rfl
    have hz₀_eq : z₀ = ![0, 0, z₀ 2] := hcoord0 zSeq z₀ hz_tend fun n => ⟨(hzMem n).2.1, (hzMem n).2.2.1⟩
    have hw₀_eq : w₀ = ![0, 0, w₀ 2] := hcoord0 wSeq w₀ hw_tend fun n => ⟨(hwMem n).2.1, (hwMem n).2.2.1⟩
    have hz₀_norm : ‖z₀ 2‖ < 4 / 3 := by
      have h : ‖z₀ 2‖ ≤ 6 / 5 := by simpa using hlim_mem.2.1 2 (Set.mem_univ _)
      linarith
    have hw₀_norm : ‖w₀ 2‖ < 4 / 3 := by
      have h : ‖w₀ 2‖ ≤ 6 / 5 := by simpa using hlim_mem.2.2 2 (Set.mem_univ _)
      linarith
    have hz₀_U : z₀ ∈ U_q a₀ := by
      have hin := hEllQ_in 0 a₀ (z₀ 2) h0in hz₀_norm
      rw [(hH0_spec a₀ (z₀ 2) (mem_ball_zero_iff.mpr (hz₀_norm.trans (by norm_num)))).1] at hin
      rw [hz₀_eq]; exact hin.1
    have hw₀_U : w₀ ∈ U_q b₀ := by
      have hin := hEllQ_in 0 b₀ (w₀ 2) h0in hw₀_norm
      rw [(hH0_spec b₀ (w₀ 2) (mem_ball_zero_iff.mpr (hw₀_norm.trans (by norm_num)))).1] at hin
      rw [hw₀_eq]; exact hin.1
    obtain ⟨i₀, hi₀_ev, hi₀_diff⟩ := hf'_map_U.2 (a₀, z₀) hz₀_U
    obtain ⟨j₀, hj₀_ev, hj₀_diff⟩ := hf'_map_U.2 (b₀, w₀) hw₀_U
    -- Use Hausdorffness of `IsHoloAtlas 3 U O φ` to conclude `AtlasSame O φ (f' (a₀, z₀)) (f' (b₀, w₀))`
    have hev_all : ∀ᶠ k in atTop,
        aSeq (φsub k) = a₀ ∧ bSeq (φsub k) = b₀ ∧
        AtlasInChart O (f' (a₀, zSeq (φsub k))) i₀ ∧
        AtlasInChart O (f' (b₀, wSeq (φsub k))) j₀ := by
      filter_upwards [ha_ev, hb_ev, hz_tend hi₀_ev, hw_tend hj₀_ev] with k h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_all
    let xSeq : ℕ → Fin 3 → ℂ := fun m => atlasCoord φ (f' (a₀, zSeq (φsub (m + K₀)))) i₀
    have hx_O : ∀ m, xSeq m ∈ O i₀ j₀ ∧
        φ i₀ j₀ (xSeq m) = atlasCoord φ (f' (b₀, wSeq (φsub (m + K₀)))) j₀ := by
      intro m
      have hm := hK₀ (m + K₀) (Nat.le_add_left K₀ m)
      have hs := hSameW (φsub (m + K₀))
      rw [hm.1, hm.2.1] at hs
      have h1 := qb_atlasSame_inChart hAtlas hs hm.2.2.1
      have htr := qb_atlasInChart_transition hAtlas h1.1 hm.2.2.2
      have htr1 := htr.1
      rw [← h1.2] at htr1
      exact ⟨htr1, by dsimp only [xSeq]; rw [h1.2]; exact htr.2⟩
    have hx_tend : Tendsto xSeq atTop (𝓝 (atlasCoord φ (f' (a₀, z₀)) i₀)) :=
      (hi₀_diff.continuousAt.tendsto.comp hz_tend).comp (tendsto_add_atTop_nat K₀)
    have hy_tend : Tendsto (fun m => φ i₀ j₀ (xSeq m)) atTop (𝓝 (atlasCoord φ (f' (b₀, w₀)) j₀)) := by
      have heq : (fun m => φ i₀ j₀ (xSeq m)) =
          fun m => atlasCoord φ (f' (b₀, wSeq (φsub (m + K₀)))) j₀ :=
        funext fun m => (hx_O m).2
      rw [heq]
      exact (hj₀_diff.continuousAt.tendsto.comp hw_tend).comp (tendsto_add_atTop_nat K₀)
    have hHaus := hAtlas.2.2.2.2.2.2.2 i₀ j₀
      (atlasCoord φ (f' (a₀, z₀)) i₀) (qb_atlasInChart_mem_U hAtlas hi₀_ev.self_of_nhds)
      (atlasCoord φ (f' (b₀, w₀)) j₀) (qb_atlasInChart_mem_U hAtlas hj₀_ev.self_of_nhds)
      ⟨xSeq, fun m => (hx_O m).1, hx_tend, hy_tend⟩
    have hsame_lim_W : AtlasSame O φ (ℓ 0 a₀ (z₀ 2)) (ℓ 0 b₀ (w₀ 2)) := by
      have hf_a0 : f' (a₀, z₀) = ℓ 0 a₀ (z₀ 2) := by
        conv_lhs => rw [hz₀_eq]
        dsimp only [f', F_inc]
        rw [qb_alphaSection_zero_z2, hχ0, hB0, (hMob_id a₀ (z₀ 2)).1]
      have hf_b0 : f' (b₀, w₀) = ℓ 0 b₀ (w₀ 2) := by
        conv_lhs => rw [hw₀_eq]
        dsimp only [f', F_inc]
        rw [qb_alphaSection_zero_z2, hχ0, hB0, (hMob_id b₀ (w₀ 2)).1]
      have h1 : AtlasSame O φ (f' (a₀, z₀)) (i₀, atlasCoord φ (f' (a₀, z₀)) i₀) :=
        qb_atlasInChart_same_coord hAtlas hi₀_ev.self_of_nhds
      have h2 : AtlasSame O φ (i₀, atlasCoord φ (f' (a₀, z₀)) i₀) (j₀, atlasCoord φ (f' (b₀, w₀)) j₀) :=
        ⟨hHaus.1, hHaus.2⟩
      have h3 : AtlasSame O φ (j₀, atlasCoord φ (f' (b₀, w₀)) j₀) (f' (b₀, w₀)) :=
        qb_atlasSame_symm hAtlas (qb_atlasInChart_same_coord hAtlas hj₀_ev.self_of_nhds)
      rw [← hf_a0, ← hf_b0]
      exact qb_atlasSame_trans hAtlas (qb_atlasSame_trans hAtlas h1 h2) h3
    have hp1 : P1Same a₀ (z₀ 2) b₀ (w₀ 2) :=
      (hAtW 0 (mem_ball_self hr_W)).1.2.1 a₀ (z₀ 2) b₀ (w₀ 2) hsame_lim_W
    have hsame_lim_Q : AtlasSame O_q φ_q (a₀, z₀) (b₀, w₀) := by
      have h1 := ((hLineQ_props 0 h0in).1 a₀ (z₀ 2) b₀ (w₀ 2)).mp hp1
      have hin_z := hEllQ_in 0 a₀ (z₀ 2) h0in hz₀_norm
      have hin_w := hEllQ_in 0 b₀ (w₀ 2) h0in hw₀_norm
      have hz_eq' : atlasCoord φ_q (ℓ_q 0 a₀ (z₀ 2)) a₀ = z₀ := by
        rw [hin_z.2.2, (hH0_spec a₀ (z₀ 2) (mem_ball_zero_iff.mpr (hz₀_norm.trans (by norm_num)))).1, ← hz₀_eq]
      have hw_eq' : atlasCoord φ_q (ℓ_q 0 b₀ (w₀ 2)) b₀ = w₀ := by
        rw [hin_w.2.2, (hH0_spec b₀ (w₀ 2) (mem_ball_zero_iff.mpr (hw₀_norm.trans (by norm_num)))).1, ← hw₀_eq]
      have hs1 : AtlasSame O_q φ_q (a₀, z₀) (ℓ_q 0 a₀ (z₀ 2)) := by
        have h := qb_atlasSame_symm hAtlasQ (qb_atlasInChart_same_coord hAtlasQ hin_z.2.1)
        rwa [hz_eq'] at h
      have hs2 : AtlasSame O_q φ_q (ℓ_q 0 b₀ (w₀ 2)) (b₀, w₀) := by
        have h := qb_atlasInChart_same_coord hAtlasQ hin_w.2.1
        rwa [hw_eq'] at h
      exact qb_atlasSame_trans hAtlasQ (qb_atlasSame_trans hAtlasQ hs1 h1) hs2
    -- Local injectivity of `f' (b₀, ·)` at `w₀` contradicts `¬ AtlasSame O_q φ_q` for large `k`
    obtain ⟨e, hw₀_src, _, he_eq, _⟩ := hf'_local_biholo b₀ w₀ j₀ hw₀_U hj₀_ev.self_of_nhds
    have hφ_cont : ContinuousAt (φ_q a₀ b₀) z₀ :=
      ((hAtlasQ.2.2.2.1 a₀ b₀).differentiableAt ((hAtlasQ.2.1 a₀ b₀).1.mem_nhds hsame_lim_Q.1)).continuousAt
    have hφ_tend : Tendsto (fun k => φ_q a₀ b₀ (zSeq (φsub k))) atTop (𝓝 w₀) := by
      have ht := hφ_cont.tendsto.comp hz_tend
      rwa [hsame_lim_Q.2] at ht
    have hcontr_ev : ∀ᶠ k in atTop,
        aSeq (φsub k) = a₀ ∧ bSeq (φsub k) = b₀ ∧
        zSeq (φsub k) ∈ O_q a₀ b₀ ∧
        φ_q a₀ b₀ (zSeq (φsub k)) ∈ e.source ∧
        wSeq (φsub k) ∈ e.source := by
      filter_upwards [ha_ev, hb_ev, hz_tend ((hAtlasQ.2.1 a₀ b₀).1.mem_nhds hsame_lim_Q.1),
        hφ_tend (e.open_source.mem_nhds hw₀_src), hw_tend (e.open_source.mem_nhds hw₀_src)] with
        k h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨k, ha_k, hb_k, hzO_k, hφ_src, hw_src⟩ := hcontr_ev.exists
    have hsame_zφ : AtlasSame O_q φ_q (a₀, zSeq (φsub k)) (b₀, φ_q a₀ b₀ (zSeq (φsub k))) :=
      ⟨hzO_k, rfl⟩
    have hsame_f1 : AtlasSame O φ (f' (b₀, φ_q a₀ b₀ (zSeq (φsub k)))) (f' (b₀, wSeq (φsub k))) := by
      have h1 := hf'_map_U.1 (a₀, zSeq (φsub k)) (b₀, φ_q a₀ b₀ (zSeq (φsub k)))
        (ha_k ▸ (hzMem (φsub k)).1) (he_eq _ hφ_src).1 hsame_zφ
      have h2 := hSameW (φsub k)
      rw [ha_k, hb_k] at h2
      exact qb_atlasSame_trans hAtlas (qb_atlasSame_symm hAtlas h1) h2
    have he_eq_val : e (φ_q a₀ b₀ (zSeq (φsub k))) = e (wSeq (φsub k)) := by
      rw [(he_eq _ hφ_src).2.2, (he_eq _ hw_src).2.2]
      exact (qb_atlasSame_inChart hAtlas hsame_f1 (he_eq _ hφ_src).2.1).2
    have hφ_eq_w : φ_q a₀ b₀ (zSeq (φsub k)) = wSeq (φsub k) := e.injOn hφ_src hw_src he_eq_val
    have hsame_final : AtlasSame O_q φ_q (aSeq (φsub k), zSeq (φsub k)) (bSeq (φsub k), wSeq (φsub k)) := by
      rw [ha_k, hb_k]; exact ⟨hzO_k, hφ_eq_w⟩
    exact hNotSameQ (φsub k) hsame_final
  obtain ⟨δ, hδ_pos, hInj⟩ := hGlobInj
  let V' : Bool → Set (Fin 3 → ℂ) := Vbox δ
  have hV'_nbhd : IsAtlasNbhd U_q O_q φ_q V' {q | ∃ a ζ, q = ℓ_q 0 a ζ} := hVbox_nbhd δ hδ_pos
  have hf'_map_V' : IsAtlasMapOn O_q φ_q O φ V' f' :=
    ⟨fun p q hp hq h => hf'_map_U.1 p q hp.1 hq.1 h, fun p hp => hf'_map_U.2 p hp.1⟩
  -- Step K: Define open image `V` and global inverse `f : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ)`
  let V : ι → Set (Fin 3 → ℂ) := fun i =>
    {y ∈ U i | ∃ (a : Bool) (z : Fin 3 → ℂ), z ∈ V' a ∧ AtlasSame O φ (f' (a, z)) (i, y)}
  have hV_open : ∀ i, IsOpen (V i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨_, a, z, hzV', hsame⟩
    have hi : AtlasInChart O (f' (a, z)) i := hsame.1
    have hcoord : atlasCoord φ (f' (a, z)) i = y := hsame.2
    obtain ⟨e, hz_src, hy_tgt, he_eq, _⟩ := hf'_local_biholo a z i hzV'.1 hi
    rw [hcoord] at hy_tgt
    let W_src := e.source ∩ V' a
    have hW_src_open : IsOpen W_src := e.open_source.inter (hV'_nbhd.1 a).1
    let e2 := e.restrOpen W_src hW_src_open
    have hy_tgt2 : y ∈ e2.target := by
      have h1 : e.symm y = z := by rw [← hcoord, ← (he_eq z hz_src).2.2]; exact e.left_inv hz_src
      exact ⟨hy_tgt, show e.symm y ∈ W_src by rw [h1]; exact ⟨hz_src, hzV'⟩⟩
    refine Filter.mem_of_superset (e2.open_target.mem_nhds hy_tgt2) fun y' hy' => ?_
    have hz'_src : e.symm y' ∈ e.source := (hy'.2).1
    have hz'_V' : e.symm y' ∈ V' a := (hy'.2).2
    have he_y' : atlasCoord φ (f' (a, e.symm y')) i = y' := by
      rw [← (he_eq _ hz'_src).2.2]; exact e.right_inv hy'.1
    have hsame_y' : AtlasSame O φ (f' (a, e.symm y')) (i, y') := ⟨(he_eq _ hz'_src).2.1, he_y'⟩
    exact ⟨(qb_atlasSame_mem_U hAtlas hsame_y').2, a, e.symm y', hz'_V', hsame_y'⟩
  have hV_nbhd : IsAtlasNbhd U O φ V {p | ∃ a ζ, p = ℓ 0 a ζ} := by
    refine ⟨fun i => ⟨hV_open i, fun _ hy => hy.1⟩, ?_⟩
    rintro _ ⟨a, ζ, rfl⟩
    by_cases hζ : ‖ζ‖ < 6 / 5
    · have hin := hEllQ_in 0 a ζ h0in (hζ.trans (by norm_num))
      have hz0 : H_q a (0, ζ) = ![0, 0, ζ] :=
        (hH0_spec a ζ (mem_ball_zero_iff.mpr (hζ.trans (by norm_num)))).1
      have hzV' : ![0, 0, ζ] ∈ V' a := by
        refine ⟨hz0 ▸ hin.1, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, norm_zero]
        exact ⟨hδ_pos, hδ_pos, hζ⟩
      have hf0 : f' (a, ![0, 0, ζ]) = ℓ 0 a ζ := by
        dsimp only [f', F_inc]; rw [qb_alphaSection_zero_z2, hχ0, hB0, (hMob_id a ζ).1]
      have hpU : (ℓ 0 a ζ).2 ∈ U (ℓ 0 a ζ).1 := by
        obtain ⟨j, hj, _⟩ := hHolW a (0, ζ) ⟨mem_ball_self hr_W, Set.mem_univ _⟩
        exact (hAtlas.2.1 _ j).2 hj.self_of_nhds
      refine ⟨ℓ 0 a ζ, qb_atlasSame_refl hAtlas hpU, hpU, a, ![0, 0, ζ], hzV',
        hf0.symm ▸ qb_atlasSame_refl hAtlas hpU⟩
    · have hζ_ne : ζ ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hζ; linarith
      have hζinv : ‖ζ⁻¹‖ < 6 / 5 := by
        rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hζ_ne) (by norm_num)]; linarith
      have hin := hEllQ_in 0 (!a) ζ⁻¹ h0in (hζinv.trans (by norm_num))
      have hz0 : H_q (!a) (0, ζ⁻¹) = ![0, 0, ζ⁻¹] :=
        (hH0_spec (!a) ζ⁻¹ (mem_ball_zero_iff.mpr (hζinv.trans (by norm_num)))).1
      have hzV' : ![0, 0, ζ⁻¹] ∈ V' (!a) := by
        refine ⟨hz0 ▸ hin.1, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, norm_zero]
        exact ⟨hδ_pos, hδ_pos, hζinv⟩
      have hf0 : f' (!a, ![0, 0, ζ⁻¹]) = ℓ 0 (!a) ζ⁻¹ := by
        dsimp only [f', F_inc]; rw [qb_alphaSection_zero_z2, hχ0, hB0, (hMob_id (!a) ζ⁻¹).1]
      have hsameW := (hAtW 0 (mem_ball_self hr_W)).1.1 a ζ (!a) ζ⁻¹
        (Or.inr ⟨by cases a <;> decide, hζ_ne, rfl⟩)
      have hpU : (ℓ 0 a ζ).2 ∈ U (ℓ 0 a ζ).1 := (qb_atlasSame_mem_U hAtlas hsameW).1
      refine ⟨ℓ 0 a ζ, qb_atlasSame_refl hAtlas hpU, hpU, !a, ![0, 0, ζ⁻¹], hzV',
        hf0.symm ▸ qb_atlasSame_symm hAtlas hsameW⟩
  classical
  let f : ι × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ) := fun p =>
    if hp : p.2 ∈ V p.1 then
      (Classical.choose hp.2, Classical.choose (Classical.choose_spec hp.2))
    else (false, 0)
  have hf_spec : ∀ p : ι × (Fin 3 → ℂ), p.2 ∈ V p.1 →
      (f p).2 ∈ V' (f p).1 ∧ AtlasSame O φ (f' (f p)) p := by
    intro p hp
    dsimp only [f]
    simp only [hp, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec hp.2)
  have hf_map_V : IsAtlasMapOn O φ O_q φ_q V f := by
    refine ⟨?_, ?_⟩
    · intro p q hp hq hsame
      have h1 := hf_spec p hp
      have h2 := hf_spec q hq
      exact hInj (f p).1 (f q).1 (f p).2 (f q).2 h1.1 h2.1
        (qb_atlasSame_trans hAtlas (qb_atlasSame_trans hAtlas h1.2 hsame) (qb_atlasSame_symm hAtlas h2.2))
    · intro p hp
      have hsp := hf_spec p hp
      let a := (f p).1
      let z := (f p).2
      have hi : AtlasInChart O (f' (a, z)) p.1 := hsp.2.1
      have hcoord : atlasCoord φ (f' (a, z)) p.1 = p.2 := hsp.2.2
      obtain ⟨e, hz_src, hy_tgt, he_eq, he_symm⟩ := hf'_local_biholo a z p.1 hsp.1.1 hi
      rw [hcoord] at hy_tgt he_symm
      let W_src := e.source ∩ V' a
      have hW_src_open : IsOpen W_src := e.open_source.inter (hV'_nbhd.1 a).1
      let e2 := e.restrOpen W_src hW_src_open
      have hy_tgt2 : p.2 ∈ e2.target := by
        have h1 : e.symm p.2 = z := by rw [← hcoord, ← (he_eq z hz_src).2.2]; exact e.left_inv hz_src
        exact ⟨hy_tgt, show e.symm p.2 ∈ W_src by rw [h1]; exact ⟨hz_src, hsp.1⟩⟩
      refine ⟨a, ?_, ?_⟩
      · refine Filter.mem_of_superset (Filter.inter_mem ((hV_open p.1).mem_nhds hp)
          (e2.open_target.mem_nhds hy_tgt2)) fun y' ⟨hy'V, hy'tgt⟩ => ?_
        have hsp' := hf_spec (p.1, y') hy'V
        have hsame_y' : AtlasSame O φ (f' (a, e.symm y')) (p.1, y') :=
          ⟨(he_eq _ hy'tgt.2.1).2.1, by change atlasCoord φ (f' (a, e.symm y')) p.1 = y'; rw [← (he_eq _ hy'tgt.2.1).2.2]; exact e.right_inv hy'tgt.1⟩
        have hsameQ := hInj (f (p.1, y')).1 a (f (p.1, y')).2 (e.symm y') hsp'.1 hy'tgt.2.2
          (qb_atlasSame_trans hAtlas hsp'.2 (qb_atlasSame_symm hAtlas hsame_y'))
        exact hsameQ.1
      · have hev : (fun y' => atlasCoord φ_q (f (p.1, y')) a) =ᶠ[𝓝 p.2] e.symm := by
          refine Filter.mem_of_superset (Filter.inter_mem ((hV_open p.1).mem_nhds hp)
            (e2.open_target.mem_nhds hy_tgt2)) fun y' ⟨hy'V, hy'tgt⟩ => ?_
          have hsp' := hf_spec (p.1, y') hy'V
          have hsame_y' : AtlasSame O φ (f' (a, e.symm y')) (p.1, y') :=
            ⟨(he_eq _ hy'tgt.2.1).2.1, by change atlasCoord φ (f' (a, e.symm y')) p.1 = y'; rw [← (he_eq _ hy'tgt.2.1).2.2]; exact e.right_inv hy'tgt.1⟩
          have hsameQ := hInj (f (p.1, y')).1 a (f (p.1, y')).2 (e.symm y') hsp'.1 hy'tgt.2.2
            (qb_atlasSame_trans hAtlas hsp'.2 (qb_atlasSame_symm hAtlas hsame_y'))
          exact hsameQ.2
        exact he_symm.congr_of_eventuallyEq hev
  -- Step L: Mutual inverse `AtlasMapsTo`, line preservation, and central line identity
  have hInv1 : ∀ q p, AtlasMapsTo O_q φ_q O φ V' f' q p → AtlasMapsTo O φ O_q φ_q V f p q := by
    rintro q p ⟨q₀, hqq₀, hq₀V', hfq₀p⟩
    have hpU : p.2 ∈ U p.1 := (qb_atlasSame_mem_U hAtlas hfq₀p).2
    have hpV : p.2 ∈ V p.1 := ⟨hpU, q₀.1, q₀.2, hq₀V', hfq₀p⟩
    have hsp := hf_spec p hpV
    have hsameQ : AtlasSame O_q φ_q (f p) q₀ :=
      hInj (f p).1 q₀.1 (f p).2 q₀.2 hsp.1 hq₀V'
        (qb_atlasSame_trans hAtlas hsp.2 (qb_atlasSame_symm hAtlas hfq₀p))
    exact ⟨p, qb_atlasSame_refl hAtlas hpU, hpV,
      qb_atlasSame_trans hAtlasQ hsameQ (qb_atlasSame_symm hAtlasQ hqq₀)⟩
  have hInv2 : ∀ p q, AtlasMapsTo O φ O_q φ_q V f p q → AtlasMapsTo O_q φ_q O φ V' f' q p := by
    rintro p q ⟨p₀, hpp₀, hp₀V, hfp₀q⟩
    have hsp := hf_spec p₀ hp₀V
    exact ⟨f p₀, qb_atlasSame_symm hAtlasQ hfp₀q, hsp.1,
      qb_atlasSame_trans hAtlas hsp.2 (qb_atlasSame_symm hAtlas hpp₀)⟩
  have hLines : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r_map : Bool → ℂ → Bool × ℂ, ∀ a ζ,
      AtlasMapsTo O_q φ_q O φ V' f' (ℓ_q x a ζ) (ℓ (χ x) (r_map a ζ).1 (r_map a ζ).2) := by
    -- By compactness of `closedBall 0 (11/10)`, `H_q a (x, ζ) ∈ V' a` for small `x` and `‖ζ‖ ≤ 11/10`
    have hSmall : ∀ a : Bool, ∀ᶠ x in 𝓝 (0 : Point), ∀ ζ : ℂ, ‖ζ‖ ≤ 11 / 10 → H_q a (x, ζ) ∈ V' a := by
      intro a
      have hK_cpt : IsCompact (closedBall (0 : ℂ) (11 / 10)) := isCompact_closedBall _ _
      let S_op : Set (Point × ℂ) :=
        {p ∈ ball (0 : Point) rH ×ˢ ball (0 : ℂ) 2 | H_q a p ∈ V' a}
      have hS_open : IsOpen S_op := by
        rw [isOpen_iff_mem_nhds]
        intro p ⟨hpD, hpV'⟩
        have hcont := ((hHSpec a).1 p hpD).continuousAt
        exact Filter.inter_mem ((isOpen_ball.prod isOpen_ball).mem_nhds hpD)
          (hcont.preimage_mem_nhds ((hV'_nbhd.1 a).1.mem_nhds hpV'))
      have hslice : {(0 : Point)} ×ˢ closedBall (0 : ℂ) (11 / 10) ⊆ S_op := by
        rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
        have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
        subst hx0
        have hζ' : ‖ζ‖ ≤ 11 / 10 := by simpa using hζ
        have hin := hEllQ_in 0 a ζ h0in (by linarith)
        have hz0 := (hH0_spec a ζ (mem_ball_zero_iff.mpr (by linarith))).1
        refine ⟨⟨mem_ball_self (hr_pos.trans hr_rH), mem_ball_zero_iff.mpr (by linarith)⟩, hin.1, ?_⟩
        rw [hz0]; simp [hδ_pos]; linarith
      obtain ⟨U_x, _, hUx_open, _, h0Ux, hKVx, hprod_sub⟩ :=
        generalized_tube_lemma isCompact_singleton hK_cpt hS_open hslice
      exact Filter.mem_of_superset (hUx_open.mem_nhds (h0Ux rfl)) fun x hx ζ hζ =>
        (hprod_sub ⟨hx, hKVx (by simpa using hζ)⟩).2
    have hl2_nhds : {x : Point | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r} ∈ 𝓝 (0 : Point) :=
      (isOpen_lt (continuous_norm.comp qbToLp2CLM.continuous) continuous_const).mem_nhds h0in
    filter_upwards [hl2_nhds, hSmall false, hSmall true] with x hx_l2 hSf hSt
    have hS : ∀ a : Bool, ∀ ζ : ℂ, ‖ζ‖ ≤ 11 / 10 → H_q a (x, ζ) ∈ V' a := fun a => by
      cases a; exact hSf; exact hSt
    refine ⟨fun a ζ => if ‖ζ‖ ≤ 11 / 10 then (a, spinMobius (B x) a ζ)
        else (!a, spinMobius (B x) (!a) ζ⁻¹), fun a ζ => ?_⟩
    by_cases hζ : ‖ζ‖ ≤ 11 / 10
    · simp only [hζ, ↓reduceIte]
      have hin := hEllQ_in x a ζ hx_l2 (by linarith)
      have hV' := hS a ζ hζ
      have hhs := hHit_same a (x, ζ) hx_l2 (mem_ball_zero_iff.mpr (by linarith)) hin.1
      exact ⟨(a, H_q a (x, ζ)), ⟨hin.2.1, hin.2.2⟩, hV', qb_atlasSame_symm hAtlas hhs⟩
    · simp only [hζ, ↓reduceIte]
      have hζ_ne : ζ ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hζ; linarith
      have hζinv : ‖ζ⁻¹‖ ≤ 11 / 10 := by
        rw [norm_inv]
        have h1 : (11 / 10 : ℝ) < ‖ζ‖ := not_le.mp hζ
        have h2 : ‖ζ‖⁻¹ < (11 / 10 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h1
        have h3 : (11 / 10 : ℝ)⁻¹ ≤ 11 / 10 := by norm_num
        linarith
      have hin := hEllQ_in x (!a) ζ⁻¹ hx_l2 (by linarith)
      have hV' := hS (!a) ζ⁻¹ hζinv
      have hhs := hHit_same (!a) (x, ζ⁻¹) hx_l2 (mem_ball_zero_iff.mpr (by linarith)) hin.1
      have hsameQ := ((hLineQ_props x hx_l2).1 a ζ (!a) ζ⁻¹).mp
        (Or.inr ⟨by cases a <;> decide, hζ_ne, rfl⟩)
      exact ⟨(!a, H_q (!a) (x, ζ⁻¹)), qb_atlasSame_trans hAtlasQ hsameQ ⟨hin.2.1, hin.2.2⟩,
        hV', qb_atlasSame_symm hAtlas hhs⟩
  have hCentral : ∀ a ζ, AtlasMapsTo O_q φ_q O φ V' f' (ℓ_q 0 a ζ) (ℓ 0 a ζ) := by
    intro a ζ
    by_cases hζ : ‖ζ‖ < 6 / 5
    · have hin := hEllQ_in 0 a ζ h0in (hζ.trans (by norm_num))
      have hz0 : H_q a (0, ζ) = ![0, 0, ζ] :=
        (hH0_spec a ζ (mem_ball_zero_iff.mpr (hζ.trans (by norm_num)))).1
      have hV' : H_q a (0, ζ) ∈ V' a := by
        refine ⟨hin.1, ?_⟩
        rw [hz0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, norm_zero]
        exact ⟨hδ_pos, hδ_pos, hζ⟩
      have hf0 : f' (a, H_q a (0, ζ)) = ℓ 0 a ζ := by
        rw [hz0]; dsimp only [f', F_inc]; rw [qb_alphaSection_zero_z2, hχ0, hB0, (hMob_id a ζ).1]
      have hpU : (ℓ 0 a ζ).2 ∈ U (ℓ 0 a ζ).1 := by
        obtain ⟨j, hj, _⟩ := hHolW a (0, ζ) ⟨mem_ball_self hr_W, Set.mem_univ _⟩
        exact (hAtlas.2.1 _ j).2 hj.self_of_nhds
      exact ⟨(a, H_q a (0, ζ)), ⟨hin.2.1, hin.2.2⟩, hV', hf0.symm ▸ qb_atlasSame_refl hAtlas hpU⟩
    · have hζ_ne : ζ ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hζ; linarith
      have hζinv : ‖ζ⁻¹‖ < 6 / 5 := by
        rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hζ_ne) (by norm_num)]; linarith
      have hin := hEllQ_in 0 (!a) ζ⁻¹ h0in (hζinv.trans (by norm_num))
      have hz0 : H_q (!a) (0, ζ⁻¹) = ![0, 0, ζ⁻¹] :=
        (hH0_spec (!a) ζ⁻¹ (mem_ball_zero_iff.mpr (hζinv.trans (by norm_num)))).1
      have hV' : H_q (!a) (0, ζ⁻¹) ∈ V' (!a) := by
        refine ⟨hin.1, ?_⟩
        rw [hz0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, norm_zero]
        exact ⟨hδ_pos, hδ_pos, hζinv⟩
      have hf0 : f' (!a, H_q (!a) (0, ζ⁻¹)) = ℓ 0 (!a) ζ⁻¹ := by
        rw [hz0]; dsimp only [f', F_inc]; rw [qb_alphaSection_zero_z2, hχ0, hB0, (hMob_id (!a) ζ⁻¹).1]
      have hsameQ := ((hLineQ_props 0 h0in).1 a ζ (!a) ζ⁻¹).mp
        (Or.inr ⟨by cases a <;> decide, hζ_ne, rfl⟩)
      have hsameW := (hAtW 0 (mem_ball_self hr_W)).1.1 a ζ (!a) ζ⁻¹
        (Or.inr ⟨by cases a <;> decide, hζ_ne, rfl⟩)
      exact ⟨(!a, H_q (!a) (0, ζ⁻¹)), qb_atlasSame_trans hAtlasQ hsameQ ⟨hin.2.1, hin.2.2⟩,
        hV', hf0.symm ▸ qb_atlasSame_symm hAtlas hsameW⟩
  exact ⟨V', V, f', f, E'_cal, s, hs_sq, hf'_formula, hE'_formula,
    hV'_nbhd, hV_nbhd, hf'_map_U, hf'_map_V', hf_map_V, hInv1, hInv2, hLines, hCentral,
    hE'_diff, hE'_trans, fun a i z hz hi => ⟨hE'_ne a i z hz hi, hAK_pres a i z hz hi, hTau_pres a i z hz hi⟩,
    hKappa_pres⟩

end ProjectiveTwistorEinsteinGerms.Cards
