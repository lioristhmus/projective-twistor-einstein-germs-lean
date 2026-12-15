module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_comparison_naturality_and_root_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_physical_scale_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_p1_line_mobius
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holo_root_near_one
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Complex.Basic

/-!
# Solution for `T_7_1_comparison_naturality_and_root_lift`

Proves:
1. Naturality of the physical scale: under any comparison `(ψ, V, V', f, f', E)` preserving lines,
   `aK`, and `τ`, pulling back the physical scale `g₂` via `ψ` satisfies `IsOrdinaryPhysicalScale`
   for Object 1, hence `pullback ψ g₂ =ᶠ[𝓝 0] g₁` by `T_7_1_physical_scale_unique`.
2. Existence and uniqueness of the root- and `κ`-calibrated bundle isomorphism `f_L` (`E`):
   along `ℓ₁ 0`, the ratio `Q = aK₂ · det(Df) / aK₁` equals `(κ₁ / κ₂)^4`; local 4th roots via
   `T_7_1_holo_root_near_one` (`n = 4`) on a finite ball cover of compact `ℓ₁ 0` glue after
   removing the finitely many closed mismatch loci `C_{mn}` disjoint from `ℓ₁ 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-! ### Part A: Accessors, Atlas, Chain-Rule, Determinant, and Compactness Helpers -/

private lemma cr_unl_aK_diff {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ} {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (h : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ) :
    ∀ i, DifferentiableOn ℂ (aK i) (U i) ∧ ∀ y ∈ U i, aK i y ≠ 0 := by
  rcases h.1 with ⟨_, _, _, _, _, haK, _, _, _, _, _, _, _, _, _, _⟩; exact haK

private lemma cr_unl_aK_tr {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ} {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (h : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ) :
    ∀ i j, ∀ y ∈ O i j, aK j (φ i j y) * (transJac (φ i j) y).det = lam i j y ^ 4 * aK i y := by
  rcases h.1 with ⟨_, _, _, _, _, _, haKtr, _, _, _, _, _, _, _, _, _⟩; exact haKtr

private lemma cr_unl_τ_tr {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ} {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (h : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ) :
    ∀ i j, ∀ y ∈ O i j, ∀ w, τ j (φ i j y) (fderiv ℂ (φ i j) y w) = lam i j y ^ 2 * τ i y w := by
  rcases h.1 with ⟨_, _, _, _, _, _, _, _, hτtr, _, _, _, _, _, _, _⟩; exact hτtr

private lemma cr_unl_κ_diff {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ} {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (h : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ) :
    ∀ a i, DifferentiableOn ℂ (fun ζ => κ a ζ i) {ζ | AtlasInChart O (ℓ 0 a ζ) i} := by
  rcases h.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hκd, _, _, _, _⟩; exact hκd

private lemma cr_unl_κ_tr {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ} {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (h : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ) :
    ∀ a ζ i j, AtlasInChart O (ℓ 0 a ζ) i → AtlasInChart O (ℓ 0 a ζ) j →
      κ a ζ j = (lam i j (atlasCoord φ (ℓ 0 a ζ) i))⁻¹ * κ a ζ i := by
  rcases h.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hκt, _, _, _⟩; exact hκt

private lemma cr_unl_κ_twist {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ} {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (h : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ) :
    ∀ (ζ : ℂ) i, ζ ≠ 0 → AtlasInChart O (ℓ 0 false ζ) i → AtlasInChart O (ℓ 0 true ζ⁻¹) i →
      κ false ζ i = ζ * κ true ζ⁻¹ i := by
  rcases h.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hκtw, _, _⟩; exact hκtw

private lemma cr_unl_κ_ne {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ} {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (h : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ) :
    ∀ a ζ i, AtlasInChart O (ℓ 0 a ζ) i → κ a ζ i ≠ 0 := by
  rcases h.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hκne, _⟩; exact hκne

private lemma cr_atlasSame_refl {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma cr_atlasSame_symm {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2, hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1]⟩

private lemma cr_atlasSame_trans {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q r : ι × (Fin 3 → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  exact ⟨h1.1, by rw [← h1.2, hpq.2, hqr.2]⟩

private lemma cr_atlasSame_inChart {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)} {k : ι}
    (hpq : AtlasSame O φ p q) (hpk : AtlasInChart O p k) :
    AtlasInChart O q k ∧ atlasCoord φ q k = atlasCoord φ p k := by
  have hqp := cr_atlasSame_symm hA hpq
  have htr := hA.2.2.2.2.2.2.1 q.1 p.1 k q.2 hqp.1 (hqp.2.symm ▸ hpk)
  exact ⟨htr.1, by unfold atlasCoord; rw [← htr.2, hqp.2]⟩

private lemma cr_atlasCoord_mem_O {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {p : ι × (Fin 3 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 := hA.2.2.2.2.1 p.1 i hi
  have h2 := hA.2.2.2.2.2.1 p.1 i p.2 hi
  have h3 := hA.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 (h2.symm ▸ hj)
  exact ⟨h3.1, by unfold atlasCoord; rw [← h3.2, h2]⟩

private lemma cr_lam_ne_zero {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hLB : IsHoloLineBundle U O φ lam)
    {i j : ι} {y : Fin 3 → ℂ} (hy : y ∈ O i j) : lam i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hA.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hA.2.1 i j).2 hy)] at h1
  exact right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)

private lemma cr_isOpen_and_diffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {D : Set E} {f : E → ι × (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) (hD_open : IsOpen D) (hf : IsAtlasHolOn O φ D f) (i : ι) :
    IsOpen {p : E | p ∈ D ∧ AtlasInChart O (f p) i} ∧
    DifferentiableOn ℂ (fun p : E => atlasCoord φ (f p) i)
      {p : E | p ∈ D ∧ AtlasInChart O (f p) i} := by
  have hloc : ∀ p ∈ {p : E | p ∈ D ∧ AtlasInChart O (f p) i},
      ∃ V ∈ 𝓝 p, V ⊆ {q : E | q ∈ D ∧ AtlasInChart O (f q) i} ∧
        DifferentiableAt ℂ (fun q : E => atlasCoord φ (f q) i) p := by
    intro p ⟨hpD, hpi⟩
    obtain ⟨j, hj_ev, hj_diff⟩ := hf p hpD
    have hpj : AtlasInChart O (f p) j := hj_ev.self_of_nhds
    have hOji : atlasCoord φ (f p) j ∈ O j i := (cr_atlasCoord_mem_O hA hpj hpi).1
    have hV_mem : {q : E | q ∈ D ∧ AtlasInChart O (f q) j ∧ atlasCoord φ (f q) j ∈ O j i} ∈ 𝓝 p :=
      Filter.inter_mem (hD_open.mem_nhds hpD) (Filter.inter_mem hj_ev
        (hj_diff.continuousAt.preimage_mem_nhds ((hA.2.1 j i).1.mem_nhds hOji)))
    refine ⟨_, hV_mem, fun q ⟨hqD, hqj, hqO⟩ => ?_, ?_⟩
    · exact ⟨hqD, (hA.2.2.2.2.2.2.1 (f q).1 j i (f q).2 hqj hqO).1⟩
    · have hcomp : DifferentiableAt ℂ (fun q : E => φ j i (atlasCoord φ (f q) j)) p :=
        ((hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hOji)).comp p hj_diff
      refine hcomp.congr_of_eventuallyEq (Filter.mem_of_superset hV_mem fun q ⟨_, hqj, hqO⟩ => ?_)
      exact (hA.2.2.2.2.2.2.1 (f q).1 j i (f q).2 hqj hqO).2.symm
  refine ⟨isOpen_iff_mem_nhds.mpr fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨V, hV, hsub, _⟩ := hloc p hp
    exact Filter.mem_of_superset hV hsub
  · obtain ⟨_, _, _, hdiff⟩ := hloc p hp
    exact hdiff.differentiableWithinAt

private lemma cr_own_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {D : Set E} {f : E → ι × (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) (hf : IsAtlasHolOn O φ D f) {x : E} (hx : x ∈ D) :
    AtlasInChart O (f x) (f x).1 := by
  obtain ⟨j, hj, _⟩ := hf x hx
  have hU : (f x).2 ∈ U (f x).1 := (hA.2.1 _ j).2 hj.self_of_nhds
  show (f x).2 ∈ O (f x).1 (f x).1
  rwa [(hA.2.2.1 _).1]

private lemma cr_atlasIn_of_same {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 3 → ℂ)} (hA : IsHoloAtlas 3 U O φ) {p q : ι × (Fin 3 → ℂ)}
    (hpq : AtlasSame O φ p q) (hq : AtlasIn O φ V q) : AtlasIn O φ V p := by
  obtain ⟨r, hqr, hrV⟩ := hq
  exact ⟨r, cr_atlasSame_trans hA hpq hqr, hrV⟩

private lemma cr_atlasMapsTo_eval {ι κ' : Type} {U₁ : ι → Set (Fin 3 → ℂ)}
    {O₁ : ι → ι → Set (Fin 3 → ℂ)} {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {V : ι → Set (Fin 3 → ℂ)}
    {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)}
    (hA₁ : IsHoloAtlas 3 U₁ O₁ φ₁) (hA₂ : IsHoloAtlas 3 U₂ O₂ φ₂)
    (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f) {p p₁ : ι × (Fin 3 → ℂ)} {q : κ' × (Fin 3 → ℂ)}
    (hm : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q) (hp1 : AtlasSame O₁ φ₁ p p₁) (hV1 : p₁.2 ∈ V p₁.1) :
    AtlasSame O₂ φ₂ (f p₁) q := by
  obtain ⟨p₀, hp₀, hp₀V, hf₀⟩ := hm
  exact cr_atlasSame_trans hA₂
    (hf.1 p₁ p₀ hV1 hp₀V (cr_atlasSame_trans hA₁ (cr_atlasSame_symm hA₁ hp1) hp₀)) hf₀

private lemma cr_isOpen_map_chart {ι κ' : Type}
    {O₁ : ι → ι → Set (Fin 3 → ℂ)} {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {V : ι → Set (Fin 3 → ℂ)}
    {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)}
    (hA₂ : IsHoloAtlas 3 U₂ O₂ φ₂) (hV_open : ∀ i, IsOpen (V i))
    (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f) (i : ι) (i' : κ') :
    IsOpen {y : Fin 3 → ℂ | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'} ∧
    DifferentiableOn ℂ (fun y => atlasCoord φ₂ (f (i, y)) i')
      {y : Fin 3 → ℂ | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'} :=
  cr_isOpen_and_diffOn hA₂ (hV_open i) (fun y hy => hf.2 (i, y) hy) i'

private lemma cr_transJac_mulVec {n : ℕ} (f : (Fin n → ℂ) → (Fin n → ℂ)) (y v : Fin n → ℂ) :
    (transJac f y).mulVec v = fderiv ℂ f y v := by
  change (Matrix.toLin' (LinearMap.toMatrix' (fderiv ℂ f y).toLinearMap)) v = fderiv ℂ f y v
  rw [Matrix.toLin'_toMatrix']; rfl

private lemma cr_transJac_comp {f g : (Fin 3 → ℂ) → (Fin 3 → ℂ)} {y : Fin 3 → ℂ}
    (hf : DifferentiableAt ℂ f (g y)) (hg : DifferentiableAt ℂ g y) :
    transJac (f ∘ g) y = transJac f (g y) * transJac g y := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  change (transJac (f ∘ g) y).mulVec v = (transJac f (g y) * transJac g y).mulVec v
  rw [← Matrix.mulVec_mulVec, cr_transJac_mulVec, cr_transJac_mulVec, cr_transJac_mulVec,
    fderiv_comp y hf hg, ContinuousLinearMap.comp_apply]

private lemma cr_transJac_of_eventually_id {g : (Fin 3 → ℂ) → (Fin 3 → ℂ)} {y : Fin 3 → ℂ}
    (hev : g =ᶠ[𝓝 y] id) : transJac g y = 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  change (transJac g y).mulVec v = (1 : Matrix (Fin 3) (Fin 3) ℂ).mulVec v
  rw [cr_transJac_mulVec, hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, Matrix.one_mulVec]

private lemma cr_det_mulVec (J : Matrix (Fin 3) (Fin 3) ℂ) (v0 v1 v2 : Fin 3 → ℂ) :
    (Matrix.of ![J.mulVec v0, J.mulVec v1, J.mulVec v2]).det =
      J.det * (Matrix.of ![v0, v1, v2]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private lemma cr_det_row_shear (c t0 t1 : ℂ) (v u0 u1 : Fin 3 → ℂ) :
    (Matrix.of ![c • v, u0 + t0 • v, u1 + t1 • v]).det =
      (Matrix.of ![c • v, u0, u1]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma cr_fourth_root_eq_one {ω : ℂ} (h4 : ω ^ 4 = 1) (hclose : ‖ω - 1‖ < 1) : ω = 1 := by
  have hfac : (ω - 1) * (ω + 1) * (ω - Complex.I) * (ω + Complex.I) = 0 := by
    calc (ω - 1) * (ω + 1) * (ω - Complex.I) * (ω + Complex.I)
        = (ω ^ 2 - 1) * (ω ^ 2 - Complex.I ^ 2) := by ring
      _ = (ω ^ 2 - 1) * (ω ^ 2 + 1) := by rw [Complex.I_sq]; ring
      _ = ω ^ 4 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr h4
  rcases mul_eq_zero.mp hfac with h123 | h4'
  · rcases mul_eq_zero.mp h123 with h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact sub_eq_zero.mp h1'
      · exfalso
        have hω : ω = -1 := eq_neg_of_add_eq_zero_left h2'
        rw [hω] at hclose
        have hn : ‖(-1 : ℂ) - 1‖ = 2 := by
          have : (-1 : ℂ) - 1 = (-2 : ℂ) := by ring
          rw [this, norm_neg, Complex.norm_ofNat]
        linarith
    · exfalso
      have hω : ω = Complex.I := sub_eq_zero.mp h3'
      rw [hω] at hclose
      have hsq : ‖Complex.I - 1‖ ^ 2 = 2 := by
        rw [Complex.sq_norm]; simp [Complex.normSq_apply]; norm_num
      nlinarith [norm_nonneg (Complex.I - 1)]
  · exfalso
    have hω : ω = -Complex.I := eq_neg_of_add_eq_zero_left h4'
    rw [hω] at hclose
    have hsq : ‖-Complex.I - 1‖ ^ 2 = 2 := by
      rw [Complex.sq_norm]; simp [Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (-Complex.I - 1)]

private lemma cr_fourth_root_ge_one {ω : ℂ} (h4 : ω ^ 4 = 1) (hne : ω ≠ 1) : 1 ≤ ‖ω - 1‖ :=
  le_of_not_gt fun hlt => hne (cr_fourth_root_eq_one h4 hlt)

private lemma cr_transJac_phi_det_ne_zero {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ) {i j : ι} {y : Fin 3 → ℂ} (hy : y ∈ O i j) :
    (transJac (φ i j) y).det ≠ 0 := by
  have hφy : φ i j y ∈ O j i := hA.2.2.2.2.1 i j hy
  have hd1 : DifferentiableAt ℂ (φ i j) y := (hA.2.2.2.1 i j).differentiableAt ((hA.2.1 i j).1.mem_nhds hy)
  have hd2 : DifferentiableAt ℂ (φ j i) (φ i j y) :=
    (hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hφy)
  have hev : (φ j i ∘ φ i j) =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset ((hA.2.1 i j).1.mem_nhds hy) fun z hz => hA.2.2.2.2.2.1 i j z hz
  have hmul : transJac (φ j i) (φ i j y) * transJac (φ i j) y = 1 := by
    rw [← cr_transJac_comp hd2 hd1]
    exact cr_transJac_of_eventually_id hev
  intro h0
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
  exact zero_ne_one hd

private lemma cr_trans_f_comp_phi {ι κ' : Type} {U₁ : ι → Set (Fin 3 → ℂ)}
    {O₁ : ι → ι → Set (Fin 3 → ℂ)} {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {V : ι → Set (Fin 3 → ℂ)}
    {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)}
    (hA₁ : IsHoloAtlas 3 U₁ O₁ φ₁) (hA₂ : IsHoloAtlas 3 U₂ O₂ φ₂)
    (hV_open : ∀ i, IsOpen (V i)) (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f)
    {i₁ i₂ : ι} {i₁' i₂' : κ'} {y : Fin 3 → ℂ}
    (hyO : y ∈ O₁ i₁ i₂) (hy1 : y ∈ V i₁) (hy2 : φ₁ i₁ i₂ y ∈ V i₂)
    (hi1' : AtlasInChart O₂ (f (i₁, y)) i₁') (hi2' : AtlasInChart O₂ (f (i₂, φ₁ i₁ i₂ y)) i₂') :
    transJac (fun z => atlasCoord φ₂ (f (i₂, z)) i₂') (φ₁ i₁ i₂ y) * transJac (φ₁ i₁ i₂) y =
      transJac (φ₂ i₁' i₂') (atlasCoord φ₂ (f (i₁, y)) i₁') *
        transJac (fun z => atlasCoord φ₂ (f (i₁, z)) i₁') y := by
  have ⟨hO1_open, hO1_diff⟩ := cr_isOpen_map_chart hA₂ hV_open hf i₁ i₁'
  have ⟨hO2_open, hO2_diff⟩ := cr_isOpen_map_chart hA₂ hV_open hf i₂ i₂'
  have hφ_diff : DifferentiableAt ℂ (φ₁ i₁ i₂) y :=
    (hA₁.2.2.2.1 i₁ i₂).differentiableAt ((hA₁.2.1 i₁ i₂).1.mem_nhds hyO)
  have hf1_diff : DifferentiableAt ℂ (fun z => atlasCoord φ₂ (f (i₁, z)) i₁') y :=
    hO1_diff.differentiableAt (hO1_open.mem_nhds ⟨hy1, hi1'⟩)
  have hf2_diff : DifferentiableAt ℂ (fun z => atlasCoord φ₂ (f (i₂, z)) i₂') (φ₁ i₁ i₂ y) :=
    hO2_diff.differentiableAt (hO2_open.mem_nhds ⟨hy2, hi2'⟩)
  have hsame0 : AtlasSame O₂ φ₂ (f (i₁, y)) (f (i₂, φ₁ i₁ i₂ y)) :=
    hf.1 (i₁, y) (i₂, φ₁ i₁ i₂ y) hy1 hy2 ⟨hyO, rfl⟩
  have hi2'_at1 := (cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hsame0) hi2').1
  have hmem2 := (cr_atlasCoord_mem_O hA₂ hi1' hi2'_at1).1
  have hφ2_diff : DifferentiableAt ℂ (φ₂ i₁' i₂') (atlasCoord φ₂ (f (i₁, y)) i₁') :=
    (hA₂.2.2.2.1 i₁' i₂').differentiableAt ((hA₂.2.1 i₁' i₂').1.mem_nhds hmem2)
  have hev : ((fun z => atlasCoord φ₂ (f (i₂, z)) i₂') ∘ φ₁ i₁ i₂) =ᶠ[𝓝 y]
      (φ₂ i₁' i₂' ∘ fun z => atlasCoord φ₂ (f (i₁, z)) i₁') := by
    filter_upwards [(hA₁.2.1 i₁ i₂).1.mem_nhds hyO,
      hO1_open.mem_nhds ⟨hy1, hi1'⟩,
      hφ_diff.continuousAt.preimage_mem_nhds (hO2_open.mem_nhds ⟨hy2, hi2'⟩)] with z hzO hz1 hz2
    have hs : AtlasSame O₂ φ₂ (f (i₁, z)) (f (i₂, φ₁ i₁ i₂ z)) :=
      hf.1 (i₁, z) (i₂, φ₁ i₁ i₂ z) hz1.1 hz2.1 ⟨hzO, rfl⟩
    have h1 := cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hs) hz2.2
    exact h1.2.symm.trans (cr_atlasCoord_mem_O hA₂ hz1.2 h1.1).2.symm
  rw [← cr_transJac_comp (f := fun z => atlasCoord φ₂ (f (i₂, z)) i₂') (g := φ₁ i₁ i₂) hf2_diff hφ_diff,
    ← cr_transJac_comp (f := φ₂ i₁' i₂') (g := fun z => atlasCoord φ₂ (f (i₁, z)) i₁') hφ2_diff hf1_diff]
  unfold transJac; exact congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => LinearMap.toMatrix' L.toLinearMap)
    hev.fderiv_eq

private lemma cr_f_inv_jac {ι κ' : Type} {U₁ : ι → Set (Fin 3 → ℂ)}
    {O₁ : ι → ι → Set (Fin 3 → ℂ)} {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 3 → ℂ)} {V' : κ' → Set (Fin 3 → ℂ)}
    {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)} {f' : κ' × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)}
    (hA₁ : IsHoloAtlas 3 U₁ O₁ φ₁) (hA₂ : IsHoloAtlas 3 U₂ O₂ φ₂)
    (hV_open : ∀ i, IsOpen (V i)) (hV'_open : ∀ i', IsOpen (V' i'))
    (hV_sub : ∀ i, V i ⊆ U₁ i) (hV'_sub : ∀ i', V' i' ⊆ U₂ i')
    (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f) (hf' : IsAtlasMapOn O₂ φ₂ O₁ φ₁ V' f')
    (hff' : ∀ p q, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q → AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p)
    {i : ι} {i' : κ'} {y : Fin 3 → ℂ} (hyV : y ∈ V i)
    (hi' : AtlasInChart O₂ (f (i, y)) i') (hzV' : atlasCoord φ₂ (f (i, y)) i' ∈ V' i') :
    AtlasInChart O₁ (f' (i', atlasCoord φ₂ (f (i, y)) i')) i ∧
    atlasCoord φ₁ (f' (i', atlasCoord φ₂ (f (i, y)) i')) i = y ∧
    transJac (fun z => atlasCoord φ₁ (f' (i', z)) i) (atlasCoord φ₂ (f (i, y)) i') *
      transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y = 1 := by
  have hm_at : ∀ y' ∈ V i, AtlasInChart O₂ (f (i, y')) i' →
      atlasCoord φ₂ (f (i, y')) i' ∈ V' i' →
      AtlasSame O₁ φ₁ (f' (i', atlasCoord φ₂ (f (i, y')) i')) (i, y') := by
    intro y' hy' hi'y hz'
    have hm1 : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (i, y') (i', atlasCoord φ₂ (f (i, y')) i') :=
      ⟨(i, y'), cr_atlasSame_refl hA₁ (hV_sub i hy'), hy', ⟨hi'y, rfl⟩⟩
    have hm2 := hff' _ _ hm1
    exact cr_atlasMapsTo_eval hA₂ hA₁ hf' hm2 (cr_atlasSame_refl hA₂ (hV'_sub i' hz')) hz'
  have hs0 := hm_at y hyV hi' hzV'
  have ⟨hO1_open, hO1_diff⟩ := cr_isOpen_map_chart hA₂ hV_open hf i i'
  have ⟨hO2_open, hO2_diff⟩ := cr_isOpen_map_chart hA₁ hV'_open hf' i' i
  have hf_diff : DifferentiableAt ℂ (fun y' => atlasCoord φ₂ (f (i, y')) i') y :=
    hO1_diff.differentiableAt (hO1_open.mem_nhds ⟨hyV, hi'⟩)
  have hf'_diff : DifferentiableAt ℂ (fun z => atlasCoord φ₁ (f' (i', z)) i) (atlasCoord φ₂ (f (i, y)) i') :=
    hO2_diff.differentiableAt (hO2_open.mem_nhds ⟨hzV', hs0.1⟩)
  refine ⟨hs0.1, hs0.2, ?_⟩
  have hev : ((fun z => atlasCoord φ₁ (f' (i', z)) i) ∘ fun y' => atlasCoord φ₂ (f (i, y')) i') =ᶠ[𝓝 y] id := by
    filter_upwards [hO1_open.mem_nhds ⟨hyV, hi'⟩,
      hf_diff.continuousAt.preimage_mem_nhds ((hV'_open i').mem_nhds hzV')] with y' hy' hz'
    exact (hm_at y' hy'.1 hy'.2 hz').2
  rw [← cr_transJac_comp (f := fun z => atlasCoord φ₁ (f' (i', z)) i)
    (g := fun y' => atlasCoord φ₂ (f (i, y')) i') hf'_diff hf_diff]
  exact cr_transJac_of_eventually_id hev

private lemma cr_f_det_ne_zero {ι κ' : Type} {U₁ : ι → Set (Fin 3 → ℂ)}
    {O₁ : ι → ι → Set (Fin 3 → ℂ)} {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {V : ι → Set (Fin 3 → ℂ)} {V' : κ' → Set (Fin 3 → ℂ)}
    {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)} {f' : κ' × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)}
    (hA₁ : IsHoloAtlas 3 U₁ O₁ φ₁) (hA₂ : IsHoloAtlas 3 U₂ O₂ φ₂)
    (hV_open : ∀ i, IsOpen (V i)) (hV'_open : ∀ i', IsOpen (V' i'))
    (hV_sub : ∀ i, V i ⊆ U₁ i) (hV'_sub : ∀ i', V' i' ⊆ U₂ i')
    (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f) (hf' : IsAtlasMapOn O₂ φ₂ O₁ φ₁ V' f')
    (hff' : ∀ p q, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q → AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p)
    {i : ι} {i' : κ'} {y : Fin 3 → ℂ} (hyV : y ∈ V i)
    (hi' : AtlasInChart O₂ (f (i, y)) i') (hV'in : AtlasIn O₂ φ₂ V' (f (i, y))) :
    (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det ≠ 0 := by
  obtain ⟨⟨j', w'⟩, hsame, hwV'⟩ := hV'in
  have hj' : AtlasInChart O₂ (f (i, y)) j' := hsame.1
  have hcoord : atlasCoord φ₂ (f (i, y)) j' = w' := hsame.2
  have hinv := (cr_f_inv_jac hA₁ hA₂ hV_open hV'_open hV_sub hV'_sub hf hf' hff'
    hyV hj' (by rw [hcoord]; exact hwV')).2.2
  have hdet_j' : (transJac (fun y' => atlasCoord φ₂ (f (i, y')) j') y).det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hinv
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hφ_self : φ₁ i i y = y := (hA₁.2.2.1 i).2 y (hV_sub i hyV)
  have hcomp := cr_trans_f_comp_phi hA₁ hA₂ hV_open hf
    ((hA₁.2.2.1 i).1.symm ▸ hV_sub i hyV) hyV (by rw [hφ_self]; exact hyV) hj'
    (by rw [hφ_self]; exact hi')
  have hφid : transJac (φ₁ i i) y = 1 := cr_transJac_of_eventually_id
    (Filter.mem_of_superset ((hA₁.1 i).mem_nhds (hV_sub i hyV)) fun z hz => (hA₁.2.2.1 i).2 z hz)
  rw [hφ_self, hφid, Matrix.mul_one] at hcomp
  rw [hcomp, Matrix.det_mul]
  exact mul_ne_zero (cr_transJac_phi_det_ne_zero hA₂ (cr_atlasCoord_mem_O hA₂ hj' hi').1) hdet_j'

private lemma cr_compact_tube_ball {K : Set ℂ} {P : MPt → ℂ → Prop}
    (hK : IsCompact K)
    (hloc : ∀ ζ₀ ∈ K, ∃ (rx : ℝ) (_ : 0 < rx) (rζ : ℝ) (_ : 0 < rζ),
      ∀ x ∈ Metric.ball (0 : MPt) rx, ∀ ζ ∈ Metric.ball ζ₀ rζ, P x ζ) :
    ∃ ρ > 0, ∀ x ∈ Metric.ball (0 : MPt) ρ, ∀ ζ ∈ K, P x ζ := by
  classical
  have hloc' : ∀ ζ₀ : ℂ, ∃ (rx rζ : ℝ), 0 < rx ∧ 0 < rζ ∧
      (ζ₀ ∈ K → ∀ x ∈ Metric.ball (0 : MPt) rx, ∀ ζ ∈ Metric.ball ζ₀ rζ, P x ζ) := by
    intro ζ₀
    by_cases h : ζ₀ ∈ K
    · obtain ⟨rx, hrx, rζ, hrζ, hP⟩ := hloc ζ₀ h
      exact ⟨rx, rζ, hrx, hrζ, fun _ => hP⟩
    · exact ⟨1, 1, one_pos, one_pos, fun h' => (h h').elim⟩
  choose rx rζ hrx hrζ hP using hloc'
  have hcov : K ⊆ ⋃ ζ₀ ∈ K, Metric.ball ζ₀ (rζ ζ₀) :=
    fun ζ hζ => Set.mem_iUnion₂.mpr ⟨ζ, hζ, Metric.mem_ball_self (hrζ ζ)⟩
  obtain ⟨t_set, ht_sub, ht_fin, ht_cov⟩ :=
    hK.elim_finite_subcover_image (fun ζ _ => Metric.isOpen_ball) hcov
  let t : Finset ℂ := ht_fin.toFinset
  by_cases ht_empty : t = ∅
  · refine ⟨1, one_pos, fun _ _ ζ hζ => ?_⟩
    obtain ⟨ζ₀, hζ₀_set, _⟩ := Set.mem_iUnion₂.mp (ht_cov hζ)
    have hmem : ζ₀ ∈ t := ht_fin.mem_toFinset.mpr hζ₀_set
    rw [ht_empty] at hmem
    exact (Finset.notMem_empty ζ₀ hmem).elim
  · have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht_empty
    let S : Finset ℝ := t.image rx
    have hSne : S.Nonempty := hne.image _
    refine ⟨S.min' hSne, ?_, fun x hx ζ hζ => ?_⟩
    · show 0 < S.min' hSne
      rw [Finset.lt_min'_iff]; intro r hr
      rcases Finset.mem_image.mp hr with ⟨ζ₀, _, rfl⟩
      exact hrx ζ₀
    · obtain ⟨ζ₀, hζ₀_set, hζ_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hζ)
      have hζ₀_t : ζ₀ ∈ t := ht_fin.mem_toFinset.mpr hζ₀_set
      have hle : S.min' hSne ≤ rx ζ₀ := Finset.min'_le S _ (Finset.mem_image_of_mem rx hζ₀_t)
      exact hP ζ₀ (ht_sub hζ₀_set) x (Metric.ball_subset_ball hle hx) ζ hζ_ball

private lemma cr_lines_eventually_in_nbhd {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {V : ι → Set (Fin 3 → ℂ)}
    (hA : IsHoloAtlas 3 U O φ)
    (hℓ_nhds : ∃ W ∈ 𝓝 (0 : MPt), ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2))
    (hemb_ev : ∀ᶠ x in 𝓝 (0 : MPt), IsLineEmbedding O φ (ℓ x))
    (hV : IsAtlasNbhd U O φ V {p | ∃ a ζ, p = ℓ 0 a ζ}) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a ζ, AtlasIn O φ V (ℓ x a ζ) := by
  obtain ⟨W₀, hW₀_mem, hℓ_hol₀⟩ := hℓ_nhds
  obtain ⟨W, hW_sub, hW_open, h0W⟩ := mem_nhds_iff.mp hW₀_mem
  have hℓ_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ p.1 a p.2) :=
    fun a p hp => hℓ_hol₀ a p ⟨hW_sub hp.1, hp.2⟩
  have htube : ∀ a : Bool, ∃ ρ > 0, ∀ x ∈ Metric.ball (0 : MPt) ρ,
      ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, AtlasIn O φ V (ℓ x a ζ) := by
    intro a
    refine cr_compact_tube_ball (isCompact_closedBall (0 : ℂ) 1) fun ζ₀ _ => ?_
    obtain ⟨⟨i₀, y₀⟩, hsame0, hy₀V⟩ := hV.2 (ℓ 0 a ζ₀) ⟨a, ζ₀, rfl⟩
    have hcoord0 : atlasCoord φ (ℓ 0 a ζ₀) i₀ = y₀ := hsame0.2
    have ⟨hS_open, hS_diff⟩ := cr_isOpen_and_diffOn hA (hW_open.prod isOpen_univ) (hℓ_hol a) i₀
    have hp0 : ((0 : MPt), ζ₀) ∈ {p : MPt × ℂ | p ∈ W ×ˢ Set.univ ∧ AtlasInChart O (ℓ p.1 a p.2) i₀} :=
      ⟨⟨h0W, Set.mem_univ _⟩, hsame0.1⟩
    have hcont : ContinuousAt (fun p : MPt × ℂ => atlasCoord φ (ℓ p.1 a p.2) i₀) (0, ζ₀) :=
      hS_diff.continuousOn.continuousAt (hS_open.mem_nhds hp0)
    have hev : ∀ᶠ p : MPt × ℂ in 𝓝 ((0 : MPt), ζ₀),
        AtlasInChart O (ℓ p.1 a p.2) i₀ ∧ atlasCoord φ (ℓ p.1 a p.2) i₀ ∈ V i₀ :=
      Filter.inter_mem (Filter.mem_of_superset (hS_open.mem_nhds hp0) fun _ h => h.2)
        (hcont.preimage_mem_nhds ((hV.1 i₀).1.mem_nhds (by rw [hcoord0]; exact hy₀V)))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hev
    refine ⟨r, hr_pos, r, hr_pos, fun x hx ζ hζ => ?_⟩
    have hp : (x, ζ) ∈ Metric.ball ((0 : MPt), ζ₀) r := by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hζ)
    have ⟨hin, hVmem⟩ := hr_sub hp
    exact ⟨(i₀, atlasCoord φ (ℓ x a ζ) i₀), ⟨hin, rfl⟩, hVmem⟩
  obtain ⟨ρf, hρf_pos, hρf⟩ := htube false
  obtain ⟨ρt, hρt_pos, hρt⟩ := htube true
  filter_upwards [Metric.ball_mem_nhds (0 : MPt) (lt_min hρf_pos hρt_pos), hemb_ev] with x hx hemb
  intro a ζ
  have hxf : x ∈ Metric.ball (0 : MPt) ρf := Metric.ball_subset_ball (min_le_left _ _) hx
  have hxt : x ∈ Metric.ball (0 : MPt) ρt := Metric.ball_subset_ball (min_le_right _ _) hx
  by_cases hnorm : ‖ζ‖ ≤ 1
  · cases a
    · exact hρf x hxf ζ (mem_closedBall_zero_iff.mpr hnorm)
    · exact hρt x hxt ζ (mem_closedBall_zero_iff.mpr hnorm)
  · have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
    have hinv : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hnorm)
    cases a
    · exact cr_atlasIn_of_same hA (hemb.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩))
        (hρt x hxt ζ⁻¹ (mem_closedBall_zero_iff.mpr hinv))
    · exact cr_atlasIn_of_same hA (hemb.1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩))
        (hρf x hxf ζ⁻¹ (mem_closedBall_zero_iff.mpr hinv))

private lemma cr_an_fin3 (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {S : Set E} {f : E → Fin 3 → ℂ} (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) :
    AnalyticOnNhd ℂ f S := by
  intro x hx
  refine AnalyticAt.pi fun c => ?_
  exact hOsg E S (fun y => f y c) hS
    (fun y hy => ((ContinuousLinearMap.proj c : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt y
      (hf y hy))) x hx

private lemma cr_det_transJac_diffOn (hOsg : T_holo_osgood)
    {S : Set (Fin 3 → ℂ)} {g : (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hS : IsOpen S) (hg : DifferentiableOn ℂ g S) :
    DifferentiableOn ℂ (fun y => (transJac g y).det) S := by
  intro y hy
  have han : AnalyticAt ℂ g y := cr_an_fin3 hOsg hS hg y hy
  have hfd : DifferentiableAt ℂ (fun z => fderiv ℂ g z) y := han.fderiv.differentiableAt
  have hent : ∀ a b : Fin 3, DifferentiableAt ℂ (fun z => transJac g z a b) y := fun a b => by
    let eb : Fin 3 → ℂ := Pi.single b (1 : ℂ)
    have h1 : DifferentiableAt ℂ (fun z => fderiv ℂ g z eb) y :=
      hfd.clm_apply (differentiableAt_const eb)
    have h2 : DifferentiableAt ℂ (fun z => (fderiv ℂ g z eb) a) y :=
      (ContinuousLinearMap.proj a : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp y h1
    have heq : (fun z => transJac g z a b) = fun z => (fderiv ℂ g z eb) a := by
      funext z
      have hmv := cr_transJac_mulVec g z eb
      have hval := congrFun hmv a
      simpa [eb, Matrix.mulVec, dotProduct, Pi.single_apply] using hval
    rwa [heq]
  have hdet : DifferentiableAt ℂ (fun z => (transJac g z).det) y := by
    simp_rw [Matrix.det_fin_three]
    exact (((((((hent 0 0).fun_mul (hent 1 1)).fun_mul (hent 2 2)).fun_sub
      (((hent 0 0).fun_mul (hent 1 2)).fun_mul (hent 2 1))).fun_sub
      (((hent 0 1).fun_mul (hent 1 0)).fun_mul (hent 2 2))).fun_add
      (((hent 0 1).fun_mul (hent 1 2)).fun_mul (hent 2 0))).fun_add
      (((hent 0 2).fun_mul (hent 1 0)).fun_mul (hent 2 1))).fun_sub
      (((hent 0 2).fun_mul (hent 1 1)).fun_mul (hent 2 0))
  exact hdet.differentiableWithinAt

private lemma cr_p1_normalize (b : Bool) (w : ℂ) :
    ∃ (b' : Bool) (w' : ℂ), w' ∈ Metric.closedBall (0 : ℂ) 1 ∧ P1Same b w b' w' := by
  by_cases h : ‖w‖ ≤ 1
  · exact ⟨b, w, mem_closedBall_zero_iff.mpr h, Or.inl ⟨rfl, rfl⟩⟩
  · have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at h; linarith
    refine ⟨!b, w⁻¹, mem_closedBall_zero_iff.mpr ?_, Or.inr ⟨by cases b <;> decide, hw0, rfl⟩⟩
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge h)

private lemma cr_p1_subseq {b : ℕ → Bool} {w : ℕ → ℂ}
    (hw : ∀ n, w n ∈ Metric.closedBall (0 : ℂ) 1) :
    ∃ (bstar : Bool) (wstar : ℂ) (ns : ℕ → ℕ),
      StrictMono ns ∧ (∀ k, b (ns k) = bstar) ∧
      Tendsto (fun k => w (ns k)) atTop (𝓝 wstar) := by
  have hinf : (∃ᶠ n in atTop, b n = false) ∨ (∃ᶠ n in atTop, b n = true) := by
    by_contra h
    push Not at h
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h.1
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h.2
    have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
    have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
    cases hb : b (max N₁ N₂) <;> simp_all
  rcases hinf with hf | ht
  · obtain ⟨φ₁, hφ₁_mono, hφ₁_eq⟩ := Filter.extraction_of_frequently_atTop hf
    obtain ⟨wstar, _, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (fun k => hw (φ₁ k))
    exact ⟨false, wstar, φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, fun k => hφ₁_eq (φ₂ k), hφ₂_lim⟩
  · obtain ⟨φ₁, hφ₁_mono, hφ₁_eq⟩ := Filter.extraction_of_frequently_atTop ht
    obtain ⟨wstar, _, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (fun k => hw (φ₁ k))
    exact ⟨true, wstar, φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, fun k => hφ₁_eq (φ₂ k), hφ₂_lim⟩

/-! ### Part B: Naturality of the Physical Scale under Comparisons -/

private theorem cr_pullback_is_physical_scale
    (hOsg : T_holo_osgood) (hMob : T_7_1_p1_line_mobius)
    {ι κ' : Type}
    {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
    {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
    {τ₁ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → ι → ℂ}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
    {τ₂ : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → κ' → ℂ}
    {g₂ : MetricField}
    {ψ : MPt → MPt} {V : ι → Set (Fin 3 → ℂ)} {V' : κ' → Set (Fin 3 → ℂ)}
    {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)} {f' : κ' × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)}
    {E_L : ι → κ' → (Fin 3 → ℂ) → ℂ}
    (hUnl₁ : IsOrdinaryUnlabeled U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁)
    (hUnl₂ : IsOrdinaryUnlabeled U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂)
    (hg₂ : IsOrdinaryPhysicalScale O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ g₂)
    (hψ_an : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0) (hDψ0 : HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0)
    (hV : IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a ζ, p = ℓ₁ 0 a ζ})
    (hV' : IsAtlasNbhd U₂ O₂ φ₂ V' {q | ∃ a ζ, q = ℓ₂ 0 a ζ})
    (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f) (hf' : IsAtlasMapOn O₂ φ₂ O₁ φ₁ V' f')
    (hff' : ∀ p q, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q → AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p)
    (hf'f : ∀ p q, AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p → AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q)
    (hlines : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
      AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ x a ζ) (ℓ₂ (ψ x) (r a ζ).1 (r a ζ).2))
    (hE_diff : ∀ (i : ι) (i' : κ'), DifferentiableOn ℂ (fun y => E_L i i' y)
      {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'})
    (hE_tr : ∀ (i i₂ : ι) (i' i₂' : κ') (y y₂ : Fin 3 → ℂ), y ∈ V i → y₂ ∈ V i₂ →
      AtlasSame O₁ φ₁ (i, y) (i₂, y₂) → AtlasInChart O₂ (f (i, y)) i' →
      AtlasInChart O₂ (f (i₂, y₂)) i₂' →
      E_L i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E_L i i' y)
    (hE_cal : ∀ (i : ι) (i' : κ') (y : Fin 3 → ℂ), y ∈ V i → AtlasInChart O₂ (f (i, y)) i' →
      E_L i i' y ≠ 0 ∧
      aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
          (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det =
        E_L i i' y ^ 4 * aK₁ i y ∧
      ∀ w, τ₂ i' (atlasCoord φ₂ (f (i, y)) i')
          (fderiv ℂ (fun y' => atlasCoord φ₂ (f (i, y')) i') y w) = E_L i i' y ^ 2 * τ₁ i y w) :
    IsOrdinaryPhysicalScale O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ (ActualNonlinearMetricPullback.pullback ψ g₂) := by
  classical
  have hA₁ : IsHoloAtlas 3 U₁ O₁ φ₁ := hUnl₁.1.1
  have hLB₁ : IsHoloLineBundle U₁ O₁ φ₁ lam₁ := hUnl₁.1.2.1
  have hℓ₁_nhds := hUnl₁.1.2.2.1
  have hℓ₁_emb_ev : ∀ᶠ x in 𝓝 (0 : MPt), IsLineEmbedding O₁ φ₁ (ℓ₁ x) :=
    hUnl₁.1.2.2.2.1.mono fun _ h => h.1
  have haK₁_tr := cr_unl_aK_tr hUnl₁
  have hτ₁_tr := cr_unl_τ_tr hUnl₁
  have hA₂ : IsHoloAtlas 3 U₂ O₂ φ₂ := hUnl₂.1.1
  have hLB₂ : IsHoloLineBundle U₂ O₂ φ₂ lam₂ := hUnl₂.1.2.1
  have hℓ₂_nhds := hUnl₂.1.2.2.1
  have hℓ₂_emb_ev : ∀ᶠ x in 𝓝 (0 : MPt), IsLineEmbedding O₂ φ₂ (ℓ₂ x) :=
    hUnl₂.1.2.2.2.1.mono fun _ h => h.1
  refine ⟨ActualNonlinearMetricPullback.pullback_analytic ψ hψ_an g₂ 0 hψ0 hg₂.1, ?_⟩
  have hψ_tend : Tendsto ψ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hψ0] using hψ_an.continuousAt.tendsto
  have hℓ₁_V_ev := cr_lines_eventually_in_nbhd hA₁ hℓ₁_nhds hℓ₁_emb_ev hV
  have hℓ₂_V'_ev := cr_lines_eventually_in_nbhd hA₂ hℓ₂_nhds hℓ₂_emb_ev hV'
  obtain ⟨W₁_0, hW₁_mem, hℓ₁_hol0⟩ := hℓ₁_nhds
  obtain ⟨W₂_0, hW₂_mem, hℓ₂_hol0⟩ := hℓ₂_nhds
  have hJ0 : ActualNonlinearMetricPullback.jacobian ψ 0 = 1 := by
    unfold ActualNonlinearMetricPullback.jacobian
    rw [hDψ0.fderiv, ContinuousLinearMap.coe_id, LinearMap.toMatrix'_id]
  have hJ_an : ∀ a b, AnalyticAt ℂ (fun x => ActualNonlinearMetricPullback.jacobian ψ x a b) 0 :=
    fun a b => ActualNonlinearMetricPullback.jacobian_analytic ψ hψ_an a b
  have hJ_det_ev : ∀ᶠ x in 𝓝 (0 : MPt), (ActualNonlinearMetricPullback.jacobian ψ x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det _ hJ_an).continuousAt.eventually_ne
      (by rw [hJ0, Matrix.det_one]; exact one_ne_zero)
  have hgood_ev : ∀ᶠ z in 𝓝 (0 : MPt),
      AnalyticAt ℂ ψ z ∧ (ActualNonlinearMetricPullback.jacobian ψ z).det ≠ 0 ∧
      z ∈ W₁_0 ∧ ψ z ∈ W₂_0 ∧
      IsLineEmbedding O₁ φ₁ (ℓ₁ z) ∧ IsLineEmbedding O₂ φ₂ (ℓ₂ (ψ z)) ∧
      (∀ a ζ, AtlasIn O₁ φ₁ V (ℓ₁ z a ζ)) ∧
      (∀ a ζ, AtlasIn O₂ φ₂ V' (ℓ₂ (ψ z) a ζ)) ∧
      (∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
        AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ z a ζ) (ℓ₂ (ψ z) (r a ζ).1 (r a ζ).2)) := by
    filter_upwards [hψ_an.eventually_analyticAt, hJ_det_ev, hW₁_mem, hψ_tend.eventually hW₂_mem,
      hℓ₁_emb_ev, hψ_tend.eventually hℓ₂_emb_ev, hℓ₁_V_ev, hψ_tend.eventually hℓ₂_V'_ev, hlines]
      with z h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨U_good, hU_sub, hU_open, h0U⟩ := mem_nhds_iff.mp hgood_ev
  have hgood : ∀ z ∈ U_good, _ := fun z hz => hU_sub hz
  have hsurj_line : ∀ z ∈ U_good, ∀ b w, ∃ a ζ,
      AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' (ℓ₂ (ψ z) b w) (ℓ₁ z a ζ) := by
    intro z hz
    have hgz := hgood z hz
    let repV : ι × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ) :=
      fun p => if h : AtlasIn O₁ φ₁ V p then Classical.choose h else p
    have hrepV : ∀ p, AtlasIn O₁ φ₁ V p →
        AtlasSame O₁ φ₁ p (repV p) ∧ (repV p).2 ∈ V (repV p).1 := fun p hp => by
      dsimp only [repV]; split_ifs
      exact Classical.choose_spec hp
    let σ₂ : Bool → ℂ → κ' × (Fin 3 → ℂ) := fun a ζ => f (repV (ℓ₁ z a ζ))
    have hσ2_hol : ∀ a, IsAtlasHolOn O₂ φ₂ Set.univ (σ₂ a) := by
      intro a ζ₀ _
      obtain ⟨⟨i₀, y₀⟩, hs0, hy0V⟩ := hgz.2.2.2.2.2.2.1 a ζ₀
      have hcoord0 : atlasCoord φ₁ (ℓ₁ z a ζ₀) i₀ = y₀ := hs0.2
      obtain ⟨j', hj'_ev, hj'_diff⟩ := hf.2 (i₀, y₀) hy0V
      have hℓ1_z : IsAtlasHolOn O₁ φ₁ Set.univ (ℓ₁ z a) := fun ζ _ => by
        obtain ⟨j, hj, hjd⟩ := hℓ₁_hol0 a (z, ζ) ⟨hgz.2.2.1, Set.mem_univ _⟩
        have hc : DifferentiableAt ℂ (fun w : ℂ => (z, w)) ζ :=
          (differentiableAt_const z).prodMk differentiableAt_id
        exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp ζ hc⟩
      have ⟨hSi_open, hSi_diff⟩ := cr_isOpen_and_diffOn hA₁ isOpen_univ hℓ1_z i₀
      have hζ0_in : AtlasInChart O₁ (ℓ₁ z a ζ₀) i₀ := hs0.1
      have hcont : ContinuousAt (fun ζ => atlasCoord φ₁ (ℓ₁ z a ζ) i₀) ζ₀ :=
        hSi_diff.continuousOn.continuousAt (hSi_open.mem_nhds ⟨trivial, hζ0_in⟩)
      have hev_y : ∀ᶠ ζ in 𝓝 ζ₀, AtlasInChart O₁ (ℓ₁ z a ζ) i₀ ∧
          atlasCoord φ₁ (ℓ₁ z a ζ) i₀ ∈ V i₀ ∧
          AtlasInChart O₂ (f (i₀, atlasCoord φ₁ (ℓ₁ z a ζ) i₀)) j' := by
        filter_upwards [Filter.mem_of_superset (hSi_open.mem_nhds ⟨trivial, hζ0_in⟩) fun _ h => h.2,
          hcont.preimage_mem_nhds ((hV.1 i₀).1.mem_nhds (by rw [hcoord0]; exact hy0V)),
          hcont.tendsto.eventually (by rw [hcoord0]; exact hj'_ev : ∀ᶠ y in 𝓝 (atlasCoord φ₁ (ℓ₁ z a ζ₀) i₀),
            AtlasInChart O₂ (f (i₀, y)) j')] with ζ h1 h2 h3
        exact ⟨h1, h2, h3⟩
      have hev_same : ∀ᶠ ζ in 𝓝 ζ₀,
          AtlasSame O₂ φ₂ (σ₂ a ζ) (f (i₀, atlasCoord φ₁ (ℓ₁ z a ζ) i₀)) := by
        filter_upwards [hev_y] with ζ ⟨h1, h2, _⟩
        have ⟨hsr, hrV⟩ := hrepV (ℓ₁ z a ζ) (hgz.2.2.2.2.2.2.1 a ζ)
        exact hf.1 (repV (ℓ₁ z a ζ)) (i₀, atlasCoord φ₁ (ℓ₁ z a ζ) i₀) hrV h2
          (cr_atlasSame_trans hA₁ (cr_atlasSame_symm hA₁ hsr) ⟨h1, rfl⟩)
      refine ⟨j', ?_, ?_⟩
      · filter_upwards [hev_y, hev_same] with ζ ⟨_, _, h3⟩ hs
        exact (cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hs) h3).1
      · have hcomp : DifferentiableAt ℂ
            ((fun y => atlasCoord φ₂ (f (i₀, y)) j') ∘ (fun ζ => atlasCoord φ₁ (ℓ₁ z a ζ) i₀)) ζ₀ :=
          (by rw [hcoord0]; exact hj'_diff : DifferentiableAt ℂ (fun y => atlasCoord φ₂ (f (i₀, y)) j')
            (atlasCoord φ₁ (ℓ₁ z a ζ₀) i₀)).comp ζ₀
            (hSi_diff.differentiableAt (hSi_open.mem_nhds ⟨trivial, hζ0_in⟩))
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [hev_y, hev_same] with ζ ⟨_, _, h3⟩ hs
        exact (cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hs) h3).2
    have hσ1_hol : ∀ a, IsAtlasHolOn O₂ φ₂ Set.univ (ℓ₂ (ψ z) a) := fun a ζ _ => by
      obtain ⟨j, hj, hjd⟩ := hℓ₂_hol0 a (ψ z, ζ) ⟨hgz.2.2.2.1, Set.mem_univ _⟩
      have hc : DifferentiableAt ℂ (fun w : ℂ => (ψ z, w)) ζ :=
        (differentiableAt_const (ψ z)).prodMk differentiableAt_id
      exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp ζ hc⟩
    have hσ2_img : ∀ a ζ, ∃ a' ζ', AtlasSame O₂ φ₂ (σ₂ a ζ) (ℓ₂ (ψ z) a' ζ') := by
      obtain ⟨r, hr⟩ := hgz.2.2.2.2.2.2.2.2
      intro a ζ
      have ⟨hsr, hrV⟩ := hrepV (ℓ₁ z a ζ) (hgz.2.2.2.2.2.2.1 a ζ)
      exact ⟨(r a ζ).1, (r a ζ).2, cr_atlasMapsTo_eval hA₁ hA₂ hf (hr a ζ) hsr hrV⟩
    have hσ2_emb : IsLineEmbedding O₂ φ₂ σ₂ := by
      refine ⟨?_, ?_, ?_⟩
      · intro a ζ a' ζ' hp1
        have ⟨hs1, hV1⟩ := hrepV (ℓ₁ z a ζ) (hgz.2.2.2.2.2.2.1 a ζ)
        have ⟨hs2, hV2⟩ := hrepV (ℓ₁ z a' ζ') (hgz.2.2.2.2.2.2.1 a' ζ')
        exact hf.1 _ _ hV1 hV2
          (cr_atlasSame_trans hA₁ (cr_atlasSame_symm hA₁ hs1)
            (cr_atlasSame_trans hA₁ (hgz.2.2.2.2.1.1 a ζ a' ζ' hp1) hs2))
      · intro a ζ a' ζ' hsame
        have ⟨hs1, hV1⟩ := hrepV (ℓ₁ z a ζ) (hgz.2.2.2.2.2.2.1 a ζ)
        have ⟨hs2, hV2⟩ := hrepV (ℓ₁ z a' ζ') (hgz.2.2.2.2.2.2.1 a' ζ')
        obtain ⟨b, w, hbw⟩ := hσ2_img a ζ
        have hV'in : AtlasIn O₂ φ₂ V' (σ₂ a ζ) :=
          cr_atlasIn_of_same hA₂ hbw (hgz.2.2.2.2.2.2.2.1 b w)
        obtain ⟨q₀, hq₀, hq₀V'⟩ := hV'in
        have hm1 : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ z a ζ) q₀ := ⟨_, hs1, hV1, hq₀⟩
        have hm2 : AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ z a' ζ') q₀ :=
          ⟨_, hs2, hV2, cr_atlasSame_trans hA₂ (cr_atlasSame_symm hA₂ hsame) hq₀⟩
        have h1' := cr_atlasMapsTo_eval hA₂ hA₁ hf' (hff' _ _ hm1) (cr_atlasSame_refl hA₂ ((hV'.1 q₀.1).2 hq₀V')) hq₀V'
        have h2' := cr_atlasMapsTo_eval hA₂ hA₁ hf' (hff' _ _ hm2) (cr_atlasSame_refl hA₂ ((hV'.1 q₀.1).2 hq₀V')) hq₀V'
        exact hgz.2.2.2.2.1.2.1 a ζ a' ζ' (cr_atlasSame_trans hA₁ (cr_atlasSame_symm hA₁ h1') h2')
      · intro a ζ j' hj'
        have ⟨hsr, hrV⟩ := hrepV (ℓ₁ z a ζ) (hgz.2.2.2.2.2.2.1 a ζ)
        let i₀ := (repV (ℓ₁ z a ζ)).1
        let y₀ := (repV (ℓ₁ z a ζ)).2
        have hsr_coord : atlasCoord φ₁ (ℓ₁ z a ζ) i₀ = y₀ := hsr.2
        have hℓ1_z : IsAtlasHolOn O₁ φ₁ Set.univ (ℓ₁ z a) := fun w _ => by
          obtain ⟨j, hj, hjd⟩ := hℓ₁_hol0 a (z, w) ⟨hgz.2.2.1, Set.mem_univ _⟩
          have hc : DifferentiableAt ℂ (fun u : ℂ => (z, u)) w :=
            (differentiableAt_const z).prodMk differentiableAt_id
          exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp w hc⟩
        have ⟨hSi_open, hSi_diff⟩ := cr_isOpen_and_diffOn hA₁ isOpen_univ hℓ1_z i₀
        have ⟨hOf_open, hOf_diff⟩ := cr_isOpen_map_chart hA₂ (fun i => (hV.1 i).1) hf i₀ j'
        have hj'0 : AtlasInChart O₂ (f (i₀, y₀)) j' := hj'
        have hev_eq : (fun w => atlasCoord φ₂ (σ₂ a w) j') =ᶠ[𝓝 ζ]
            fun w => atlasCoord φ₂ (f (i₀, atlasCoord φ₁ (ℓ₁ z a w) i₀)) j' := by
          have hcont := hSi_diff.continuousOn.continuousAt (hSi_open.mem_nhds ⟨trivial, hsr.1⟩)
          filter_upwards [Filter.mem_of_superset (hSi_open.mem_nhds ⟨trivial, hsr.1⟩) fun _ h => h.2,
            hcont.preimage_mem_nhds (hOf_open.mem_nhds ⟨by rw [hsr_coord]; exact hrV,
              by rw [hsr_coord]; exact hj'0⟩)] with w hw1 hw2
          have ⟨hsrw, hrVw⟩ := hrepV (ℓ₁ z a w) (hgz.2.2.2.2.2.2.1 a w)
          have hsm := hf.1 (repV (ℓ₁ z a w)) (i₀, atlasCoord φ₁ (ℓ₁ z a w) i₀) hrVw hw2.1
            (cr_atlasSame_trans hA₁ (cr_atlasSame_symm hA₁ hsrw) ⟨hw1, rfl⟩)
          exact (cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hsm) hw2.2).2
        have hd_ℓ : HasDerivAt (fun w => atlasCoord φ₁ (ℓ₁ z a w) i₀) (curveVel φ₁ (ℓ₁ z) a ζ i₀) ζ :=
          (hSi_diff.differentiableAt (hSi_open.mem_nhds ⟨trivial, hsr.1⟩)).hasDerivAt
        have hd_f : HasFDerivAt (fun y => atlasCoord φ₂ (f (i₀, y)) j')
            (fderiv ℂ (fun y => atlasCoord φ₂ (f (i₀, y)) j') y₀) (atlasCoord φ₁ (ℓ₁ z a ζ) i₀) := by
          rw [hsr_coord]; exact (hOf_diff.differentiableAt (hOf_open.mem_nhds ⟨hrV, hj'0⟩)).hasFDerivAt
        have hvel : curveVel φ₂ σ₂ a ζ j' =
            (transJac (fun y => atlasCoord φ₂ (f (i₀, y)) j') y₀).mulVec (curveVel φ₁ (ℓ₁ z) a ζ i₀) := by
          rw [cr_transJac_mulVec]
          exact ((hd_f.comp_hasDerivAt ζ hd_ℓ).congr_of_eventuallyEq hev_eq).deriv
        obtain ⟨b, w, hbw⟩ := hσ2_img a ζ
        have hV'in : AtlasIn O₂ φ₂ V' (f (i₀, y₀)) :=
          cr_atlasIn_of_same hA₂ hbw (hgz.2.2.2.2.2.2.2.1 b w)
        have hdet := cr_f_det_ne_zero hA₁ hA₂ (fun i => (hV.1 i).1) (fun i' => (hV'.1 i').1)
          (fun i => (hV.1 i).2) (fun i' => (hV'.1 i').2) hf hf' hff' hrV hj'0 hV'in
        intro h0
        rw [hvel] at h0
        have hv0 := congrArg (fun v => (transJac (fun y => atlasCoord φ₂ (f (i₀, y)) j') y₀)⁻¹.mulVec v) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hv0
        exact hgz.2.2.2.2.1.2.2 a ζ i₀ hsr.1 hv0
    obtain ⟨_, _, hsurj, _, _⟩ := hMob.1 hA₂ hσ1_hol hσ2_hol hgz.2.2.2.2.2.1 hσ2_emb hσ2_img
    intro b w
    obtain ⟨a, ζ, hs⟩ := hsurj b w
    have ⟨hsr, hrV⟩ := hrepV (ℓ₁ z a ζ) (hgz.2.2.2.2.2.2.1 a ζ)
    exact ⟨a, ζ, hff' _ _ ⟨_, hsr, hrV, hs⟩⟩
  filter_upwards [hU_open.mem_nhds h0U, hψ_tend.eventually hg₂.2] with x hx hgx₂
  obtain ⟨E₂, m₂, k₂, u₂, hE2_gram, ⟨W₂_nhd, hW₂_mem', hm2_hol_raw⟩, hm2_img, hm2_emb0,
    hu2_mark, hk2_cal, hroot2⟩ := hgx₂
  have hgx := hgood x hx
  let Jx : Matrix Index Index ℂ := ActualNonlinearMetricPullback.jacobian ψ x
  have hJx_unit : IsUnit Jx.det := isUnit_iff_ne_zero.mpr hgx.2.1
  let M₂ : Matrix Index Index ℂ := LinearMap.toMatrix' E₂.toLinearMap
  have hM2_apply : ∀ v : MPt, M₂.mulVec v = E₂ v := fun v => by
    change (Matrix.toLin' (LinearMap.toMatrix' E₂.toLinearMap)) v = E₂ v
    rw [Matrix.toLin'_toMatrix']; rfl
  have hM2_det_ne : M₂.det ≠ 0 := by
    have hM2_gram : M₂.transpose * g₂ (ψ x) * M₂ = FixedTangent.metric := by
      ext a b
      have h := hE2_gram (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ))
      have hEa : E₂ (Pi.single a (1 : ℂ)) = fun c => M₂ c a := funext fun c => by
        rw [← hM2_apply]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hEb : E₂ (Pi.single b (1 : ℂ)) = fun d => M₂ d b := funext fun d => by
        rw [← hM2_apply]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hEa, hEb] at h
      have hrhs : ∑ c, ∑ d, (Pi.single a (1 : ℂ) : MPt) c * FixedTangent.metric c d *
          (Pi.single b (1 : ℂ) : MPt) d = FixedTangent.metric a b := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro d _ hdb; rw [Pi.single_eq_of_ne hdb, mul_zero]
          · intro ha; exact (ha (Finset.mem_univ _)).elim
        · intro c _ hca
          exact Finset.sum_eq_zero fun d _ => by rw [Pi.single_eq_of_ne hca, zero_mul, zero_mul]
        · intro ha; exact (ha (Finset.mem_univ _)).elim
      rw [hrhs] at h
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring).trans h
    intro h0
    have hd := congrArg Matrix.det hM2_gram
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at hd
    exact (isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)) hd.symm
  have hM2_unit : IsUnit M₂.det := isUnit_iff_ne_zero.mpr hM2_det_ne
  let E₁ : MPt →L[ℂ] MPt := (Matrix.toLin' (Jx⁻¹ * M₂)).toContinuousLinearMap
  have hJE1 : ∀ v : MPt, Jx.mulVec (E₁ v) = E₂ v := fun v => by
    change Jx.mulVec ((Jx⁻¹ * M₂).mulVec v) = E₂ v
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Jx hJx_unit,
      Matrix.one_mul, hM2_apply]
  have hE1_gram : ∀ v v' : MPt,
      ∑ c, ∑ d, E₁ v c * ActualNonlinearMetricPullback.pullback ψ g₂ x c d * E₁ v' d =
        ∑ c, ∑ d, v c * FixedTangent.metric c d * v' d := by
    intro v v'
    let F : Index → Index → Index → Index → ℂ := fun a b c d =>
      (Jx a c * E₁ v c) * g₂ (ψ x) a b * (Jx b d * E₁ v' d)
    have hL1 : ∀ c d, E₁ v c * ActualNonlinearMetricPullback.pullback ψ g₂ x c d * E₁ v' d =
        ∑ a, ∑ b, F a b c d := fun c d => by
      change E₁ v c * ((Jx.transpose * g₂ (ψ x)) * Jx) c d * E₁ v' d = _
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only [F]; ring
    have hR1 : ∀ a b, (Jx.mulVec (E₁ v)) a * g₂ (ψ x) a b * (Jx.mulVec (E₁ v')) b =
        ∑ c, ∑ d, F a b c d := fun a b => by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hlhs : ∑ c, ∑ d, E₁ v c * ActualNonlinearMetricPullback.pullback ψ g₂ x c d * E₁ v' d =
        ∑ a, ∑ b, (Jx.mulVec (E₁ v)) a * g₂ (ψ x) a b * (Jx.mulVec (E₁ v')) b := by
      simp_rw [hL1, hR1]
      calc ∑ c, ∑ d, ∑ a, ∑ b, F a b c d
          = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
              Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d :=
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d := Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ c, ∑ d, F a b c d :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hlhs, hJE1 v, hJE1 v']
    exact hE2_gram v v'
  let χ : MPt → MPt := fun y => M₂⁻¹.mulVec (ψ (x + E₁ y) - ψ x)
  have hχ0 : χ 0 = 0 := by simp [χ]
  have hDχ0 : HasFDerivAt χ (ContinuousLinearMap.id ℂ MPt) 0 := by
    have hψ_fd : HasFDerivAt ψ (Matrix.toLin' Jx).toContinuousLinearMap (x + E₁ 0) := by
      rw [map_zero, add_zero]
      have h1 := hgx.1.differentiableAt.hasFDerivAt
      have heq : (Matrix.toLin' Jx).toContinuousLinearMap = fderiv ℂ ψ x := by
        refine ContinuousLinearMap.ext fun v => ?_
        change (Matrix.toLin' (LinearMap.toMatrix' (fderiv ℂ ψ x).toLinearMap)) v = fderiv ℂ ψ x v
        rw [Matrix.toLin'_toMatrix']; rfl
      rwa [heq]
    have hlin : HasFDerivAt (fun y : MPt => x + E₁ y) E₁ 0 :=
      (hasFDerivAt_const x (0 : MPt)).add E₁.hasFDerivAt |>.congr_fderiv (zero_add E₁)
    have hsub : HasFDerivAt (fun y : MPt => ψ (x + E₁ y) - ψ x)
        (((Matrix.toLin' Jx).toContinuousLinearMap).comp E₁) 0 :=
      (hψ_fd.comp 0 hlin).sub_const (ψ x)
    have hcomp := (Matrix.toLin' M₂⁻¹).toContinuousLinearMap.hasFDerivAt.comp 0 hsub
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    change M₂⁻¹.mulVec (Jx.mulVec (E₁ v)) = v
    rw [hJE1 v, ← hM2_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₂ hM2_unit, Matrix.one_mulVec]
  have hE2χ : ∀ y : MPt, ψ x + E₂ (χ y) = ψ (x + E₁ y) := fun y => by
    rw [← hM2_apply]; dsimp only [χ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₂ hM2_unit, Matrix.one_mulVec, add_sub_cancel]
  let repV' : κ' × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ) :=
    fun q => if h : AtlasIn O₂ φ₂ V' q then Classical.choose h else q
  have hrepV' : ∀ q, AtlasIn O₂ φ₂ V' q →
      AtlasSame O₂ φ₂ q (repV' q) ∧ (repV' q).2 ∈ V' (repV' q).1 := fun q hq => by
    dsimp only [repV']; split_ifs
    exact Classical.choose_spec hq
  let repV : ι × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ) :=
    fun p => if h : AtlasIn O₁ φ₁ V p then Classical.choose h else p
  have hrepV : ∀ p, AtlasIn O₁ φ₁ V p →
      AtlasSame O₁ φ₁ p (repV p) ∧ (repV p).2 ∈ V (repV p).1 := fun p hp => by
    dsimp only [repV]; split_ifs
    exact Classical.choose_spec hp
  let m₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ) := fun y a ζ => f' (repV' (m₂ (χ y) a ζ))
  have hm_good_ev : ∀ᶠ y in 𝓝 (0 : MPt),
      x + E₁ y ∈ U_good ∧ AnalyticAt ℂ ψ (x + E₁ y) ∧ χ y ∈ W₂_nhd ∧
      (∀ a ζ, ∃ a' ζ', AtlasSame O₂ φ₂ (m₂ (χ y) a ζ) (ℓ₂ (ψ x + E₂ (χ y)) a' ζ')) := by
    have hcx : ContinuousAt (fun y : MPt => x + E₁ y) 0 :=
      continuousAt_const.add E₁.continuous.continuousAt
    have hcχ : ContinuousAt χ 0 := hDχ0.continuousAt
    filter_upwards [
      hcx.preimage_mem_nhds (by rw [map_zero, add_zero]; exact hU_open.mem_nhds hx),
      hcx.tendsto.eventually (by rw [map_zero, add_zero]; exact hgx.1.eventually_analyticAt :
        ∀ᶠ z in 𝓝 (x + E₁ 0), AnalyticAt ℂ ψ z),
      hcχ.preimage_mem_nhds (by rw [hχ0]; exact hW₂_mem'),
      hcχ.tendsto.eventually (by rw [hχ0]; exact hm2_img :
        ∀ᶠ z in 𝓝 (χ 0), ∀ a ζ, ∃ a' ζ', AtlasSame O₂ φ₂ (m₂ z a ζ) (ℓ₂ (ψ x + E₂ z) a' ζ'))]
      with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨W_m1, hWm1_sub, hWm1_open, h0Wm1⟩ := mem_nhds_iff.mp hm_good_ev
  have hm2_inV' : ∀ y ∈ W_m1, ∀ a ζ, AtlasIn O₂ φ₂ V' (m₂ (χ y) a ζ) := by
    intro y hy a ζ
    have ⟨hyU, _, _, hy_img⟩ := hWm1_sub hy
    obtain ⟨a', ζ', hs⟩ := hy_img a ζ
    rw [hE2χ y] at hs
    exact cr_atlasIn_of_same hA₂ hs ((hgood _ hyU).2.2.2.2.2.2.2.1 a' ζ')
  have hm1_hol : ∀ a, IsAtlasHolOn O₁ φ₁ (W_m1 ×ˢ Set.univ) (fun p : MPt × ℂ => m₁ p.1 a p.2) := by
    intro a ⟨y₀, ζ₀⟩ ⟨hy₀, _⟩
    have hV'0 := hm2_inV' y₀ hy₀ a ζ₀
    obtain ⟨⟨i', z₀'⟩, hs0, hz0V'⟩ := hV'0
    have hs0_coord : atlasCoord φ₂ (m₂ (χ y₀) a ζ₀) i' = z₀' := hs0.2
    obtain ⟨j, hj_ev, hj_diff⟩ := hf'.2 (i', z₀') hz0V'
    have hχ_diff_y0 : DifferentiableAt ℂ χ y₀ := by
      have hψ_d : DifferentiableAt ℂ ψ (x + E₁ y₀) := (hWm1_sub hy₀).2.1.differentiableAt
      exact (Matrix.toLin' M₂⁻¹).toContinuousLinearMap.differentiableAt.comp _
        ((hψ_d.comp y₀ ((differentiableAt_const x).add E₁.differentiableAt)).sub (differentiableAt_const _))
    have hχ_in_W2 : ∀ y ∈ W_m1, χ y ∈ W₂_nhd := fun y hy => (hWm1_sub hy).2.2.1
    have hm2_at : IsAtlasHolAt O₂ φ₂ (fun p : MPt × ℂ => m₂ (χ p.1) a p.2) (y₀, ζ₀) i' := by
      obtain ⟨j', hj'_ev, hj'_diff⟩ := hm2_hol_raw a (χ y₀, ζ₀) ⟨hχ_in_W2 y₀ hy₀, Set.mem_univ _⟩
      have hχ_fst : DifferentiableAt ℂ (fun p : MPt × ℂ => χ p.1) (y₀, ζ₀) :=
        DifferentiableAt.comp (f := Prod.fst) (g := χ) (y₀, ζ₀) hχ_diff_y0 differentiableAt_fst
      have hcomp_diff : DifferentiableAt ℂ (fun p : MPt × ℂ => (χ p.1, p.2)) (y₀, ζ₀) :=
        hχ_fst.prodMk differentiableAt_snd
      have hcomp_cont : ContinuousAt (fun p : MPt × ℂ => (χ p.1, p.2)) (y₀, ζ₀) :=
        hcomp_diff.continuousAt
      have hj'0 : AtlasInChart O₂ (m₂ (χ y₀) a ζ₀) j' := hj'_ev.self_of_nhds
      have hOj'i' := (cr_atlasCoord_mem_O hA₂ hj'0 hs0.1).1
      have hcm_j' : DifferentiableAt ℂ
          ((fun p : MPt × ℂ => atlasCoord φ₂ (m₂ p.1 a p.2) j') ∘ (fun p : MPt × ℂ => (χ p.1, p.2))) (y₀, ζ₀) :=
        hj'_diff.comp (y₀, ζ₀) hcomp_diff
      have hev_j' : ∀ᶠ p : MPt × ℂ in 𝓝 (y₀, ζ₀),
          AtlasInChart O₂ (m₂ (χ p.1) a p.2) j' ∧
          atlasCoord φ₂ (m₂ (χ p.1) a p.2) j' ∈ O₂ j' i' :=
        Filter.inter_mem (hcomp_cont.preimage_mem_nhds hj'_ev)
          (hcm_j'.continuousAt.preimage_mem_nhds ((hA₂.2.1 j' i').1.mem_nhds hOj'i'))
      refine ⟨hev_j'.mono fun p hp => (hA₂.2.2.2.2.2.2.1 _ j' i' _ hp.1 hp.2).1, ?_⟩
      have hc2 : DifferentiableAt ℂ
          (φ₂ j' i' ∘ (fun p : MPt × ℂ => atlasCoord φ₂ (m₂ (χ p.1) a p.2) j')) (y₀, ζ₀) :=
        ((hA₂.2.2.2.1 j' i').differentiableAt ((hA₂.2.1 j' i').1.mem_nhds hOj'i')).comp (y₀, ζ₀) hcm_j'
      exact hc2.congr_of_eventuallyEq (hev_j'.mono fun p hp => (hA₂.2.2.2.2.2.2.1 _ j' i' _ hp.1 hp.2).2.symm)
    have hev_m : ∀ᶠ p : MPt × ℂ in 𝓝 (y₀, ζ₀),
        p.1 ∈ W_m1 ∧ AtlasInChart O₂ (m₂ (χ p.1) a p.2) i' ∧
        atlasCoord φ₂ (m₂ (χ p.1) a p.2) i' ∈ V' i' ∧
        AtlasInChart O₁ (f' (i', atlasCoord φ₂ (m₂ (χ p.1) a p.2) i')) j := by
      filter_upwards [continuousAt_fst.preimage_mem_nhds (hWm1_open.mem_nhds hy₀),
        hm2_at.1,
        hm2_at.2.continuousAt.preimage_mem_nhds ((hV'.1 i').1.mem_nhds (by rw [hs0_coord]; exact hz0V')),
        hm2_at.2.continuousAt.tendsto.eventually (by rw [hs0_coord]; exact hj_ev :
          ∀ᶠ z in 𝓝 (atlasCoord φ₂ (m₂ (χ y₀) a ζ₀) i'), AtlasInChart O₁ (f' (i', z)) j)]
        with p h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hev_same : ∀ᶠ p : MPt × ℂ in 𝓝 (y₀, ζ₀),
        AtlasSame O₁ φ₁ (m₁ p.1 a p.2) (f' (i', atlasCoord φ₂ (m₂ (χ p.1) a p.2) i')) := by
      filter_upwards [hev_m] with p ⟨h1, h2, h3, _⟩
      have ⟨hsr, hrV'⟩ := hrepV' (m₂ (χ p.1) a p.2) (hm2_inV' p.1 h1 a p.2)
      exact hf'.1 (repV' (m₂ (χ p.1) a p.2)) (i', atlasCoord φ₂ (m₂ (χ p.1) a p.2) i') hrV' h3
        (cr_atlasSame_trans hA₂ (cr_atlasSame_symm hA₂ hsr) ⟨h2, rfl⟩)
    refine ⟨j, ?_, ?_⟩
    · filter_upwards [hev_m, hev_same] with p ⟨_, _, _, h4⟩ hs
      exact (cr_atlasSame_inChart hA₁ (cr_atlasSame_symm hA₁ hs) h4).1
    · have hcomp : DifferentiableAt ℂ
          ((fun z => atlasCoord φ₁ (f' (i', z)) j) ∘ (fun p : MPt × ℂ => atlasCoord φ₂ (m₂ (χ p.1) a p.2) i'))
          (y₀, ζ₀) :=
        (by rw [hs0_coord]; exact hj_diff : DifferentiableAt ℂ (fun z => atlasCoord φ₁ (f' (i', z)) j)
          (atlasCoord φ₂ (m₂ (χ y₀) a ζ₀) i')).comp (y₀, ζ₀) hm2_at.2
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hev_m, hev_same] with p ⟨_, _, _, h4⟩ hs
      exact (cr_atlasSame_inChart hA₁ (cr_atlasSame_symm hA₁ hs) h4).2
  have hm1_img : ∀ᶠ y in 𝓝 (0 : MPt), ∀ a ζ, ∃ a' ζ', AtlasSame O₁ φ₁ (m₁ y a ζ) (ℓ₁ (x + E₁ y) a' ζ') := by
    filter_upwards [hWm1_open.mem_nhds h0Wm1] with y hy a ζ
    have ⟨hyU, _, _, hy_img⟩ := hWm1_sub hy
    obtain ⟨b, w, hbw⟩ := hy_img a ζ
    rw [hE2χ y] at hbw
    obtain ⟨a', ζ', hmap⟩ := hsurj_line (x + E₁ y) hyU b w
    have ⟨hsr, hrV'⟩ := hrepV' (m₂ (χ y) a ζ) (hm2_inV' y hy a ζ)
    exact ⟨a', ζ', cr_atlasMapsTo_eval hA₂ hA₁ hf' hmap
      (cr_atlasSame_trans hA₂ (cr_atlasSame_symm hA₂ hbw) hsr) hrV'⟩
  have hm1_0_inV : ∀ a ζ, AtlasIn O₁ φ₁ V (m₁ 0 a ζ) := fun a ζ => by
    obtain ⟨a', ζ', hs⟩ := hm1_img.self_of_nhds a ζ
    rw [map_zero, add_zero] at hs
    exact cr_atlasIn_of_same hA₁ hs (hgx.2.2.2.2.2.2.1 a' ζ')
  have hm1_f_back : ∀ a ζ (p : ι × (Fin 3 → ℂ)), p.2 ∈ V p.1 → AtlasSame O₁ φ₁ (m₁ 0 a ζ) p →
      AtlasSame O₂ φ₂ (f p) (m₂ 0 a ζ) := by
    intro a ζ p hpV hsp
    have ⟨hsr, hrV'⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
    have hU1 : (f' (repV' (m₂ 0 a ζ))).2 ∈ U₁ (f' (repV' (m₂ 0 a ζ))).1 := by
      have ⟨i', hi'⟩ := hf'.2 (repV' (m₂ 0 a ζ)) hrV'
      exact (hA₁.2.1 _ i').2 hi'.1.self_of_nhds
    have hm' : AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' (m₂ 0 a ζ) (m₁ 0 a ζ) :=
      ⟨repV' (m₂ 0 a ζ), hsr, hrV', by
        simpa only [m₁, hχ0] using cr_atlasSame_refl hA₁ hU1⟩
    exact cr_atlasMapsTo_eval hA₁ hA₂ hf (hf'f _ _ hm') hsp hpV
  have hm1_0_hol : ∀ a, IsAtlasHolOn O₁ φ₁ Set.univ (m₁ 0 a) := fun a ζ _ => by
    obtain ⟨j, hj, hjd⟩ := hm1_hol a (0, ζ) ⟨h0Wm1, Set.mem_univ _⟩
    have hc : DifferentiableAt ℂ (fun w : ℂ => ((0 : MPt), w)) ζ :=
      (differentiableAt_const (0 : MPt)).prodMk differentiableAt_id
    exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp ζ hc⟩
  have hm2_0_hol : ∀ a, IsAtlasHolOn O₂ φ₂ Set.univ (m₂ 0 a) := fun a ζ _ => by
    obtain ⟨j, hj, hjd⟩ := hm2_hol_raw a (0, ζ) ⟨hχ0 ▸ (hWm1_sub h0Wm1).2.2.1, Set.mem_univ _⟩
    have hc : DifferentiableAt ℂ (fun w : ℂ => ((0 : MPt), w)) ζ :=
      (differentiableAt_const (0 : MPt)).prodMk differentiableAt_id
    exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp ζ hc⟩
  have hm1_emb0 : IsLineEmbedding O₁ φ₁ (m₁ 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ζ a' ζ' hp1
      have ⟨hs1, hV'1⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
      have ⟨hs2, hV'2⟩ := hrepV' (m₂ 0 a' ζ') (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a' ζ')
      have hs0 : AtlasSame O₂ φ₂ (m₂ 0 a ζ) (m₂ 0 a' ζ') := hm2_emb0.1 a ζ a' ζ' hp1
      simpa only [m₁, hχ0] using hf'.1 _ _ hV'1 hV'2
        (cr_atlasSame_trans hA₂ (cr_atlasSame_symm hA₂ hs1) (cr_atlasSame_trans hA₂ hs0 hs2))
    · intro a ζ a' ζ' hsame
      have ⟨hs1, hV1⟩ := hrepV (m₁ 0 a ζ) (hm1_0_inV a ζ)
      have ⟨hs2, hV2⟩ := hrepV (m₁ 0 a' ζ') (hm1_0_inV a' ζ')
      have hf1 := hm1_f_back a ζ _ hV1 hs1
      have hf2 := hm1_f_back a' ζ' _ hV2 hs2
      have hfeq := hf.1 _ _ hV1 hV2
        (cr_atlasSame_trans hA₁ (cr_atlasSame_symm hA₁ hs1) (cr_atlasSame_trans hA₁ hsame hs2))
      exact hm2_emb0.2.1 a ζ a' ζ'
        (cr_atlasSame_trans hA₂ (cr_atlasSame_symm hA₂ hf1) (cr_atlasSame_trans hA₂ hfeq hf2))
    · intro a ζ i hi
      have ⟨hsr, hrV'⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
      let i' := (repV' (m₂ 0 a ζ)).1
      let z' := (repV' (m₂ 0 a ζ)).2
      have hsr_coord : atlasCoord φ₂ (m₂ 0 a ζ) i' = z' := hsr.2
      have ⟨hSi'_open, hSi'_diff⟩ := cr_isOpen_and_diffOn hA₂ isOpen_univ (hm2_0_hol a) i'
      have ⟨hOf'_open, hOf'_diff⟩ := cr_isOpen_map_chart hA₁ (fun j' => (hV'.1 j').1) hf' i' i
      have hi_f' : AtlasInChart O₁ (f' (i', z')) i := by
        have hq_eta : (i', z') = repV' (m₂ 0 a ζ) := Prod.mk.eta
        rw [hq_eta]; simpa only [m₁, hχ0] using hi
      have hev_eq : (fun w => atlasCoord φ₁ (m₁ 0 a w) i) =ᶠ[𝓝 ζ]
          fun w => atlasCoord φ₁ (f' (i', atlasCoord φ₂ (m₂ 0 a w) i')) i := by
        have hcont := hSi'_diff.continuousOn.continuousAt (hSi'_open.mem_nhds ⟨trivial, hsr.1⟩)
        filter_upwards [Filter.mem_of_superset (hSi'_open.mem_nhds ⟨trivial, hsr.1⟩) fun _ h => h.2,
          hcont.preimage_mem_nhds (hOf'_open.mem_nhds ⟨by rw [hsr_coord]; exact hrV',
            by rw [hsr_coord]; exact hi_f'⟩)] with w hw1 hw2
        have ⟨hsrw, hrV'w⟩ := hrepV' (m₂ 0 a w) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a w)
        have hsm := hf'.1 (repV' (m₂ 0 a w)) (i', atlasCoord φ₂ (m₂ 0 a w) i') hrV'w hw2.1
          (cr_atlasSame_trans hA₂ (cr_atlasSame_symm hA₂ hsrw) ⟨hw1, rfl⟩)
        simpa only [m₁, hχ0] using (cr_atlasSame_inChart hA₁ (cr_atlasSame_symm hA₁ hsm) hw2.2).2
      have hd2 : HasDerivAt (fun w => atlasCoord φ₂ (m₂ 0 a w) i') (curveVel φ₂ (m₂ 0) a ζ i') ζ :=
        (hSi'_diff.differentiableAt (hSi'_open.mem_nhds ⟨trivial, hsr.1⟩)).hasDerivAt
      have hd_f' : HasFDerivAt (fun z => atlasCoord φ₁ (f' (i', z)) i)
          (fderiv ℂ (fun z => atlasCoord φ₁ (f' (i', z)) i) z') (atlasCoord φ₂ (m₂ 0 a ζ) i') := by
        rw [hsr_coord]; exact (hOf'_diff.differentiableAt (hOf'_open.mem_nhds ⟨hrV', hi_f'⟩)).hasFDerivAt
      have hvel : curveVel φ₁ (m₁ 0) a ζ i =
          (transJac (fun z => atlasCoord φ₁ (f' (i', z)) i) z').mulVec (curveVel φ₂ (m₂ 0) a ζ i') := by
        rw [cr_transJac_mulVec]
        exact ((hd_f'.comp_hasDerivAt ζ hd2).congr_of_eventuallyEq hev_eq).deriv
      have hdet := cr_f_det_ne_zero hA₂ hA₁ (fun j' => (hV'.1 j').1) (fun j => (hV.1 j).1)
        (fun j' => (hV'.1 j').2) (fun j => (hV.1 j).2) hf' hf (fun q p h => hf'f p q h) hrV' hi_f'
        (by
          have hq_eta : (i', z') = repV' (m₂ 0 a ζ) := Prod.mk.eta
          rw [hq_eta]; simpa only [m₁, hχ0] using hm1_0_inV a ζ)
      intro h0
      rw [hvel] at h0
      have hv0 := congrArg (fun v => (transJac (fun z => atlasCoord φ₁ (f' (i', z)) i) z')⁻¹.mulVec v) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hv0
      exact hm2_emb0.2.2 a ζ i' hsr.1 hv0
  let u₁ : SpinIndex → Bool → ℂ → ι → Fin 3 → ℂ := fun A a ζ i =>
    let q := repV' (m₂ 0 a ζ)
    (transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) i) q.2).mulVec (u₂ A a ζ q.1)
  have hu1_indep : ∀ A a ζ i (i' : κ') (z' : Fin 3 → ℂ),
      AtlasInChart O₁ (m₁ 0 a ζ) i → z' ∈ V' i' → AtlasSame O₂ φ₂ (m₂ 0 a ζ) (i', z') →
      u₁ A a ζ i = (transJac (fun z => atlasCoord φ₁ (f' (i', z)) i) z').mulVec (u₂ A a ζ i') := by
    intro A a ζ i i' z' hi hz'V' hsz'
    have ⟨hsr, hrV'⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
    let q := repV' (m₂ 0 a ζ)
    have hsr_coord : atlasCoord φ₂ (m₂ 0 a ζ) q.1 = q.2 := hsr.2
    have hq_same : AtlasSame O₂ φ₂ q (i', z') :=
      cr_atlasSame_trans hA₂ (cr_atlasSame_symm hA₂ hsr) hsz'
    have hq_coord : φ₂ q.1 i' q.2 = z' := hq_same.2
    have hq_in_i : AtlasInChart O₁ (f' q) i := by simpa only [m₁, hχ0, q] using hi
    have hf'_same : AtlasSame O₁ φ₁ (f' q) (f' (i', z')) := hf'.1 q (i', z') hrV' hz'V' hq_same
    have hz'_in_i : AtlasInChart O₁ (f' (i', z')) i :=
      (cr_atlasSame_inChart hA₁ hf'_same hq_in_i).1
    have hcomp := cr_trans_f_comp_phi hA₂ hA₁ (fun j' => (hV'.1 j').1) hf' hq_same.1 hrV'
      (by rw [hq_coord]; exact hz'V') hq_in_i (by rw [hq_coord]; exact hz'_in_i)
    have hφid : transJac (φ₁ i i) (atlasCoord φ₁ (f' q) i) = 1 := by
      have hU : atlasCoord φ₁ (f' q) i ∈ U₁ i := (hA₁.2.1 i _).2 (hA₁.2.2.2.2.1 _ i hq_in_i)
      exact cr_transJac_of_eventually_id
        (Filter.mem_of_superset ((hA₁.1 i).mem_nhds hU) fun z hz => (hA₁.2.2.1 i).2 z hz)
    rw [hq_coord, hφid, Matrix.one_mul] at hcomp
    dsimp only [u₁]
    rw [← hcomp, ← Matrix.mulVec_mulVec]
    have hu2_tr := (hu2_mark.1 A).2.1 a ζ q.1 i' hsr.1 hsz'.1
    rw [hsr_coord] at hu2_tr
    rw [← hu2_tr]
  have hvel1_rel : ∀ a ζ i (i' : κ') (z' : Fin 3 → ℂ),
      AtlasInChart O₁ (m₁ 0 a ζ) i → z' ∈ V' i' → AtlasSame O₂ φ₂ (m₂ 0 a ζ) (i', z') →
      curveVel φ₁ (m₁ 0) a ζ i =
        (transJac (fun z => atlasCoord φ₁ (f' (i', z)) i) z').mulVec (curveVel φ₂ (m₂ 0) a ζ i') := by
    intro a ζ i i' z' hi hz'V' hsz'
    have hsz'_coord : atlasCoord φ₂ (m₂ 0 a ζ) i' = z' := hsz'.2
    have ⟨hSi'_open, hSi'_diff⟩ := cr_isOpen_and_diffOn hA₂ isOpen_univ (hm2_0_hol a) i'
    have ⟨hOf'_open, hOf'_diff⟩ := cr_isOpen_map_chart hA₁ (fun j' => (hV'.1 j').1) hf' i' i
    have ⟨hsr, hrV'⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
    have hsm0 := hf'.1 (repV' (m₂ 0 a ζ)) (i', z') hrV' hz'V'
      (cr_atlasSame_trans hA₂ (cr_atlasSame_symm hA₂ hsr) hsz')
    have hi_z' : AtlasInChart O₁ (f' (i', z')) i :=
      (cr_atlasSame_inChart hA₁ hsm0 (by simpa only [m₁, hχ0] using hi)).1
    have hev : (fun w => atlasCoord φ₁ (m₁ 0 a w) i) =ᶠ[𝓝 ζ]
        fun w => atlasCoord φ₁ (f' (i', atlasCoord φ₂ (m₂ 0 a w) i')) i := by
      have hcont := hSi'_diff.continuousOn.continuousAt (hSi'_open.mem_nhds ⟨trivial, hsz'.1⟩)
      filter_upwards [Filter.mem_of_superset (hSi'_open.mem_nhds ⟨trivial, hsz'.1⟩) fun _ h => h.2,
        hcont.preimage_mem_nhds (hOf'_open.mem_nhds ⟨by rw [hsz'_coord]; exact hz'V',
          by rw [hsz'_coord]; exact hi_z'⟩)] with w hw1 hw2
      have ⟨hsrw, hrV'w⟩ := hrepV' (m₂ 0 a w) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a w)
      have hsm := hf'.1 (repV' (m₂ 0 a w)) (i', atlasCoord φ₂ (m₂ 0 a w) i') hrV'w hw2.1
        (cr_atlasSame_trans hA₂ (cr_atlasSame_symm hA₂ hsrw) ⟨hw1, rfl⟩)
      simpa only [m₁, hχ0] using (cr_atlasSame_inChart hA₁ (cr_atlasSame_symm hA₁ hsm) hw2.2).2
    have hd2 : HasDerivAt (fun w => atlasCoord φ₂ (m₂ 0 a w) i') (curveVel φ₂ (m₂ 0) a ζ i') ζ :=
      (hSi'_diff.differentiableAt (hSi'_open.mem_nhds ⟨trivial, hsz'.1⟩)).hasDerivAt
    have hd_f' : HasFDerivAt (fun z => atlasCoord φ₁ (f' (i', z)) i)
        (fderiv ℂ (fun z => atlasCoord φ₁ (f' (i', z)) i) z') (atlasCoord φ₂ (m₂ 0 a ζ) i') := by
      rw [hsz'_coord]; exact (hOf'_diff.differentiableAt (hOf'_open.mem_nhds ⟨hz'V', hi_z'⟩)).hasFDerivAt
    rw [cr_transJac_mulVec]
    exact ((hd_f'.comp_hasDerivAt ζ hd2).congr_of_eventuallyEq hev).deriv
  have hu1_mark : IsOrdinaryMarking O₁ φ₁ m₁ u₁ := by
    refine ⟨?_, ?_, ?_⟩
    · intro A
      refine ⟨?_, ?_, ?_⟩
      · intro a i ζ₀ hζ₀
        have hζ₀' : AtlasInChart O₁ (m₁ 0 a ζ₀) i := hζ₀
        have ⟨hsr, hrV'⟩ := hrepV' (m₂ 0 a ζ₀) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ₀)
        let i' := (repV' (m₂ 0 a ζ₀)).1
        let z' := (repV' (m₂ 0 a ζ₀)).2
        have hsr_coord : atlasCoord φ₂ (m₂ 0 a ζ₀) i' = z' := hsr.2
        have ⟨hS1_open, _⟩ := cr_isOpen_and_diffOn hA₁ isOpen_univ (hm1_0_hol a) i
        have ⟨hSi'_open, hSi'_diff⟩ := cr_isOpen_and_diffOn hA₂ isOpen_univ (hm2_0_hol a) i'
        have ⟨hOf'_open, hOf'_diff⟩ := cr_isOpen_map_chart hA₁ (fun j' => (hV'.1 j').1) hf' i' i
        have hi_f' : AtlasInChart O₁ (f' (i', z')) i := by
          have hq_eta : (i', z') = repV' (m₂ 0 a ζ₀) := Prod.mk.eta
          rw [hq_eta]; simpa only [m₁, hχ0] using hζ₀'
        have hfd_diff : DifferentiableAt ℂ (fun z => fderiv ℂ (fun u => atlasCoord φ₁ (f' (i', u)) i) z) z' :=
          (cr_an_fin3 hOsg hOf'_open hOf'_diff z' ⟨hrV', hi_f'⟩).fderiv.differentiableAt
        have hcoord_d : DifferentiableAt ℂ (fun w => atlasCoord φ₂ (m₂ 0 a w) i') ζ₀ :=
          hSi'_diff.differentiableAt (hSi'_open.mem_nhds ⟨trivial, hsr.1⟩)
        have hL_d : DifferentiableAt ℂ
            ((fun z => fderiv ℂ (fun u => atlasCoord φ₁ (f' (i', u)) i) z) ∘
              (fun w => atlasCoord φ₂ (m₂ 0 a w) i')) ζ₀ :=
          (by rw [hsr_coord]; exact hfd_diff : DifferentiableAt ℂ
            (fun z => fderiv ℂ (fun u => atlasCoord φ₁ (f' (i', u)) i) z)
            (atlasCoord φ₂ (m₂ 0 a ζ₀) i')).comp ζ₀ hcoord_d
        have hu2_d : DifferentiableAt ℂ (fun w => u₂ A a w i') ζ₀ := by
          have ⟨hS2_o, _⟩ := cr_isOpen_and_diffOn hA₂ isOpen_univ (hm2_0_hol a) i'
          have hmem : {w : ℂ | AtlasInChart O₂ (m₂ 0 a w) i'} ∈ 𝓝 ζ₀ :=
            Filter.mem_of_superset (hS2_o.mem_nhds ⟨trivial, hsr.1⟩) fun _ h => h.2
          exact ((hu2_mark.1 A).1 a i' ζ₀ hsr.1).differentiableAt hmem
        have hprod_d : DifferentiableAt ℂ
            (fun w => fderiv ℂ (fun u => atlasCoord φ₁ (f' (i', u)) i)
              (atlasCoord φ₂ (m₂ 0 a w) i') (u₂ A a w i')) ζ₀ :=
          hL_d.clm_apply hu2_d
        have hev : (fun w => u₁ A a w i) =ᶠ[𝓝 ζ₀]
            fun w => fderiv ℂ (fun u => atlasCoord φ₁ (f' (i', u)) i)
              (atlasCoord φ₂ (m₂ 0 a w) i') (u₂ A a w i') := by
          filter_upwards [Filter.mem_of_superset (hS1_open.mem_nhds ⟨trivial, hζ₀'⟩) fun _ h => h.2,
            Filter.mem_of_superset (hSi'_open.mem_nhds ⟨trivial, hsr.1⟩) fun _ h => h.2,
            hcoord_d.continuousAt.preimage_mem_nhds ((hV'.1 i').1.mem_nhds (by rw [hsr_coord]; exact hrV'))]
            with w hw1 hw2 hwV'
          rw [hu1_indep A a w i i' (atlasCoord φ₂ (m₂ 0 a w) i') hw1 hwV' ⟨hw2, rfl⟩, cr_transJac_mulVec]
        exact (hprod_d.congr_of_eventuallyEq hev).differentiableWithinAt
      · intro a ζ i j hi hj
        have ⟨hsr, hrV'⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
        let i' := (repV' (m₂ 0 a ζ)).1
        let z' := (repV' (m₂ 0 a ζ)).2
        have hq_eta : (i', z') = repV' (m₂ 0 a ζ) := Prod.mk.eta
        have hi_f' : AtlasInChart O₁ (f' (i', z')) i := by
          rw [hq_eta]; simpa only [m₁, hχ0] using hi
        have hj_f' : AtlasInChart O₁ (f' (i', z')) j := by
          rw [hq_eta]; simpa only [m₁, hχ0] using hj
        have hφ2_self : φ₂ i' i' z' = z' := (hA₂.2.2.1 i').2 z' ((hV'.1 i').2 hrV')
        have hcomp := cr_trans_f_comp_phi hA₂ hA₁ (fun j' => (hV'.1 j').1) hf'
          ((hA₂.2.2.1 i').1.symm ▸ (hV'.1 i').2 hrV') hrV'
          (by rw [hφ2_self]; exact hrV') hi_f' (by rw [hφ2_self]; exact hj_f')
        have hφid : transJac (φ₂ i' i') z' = 1 := cr_transJac_of_eventually_id
          (Filter.mem_of_superset ((hA₂.1 i').mem_nhds ((hV'.1 i').2 hrV')) fun u hu => (hA₂.2.2.1 i').2 u hu)
        rw [hφ2_self, hφid, Matrix.mul_one] at hcomp
        dsimp only [u₁]
        rw [hcomp, ← Matrix.mulVec_mulVec]
        simp only [m₁, hχ0, Prod.mk.eta]
      · intro ζ i hζ hi hi'
        have ⟨hsr, hrV'⟩ := hrepV' (m₂ 0 true ζ⁻¹) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 true ζ⁻¹)
        let i' := (repV' (m₂ 0 true ζ⁻¹)).1
        let z' := (repV' (m₂ 0 true ζ⁻¹)).2
        have hsame_f : AtlasSame O₂ φ₂ (m₂ 0 false ζ) (i', z') :=
          cr_atlasSame_trans hA₂ (hm2_emb0.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ, rfl⟩)) hsr
        rw [hu1_indep A false ζ i i' z' hi hrV' hsame_f,
          hu1_indep A true ζ⁻¹ i i' z' hi' hrV' hsr,
          (hu2_mark.1 A).2.2 ζ i' hζ hsame_f.1 hsr.1, Matrix.mulVec_smul]
    · intro a ζ i hi
      have ⟨hsr, hrV'⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
      let i' := (repV' (m₂ 0 a ζ)).1
      let z' := (repV' (m₂ 0 a ζ)).2
      have hq_eta : (i', z') = repV' (m₂ 0 a ζ) := Prod.mk.eta
      have hi_f' : AtlasInChart O₁ (f' (i', z')) i := by
        rw [hq_eta]; simpa only [m₁, hχ0] using hi
      have hdet := cr_f_det_ne_zero hA₂ hA₁ (fun j' => (hV'.1 j').1) (fun j => (hV.1 j).1)
        (fun j' => (hV'.1 j').2) (fun j => (hV.1 j).2) hf' hf (fun q p h => hf'f p q h) hrV' hi_f'
        (by rw [hq_eta]; simpa only [m₁, hχ0] using hm1_0_inV a ζ)
      let J := transJac (fun z => atlasCoord φ₁ (f' (i', z)) i) z'
      have hli2 := hu2_mark.2.1 a ζ i' hsr.1
      rw [Fintype.linearIndependent_iff] at hli2 ⊢
      intro c hc
      have hvec : ∑ k : Fin 3, c k • ![curveVel φ₁ (m₁ 0) a ζ i, u₁ 0 a ζ i, u₁ 1 a ζ i] k =
          J.mulVec (∑ k : Fin 3, c k • ![curveVel φ₂ (m₂ 0) a ζ i', u₂ 0 a ζ i', u₂ 1 a ζ i'] k) := by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Matrix.mulVec_add, Matrix.mulVec_smul,
          hvel1_rel a ζ i i' z' hi hrV' hsr, hu1_indep 0 a ζ i i' z' hi hrV' hsr,
          hu1_indep 1 a ζ i i' z' hi hrV' hsr, J]
      rw [hvec] at hc
      have h0 := congrArg (fun v => J⁻¹.mulVec v) hc
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h0
      exact hli2 c h0
    · intro v a ζ i hi
      have ⟨hsr, hrV'⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
      let i' := (repV' (m₂ 0 a ζ)).1
      let z' := (repV' (m₂ 0 a ζ)).2
      have hq_eta : (i', z') = repV' (m₂ 0 a ζ) := Prod.mk.eta
      have hsr_coord : atlasCoord φ₂ (m₂ 0 a ζ) i' = z' := hsr.2
      have hi_f' : AtlasInChart O₁ (f' (i', z')) i := by
        rw [hq_eta]; simpa only [m₁, hχ0] using hi
      obtain ⟨t₂, ht₂⟩ := hu2_mark.2.2 v a ζ i' hsr.1
      refine ⟨t₂, ?_⟩
      have ⟨hOf'_open, hOf'_diff⟩ := cr_isOpen_map_chart hA₁ (fun j' => (hV'.1 j').1) hf' i' i
      have hm2_at : IsAtlasHolAt O₂ φ₂ (fun y : MPt => m₂ y a ζ) 0 i' := by
        obtain ⟨j', hj'_ev, hj'_diff⟩ := hm2_hol_raw a (0, ζ) ⟨hχ0 ▸ (hWm1_sub h0Wm1).2.2.1, Set.mem_univ _⟩
        have hcomp_d : DifferentiableAt ℂ (fun y : MPt => (y, ζ)) 0 :=
          differentiableAt_id.prodMk (differentiableAt_const ζ)
        have hj'0 : AtlasInChart O₂ (m₂ 0 a ζ) j' := hj'_ev.self_of_nhds
        have hOj'i' := (cr_atlasCoord_mem_O hA₂ hj'0 hsr.1).1
        have hcm_j' : DifferentiableAt ℂ
            ((fun p : MPt × ℂ => atlasCoord φ₂ (m₂ p.1 a p.2) j') ∘ (fun y : MPt => (y, ζ))) 0 :=
          hj'_diff.comp 0 hcomp_d
        have hev_j' : ∀ᶠ y in 𝓝 (0 : MPt), AtlasInChart O₂ (m₂ y a ζ) j' ∧
            atlasCoord φ₂ (m₂ y a ζ) j' ∈ O₂ j' i' :=
          Filter.inter_mem (hcomp_d.continuousAt.preimage_mem_nhds hj'_ev)
            (hcm_j'.continuousAt.preimage_mem_nhds ((hA₂.2.1 j' i').1.mem_nhds hOj'i'))
        refine ⟨hev_j'.mono fun y hy => (hA₂.2.2.2.2.2.2.1 _ j' i' _ hy.1 hy.2).1, ?_⟩
        have hc2 : DifferentiableAt ℂ
            (φ₂ j' i' ∘ (fun y : MPt => atlasCoord φ₂ (m₂ y a ζ) j')) 0 :=
          ((hA₂.2.2.2.1 j' i').differentiableAt ((hA₂.2.1 j' i').1.mem_nhds hOj'i')).comp 0 hcm_j'
        exact hc2.congr_of_eventuallyEq (hev_j'.mono fun y hy => (hA₂.2.2.2.2.2.2.1 _ j' i' _ hy.1 hy.2).2.symm)
      have hline_s : HasDerivAt (fun s : ℂ => χ (s • v)) v 0 := by
        have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by
          simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const v
        have h2 : HasFDerivAt χ (ContinuousLinearMap.id ℂ MPt) ((0 : ℂ) • v) := by
          rw [zero_smul]; exact hDχ0
        exact h2.comp_hasDerivAt 0 h1
      have hdir2 : HasDerivAt (fun s : ℂ => atlasCoord φ₂ (m₂ (χ (s • v)) a ζ) i')
          (deriv (fun s : ℂ => atlasCoord φ₂ (m₂ (s • v) a ζ) i') 0) 0 := by
        have hdir_lin : HasDerivAt (fun s : ℂ => atlasCoord φ₂ (m₂ (s • v) a ζ) i')
            (fderiv ℂ (fun y : MPt => atlasCoord φ₂ (m₂ y a ζ) i') 0 v) 0 := by
          have h1 : HasDerivAt (fun s : ℂ => s • v) v 0 := by
            simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const v
          have h2 : HasFDerivAt (fun y : MPt => atlasCoord φ₂ (m₂ y a ζ) i')
              (fderiv ℂ (fun y : MPt => atlasCoord φ₂ (m₂ y a ζ) i') 0) ((0 : ℂ) • v) := by
            rw [zero_smul]; exact hm2_at.2.hasFDerivAt
          exact h2.comp_hasDerivAt 0 h1
        rw [hdir_lin.deriv]
        have h2 : HasFDerivAt (fun y : MPt => atlasCoord φ₂ (m₂ y a ζ) i')
            (fderiv ℂ (fun y : MPt => atlasCoord φ₂ (m₂ y a ζ) i') 0) (χ ((0 : ℂ) • v)) := by
          rw [zero_smul, hχ0]; exact hm2_at.2.hasFDerivAt
        exact h2.comp_hasDerivAt 0 hline_s
      have hd_f' : HasFDerivAt (fun z => atlasCoord φ₁ (f' (i', z)) i)
          (fderiv ℂ (fun z => atlasCoord φ₁ (f' (i', z)) i) z') (atlasCoord φ₂ (m₂ (χ ((0 : ℂ) • v)) a ζ) i') := by
        rw [zero_smul, hχ0, hsr_coord]; exact (hOf'_diff.differentiableAt (hOf'_open.mem_nhds ⟨hrV', hi_f'⟩)).hasFDerivAt
      have hev_s : (fun s : ℂ => atlasCoord φ₁ (m₁ (s • v) a ζ) i) =ᶠ[𝓝 (0 : ℂ)]
          fun s : ℂ => atlasCoord φ₁ (f' (i', atlasCoord φ₂ (m₂ (χ (s • v)) a ζ) i')) i := by
        have hsc : ContinuousAt (fun s : ℂ => s • v) 0 := continuousAt_id.smul continuousAt_const
        filter_upwards [hsc.preimage_mem_nhds (by rw [zero_smul]; exact hWm1_open.mem_nhds h0Wm1),
          hline_s.continuousAt.tendsto.eventually (by rw [zero_smul, hχ0]; exact hm2_at.1 :
            ∀ᶠ y in 𝓝 (χ ((0 : ℂ) • v)), AtlasInChart O₂ (m₂ y a ζ) i'),
          hdir2.continuousAt.preimage_mem_nhds (hOf'_open.mem_nhds ⟨by rw [zero_smul, hχ0, hsr_coord]; exact hrV',
            by rw [zero_smul, hχ0, hsr_coord]; exact hi_f'⟩)] with s hs1 hs2 hs3
        have ⟨hsrs, hrV's⟩ := hrepV' (m₂ (χ (s • v)) a ζ) (hm2_inV' (s • v) hs1 a ζ)
        have hsm := hf'.1 (repV' (m₂ (χ (s • v)) a ζ)) (i', atlasCoord φ₂ (m₂ (χ (s • v)) a ζ) i') hrV's hs3.1
          (cr_atlasSame_trans hA₂ (cr_atlasSame_symm hA₂ hsrs) ⟨hs2, rfl⟩)
        exact (cr_atlasSame_inChart hA₁ (cr_atlasSame_symm hA₁ hsm) hs3.2).2
      have hdir1 : deriv (fun s : ℂ => atlasCoord φ₁ (m₁ (s • v) a ζ) i) 0 =
          (transJac (fun z => atlasCoord φ₁ (f' (i', z)) i) z').mulVec
            (deriv (fun s : ℂ => atlasCoord φ₂ (m₂ (s • v) a ζ) i') 0) := by
        rw [cr_transJac_mulVec]
        exact ((hd_f'.comp_hasDerivAt 0 hdir2).congr_of_eventuallyEq hev_s).deriv
      rw [hdir1, hvel1_rel a ζ i i' z' hi hrV' hsr]
      have hu1_sum : ∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff a ζ A') • u₁ A a ζ i =
          (transJac (fun z => atlasCoord φ₁ (f' (i', z)) i) z').mulVec
            (∑ A : SpinIndex, (∑ A' : SpinIndex, v (A, A') * p1LinearCoeff a ζ A') • u₂ A a ζ i') := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Matrix.mulVec_smul, hu1_indep A a ζ i i' z' hi hrV' hsr]
      rw [hu1_sum, ← Matrix.mulVec_sub, ← Matrix.mulVec_smul, ht₂]
  -- Define `k₁` via `repV` and `repV'`, prove chart-independence, central calibration, and root calibration
  let k₁ : Bool → ℂ → ι → ℂ := fun a ζ i =>
    let p := repV (m₁ 0 a ζ)
    let q := repV' (m₂ 0 a ζ)
    (lam₁ p.1 i p.2)⁻¹ * E_L p.1 q.1 p.2 * k₂ a ζ q.1
  have hk1_indep : ∀ a ζ i (i₁ : ι) (y₁ : Fin 3 → ℂ) (i' : κ'),
      AtlasInChart O₁ (m₁ 0 a ζ) i → y₁ ∈ V i₁ → AtlasSame O₁ φ₁ (m₁ 0 a ζ) (i₁, y₁) →
      AtlasInChart O₂ (m₂ 0 a ζ) i' →
      AtlasInChart O₂ (f (i₁, y₁)) i' ∧
      atlasCoord φ₂ (f (i₁, y₁)) i' = atlasCoord φ₂ (m₂ 0 a ζ) i' ∧
      k₁ a ζ i = (lam₁ i₁ i y₁)⁻¹ * E_L i₁ i' y₁ * k₂ a ζ i' := by
    intro a ζ i i₁ y₁ i' hi hy1V hsy1 hi'
    have hf1_same : AtlasSame O₂ φ₂ (f (i₁, y₁)) (m₂ 0 a ζ) := hm1_f_back a ζ (i₁, y₁) hy1V hsy1
    have hfi' := cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hf1_same) hi'
    refine ⟨hfi'.1, hfi'.2, ?_⟩
    have ⟨hsp, hpV⟩ := hrepV (m₁ 0 a ζ) (hm1_0_inV a ζ)
    have ⟨hsq, _⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
    let p := repV (m₁ 0 a ζ)
    let q := repV' (m₂ 0 a ζ)
    have hfp_same : AtlasSame O₂ φ₂ (f p) (m₂ 0 a ζ) := hm1_f_back a ζ p hpV hsp
    have hfq := cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hfp_same) hsq.1
    have hp_y1 : AtlasSame O₁ φ₁ p (i₁, y₁) := cr_atlasSame_trans hA₁ (cr_atlasSame_symm hA₁ hsp) hsy1
    have hp_y1_c : φ₁ p.1 i₁ p.2 = y₁ := hp_y1.2
    have hpi : p.2 ∈ O₁ p.1 i := (cr_atlasSame_inChart hA₁ hsp hi).1
    have hy1i : y₁ ∈ O₁ i₁ i := (cr_atlasSame_inChart hA₁ hsy1 hi).1
    have hE := hE_tr p.1 i₁ q.1 i' p.2 y₁ hpV hy1V hp_y1 hfq.1 hfi'.1
    have hk2_tr := hk2_cal.2.1 a ζ q.1 i' hsq.1 hi'
    have hlam1_coc : lam₁ i₁ i y₁ * lam₁ p.1 i₁ p.2 = lam₁ p.1 i p.2 := by
      have h := hLB₁.2.2 p.1 i₁ i p.2 hp_y1.1 (by rw [hp_y1_c]; exact hy1i)
      rwa [hp_y1_c] at h
    have hlam1_ne1 : lam₁ p.1 i₁ p.2 ≠ 0 := cr_lam_ne_zero hA₁ hLB₁ hp_y1.1
    have hlam1_ne2 : lam₁ i₁ i y₁ ≠ 0 := cr_lam_ne_zero hA₁ hLB₁ hy1i
    have hlam2_ne : lam₂ q.1 i' (atlasCoord φ₂ (m₂ 0 a ζ) q.1) ≠ 0 :=
      cr_lam_ne_zero hA₂ hLB₂ (cr_atlasCoord_mem_O hA₂ hsq.1 hi').1
    rw [hfq.2] at hE
    dsimp only [k₁]
    rw [hk2_tr, ← hlam1_coc, mul_inv]
    have hE' : E_L i₁ i' y₁ = (lam₁ p.1 i₁ p.2)⁻¹ * (lam₂ q.1 i' (atlasCoord φ₂ (m₂ 0 a ζ) q.1) * E_L p.1 q.1 p.2) := by
      rw [← hE]; field_simp [hlam1_ne1]
    rw [hE']
    field_simp [hlam1_ne1, hlam1_ne2, hlam2_ne]
    ring
  have hk1_cal : IsLineCentralCalibration O₁ φ₁ lam₁ τ₁ (m₁ 0) k₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a i ζ₀ hζ₀
      have hζ₀' : AtlasInChart O₁ (m₁ 0 a ζ₀) i := hζ₀
      have ⟨hsp, hpV⟩ := hrepV (m₁ 0 a ζ₀) (hm1_0_inV a ζ₀)
      have ⟨hsq, _⟩ := hrepV' (m₂ 0 a ζ₀) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ₀)
      let i₁ := (repV (m₁ 0 a ζ₀)).1
      let y₁ := (repV (m₁ 0 a ζ₀)).2
      let i' := (repV' (m₂ 0 a ζ₀)).1
      have hsp_coord : atlasCoord φ₁ (m₁ 0 a ζ₀) i₁ = y₁ := hsp.2
      have ⟨hSi_open, _⟩ := cr_isOpen_and_diffOn hA₁ isOpen_univ (hm1_0_hol a) i
      have ⟨hSi1_open, hSi1_diff⟩ := cr_isOpen_and_diffOn hA₁ isOpen_univ (hm1_0_hol a) i₁
      have ⟨hSi'_open, _⟩ := cr_isOpen_and_diffOn hA₂ isOpen_univ (hm2_0_hol a) i'
      have ⟨hOf_open, _⟩ := cr_isOpen_map_chart hA₂ (fun j => (hV.1 j).1) hf i₁ i'
      have hy1_i : y₁ ∈ O₁ i₁ i := (cr_atlasSame_inChart hA₁ hsp hζ₀').1
      have hfi'0 : AtlasInChart O₂ (f (i₁, y₁)) i' := (hk1_indep a ζ₀ i i₁ y₁ i' hζ₀' hpV hsp hsq.1).1
      have hy_diff : DifferentiableAt ℂ (fun w => atlasCoord φ₁ (m₁ 0 a w) i₁) ζ₀ :=
        hSi1_diff.differentiableAt (hSi1_open.mem_nhds ⟨trivial, hsp.1⟩)
      have hlam_d : DifferentiableAt ℂ (fun w => (lam₁ i₁ i (atlasCoord φ₁ (m₁ 0 a w) i₁))⁻¹) ζ₀ := by
        have hd1 : DifferentiableAt ℂ (lam₁ i₁ i ∘ fun w => atlasCoord φ₁ (m₁ 0 a w) i₁) ζ₀ :=
          ((hLB₁.1 i₁ i).differentiableAt ((hA₁.2.1 i₁ i).1.mem_nhds (by rw [hsp_coord]; exact hy1_i))).comp ζ₀ hy_diff
        exact hd1.inv (by rw [Function.comp_apply, hsp_coord]; exact cr_lam_ne_zero hA₁ hLB₁ hy1_i)
      have hE_d : DifferentiableAt ℂ (fun w => E_L i₁ i' (atlasCoord φ₁ (m₁ 0 a w) i₁)) ζ₀ :=
        ((hE_diff i₁ i').differentiableAt
          (hOf_open.mem_nhds ⟨by rw [hsp_coord]; exact hpV, by rw [hsp_coord]; exact hfi'0⟩)).comp ζ₀ hy_diff
      have hk2_d : DifferentiableAt ℂ (fun w => k₂ a w i') ζ₀ :=
        (hk2_cal.1 a i' ζ₀ hsq.1).differentiableAt
          (Filter.mem_of_superset (hSi'_open.mem_nhds ⟨trivial, hsq.1⟩) fun _ h => h.2)
      have hev : (fun w => k₁ a w i) =ᶠ[𝓝 ζ₀]
          fun w => (lam₁ i₁ i (atlasCoord φ₁ (m₁ 0 a w) i₁))⁻¹ *
            E_L i₁ i' (atlasCoord φ₁ (m₁ 0 a w) i₁) * k₂ a w i' := by
        filter_upwards [Filter.mem_of_superset (hSi_open.mem_nhds ⟨trivial, hζ₀'⟩) fun _ h => h.2,
          Filter.mem_of_superset (hSi1_open.mem_nhds ⟨trivial, hsp.1⟩) fun _ h => h.2,
          Filter.mem_of_superset (hSi'_open.mem_nhds ⟨trivial, hsq.1⟩) fun _ h => h.2,
          hy_diff.continuousAt.preimage_mem_nhds ((hV.1 i₁).1.mem_nhds (by rw [hsp_coord]; exact hpV))]
          with w hwi hwi1 hwi' hwV
        exact (hk1_indep a w i i₁ (atlasCoord φ₁ (m₁ 0 a w) i₁) i' hwi hwV ⟨hwi1, rfl⟩ hwi').2.2
      exact (((hlam_d.fun_mul hE_d).fun_mul hk2_d).congr_of_eventuallyEq hev).differentiableWithinAt
    · intro a ζ i j hi hj
      have ⟨hsp, hpV⟩ := hrepV (m₁ 0 a ζ) (hm1_0_inV a ζ)
      have ⟨hsq, _⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
      let p := repV (m₁ 0 a ζ)
      let q := repV' (m₂ 0 a ζ)
      have hpi := cr_atlasSame_inChart hA₁ hsp hi
      have hpi_c : φ₁ p.1 i p.2 = atlasCoord φ₁ (m₁ 0 a ζ) i := hpi.2
      have hij := cr_atlasCoord_mem_O hA₁ hi hj
      have hcoc : lam₁ i j (atlasCoord φ₁ (m₁ 0 a ζ) i) * lam₁ p.1 i p.2 = lam₁ p.1 j p.2 := by
        have h := hLB₁.2.2 p.1 i j p.2 hpi.1 (by rw [hpi_c]; exact hij.1)
        rwa [hpi_c] at h
      dsimp only [k₁]
      rw [← hcoc, mul_inv]; ring
    · intro ζ i hζ hif hit
      have ⟨hsp, hpV⟩ := hrepV (m₁ 0 true ζ⁻¹) (hm1_0_inV true ζ⁻¹)
      have ⟨hsq, _⟩ := hrepV' (m₂ 0 true ζ⁻¹) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 true ζ⁻¹)
      let p := repV (m₁ 0 true ζ⁻¹)
      let q := repV' (m₂ 0 true ζ⁻¹)
      have hsf_p : AtlasSame O₁ φ₁ (m₁ 0 false ζ) p :=
        cr_atlasSame_trans hA₁ (hm1_emb0.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ, rfl⟩)) hsp
      have hsf_q : AtlasInChart O₂ (m₂ 0 false ζ) q.1 :=
        (cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ (hm2_emb0.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ, rfl⟩))) hsq.1).1
      rw [(hk1_indep false ζ i p.1 p.2 q.1 hif hpV hsf_p hsf_q).2.2,
        (hk1_indep true ζ⁻¹ i p.1 p.2 q.1 hit hpV hsp hsq.1).2.2,
        hk2_cal.2.2.1 ζ q.1 hζ hsf_q hsq.1]
      ring
    · intro a ζ i hi
      have ⟨hsp, hpV⟩ := hrepV (m₁ 0 a ζ) (hm1_0_inV a ζ)
      have ⟨hsq, _⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
      let p := repV (m₁ 0 a ζ)
      let q := repV' (m₂ 0 a ζ)
      have hpi : p.2 ∈ O₁ p.1 i := (cr_atlasSame_inChart hA₁ hsp hi).1
      have hfq : AtlasInChart O₂ (f p) q.1 := (hk1_indep a ζ i p.1 p.2 q.1 hi hpV hsp hsq.1).1
      dsimp only [k₁]
      exact mul_ne_zero
        (mul_ne_zero (inv_ne_zero (cr_lam_ne_zero hA₁ hLB₁ hpi)) (hE_cal p.1 q.1 p.2 hpV hfq).1)
        (hk2_cal.2.2.2.1 a ζ q.1 hsq.1)
    · intro a ζ i hi
      have ⟨hsp, hpV⟩ := hrepV (m₁ 0 a ζ) (hm1_0_inV a ζ)
      have ⟨hsq, hqV'⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
      let p := repV (m₁ 0 a ζ)
      let q := repV' (m₂ 0 a ζ)
      have hsp_coord : atlasCoord φ₁ (m₁ 0 a ζ) p.1 = p.2 := hsp.2
      have hsq_coord : atlasCoord φ₂ (m₂ 0 a ζ) q.1 = q.2 := hsq.2
      have ⟨hfq_in, hfq_coord, _⟩ := hk1_indep a ζ i p.1 p.2 q.1 hi hpV hsp hsq.1
      have hpi := cr_atlasSame_inChart hA₁ hsp hi
      have hpi_c : φ₁ p.1 i p.2 = atlasCoord φ₁ (m₁ 0 a ζ) i := hpi.2
      have hvel_φ : curveVel φ₁ (m₁ 0) a ζ i =
          fderiv ℂ (φ₁ p.1 i) p.2 (curveVel φ₁ (m₁ 0) a ζ p.1) := by
        have ⟨hSp_open, hSp_diff⟩ := cr_isOpen_and_diffOn hA₁ isOpen_univ (hm1_0_hol a) p.1
        have hd1 : HasDerivAt (fun w => atlasCoord φ₁ (m₁ 0 a w) p.1) (curveVel φ₁ (m₁ 0) a ζ p.1) ζ :=
          (hSp_diff.differentiableAt (hSp_open.mem_nhds ⟨trivial, hsp.1⟩)).hasDerivAt
        have hfd : HasFDerivAt (φ₁ p.1 i) (fderiv ℂ (φ₁ p.1 i) p.2) (atlasCoord φ₁ (m₁ 0 a ζ) p.1) := by
          rw [hsp_coord]; exact ((hA₁.2.2.2.1 p.1 i).differentiableAt ((hA₁.2.1 p.1 i).1.mem_nhds hpi.1)).hasFDerivAt
        have hev : (fun w => atlasCoord φ₁ (m₁ 0 a w) i) =ᶠ[𝓝 ζ]
            fun w => φ₁ p.1 i (atlasCoord φ₁ (m₁ 0 a w) p.1) := by
          filter_upwards [Filter.mem_of_superset (hSp_open.mem_nhds ⟨trivial, hsp.1⟩) fun _ h => h.2,
            hd1.continuousAt.preimage_mem_nhds ((hA₁.2.1 p.1 i).1.mem_nhds (by rw [hsp_coord]; exact hpi.1))]
            with w hw1 hw2
          exact (hA₁.2.2.2.2.2.2.1 (m₁ 0 a w).1 p.1 i (m₁ 0 a w).2 hw1 hw2).2.symm
        exact ((hfd.comp_hasDerivAt ζ hd1).congr_of_eventuallyEq hev).deriv
      have hvel_f : fderiv ℂ (fun y' => atlasCoord φ₂ (f (p.1, y')) q.1) p.2 (curveVel φ₁ (m₁ 0) a ζ p.1) =
          curveVel φ₂ (m₂ 0) a ζ q.1 := by
        have hinv := (cr_f_inv_jac hA₁ hA₂ (fun j => (hV.1 j).1) (fun j' => (hV'.1 j').1)
          (fun j => (hV.1 j).2) (fun j' => (hV'.1 j').2) hf hf' hff' hpV hfq_in
          (by rw [hfq_coord, hsq_coord]; exact hqV')).2.2
        have hv1 := hvel1_rel a ζ p.1 q.1 q.2 hsp.1 hqV' hsq
        rw [← cr_transJac_mulVec, hv1, Matrix.mulVec_mulVec]
        have h1 : transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2 *
            transJac (fun y' => atlasCoord φ₂ (f (p.1, y')) q.1) p.2 = 1 := by
          rwa [hfq_coord, hsq_coord] at hinv
        have hA_det : (transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2).det ≠ 0 := by
          intro h0; have hd := congrArg Matrix.det h1
          rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
        have hAu := isUnit_iff_ne_zero.mpr hA_det
        have hBeq : transJac (fun y' => atlasCoord φ₂ (f (p.1, y')) q.1) p.2 =
            (transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2)⁻¹ := by
          calc transJac (fun y' => atlasCoord φ₂ (f (p.1, y')) q.1) p.2
              = 1 * transJac (fun y' => atlasCoord φ₂ (f (p.1, y')) q.1) p.2 := (Matrix.one_mul _).symm
            _ = ((transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2)⁻¹ *
                  transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2) *
                  transJac (fun y' => atlasCoord φ₂ (f (p.1, y')) q.1) p.2 := by
                    rw [Matrix.nonsing_inv_mul _ hAu]
            _ = (transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2)⁻¹ *
                  (transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2 *
                  transJac (fun y' => atlasCoord φ₂ (f (p.1, y')) q.1) p.2) := Matrix.mul_assoc _ _ _
            _ = (transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2)⁻¹ := by rw [h1, Matrix.mul_one]
        have hcomm : transJac (fun y' => atlasCoord φ₂ (f (p.1, y')) q.1) p.2 *
            transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2 = 1 := by
          rw [hBeq, Matrix.nonsing_inv_mul _ hAu]
        rw [hcomm, Matrix.one_mulVec]
      have hτ_1 := hτ₁_tr p.1 i p.2 hpi.1 (curveVel φ₁ (m₁ 0) a ζ p.1)
      have hτ_2 := (hE_cal p.1 q.1 p.2 hpV hfq_in).2.2 (curveVel φ₁ (m₁ 0) a ζ p.1)
      have hlam_ne : lam₁ p.1 i p.2 ≠ 0 := cr_lam_ne_zero hA₁ hLB₁ hpi.1
      rw [hpi_c, ← hvel_φ] at hτ_1
      rw [hfq_coord, hvel_f] at hτ_2
      have hk2_eq := hk2_cal.2.2.2.2 a ζ q.1 hsq.1
      dsimp only [k₁]
      calc ((lam₁ p.1 i p.2)⁻¹ * E_L p.1 q.1 p.2 * k₂ a ζ q.1) ^ 2 *
            τ₁ i (atlasCoord φ₁ (m₁ 0 a ζ) i) (curveVel φ₁ (m₁ 0) a ζ i)
          = (lam₁ p.1 i p.2)⁻¹ ^ 2 * (E_L p.1 q.1 p.2 ^ 2 * k₂ a ζ q.1 ^ 2) *
            (lam₁ p.1 i p.2 ^ 2 * τ₁ p.1 p.2 (curveVel φ₁ (m₁ 0) a ζ p.1)) := by rw [hτ_1]; ring
        _ = k₂ a ζ q.1 ^ 2 * (E_L p.1 q.1 p.2 ^ 2 * τ₁ p.1 p.2 (curveVel φ₁ (m₁ 0) a ζ p.1)) := by
            field_simp [hlam_ne]
        _ = k₂ a ζ q.1 ^ 2 * τ₂ q.1 (atlasCoord φ₂ (m₂ 0 a ζ) q.1) (curveVel φ₂ (m₂ 0) a ζ q.1) := by
            rw [hτ_2]
        _ = if a then 1 else -1 := hk2_eq
  have hroot1 : IsOrdinaryRootCalibration O₁ φ₁ m₁ aK₁ k₁ u₁ := by
    intro a ζ i hi
    have ⟨hsp, hpV⟩ := hrepV (m₁ 0 a ζ) (hm1_0_inV a ζ)
    have ⟨hsq, hqV'⟩ := hrepV' (m₂ 0 a ζ) (by simpa only [hχ0] using hm2_inV' 0 h0Wm1 a ζ)
    let p := repV (m₁ 0 a ζ)
    let q := repV' (m₂ 0 a ζ)
    have hq_eta : (q.1, q.2) = q := Prod.mk.eta
    have hsq_coord : atlasCoord φ₂ (m₂ 0 a ζ) q.1 = q.2 := hsq.2
    have ⟨hfq_in, hfq_coord, _⟩ := hk1_indep a ζ i p.1 p.2 q.1 hi hpV hsp hsq.1
    have hpi := cr_atlasSame_inChart hA₁ hsp hi
    have hpi_c : φ₁ p.1 i p.2 = atlasCoord φ₁ (m₁ 0 a ζ) i := hpi.2
    let J_f := transJac (fun y' => atlasCoord φ₂ (f (p.1, y')) q.1) p.2
    let J_φ := transJac (φ₁ p.1 i) p.2
    let J_f' := transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) i) q.2
    have hinv := cr_f_inv_jac hA₁ hA₂ (fun j => (hV.1 j).1) (fun j' => (hV'.1 j').1)
      (fun j => (hV.1 j).2) (fun j' => (hV'.1 j').2) hf hf' hff' hpV hfq_in
      (by rw [hfq_coord, hsq_coord]; exact hqV')
    have hinv1 : AtlasInChart O₁ (f' (q.1, q.2)) p.1 := by
      have h := hinv.1; rwa [hfq_coord, hsq_coord] at h
    have hinv21 : atlasCoord φ₁ (f' (q.1, q.2)) p.1 = p.2 := by
      have h := hinv.2.1; rwa [hfq_coord, hsq_coord] at h
    have hinv22 : transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2 * J_f = 1 := by
      have h := hinv.2.2; rwa [hfq_coord, hsq_coord] at h
    have hcomp_f' : J_f' = J_φ * transJac (fun z => atlasCoord φ₁ (f' (q.1, z)) p.1) q.2 := by
      have hφ2_self : φ₂ q.1 q.1 q.2 = q.2 := (hA₂.2.2.1 q.1).2 q.2 ((hV'.1 q.1).2 hqV')
      have hc := cr_trans_f_comp_phi hA₂ hA₁ (fun j' => (hV'.1 j').1) hf'
        ((hA₂.2.2.1 q.1).1.symm ▸ (hV'.1 q.1).2 hqV') hqV'
        (by rw [hφ2_self]; exact hqV') hinv1
        (by rw [hφ2_self, hq_eta]; simpa only [m₁, hχ0, q] using hi)
      have hφid : transJac (φ₂ q.1 q.1) q.2 = 1 := cr_transJac_of_eventually_id
        (Filter.mem_of_superset ((hA₂.1 q.1).mem_nhds ((hV'.1 q.1).2 hqV')) fun z hz => (hA₂.2.2.1 q.1).2 z hz)
      rw [hφ2_self, hφid, Matrix.mul_one, hinv21] at hc
      exact hc
    have hJ_prod : J_f' * J_f = J_φ := by
      rw [hcomp_f', Matrix.mul_assoc, hinv22, Matrix.mul_one]
    have hdet_prod : J_f'.det * J_f.det = J_φ.det := by
      rw [← Matrix.det_mul, hJ_prod]
    have hdet_rows : (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₁ (m₁ 0) a ζ i,
        u₁ 0 a ζ i, u₁ 1 a ζ i]).det =
        J_f'.det * (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₂ (m₂ 0) a ζ q.1,
          u₂ 0 a ζ q.1, u₂ 1 a ζ q.1]).det := by
      have hv := hvel1_rel a ζ i q.1 q.2 hi hqV' hsq
      have hu0 := hu1_indep 0 a ζ i q.1 q.2 hi hqV' hsq
      have hu1 := hu1_indep 1 a ζ i q.1 q.2 hi hqV' hsq
      rw [hv, hu0, hu1, ← Matrix.mulVec_smul]
      exact cr_det_mulVec J_f' _ _ _
    have haK1_eq := haK₁_tr p.1 i p.2 hpi.1
    rw [hpi_c] at haK1_eq
    have haK2_eq := (hE_cal p.1 q.1 p.2 hpV hfq_in).2.1
    rw [hfq_coord] at haK2_eq
    have hr2 := hroot2 a ζ q.1 hsq.1
    have hlam_ne : lam₁ p.1 i p.2 ≠ 0 := cr_lam_ne_zero hA₁ hLB₁ hpi.1
    have hJf_ne : J_f.det ≠ 0 := cr_f_det_ne_zero hA₁ hA₂ (fun j => (hV.1 j).1) (fun j' => (hV'.1 j').1)
      (fun j => (hV.1 j).2) (fun j' => (hV'.1 j').2) hf hf' hff' hpV hfq_in
      ⟨q, ⟨hfq_in, hfq_coord.trans hsq_coord⟩, hqV'⟩
    dsimp only [k₁]
    rw [hdet_rows]
    have h1 : aK₁ i (atlasCoord φ₁ (m₁ 0 a ζ) i) * (lam₁ p.1 i p.2)⁻¹ ^ 4 * J_φ.det = aK₁ p.1 p.2 := by
      calc aK₁ i (atlasCoord φ₁ (m₁ 0 a ζ) i) * (lam₁ p.1 i p.2)⁻¹ ^ 4 * J_φ.det
          = (aK₁ i (atlasCoord φ₁ (m₁ 0 a ζ) i) * J_φ.det) * (lam₁ p.1 i p.2)⁻¹ ^ 4 := by ring
        _ = (lam₁ p.1 i p.2 ^ 4 * aK₁ p.1 p.2) * (lam₁ p.1 i p.2)⁻¹ ^ 4 := by rw [haK1_eq]
        _ = aK₁ p.1 p.2 := by field_simp [hlam_ne]
    have h2 : aK₁ i (atlasCoord φ₁ (m₁ 0 a ζ) i) * (lam₁ p.1 i p.2)⁻¹ ^ 4 * E_L p.1 q.1 p.2 ^ 4 * J_f'.det =
        aK₂ q.1 (atlasCoord φ₂ (m₂ 0 a ζ) q.1) := by
      apply mul_right_cancel₀ hJf_ne
      calc aK₁ i (atlasCoord φ₁ (m₁ 0 a ζ) i) * (lam₁ p.1 i p.2)⁻¹ ^ 4 * E_L p.1 q.1 p.2 ^ 4 * J_f'.det * J_f.det
          = (aK₁ i (atlasCoord φ₁ (m₁ 0 a ζ) i) * (lam₁ p.1 i p.2)⁻¹ ^ 4 * (J_f'.det * J_f.det)) *
              E_L p.1 q.1 p.2 ^ 4 := by ring
        _ = (aK₁ i (atlasCoord φ₁ (m₁ 0 a ζ) i) * (lam₁ p.1 i p.2)⁻¹ ^ 4 * J_φ.det) *
              E_L p.1 q.1 p.2 ^ 4 := by rw [hdet_prod]
        _ = E_L p.1 q.1 p.2 ^ 4 * aK₁ p.1 p.2 := by rw [h1]; ring
        _ = aK₂ q.1 (atlasCoord φ₂ (m₂ 0 a ζ) q.1) * J_f.det := haK2_eq.symm
    calc aK₁ i (atlasCoord φ₁ (m₁ 0 a ζ) i) *
          ((lam₁ p.1 i p.2)⁻¹ * E_L p.1 q.1 p.2 * k₂ a ζ q.1) ^ 4 *
          (J_f'.det * (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₂ (m₂ 0) a ζ q.1,
            u₂ 0 a ζ q.1, u₂ 1 a ζ q.1]).det)
        = (aK₁ i (atlasCoord φ₁ (m₁ 0 a ζ) i) * (lam₁ p.1 i p.2)⁻¹ ^ 4 * E_L p.1 q.1 p.2 ^ 4 * J_f'.det) *
            k₂ a ζ q.1 ^ 4 *
            (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₂ (m₂ 0) a ζ q.1,
              u₂ 0 a ζ q.1, u₂ 1 a ζ q.1]).det := by ring
      _ = aK₂ q.1 (atlasCoord φ₂ (m₂ 0 a ζ) q.1) * k₂ a ζ q.1 ^ 4 *
            (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₂ (m₂ 0) a ζ q.1,
              u₂ 0 a ζ q.1, u₂ 1 a ζ q.1]).det := by rw [h2]
      _ = 1 := hr2
  exact ⟨E₁, m₁, k₁, u₁, hE1_gram, ⟨W_m1, hWm1_open.mem_nhds h0Wm1, hm1_hol⟩,
    hm1_img, hm1_emb0, hu1_mark, hk1_cal, hroot1⟩

/-! ### Part C: Root- and `κ`-Calibrated Lift `f_L` (`E`) Existence -/

private lemma cr_Q_trans {ι κ' : Type}
    {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
    {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
    {V : ι → Set (Fin 3 → ℂ)} {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)}
    (hA₁ : IsHoloAtlas 3 U₁ O₁ φ₁) (hA₂ : IsHoloAtlas 3 U₂ O₂ φ₂)
    (haK₁_nz : ∀ i, ∀ y ∈ U₁ i, aK₁ i y ≠ 0)
    (haK₁_tr : ∀ i j, ∀ y ∈ O₁ i j, aK₁ j (φ₁ i j y) * (transJac (φ₁ i j) y).det = lam₁ i j y ^ 4 * aK₁ i y)
    (haK₂_tr : ∀ i' j', ∀ z ∈ O₂ i' j', aK₂ j' (φ₂ i' j' z) * (transJac (φ₂ i' j') z).det = lam₂ i' j' z ^ 4 * aK₂ i' z)
    (hV_open : ∀ i, IsOpen (V i)) (hV_sub : ∀ i, V i ⊆ U₁ i) (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f)
    {i₁ i₂ : ι} {i₁' i₂' : κ'} {y : Fin 3 → ℂ}
    (hyO : y ∈ O₁ i₁ i₂) (hy1 : y ∈ V i₁) (hy2 : φ₁ i₁ i₂ y ∈ V i₂)
    (hi1' : AtlasInChart O₂ (f (i₁, y)) i₁') (hi2' : AtlasInChart O₂ (f (i₂, φ₁ i₁ i₂ y)) i₂') :
    (aK₂ i₂' (atlasCoord φ₂ (f (i₂, φ₁ i₁ i₂ y)) i₂') *
      (transJac (fun z => atlasCoord φ₂ (f (i₂, z)) i₂') (φ₁ i₁ i₂ y)).det / aK₁ i₂ (φ₁ i₁ i₂ y)) *
        lam₁ i₁ i₂ y ^ 4 =
    lam₂ i₁' i₂' (atlasCoord φ₂ (f (i₁, y)) i₁') ^ 4 *
      (aK₂ i₁' (atlasCoord φ₂ (f (i₁, y)) i₁') *
        (transJac (fun z => atlasCoord φ₂ (f (i₁, z)) i₁') y).det / aK₁ i₁ y) := by
  have hcomp := cr_trans_f_comp_phi hA₁ hA₂ hV_open hf hyO hy1 hy2 hi1' hi2'
  have hdet_eq : (transJac (fun z => atlasCoord φ₂ (f (i₂, z)) i₂') (φ₁ i₁ i₂ y)).det *
      (transJac (φ₁ i₁ i₂) y).det =
      (transJac (φ₂ i₁' i₂') (atlasCoord φ₂ (f (i₁, y)) i₁')).det *
      (transJac (fun z => atlasCoord φ₂ (f (i₁, z)) i₁') y).det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hcomp]
  have hsame : AtlasSame O₂ φ₂ (f (i₁, y)) (f (i₂, φ₁ i₁ i₂ y)) :=
    hf.1 (i₁, y) (i₂, φ₁ i₁ i₂ y) hy1 hy2 ⟨hyO, rfl⟩
  have h2at1 := cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hsame) hi2'
  have hO2 := cr_atlasCoord_mem_O hA₂ hi1' h2at1.1
  have htr1 := haK₁_tr i₁ i₂ y hyO
  have htr2 := haK₂_tr i₁' i₂' (atlasCoord φ₂ (f (i₁, y)) i₁') hO2.1
  rw [hO2.2, h2at1.2] at htr2
  have ha1 : aK₁ i₁ y ≠ 0 := haK₁_nz i₁ y (hV_sub i₁ hy1)
  have ha2 : aK₁ i₂ (φ₁ i₁ i₂ y) ≠ 0 := haK₁_nz i₂ (φ₁ i₁ i₂ y) (hV_sub i₂ hy2)
  have hd1 : (transJac (φ₁ i₁ i₂) y).det ≠ 0 := cr_transJac_phi_det_ne_zero hA₁ hyO
  have hd2 : (transJac (φ₂ i₁' i₂') (atlasCoord φ₂ (f (i₁, y)) i₁')).det ≠ 0 :=
    cr_transJac_phi_det_ne_zero hA₂ hO2.1
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero ha1 ha2) (mul_ne_zero hd1 hd2))
  have hL : (aK₂ i₂' (atlasCoord φ₂ (f (i₂, φ₁ i₁ i₂ y)) i₂') *
      (transJac (fun z => atlasCoord φ₂ (f (i₂, z)) i₂') (φ₁ i₁ i₂ y)).det / aK₁ i₂ (φ₁ i₁ i₂ y)) *
        lam₁ i₁ i₂ y ^ 4 * (aK₁ i₁ y * aK₁ i₂ (φ₁ i₁ i₂ y) *
          ((transJac (φ₁ i₁ i₂) y).det * (transJac (φ₂ i₁' i₂') (atlasCoord φ₂ (f (i₁, y)) i₁')).det)) =
      (aK₂ i₂' (atlasCoord φ₂ (f (i₂, φ₁ i₁ i₂ y)) i₂') *
        (transJac (φ₂ i₁' i₂') (atlasCoord φ₂ (f (i₁, y)) i₁')).det) *
      ((transJac (fun z => atlasCoord φ₂ (f (i₂, z)) i₂') (φ₁ i₁ i₂ y)).det * (transJac (φ₁ i₁ i₂) y).det) *
      (lam₁ i₁ i₂ y ^ 4 * aK₁ i₁ y) := by
    field_simp [ha2]
  have hR : lam₂ i₁' i₂' (atlasCoord φ₂ (f (i₁, y)) i₁') ^ 4 *
      (aK₂ i₁' (atlasCoord φ₂ (f (i₁, y)) i₁') *
        (transJac (fun z => atlasCoord φ₂ (f (i₁, z)) i₁') y).det / aK₁ i₁ y) *
        (aK₁ i₁ y * aK₁ i₂ (φ₁ i₁ i₂ y) *
          ((transJac (φ₁ i₁ i₂) y).det * (transJac (φ₂ i₁' i₂') (atlasCoord φ₂ (f (i₁, y)) i₁')).det)) =
      (lam₂ i₁' i₂' (atlasCoord φ₂ (f (i₁, y)) i₁') ^ 4 * aK₂ i₁' (atlasCoord φ₂ (f (i₁, y)) i₁')) *
      ((transJac (φ₂ i₁' i₂') (atlasCoord φ₂ (f (i₁, y)) i₁')).det *
        (transJac (fun z => atlasCoord φ₂ (f (i₁, z)) i₁') y).det) *
      (aK₁ i₂ (φ₁ i₁ i₂ y) * (transJac (φ₁ i₁ i₂) y).det) := by
    field_simp [ha1]
  rw [hL, hR, htr2, hdet_eq, htr1]

private lemma cr_Q_on_line0 (hOsg : T_holo_osgood) (hMob : T_7_1_p1_line_mobius)
    {ι κ' : Type}
    {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
    {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
    {τ₁ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → ι → ℂ}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
    {τ₂ : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → κ' → ℂ}
    {ψ : MPt → MPt} {V : ι → Set (Fin 3 → ℂ)} {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)}
    (hUnl₁ : IsOrdinaryUnlabeled U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁)
    (hUnl₂ : IsOrdinaryUnlabeled U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂)
    (hψ_an : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0) (hDψ0 : HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0)
    (hV : IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a ζ, p = ℓ₁ 0 a ζ})
    (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f)
    (hlines : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
      AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ x a ζ) (ℓ₂ (ψ x) (r a ζ).1 (r a ζ).2))
    (hlines0 : ∀ a ζ, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ 0 a ζ) (ℓ₂ 0 a ζ))
    {a : Bool} {ζ : ℂ} {i : ι} {i' : κ'}
    (hi : AtlasInChart O₁ (ℓ₁ 0 a ζ) i)
    (hyV : atlasCoord φ₁ (ℓ₁ 0 a ζ) i ∈ V i)
    (hi' : AtlasInChart O₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a ζ) i)) i') :
    AtlasInChart O₂ (ℓ₂ 0 a ζ) i' ∧
    atlasCoord φ₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a ζ) i)) i' = atlasCoord φ₂ (ℓ₂ 0 a ζ) i' ∧
    aK₂ i' (atlasCoord φ₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a ζ) i)) i') *
        (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') (atlasCoord φ₁ (ℓ₁ 0 a ζ) i)).det /
        aK₁ i (atlasCoord φ₁ (ℓ₁ 0 a ζ) i) =
      (κ₁ a ζ i / κ₂ a ζ i') ^ 4 := by
  have hA₁ := hUnl₁.1.1
  have hA₂ := hUnl₂.1.1
  obtain ⟨W₁_0, hW₁_mem, hℓ₁_hol0⟩ := hUnl₁.1.2.2.1
  obtain ⟨W₁, hW₁_sub, hW₁_open, h0W₁⟩ := mem_nhds_iff.mp hW₁_mem
  have hℓ₁_hol : ∀ b, IsAtlasHolOn O₁ φ₁ (W₁ ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ₁ p.1 b p.2) :=
    fun b p hp => hℓ₁_hol0 b p ⟨hW₁_sub hp.1, hp.2⟩
  obtain ⟨W₂_0, hW₂_mem, hℓ₂_hol0⟩ := hUnl₂.1.2.2.1
  obtain ⟨W₂, hW₂_sub, hW₂_open, h0W₂⟩ := mem_nhds_iff.mp hW₂_mem
  have hℓ₂_hol : ∀ b, IsAtlasHolOn O₂ φ₂ (W₂ ×ˢ Set.univ) (fun p : MPt × ℂ => ℓ₂ p.1 b p.2) :=
    fun b p hp => hℓ₂_hol0 b p ⟨hW₂_sub hp.1, hp.2⟩
  have hℓ₂_emb_ev : ∀ᶠ x in 𝓝 (0 : MPt), IsLineEmbedding O₂ φ₂ (ℓ₂ x) :=
    hUnl₂.1.2.2.2.1.mono fun _ h => h.1
  obtain ⟨u₁, hu1_mark, hroot1⟩ := hUnl₁.2
  obtain ⟨u₂, hu2_mark, hroot2⟩ := hUnl₂.2
  let y := atlasCoord φ₁ (ℓ₁ 0 a ζ) i
  have hf_same0 : AtlasSame O₂ φ₂ (f (i, y)) (ℓ₂ 0 a ζ) :=
    cr_atlasMapsTo_eval hA₁ hA₂ hf (hlines0 a ζ) ⟨hi, rfl⟩ hyV
  have hi'2 := cr_atlasSame_inChart hA₂ hf_same0 hi'
  refine ⟨hi'2.1, hi'2.2.symm, ?_⟩
  let J := transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y
  have ⟨hOf_open, hOf_diff⟩ := cr_isOpen_map_chart hA₂ (fun j => (hV.1 j).1) hf i i'
  have ⟨hS1_open, hS1_diff⟩ := cr_isOpen_and_diffOn hA₁ (hW₁_open.prod isOpen_univ) (hℓ₁_hol a) i
  have hvel_eq : J.mulVec (curveVel φ₁ (ℓ₁ 0) a ζ i) = curveVel φ₂ (ℓ₂ 0) a ζ i' := by
    have hℓ1_0 : IsAtlasHolOn O₁ φ₁ Set.univ (ℓ₁ 0 a) := fun w _ => by
      obtain ⟨j, hj, hjd⟩ := hℓ₁_hol a (0, w) ⟨h0W₁, Set.mem_univ _⟩
      have hc : DifferentiableAt ℂ (fun u : ℂ => ((0 : MPt), u)) w :=
        (differentiableAt_const (0 : MPt)).prodMk differentiableAt_id
      exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp w hc⟩
    have ⟨hS1z_open, hS1z_diff⟩ := cr_isOpen_and_diffOn hA₁ isOpen_univ hℓ1_0 i
    have hd1 : HasDerivAt (fun w => atlasCoord φ₁ (ℓ₁ 0 a w) i) (curveVel φ₁ (ℓ₁ 0) a ζ i) ζ :=
      (hS1z_diff.differentiableAt (hS1z_open.mem_nhds ⟨trivial, hi⟩)).hasDerivAt
    have hd_f : HasFDerivAt (fun y' => atlasCoord φ₂ (f (i, y')) i')
        (fderiv ℂ (fun y' => atlasCoord φ₂ (f (i, y')) i') y) (atlasCoord φ₁ (ℓ₁ 0 a ζ) i) :=
      (hOf_diff.differentiableAt (hOf_open.mem_nhds ⟨hyV, hi'⟩)).hasFDerivAt
    have hev : (fun w => atlasCoord φ₂ (ℓ₂ 0 a w) i') =ᶠ[𝓝 ζ]
        fun w => atlasCoord φ₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a w) i)) i' := by
      filter_upwards [Filter.mem_of_superset (hS1z_open.mem_nhds ⟨trivial, hi⟩) fun _ h => h.2,
        hd1.continuousAt.preimage_mem_nhds (hOf_open.mem_nhds ⟨hyV, hi'⟩)] with w hw1 hw2
      have hsm := cr_atlasMapsTo_eval hA₁ hA₂ hf (p₁ := (i, atlasCoord φ₁ (ℓ₁ 0 a w) i))
        (hlines0 a w) ⟨hw1, rfl⟩ hw2.1
      exact (cr_atlasSame_inChart hA₂ hsm hw2.2).2
    rw [cr_transJac_mulVec]
    exact ((hd_f.comp_hasDerivAt ζ hd1).congr_of_eventuallyEq hev).deriv.symm
  have hdir_rel : ∀ v : MPt, ∃ t : ℂ,
      J.mulVec (deriv (fun s : ℂ => atlasCoord φ₁ (ℓ₁ (s • v) a ζ) i) 0) =
        deriv (fun s : ℂ => atlasCoord φ₂ (ℓ₂ (s • v) a ζ) i') 0 +
          t • curveVel φ₂ (ℓ₂ 0) a ζ i' := by
    intro v
    let γ : ℂ → κ' × (Fin 3 → ℂ) := fun s => f (i, atlasCoord φ₁ (ℓ₁ (s • v) a ζ) i)
    let g : ℂ → MPt := fun s => ψ (s • v)
    have hline_an : AnalyticAt ℂ (fun s : ℂ => (s • v, ζ)) 0 :=
      ((analyticAt_id (z := (0 : ℂ))).fun_smul analyticAt_const).prod analyticAt_const
    have hline_d : HasDerivAt (fun s : ℂ => s • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const v
    have hline_s_an : AnalyticAt ℂ (fun s : ℂ => atlasCoord φ₁ (ℓ₁ (s • v) a ζ) i) 0 :=
      (cr_an_fin3 hOsg hS1_open hS1_diff (0, ζ) ⟨⟨h0W₁, Set.mem_univ _⟩, hi⟩).comp_of_eq hline_an
        (by simp)
    have hg_an : AnalyticAt ℂ g 0 :=
      hψ_an.comp_of_eq ((analyticAt_id (z := (0 : ℂ))).fun_smul analyticAt_const) (by simp)
    have hg0 : g 0 = 0 := by simp [g, hψ0]
    have hg_d : HasDerivAt g v 0 := by
      have hfd : HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) ((0 : ℂ) • v) := by
        rw [zero_smul]; exact hDψ0
      exact hfd.comp_hasDerivAt 0 hline_d
    have hγ_in : ∀ᶠ s in 𝓝 (0 : ℂ), AtlasInChart O₂ (γ s) i' :=
      Filter.mem_of_superset (hline_s_an.continuousAt.preimage_mem_nhds
        (hOf_open.mem_nhds (by rw [zero_smul]; exact ⟨hyV, hi'⟩))) fun _ h => h.2
    have hγ_an : AnalyticAt ℂ (fun s => atlasCoord φ₂ (γ s) i') 0 :=
      (cr_an_fin3 hOsg hOf_open hOf_diff y ⟨hyV, hi'⟩).comp_of_eq hline_s_an (by simp [y])
    have hγ0 : AtlasSame O₂ φ₂ (γ 0) (ℓ₂ 0 a ζ) := by simpa only [γ, zero_smul] using hf_same0
    have hγ_ev : ∀ᶠ s in 𝓝 (0 : ℂ), ∃ a' ζ', AtlasSame O₂ φ₂ (γ s) (ℓ₂ (g s) a' ζ') := by
      have h0mem : ((0 : ℂ) • v, ζ) ∈ {p : MPt × ℂ | p ∈ W₁ ×ˢ Set.univ ∧ AtlasInChart O₁ (ℓ₁ p.1 a p.2) i} := by
        rw [zero_smul]; exact ⟨⟨h0W₁, Set.mem_univ _⟩, hi⟩
      filter_upwards [hline_d.continuousAt.tendsto.eventually (by rw [zero_smul]; exact hlines :
          ∀ᶠ z in 𝓝 ((0 : ℂ) • v), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
            AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ z a ζ) (ℓ₂ (ψ z) (r a ζ).1 (r a ζ).2)),
        hline_an.continuousAt.preimage_mem_nhds (hS1_open.mem_nhds h0mem),
        hline_s_an.continuousAt.preimage_mem_nhds
          ((hV.1 i).1.mem_nhds (by rw [zero_smul]; exact hyV))] with s ⟨r, hr⟩ hs1 hsV
      refine ⟨(r a ζ).1, (r a ζ).2, ?_⟩
      exact cr_atlasMapsTo_eval hA₁ hA₂ hf (p₁ := (i, atlasCoord φ₁ (ℓ₁ (s • v) a ζ) i))
        (hr a ζ) ⟨hs1.2, rfl⟩ hsV
    obtain ⟨t_imp, ht_imp⟩ := hMob.2 hA₂ hW₂_open h0W₂ hℓ₂_hol hℓ₂_emb_ev.self_of_nhds
      (hℓ₂_emb_ev.mono fun _ h => h.1) hg_an hg0 hg_d hγ_in hγ_an hγ0 hγ_ev hi'2.1
    refine ⟨t_imp, ?_⟩
    have hchain : deriv (fun s : ℂ => atlasCoord φ₂ (γ s) i') 0 =
        J.mulVec (deriv (fun s : ℂ => atlasCoord φ₁ (ℓ₁ (s • v) a ζ) i) 0) := by
      rw [cr_transJac_mulVec]
      have hfd : HasFDerivAt (fun y' => atlasCoord φ₂ (f (i, y')) i')
          (fderiv ℂ (fun y' => atlasCoord φ₂ (f (i, y')) i') y)
          (atlasCoord φ₁ (ℓ₁ ((0 : ℂ) • v) a ζ) i) := by
        rw [zero_smul]; exact (hOf_diff.differentiableAt (hOf_open.mem_nhds ⟨hyV, hi'⟩)).hasFDerivAt
      exact (hfd.comp_hasDerivAt 0 hline_s_an.differentiableAt.hasDerivAt).deriv
    rw [← hchain]; exact ht_imp
  let A' : SpinIndex := if a then 1 else 0
  have hpiA' : p1LinearCoeff a ζ A' = 1 := by cases a <;> simp [A', p1LinearCoeff]
  have hu_rel : ∀ A : SpinIndex, ∃ t : ℂ,
      J.mulVec (u₁ A a ζ i) = u₂ A a ζ i' + t • curveVel φ₂ (ℓ₂ 0) a ζ i' := by
    intro A
    let v : MPt := Pi.single (A, A') (1 : ℂ)
    obtain ⟨t_dir, ht_dir⟩ := hdir_rel v
    obtain ⟨t₁, ht₁⟩ := hu1_mark.2.2 v a ζ i hi
    obtain ⟨t₂, ht₂⟩ := hu2_mark.2.2 v a ζ i' hi'2.1
    have hsum1 : ∑ C : SpinIndex, (∑ C' : SpinIndex, v (C, C') * p1LinearCoeff a ζ C') • u₁ C a ζ i =
        u₁ A a ζ i := by
      rw [Finset.sum_eq_single A]
      · rw [Finset.sum_eq_single A']
        · simp [v, hpiA']
        · intro C' _ hC'
          change (Pi.single (A, A') (1 : ℂ) : MPt) (A, C') * p1LinearCoeff a ζ C' = 0
          rw [Pi.single_eq_of_ne (fun h => hC' (congrArg Prod.snd h)), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro C _ hC
        have hz : ∑ C', v (C, C') * p1LinearCoeff a ζ C' = 0 :=
          Finset.sum_eq_zero fun C' _ => by
            change (Pi.single (A, A') (1 : ℂ) : MPt) (C, C') * p1LinearCoeff a ζ C' = 0
            rw [Pi.single_eq_of_ne (fun h => hC (congrArg Prod.fst h)), zero_mul]
        rw [hz, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum2 : ∑ C : SpinIndex, (∑ C' : SpinIndex, v (C, C') * p1LinearCoeff a ζ C') • u₂ C a ζ i' =
        u₂ A a ζ i' := by
      rw [Finset.sum_eq_single A]
      · rw [Finset.sum_eq_single A']
        · simp [v, hpiA']
        · intro C' _ hC'
          change (Pi.single (A, A') (1 : ℂ) : MPt) (A, C') * p1LinearCoeff a ζ C' = 0
          rw [Pi.single_eq_of_ne (fun h => hC' (congrArg Prod.snd h)), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro C _ hC
        have hz : ∑ C', v (C, C') * p1LinearCoeff a ζ C' = 0 :=
          Finset.sum_eq_zero fun C' _ => by
            change (Pi.single (A, A') (1 : ℂ) : MPt) (C, C') * p1LinearCoeff a ζ C' = 0
            rw [Pi.single_eq_of_ne (fun h => hC (congrArg Prod.fst h)), zero_mul]
        rw [hz, zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum1] at ht₁; rw [hsum2] at ht₂
    have h1 := eq_add_of_sub_eq' ht₁
    have h2 := eq_add_of_sub_eq' ht₂
    rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, hvel_eq, h2] at ht_dir
    refine ⟨t₂ + t_dir - t₁, ?_⟩
    ext c
    have hc := congrFun ht_dir c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc ⊢
    linear_combination hc
  obtain ⟨t0, ht0⟩ := hu_rel 0
  obtain ⟨t1, ht1⟩ := hu_rel 1
  have hdet_rel : J.det * (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₁ (ℓ₁ 0) a ζ i,
        u₁ 0 a ζ i, u₁ 1 a ζ i]).det =
      (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₂ (ℓ₂ 0) a ζ i',
        u₂ 0 a ζ i', u₂ 1 a ζ i']).det := by
    rw [← cr_det_mulVec, Matrix.mulVec_smul, hvel_eq, ht0, ht1]
    exact cr_det_row_shear _ t0 t1 _ _ _
  have hr1 := hroot1 a ζ i hi
  have hr2 := hroot2 a ζ i' hi'2.1
  have hdet1_ne : (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₁ (ℓ₁ 0) a ζ i,
      u₁ 0 a ζ i, u₁ 1 a ζ i]).det ≠ 0 := right_ne_zero_of_mul (hr1.symm ▸ one_ne_zero)
  have haK1_ne : aK₁ i y ≠ 0 := (cr_unl_aK_diff hUnl₁ i).2 y ((hV.1 i).2 hyV)
  have hκ2_ne : κ₂ a ζ i' ≠ 0 := cr_unl_κ_ne hUnl₂ a ζ i' hi'2.1
  rw [← hdet_rel] at hr2
  have hmatch : aK₂ i' (atlasCoord φ₂ (ℓ₂ 0 a ζ) i') * κ₂ a ζ i' ^ 4 * J.det =
      aK₁ i y * κ₁ a ζ i ^ 4 := by
    apply mul_right_cancel₀ hdet1_ne
    calc aK₂ i' (atlasCoord φ₂ (ℓ₂ 0 a ζ) i') * κ₂ a ζ i' ^ 4 * J.det *
          (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₁ (ℓ₁ 0) a ζ i,
            u₁ 0 a ζ i, u₁ 1 a ζ i]).det
        = aK₂ i' (atlasCoord φ₂ (ℓ₂ 0 a ζ) i') * κ₂ a ζ i' ^ 4 *
          (J.det * (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₁ (ℓ₁ 0) a ζ i,
            u₁ 0 a ζ i, u₁ 1 a ζ i]).det) := by ring
      _ = 1 := hr2
      _ = aK₁ i y * κ₁ a ζ i ^ 4 *
          (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ₁ (ℓ₁ 0) a ζ i,
            u₁ 0 a ζ i, u₁ 1 a ζ i]).det := hr1.symm
  change aK₂ i' (atlasCoord φ₂ (f (i, y)) i') * J.det / aK₁ i y = (κ₁ a ζ i / κ₂ a ζ i') ^ 4
  rw [hi'2.2.symm, div_pow]
  field_simp [haK1_ne, hκ2_ne]
  linear_combination hmatch

private lemma cr_kappa_ratio_p1_inv {ι κ' : Type}
    {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
    {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
    {τ₁ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → ι → ℂ}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
    {τ₂ : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → κ' → ℂ}
    (hUnl₁ : IsOrdinaryUnlabeled U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁)
    (hUnl₂ : IsOrdinaryUnlabeled U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂)
    {a b : Bool} {ζ w : ℂ} {i : ι} {i' : κ'}
    (hp1 : P1Same a ζ b w)
    (hi_a : AtlasInChart O₁ (ℓ₁ 0 a ζ) i) (hi_b : AtlasInChart O₁ (ℓ₁ 0 b w) i)
    (hi'_a : AtlasInChart O₂ (ℓ₂ 0 a ζ) i') (hi'_b : AtlasInChart O₂ (ℓ₂ 0 b w) i') :
    κ₁ a ζ i / κ₂ a ζ i' = κ₁ b w i / κ₂ b w i' := by
  have htw1 := cr_unl_κ_twist hUnl₁
  have htw2 := cr_unl_κ_twist hUnl₂
  rcases hp1 with ⟨rfl, rfl⟩ | ⟨hne, hζ0, rfl⟩
  · rfl
  · cases a <;> cases b
    · exact (hne rfl).elim
    · rw [htw1 ζ i hζ0 hi_a hi_b, htw2 ζ i' hζ0 hi'_a hi'_b, mul_div_mul_left _ _ hζ0]
    · have hinv0 : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
      have h1 := htw1 ζ⁻¹ i hinv0 (by simpa only [inv_inv] using hi_b) (by simpa only [inv_inv] using hi_a)
      have h2 := htw2 ζ⁻¹ i' hinv0 (by simpa only [inv_inv] using hi'_b) (by simpa only [inv_inv] using hi'_a)
      rw [inv_inv] at h1 h2
      rw [h1, h2, mul_div_mul_left _ _ hinv0]
    · exact (hne rfl).elim

private lemma cr_kappa_ratio_close {ι κ' : Type}
    {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
    {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
    {τ₁ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → ι → ℂ}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
    {τ₂ : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → κ' → ℂ}
    (hUnl₁ : IsOrdinaryUnlabeled U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁)
    (hUnl₂ : IsOrdinaryUnlabeled U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂)
    {a₀ : Bool} {ζ₀ : ℂ} {i : ι} {i' : κ'}
    (hi0 : AtlasInChart O₁ (ℓ₁ 0 a₀ ζ₀) i) (hi'0 : AtlasInChart O₂ (ℓ₂ 0 a₀ ζ₀) i') :
    ∃ r > 0, ∀ (b : Bool) (w : ℂ),
      AtlasInChart O₁ (ℓ₁ 0 b w) i → AtlasInChart O₂ (ℓ₂ 0 b w) i' →
      atlasCoord φ₁ (ℓ₁ 0 b w) i ∈ Metric.closedBall (atlasCoord φ₁ (ℓ₁ 0 a₀ ζ₀) i) r →
      ‖(κ₁ b w i / κ₂ b w i') / (κ₁ a₀ ζ₀ i / κ₂ a₀ ζ₀ i') - 1‖ < (1 : ℝ) / 4 := by
  have hA₁ := hUnl₁.1.1
  have hA₂ := hUnl₂.1.1
  have hℓ₁_emb0 : IsLineEmbedding O₁ φ₁ (ℓ₁ 0) := hUnl₁.1.2.2.2.1.self_of_nhds.1
  have hℓ₂_emb0 : IsLineEmbedding O₂ φ₂ (ℓ₂ 0) := hUnl₂.1.2.2.2.1.self_of_nhds.1
  obtain ⟨W₁, hW₁_mem, hℓ₁_hol0⟩ := hUnl₁.1.2.2.1
  have hℓ₁_0_hol : ∀ b, IsAtlasHolOn O₁ φ₁ Set.univ (ℓ₁ 0 b) := fun b w _ => by
    obtain ⟨j, hj, hjd⟩ := hℓ₁_hol0 b (0, w) ⟨mem_of_mem_nhds hW₁_mem, Set.mem_univ _⟩
    have hc : DifferentiableAt ℂ (fun u : ℂ => ((0 : MPt), u)) w :=
      (differentiableAt_const (0 : MPt)).prodMk differentiableAt_id
    exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp w hc⟩
  obtain ⟨W₂, hW₂_mem, hℓ₂_hol0⟩ := hUnl₂.1.2.2.1
  have hℓ₂_0_hol : ∀ b, IsAtlasHolOn O₂ φ₂ Set.univ (ℓ₂ 0 b) := fun b w _ => by
    obtain ⟨j, hj, hjd⟩ := hℓ₂_hol0 b (0, w) ⟨mem_of_mem_nhds hW₂_mem, Set.mem_univ _⟩
    have hc : DifferentiableAt ℂ (fun u : ℂ => ((0 : MPt), u)) w :=
      (differentiableAt_const (0 : MPt)).prodMk differentiableAt_id
    exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp w hc⟩
  let c₀ := κ₁ a₀ ζ₀ i / κ₂ a₀ ζ₀ i'
  have hc₀_ne : c₀ ≠ 0 := div_ne_zero (cr_unl_κ_ne hUnl₁ a₀ ζ₀ i hi0) (cr_unl_κ_ne hUnl₂ a₀ ζ₀ i' hi'0)
  by_contra hnot
  push Not at hnot
  have hpick : ∀ n : ℕ, ∃ (b : Bool) (w : ℂ), w ∈ Metric.closedBall (0 : ℂ) 1 ∧
      AtlasInChart O₁ (ℓ₁ 0 b w) i ∧ AtlasInChart O₂ (ℓ₂ 0 b w) i' ∧
      atlasCoord φ₁ (ℓ₁ 0 b w) i ∈ Metric.closedBall (atlasCoord φ₁ (ℓ₁ 0 a₀ ζ₀) i) (1 / ((n : ℝ) + 1)) ∧
      (1 : ℝ) / 4 ≤ ‖(κ₁ b w i / κ₂ b w i') / c₀ - 1‖ := by
    intro n
    obtain ⟨b, w, hbi, hbi', hball, hbad⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨b', w', hw', hp1⟩ := cr_p1_normalize b w
    have hs1 := cr_atlasSame_inChart hA₁ (hℓ₁_emb0.1 b w b' w' hp1) hbi
    have hs2 := cr_atlasSame_inChart hA₂ (hℓ₂_emb0.1 b w b' w' hp1) hbi'
    have hrat := cr_kappa_ratio_p1_inv hUnl₁ hUnl₂ hp1 hbi hs1.1 hbi' hs2.1
    exact ⟨b', w', hw', hs1.1, hs2.1, by rw [hs1.2]; exact hball, by rw [← hrat]; exact hbad⟩
  choose bs ws hws_mem hbi hbi' hball hbad using hpick
  obtain ⟨bstar, wstar, ns, hns_mono, hbs_eq, hws_lim⟩ := cr_p1_subseq (b := bs) hws_mem
  let j := (ℓ₁ 0 bstar wstar).1
  have hj0 : AtlasInChart O₁ (ℓ₁ 0 bstar wstar) j :=
    cr_own_chart hA₁ (hℓ₁_0_hol bstar) (Set.mem_univ wstar)
  have ⟨hSj_open, hSj_diff⟩ := cr_isOpen_and_diffOn hA₁ isOpen_univ (hℓ₁_0_hol bstar) j
  have hev_j : ∀ᶠ k in atTop, AtlasInChart O₁ (ℓ₁ 0 bstar (ws (ns k))) j :=
    (hws_lim.eventually (hSj_open.mem_nhds ⟨trivial, hj0⟩)).mono fun _ h => h.2
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_j
  have hcoord_i_lim : Tendsto (fun k => atlasCoord φ₁ (ℓ₁ 0 bstar (ws (ns (k + K₀)))) i) atTop
      (𝓝 (atlasCoord φ₁ (ℓ₁ 0 a₀ ζ₀) i)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun k hk => ?_⟩
    have hm := hball (ns (k + K₀))
    rw [hbs_eq (k + K₀), Metric.mem_closedBall] at hm
    have hle1 : (N : ℝ) + 1 ≤ (ns (k + K₀) : ℝ) + 1 := by
      have : N ≤ ns (k + K₀) := le_trans hk (le_trans (Nat.le_add_right k K₀) (hns_mono.id_le _))
      exact_mod_cast Nat.add_le_add_right this 1
    exact lt_of_le_of_lt (le_trans hm (one_div_le_one_div_of_le (by positivity) hle1)) hN
  have hcoord_j_lim : Tendsto (fun k => atlasCoord φ₁ (ℓ₁ 0 bstar (ws (ns (k + K₀)))) j) atTop
      (𝓝 (atlasCoord φ₁ (ℓ₁ 0 bstar wstar) j)) :=
    (hSj_diff.continuousOn.continuousAt (hSj_open.mem_nhds ⟨trivial, hj0⟩)).tendsto.comp
      (hws_lim.comp (tendsto_add_atTop_nat K₀))
  have hOij : ∀ k, atlasCoord φ₁ (ℓ₁ 0 bstar (ws (ns (k + K₀)))) i ∈ O₁ i j ∧
      φ₁ i j (atlasCoord φ₁ (ℓ₁ 0 bstar (ws (ns (k + K₀)))) i) =
        atlasCoord φ₁ (ℓ₁ 0 bstar (ws (ns (k + K₀)))) j := fun k => by
    have hi_k : AtlasInChart O₁ (ℓ₁ 0 bstar (ws (ns (k + K₀)))) i := by
      have h := hbi (ns (k + K₀)); rwa [hbs_eq (k + K₀)] at h
    exact cr_atlasCoord_mem_O hA₁ hi_k (hK₀ (k + K₀) (Nat.le_add_left _ _))
  have hxi_U : atlasCoord φ₁ (ℓ₁ 0 a₀ ζ₀) i ∈ U₁ i := (hA₁.2.1 i _).2 (hA₁.2.2.2.2.1 _ i hi0)
  have hyj_U : atlasCoord φ₁ (ℓ₁ 0 bstar wstar) j ∈ U₁ j := (hA₁.2.1 j _).2 (hA₁.2.2.2.2.1 _ j hj0)
  have hgraph := hA₁.2.2.2.2.2.2.2 i j _ hxi_U _ hyj_U
    ⟨fun k => atlasCoord φ₁ (ℓ₁ 0 bstar (ws (ns (k + K₀)))) i,
      fun k => (hOij k).1, hcoord_i_lim, hcoord_j_lim.congr fun k => (hOij k).2.symm⟩
  have hsame0 : AtlasSame O₁ φ₁ (ℓ₁ 0 a₀ ζ₀) (ℓ₁ 0 bstar wstar) := by
    have h1 : AtlasSame O₁ φ₁ (ℓ₁ 0 a₀ ζ₀) (i, atlasCoord φ₁ (ℓ₁ 0 a₀ ζ₀) i) := ⟨hi0, rfl⟩
    have h2 : AtlasSame O₁ φ₁ (i, atlasCoord φ₁ (ℓ₁ 0 a₀ ζ₀) i) (j, atlasCoord φ₁ (ℓ₁ 0 bstar wstar) j) :=
      ⟨hgraph.1, hgraph.2⟩
    have h3 : AtlasSame O₁ φ₁ (ℓ₁ 0 bstar wstar) (j, atlasCoord φ₁ (ℓ₁ 0 bstar wstar) j) := ⟨hj0, rfl⟩
    exact cr_atlasSame_trans hA₁ (cr_atlasSame_trans hA₁ h1 h2) (cr_atlasSame_symm hA₁ h3)
  have hp1_star : P1Same a₀ ζ₀ bstar wstar := hℓ₁_emb0.2.1 a₀ ζ₀ bstar wstar hsame0
  have hi_star : AtlasInChart O₁ (ℓ₁ 0 bstar wstar) i := (cr_atlasSame_inChart hA₁ hsame0 hi0).1
  have hi'_star : AtlasInChart O₂ (ℓ₂ 0 bstar wstar) i' :=
    (cr_atlasSame_inChart hA₂ (hℓ₂_emb0.1 a₀ ζ₀ bstar wstar hp1_star) hi'0).1
  have hrat_star : κ₁ bstar wstar i / κ₂ bstar wstar i' = c₀ :=
    (cr_kappa_ratio_p1_inv hUnl₁ hUnl₂ hp1_star hi0 hi_star hi'0 hi'_star).symm
  have ⟨hS1i_open, _⟩ := cr_isOpen_and_diffOn hA₁ isOpen_univ (hℓ₁_0_hol bstar) i
  have ⟨hS2i'_open, _⟩ := cr_isOpen_and_diffOn hA₂ isOpen_univ (hℓ₂_0_hol bstar) i'
  have hκ1_cont : ContinuousAt (fun w => κ₁ bstar w i) wstar :=
    (cr_unl_κ_diff hUnl₁ bstar i).continuousOn.continuousAt
      (Filter.mem_of_superset (hS1i_open.mem_nhds ⟨trivial, hi_star⟩) fun _ h => h.2)
  have hκ2_cont : ContinuousAt (fun w => κ₂ bstar w i') wstar :=
    (cr_unl_κ_diff hUnl₂ bstar i').continuousOn.continuousAt
      (Filter.mem_of_superset (hS2i'_open.mem_nhds ⟨trivial, hi'_star⟩) fun _ h => h.2)
  have hκ2_ne : κ₂ bstar wstar i' ≠ 0 := cr_unl_κ_ne hUnl₂ bstar wstar i' hi'_star
  have hrat_cont : ContinuousAt (fun w => (κ₁ bstar w i / κ₂ bstar w i') / c₀ - 1) wstar :=
    ((hκ1_cont.div hκ2_cont hκ2_ne).div_const c₀).sub continuousAt_const
  have hrat_lim : Tendsto (fun k => ‖(κ₁ bstar (ws (ns k)) i / κ₂ bstar (ws (ns k)) i') / c₀ - 1‖)
      atTop (𝓝 (0 : ℝ)) := by
    have h1 := (hrat_cont.norm.tendsto).comp hws_lim
    simpa only [Function.comp_def, hrat_star, div_self hc₀_ne, sub_self, norm_zero] using h1
  obtain ⟨k, hk⟩ := (hrat_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have hb := hbad (ns k)
  rw [hbs_eq k] at hb
  linarith

private theorem cr_root_lift_exists
    (hOsg : T_holo_osgood) (hMob : T_7_1_p1_line_mobius) (hRoot : T_7_1_holo_root_near_one)
    {ι κ' : Type}
    {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
    {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
    {τ₁ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → ι → ℂ}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
    {τ₂ : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → κ' → ℂ}
    {ψ : MPt → MPt} {V : ι → Set (Fin 3 → ℂ)} {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)}
    (hUnl₁ : IsOrdinaryUnlabeled U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁)
    (hUnl₂ : IsOrdinaryUnlabeled U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂)
    (hψ_an : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0) (hDψ0 : HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0)
    (hV : IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a ζ, p = ℓ₁ 0 a ζ})
    (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f)
    (hlines : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
      AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ x a ζ) (ℓ₂ (ψ x) (r a ζ).1 (r a ζ).2))
    (hlines0 : ∀ a ζ, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ 0 a ζ) (ℓ₂ 0 a ζ)) :
    ∃ (W : ι → Set (Fin 3 → ℂ)) (E : ι → κ' → (Fin 3 → ℂ) → ℂ),
      IsAtlasNbhd U₁ O₁ φ₁ W {p | ∃ a ζ, p = ℓ₁ 0 a ζ} ∧
      (∀ i, W i ⊆ V i) ∧
      (∀ (i : ι) (i' : κ'), DifferentiableOn ℂ (fun y => E i i' y)
        {y | y ∈ W i ∧ AtlasInChart O₂ (f (i, y)) i'}) ∧
      (∀ (i i₂ : ι) (i' i₂' : κ') (y y₂ : Fin 3 → ℂ), y ∈ W i → y₂ ∈ W i₂ →
        AtlasSame O₁ φ₁ (i, y) (i₂, y₂) → AtlasInChart O₂ (f (i, y)) i' →
        AtlasInChart O₂ (f (i₂, y₂)) i₂' →
        E i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E i i' y) ∧
      (∀ (i : ι) (i' : κ') (y : Fin 3 → ℂ), y ∈ W i → AtlasInChart O₂ (f (i, y)) i' →
        E i i' y ≠ 0 ∧
        aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
            (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det =
          E i i' y ^ 4 * aK₁ i y) ∧
      (∀ a ζ (i : ι) (i' : κ'), AtlasInChart O₁ (ℓ₁ 0 a ζ) i →
        atlasCoord φ₁ (ℓ₁ 0 a ζ) i ∈ W i →
        AtlasInChart O₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a ζ) i)) i' →
        AtlasInChart O₂ (ℓ₂ 0 a ζ) i' →
        κ₁ a ζ i = E i i' (atlasCoord φ₁ (ℓ₁ 0 a ζ) i) * κ₂ a ζ i') := by
  classical
  have hA₁ := hUnl₁.1.1
  have hLB₁ := hUnl₁.1.2.1
  have hA₂ := hUnl₂.1.1
  have hLB₂ := hUnl₂.1.2.1
  have hℓ₁_emb0 : IsLineEmbedding O₁ φ₁ (ℓ₁ 0) := hUnl₁.1.2.2.2.1.self_of_nhds.1
  obtain ⟨W₁_0, hW₁_mem, hℓ₁_hol0⟩ := hUnl₁.1.2.2.1
  have hℓ₁_0_hol : ∀ b, IsAtlasHolOn O₁ φ₁ Set.univ (ℓ₁ 0 b) := fun b w _ => by
    obtain ⟨j, hj, hjd⟩ := hℓ₁_hol0 b (0, w) ⟨mem_of_mem_nhds hW₁_mem, Set.mem_univ _⟩
    have hc : DifferentiableAt ℂ (fun u : ℂ => ((0 : MPt), u)) w :=
      (differentiableAt_const (0 : MPt)).prodMk differentiableAt_id
    exact ⟨j, hc.continuousAt.preimage_mem_nhds hj, hjd.comp w hc⟩
  let Q : ι → κ' → (Fin 3 → ℂ) → ℂ := fun i i' y =>
    aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
      (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det / aK₁ i y
  have hQ_diff : ∀ i i', DifferentiableOn ℂ (Q i i') {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'} := by
    intro i i'
    have ⟨hD_open, hD_diff⟩ := cr_isOpen_map_chart hA₂ (fun j => (hV.1 j).1) hf i i'
    have hdet_d := cr_det_transJac_diffOn hOsg hD_open hD_diff
    intro y hy
    have hcoord_U2 : atlasCoord φ₂ (f (i, y)) i' ∈ U₂ i' :=
      (hA₂.2.1 i' _).2 (hA₂.2.2.2.2.1 _ i' hy.2)
    have haK2_d : DifferentiableAt ℂ (fun z => aK₂ i' (atlasCoord φ₂ (f (i, z)) i')) y :=
      DifferentiableAt.comp (g := aK₂ i') (f := fun z => atlasCoord φ₂ (f (i, z)) i') y
        ((cr_unl_aK_diff hUnl₂ i').1.differentiableAt ((hA₂.1 i').mem_nhds hcoord_U2))
        (hD_diff.differentiableAt (hD_open.mem_nhds hy))
    have haK1_d : DifferentiableAt ℂ (aK₁ i) y :=
      (cr_unl_aK_diff hUnl₁ i).1.differentiableAt ((hA₁.1 i).mem_nhds ((hV.1 i).2 hy.1))
    have haK1_ne : aK₁ i y ≠ 0 := (cr_unl_aK_diff hUnl₁ i).2 y ((hV.1 i).2 hy.1)
    have haK1_inv : DifferentiableAt ℂ (fun z => (aK₁ i z)⁻¹) y :=
      DifferentiableAt.comp (g := Inv.inv) (f := aK₁ i) y (differentiableAt_inv haK1_ne) haK1_d
    have hQ_eq : Q i i' = fun z => (aK₂ i' (atlasCoord φ₂ (f (i, z)) i') *
        (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') z).det) * (aK₁ i z)⁻¹ := by
      funext z; exact div_eq_mul_inv _ _
    rw [hQ_eq]
    exact ((haK2_d.fun_mul (hdet_d.differentiableAt (hD_open.mem_nhds hy))).fun_mul haK1_inv).differentiableWithinAt
  obtain ⟨δ_rt, rt, hδ_pos, _, _, hrt_an, hrt_prop⟩ :=
    hRoot 4 (by norm_num) ((1 : ℝ) / 4) (by norm_num)
  -- Local calibrated 4th root around every `(a, ζ₀)` in `Bool × closedBall 0 1`
  have hloc_patch : ∀ (a : Bool) (ζ₀ : ℂ),
      ∃ (i : ι) (i' : κ') (y₀ : Fin 3 → ℂ) (R r : ℝ) (e : (Fin 3 → ℂ) → ℂ) (sζ : ℝ),
        0 < r ∧ r < R ∧ 0 < sζ ∧
        Metric.ball y₀ R ⊆ {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'} ∧
        DifferentiableOn ℂ e (Metric.ball y₀ R) ∧
        (∀ y ∈ Metric.ball y₀ R, e y ≠ 0 ∧ e y ^ 4 = Q i i' y) ∧
        (∀ (b : Bool) (w : ℂ), AtlasInChart O₁ (ℓ₁ 0 b w) i →
          atlasCoord φ₁ (ℓ₁ 0 b w) i ∈ Metric.closedBall y₀ r →
          AtlasInChart O₂ (ℓ₂ 0 b w) i' ∧ e (atlasCoord φ₁ (ℓ₁ 0 b w) i) = κ₁ b w i / κ₂ b w i') ∧
        (∀ ζ ∈ Metric.ball ζ₀ sζ, AtlasInChart O₁ (ℓ₁ 0 a ζ) i ∧
          atlasCoord φ₁ (ℓ₁ 0 a ζ) i ∈ Metric.ball y₀ r) := by
    intro a ζ₀
    obtain ⟨⟨i, y₀⟩, hs0, hy0V⟩ := hV.2 (ℓ₁ 0 a ζ₀) ⟨a, ζ₀, rfl⟩
    have hs0_c : atlasCoord φ₁ (ℓ₁ 0 a ζ₀) i = y₀ := hs0.2
    obtain ⟨i', hi'_ev, _⟩ := hf.2 (i, y₀) hy0V
    have hi'0 : AtlasInChart O₂ (f (i, y₀)) i' := hi'_ev.self_of_nhds
    have hQ0 := cr_Q_on_line0 hOsg hMob hUnl₁ hUnl₂ hψ_an hψ0 hDψ0 hV hf hlines hlines0
      hs0.1 (by rw [hs0_c]; exact hy0V) (by rw [hs0_c]; exact hi'0)
    let c₀ : ℂ := κ₁ a ζ₀ i / κ₂ a ζ₀ i'
    have hc₀_ne : c₀ ≠ 0 := div_ne_zero (cr_unl_κ_ne hUnl₁ a ζ₀ i hs0.1) (cr_unl_κ_ne hUnl₂ a ζ₀ i' hQ0.1)
    have ⟨hD_open, _⟩ := cr_isOpen_map_chart hA₂ (fun j => (hV.1 j).1) hf i i'
    have hQ_cont : ContinuousAt (fun y => Q i i' y / c₀ ^ 4) y₀ :=
      ((hQ_diff i i').continuousOn.continuousAt (hD_open.mem_nhds ⟨hy0V, hi'0⟩)).div_const _
    have hQ0_val : Q i i' y₀ / c₀ ^ 4 = 1 := by
      have hq : Q i i' y₀ = c₀ ^ 4 := by simpa only [Q, c₀, hs0_c] using hQ0.2.2
      rw [hq, div_self (pow_ne_zero 4 hc₀_ne)]
    obtain ⟨r_κ, hrκ_pos, hrκ⟩ := cr_kappa_ratio_close hUnl₁ hUnl₂ hs0.1 hQ0.1
    have hev_y : ∀ᶠ y in 𝓝 y₀, y ∈ {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'} ∧
        Q i i' y / c₀ ^ 4 ∈ Metric.ball (1 : ℂ) δ_rt :=
      Filter.inter_mem (hD_open.mem_nhds ⟨hy0V, hi'0⟩)
        (hQ_cont.preimage_mem_nhds (t := Metric.ball (1 : ℂ) δ_rt)
          (by rw [hQ0_val]; exact Metric.ball_mem_nhds 1 hδ_pos))
    obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hev_y
    let R := min R₁ r_κ
    have hR_pos : 0 < R := lt_min hR₁_pos hrκ_pos
    let r := R / 2
    have hr_pos : 0 < r := half_pos hR_pos
    have hr_lt_R : r < R := half_lt_self hR_pos
    let e : (Fin 3 → ℂ) → ℂ := fun y => c₀ * rt (Q i i' y / c₀ ^ 4)
    have hR_sub : Metric.ball y₀ R ⊆ {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'} :=
      fun y hy => (hR₁_sub (Metric.ball_subset_ball (min_le_left _ _) hy)).1
    have hR_rt : ∀ y ∈ Metric.ball y₀ R, Q i i' y / c₀ ^ 4 ∈ Metric.ball (1 : ℂ) δ_rt :=
      fun y hy => (hR₁_sub (Metric.ball_subset_ball (min_le_left _ _) hy)).2
    have he_diff : DifferentiableOn ℂ e (Metric.ball y₀ R) := fun y hy => by
      have hQd : DifferentiableAt ℂ (fun z => Q i i' z / c₀ ^ 4) y := by
        simp_rw [div_eq_mul_inv]
        exact ((hQ_diff i i').differentiableAt (hD_open.mem_nhds (hR_sub hy))).fun_mul
          (differentiableAt_const (c₀ ^ 4)⁻¹)
      have hrtd : DifferentiableAt ℂ rt (Q i i' y / c₀ ^ 4) :=
        (hrt_an _ (hR_rt y hy)).differentiableAt
      exact ((differentiableAt_const c₀).fun_mul (hrtd.comp y hQd)).differentiableWithinAt
    have he_prop : ∀ y ∈ Metric.ball y₀ R, e y ≠ 0 ∧ e y ^ 4 = Q i i' y := fun y hy => by
      have ⟨hpow, hclose⟩ := hrt_prop _ (hR_rt y hy)
      have hrt_ne : rt (Q i i' y / c₀ ^ 4) ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hclose; linarith
      refine ⟨mul_ne_zero hc₀_ne hrt_ne, ?_⟩
      dsimp only [e]
      rw [mul_pow, hpow, mul_div_cancel₀ _ (pow_ne_zero 4 hc₀_ne)]
    have he_line : ∀ (b : Bool) (w : ℂ), AtlasInChart O₁ (ℓ₁ 0 b w) i →
        atlasCoord φ₁ (ℓ₁ 0 b w) i ∈ Metric.closedBall y₀ r →
        AtlasInChart O₂ (ℓ₂ 0 b w) i' ∧ e (atlasCoord φ₁ (ℓ₁ 0 b w) i) = κ₁ b w i / κ₂ b w i' := by
      intro b w hbi hball
      have hballR : atlasCoord φ₁ (ℓ₁ 0 b w) i ∈ Metric.ball y₀ R :=
        Metric.closedBall_subset_ball hr_lt_R hball
      have hDmem := hR_sub hballR
      have hQb := cr_Q_on_line0 hOsg hMob hUnl₁ hUnl₂ hψ_an hψ0 hDψ0 hV hf hlines hlines0
        hbi hDmem.1 hDmem.2
      refine ⟨hQb.1, ?_⟩
      have hcl_κ := hrκ b w hbi hQb.1
        (Metric.closedBall_subset_closedBall (le_trans hr_lt_R.le (min_le_right _ _))
          (by rw [hs0_c]; exact hball))
      let u := rt (Q i i' (atlasCoord φ₁ (ℓ₁ 0 b w) i) / c₀ ^ 4)
      let v := (κ₁ b w i / κ₂ b w i') / c₀
      have hcl_rt : ‖u - 1‖ < (1 : ℝ) / 4 := (hrt_prop _ (hR_rt _ hballR)).2
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hcl_rt; linarith
      have hω4 : (v / u) ^ 4 = 1 := by
        have hu4 : u ^ 4 = Q i i' (atlasCoord φ₁ (ℓ₁ 0 b w) i) / c₀ ^ 4 :=
          (hrt_prop _ (hR_rt _ hballR)).1
        have hv4 : v ^ 4 = Q i i' (atlasCoord φ₁ (ℓ₁ 0 b w) i) / c₀ ^ 4 := by
          dsimp only [v]; rw [div_pow, ← hQb.2.2]
        rw [div_pow, hv4, ← hu4, div_self (pow_ne_zero 4 hu_ne)]
      have hω_close : ‖v / u - 1‖ < 1 := by
        have hsub : v / u - 1 = (v - u) / u := by rw [sub_div, div_self hu_ne]
        rw [hsub, norm_div]
        have hvu : ‖v - u‖ < 1 / 2 := by
          calc ‖v - u‖ = ‖(v - 1) - (u - 1)‖ := by ring_nf
            _ ≤ ‖v - 1‖ + ‖u - 1‖ := norm_sub_le _ _
            _ < 1 / 4 + 1 / 4 := add_lt_add hcl_κ hcl_rt
            _ = 1 / 2 := by norm_num
        have hu_gt : (3 : ℝ) / 4 < ‖u‖ := by
          have htri : ‖(1 : ℂ)‖ - ‖u‖ ≤ ‖(1 : ℂ) - u‖ := norm_sub_norm_le _ _
          rw [norm_one, norm_sub_rev] at htri; linarith
        rw [div_lt_one (by linarith)]
        linarith
      have hvu_eq : v / u = 1 := cr_fourth_root_eq_one hω4 hω_close
      have hvu_eq' : v = u := (div_eq_one_iff_eq hu_ne).mp hvu_eq
      dsimp only [e]
      change c₀ * u = κ₁ b w i / κ₂ b w i'
      rw [← hvu_eq']; dsimp only [v]; exact mul_div_cancel₀ _ hc₀_ne
    have ⟨hS1i_open, hS1i_diff⟩ := cr_isOpen_and_diffOn hA₁ isOpen_univ (hℓ₁_0_hol a) i
    have hcont_ζ : ContinuousAt (fun ζ => atlasCoord φ₁ (ℓ₁ 0 a ζ) i) ζ₀ :=
      hS1i_diff.continuousOn.continuousAt (hS1i_open.mem_nhds ⟨trivial, hs0.1⟩)
    have hev_ζ : ∀ᶠ ζ in 𝓝 ζ₀, AtlasInChart O₁ (ℓ₁ 0 a ζ) i ∧
        atlasCoord φ₁ (ℓ₁ 0 a ζ) i ∈ Metric.ball y₀ r :=
      Filter.inter_mem (Filter.mem_of_superset (hS1i_open.mem_nhds ⟨trivial, hs0.1⟩) fun _ h => h.2)
        (hcont_ζ.preimage_mem_nhds (t := Metric.ball y₀ r)
          (by rw [hs0_c]; exact Metric.ball_mem_nhds y₀ hr_pos))
    obtain ⟨sζ, hsζ_pos, hsζ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hev_ζ
    exact ⟨i, i', y₀, R, r, e, sζ, hr_pos, hr_lt_R, hsζ_pos, hR_sub, he_diff, he_prop, he_line,
      fun ζ hζ => hsζ_sub hζ⟩
  -- Extract finite subcovers for `a = false` and `a = true` over compact `closedBall 0 1`
  choose pi pi' py pR pr pe psζ hpr_pos hpr_lt hpsζ_pos hpR_sub hpe_diff hpe_prop hpe_line hpcov using hloc_patch
  have hfin_a : ∀ a : Bool, ∃ t : Finset ℂ,
      Metric.closedBall (0 : ℂ) 1 ⊆ ⋃ ζ₀ ∈ t, Metric.ball ζ₀ (psζ a ζ₀) := fun a => by
    have hcov : Metric.closedBall (0 : ℂ) 1 ⊆ ⋃ ζ₀ ∈ Metric.closedBall (0 : ℂ) 1,
        Metric.ball ζ₀ (psζ a ζ₀) :=
      fun ζ hζ => Set.mem_iUnion₂.mpr ⟨ζ, hζ, Metric.mem_ball_self (hpsζ_pos a ζ)⟩
    obtain ⟨t_set, _, ht_fin, ht_cov⟩ := (isCompact_closedBall (0 : ℂ) 1).elim_finite_subcover_image
      (fun ζ _ => Metric.isOpen_ball) hcov
    refine ⟨ht_fin.toFinset, fun ζ hζ => ?_⟩
    obtain ⟨ζ₀, hζ₀, hball⟩ := Set.mem_iUnion₂.mp (ht_cov hζ)
    exact Set.mem_iUnion₂.mpr ⟨ζ₀, ht_fin.mem_toFinset.mpr hζ₀, hball⟩
  obtain ⟨tf, htf⟩ := hfin_a false
  obtain ⟨tt, htt⟩ := hfin_a true
  let idxSet : Finset (Bool × ℂ) := tf.map ⟨fun ζ => (false, ζ), fun _ _ h => (Prod.mk.inj h).2⟩ ∪
    tt.map ⟨fun ζ => (true, ζ), fun _ _ h => (Prod.mk.inj h).2⟩
  let Ix := {m : Bool × ℂ // m ∈ idxSet}
  let mi : Ix → ι := fun m => pi m.1.1 m.1.2
  let mi' : Ix → κ' := fun m => pi' m.1.1 m.1.2
  let my : Ix → Fin 3 → ℂ := fun m => py m.1.1 m.1.2
  let mR : Ix → ℝ := fun m => pR m.1.1 m.1.2
  let mr : Ix → ℝ := fun m => pr m.1.1 m.1.2
  let me : Ix → (Fin 3 → ℂ) → ℂ := fun m => pe m.1.1 m.1.2
  let mK : Ix → Set (Fin 3 → ℂ) := fun m => Metric.closedBall (my m) (mr m)
  have hmK_sub_R : ∀ m : Ix, mK m ⊆ Metric.ball (my m) (mR m) :=
    fun m => Metric.closedBall_subset_ball (hpr_lt m.1.1 m.1.2)
  have hmR_sub_D : ∀ m : Ix, Metric.ball (my m) (mR m) ⊆ {y | y ∈ V (mi m) ∧ AtlasInChart O₂ (f (mi m, y)) (mi' m)} :=
    fun m => hpR_sub m.1.1 m.1.2
  -- Mismatch sets `C m n ⊆ mK m`
  let C : Ix → Ix → Set (Fin 3 → ℂ) := fun m n =>
    {y | y ∈ mK m ∧ y ∈ O₁ (mi m) (mi n) ∧ φ₁ (mi m) (mi n) y ∈ mK n ∧
      me n (φ₁ (mi m) (mi n) y) * lam₁ (mi m) (mi n) y ≠
        lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, y)) (mi' m)) * me m y}
  have hC_closed : ∀ m n : Ix, IsClosed (C m n) := by
    intro m n
    rw [← isSeqClosed_iff_isClosed]
    intro ys ystar hys hys_lim
    have hy_Km : ystar ∈ mK m :=
      Metric.isClosed_closedBall.mem_of_tendsto hys_lim (Filter.Eventually.of_forall fun k => (hys k).1)
    have hzk_mem : ∀ k, φ₁ (mi m) (mi n) (ys k) ∈ mK n := fun k => (hys k).2.2.1
    obtain ⟨zstar, hzstar_Kn, ns, hns_mono, hz_lim⟩ :=
      (isCompact_closedBall (my n) (mr n)).tendsto_subseq hzk_mem
    have hy_U : ystar ∈ U₁ (mi m) := (hV.1 (mi m)).2 (hmR_sub_D m (hmK_sub_R m hy_Km)).1
    have hz_U : zstar ∈ U₁ (mi n) := (hV.1 (mi n)).2 (hmR_sub_D n (hmK_sub_R n hzstar_Kn)).1
    have hgraph := hA₁.2.2.2.2.2.2.2 (mi m) (mi n) ystar hy_U zstar hz_U
      ⟨fun k => ys (ns k), fun k => (hys (ns k)).2.1, hys_lim.comp hns_mono.tendsto_atTop, hz_lim⟩
    have hφstar_Kn : φ₁ (mi m) (mi n) ystar ∈ mK n := by rw [hgraph.2]; exact hzstar_Kn
    refine ⟨hy_Km, hgraph.1, hφstar_Kn, ?_⟩
    -- Ratio is continuous at `ystar` and is a 4th root of unity ≠ 1 along the sequence
    let Rfun : (Fin 3 → ℂ) → ℂ := fun u =>
      (me n (φ₁ (mi m) (mi n) u) * lam₁ (mi m) (mi n) u) /
        (lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, u)) (mi' m)) * me m u)
    have hratio4 : ∀ u, u ∈ mK m → u ∈ O₁ (mi m) (mi n) → φ₁ (mi m) (mi n) u ∈ mK n →
        lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, u)) (mi' m)) * me m u ≠ 0 ∧ Rfun u ^ 4 = 1 := by
      intro u huKm huO huKn
      have hDu := hmR_sub_D m (hmK_sub_R m huKm)
      have hDφu := hmR_sub_D n (hmK_sub_R n huKn)
      have hsame_f := hf.1 (mi m, u) (mi n, φ₁ (mi m) (mi n) u) hDu.1 hDφu.1 ⟨huO, rfl⟩
      have h2at1 := cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hsame_f) hDφu.2
      have hO2 := cr_atlasCoord_mem_O hA₂ hDu.2 h2at1.1
      have hlam2_ne : lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, u)) (mi' m)) ≠ 0 :=
        cr_lam_ne_zero hA₂ hLB₂ hO2.1
      have hmem_p := hpe_prop m.1.1 m.1.2 u (hmK_sub_R m huKm)
      have hmen_p := hpe_prop n.1.1 n.1.2 (φ₁ (mi m) (mi n) u) (hmK_sub_R n huKn)
      have hden_ne : lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, u)) (mi' m)) * me m u ≠ 0 :=
        mul_ne_zero hlam2_ne hmem_p.1
      refine ⟨hden_ne, ?_⟩
      have hQtr := cr_Q_trans hA₁ hA₂ (fun j => (cr_unl_aK_diff hUnl₁ j).2)
        (cr_unl_aK_tr hUnl₁) (cr_unl_aK_tr hUnl₂) (fun j => (hV.1 j).1) (fun j => (hV.1 j).2) hf
        huO hDu.1 hDφu.1 hDu.2 hDφu.2
      dsimp only [Rfun]
      rw [div_pow, mul_pow, mul_pow, hmen_p.2, hmem_p.2]
      have hQeq : Q (mi n) (mi' n) (φ₁ (mi m) (mi n) u) * lam₁ (mi m) (mi n) u ^ 4 =
          lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, u)) (mi' m)) ^ 4 * Q (mi m) (mi' m) u := hQtr
      have hden4_ne : lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, u)) (mi' m)) ^ 4 * Q (mi m) (mi' m) u ≠ 0 := by
        rw [← hmem_p.2, ← mul_pow]; exact pow_ne_zero 4 hden_ne
      rw [hQeq, div_self hden4_ne]
    have hR_cont : ContinuousAt Rfun ystar := by
      have hφ_c : ContinuousAt (φ₁ (mi m) (mi n)) ystar :=
        (hA₁.2.2.2.1 (mi m) (mi n)).continuousOn.continuousAt ((hA₁.2.1 (mi m) (mi n)).1.mem_nhds hgraph.1)
      have hen_c : ContinuousAt (fun u => me n (φ₁ (mi m) (mi n) u)) ystar :=
        ((hpe_diff n.1.1 n.1.2).continuousOn.continuousAt
          (Metric.isOpen_ball.mem_nhds (hmK_sub_R n hφstar_Kn))).comp hφ_c
      have hlam1_c : ContinuousAt (lam₁ (mi m) (mi n)) ystar :=
        (hLB₁.1 (mi m) (mi n)).continuousOn.continuousAt ((hA₁.2.1 (mi m) (mi n)).1.mem_nhds hgraph.1)
      have ⟨hDm_open, hDm_diff⟩ := cr_isOpen_map_chart hA₂ (fun j => (hV.1 j).1) hf (mi m) (mi' m)
      have hf_c : ContinuousAt (fun u => atlasCoord φ₂ (f (mi m, u)) (mi' m)) ystar :=
        hDm_diff.continuousOn.continuousAt (hDm_open.mem_nhds (hmR_sub_D m (hmK_sub_R m hy_Km)))
      have hsame_y := hf.1 (mi m, ystar) (mi n, φ₁ (mi m) (mi n) ystar)
        (hmR_sub_D m (hmK_sub_R m hy_Km)).1 (hmR_sub_D n (hmK_sub_R n hφstar_Kn)).1
        ⟨hgraph.1, rfl⟩
      have h2at1_y := cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hsame_y)
        (hmR_sub_D n (hmK_sub_R n hφstar_Kn)).2
      have hO2_y := (cr_atlasCoord_mem_O hA₂ (hmR_sub_D m (hmK_sub_R m hy_Km)).2 h2at1_y.1).1
      have hlam2_c : ContinuousAt (fun u => lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, u)) (mi' m))) ystar :=
        ContinuousAt.comp (g := lam₂ (mi' m) (mi' n))
          (f := fun u => atlasCoord φ₂ (f (mi m, u)) (mi' m))
          ((hLB₂.1 (mi' m) (mi' n)).continuousOn.continuousAt ((hA₂.2.1 (mi' m) (mi' n)).1.mem_nhds hO2_y))
          hf_c
      have hem_c : ContinuousAt (me m) ystar :=
        (hpe_diff m.1.1 m.1.2).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hmK_sub_R m hy_Km))
      exact (hen_c.mul hlam1_c).div (hlam2_c.mul hem_c)
        (hratio4 ystar hy_Km hgraph.1 hφstar_Kn).1
    have hnorm_ge : ∀ k, (1 : ℝ) ≤ ‖Rfun (ys (ns k)) - 1‖ := fun k => by
      have hk := hys (ns k)
      have ⟨hden_ne, h4⟩ := hratio4 (ys (ns k)) hk.1 hk.2.1 hk.2.2.1
      have hne1 : Rfun (ys (ns k)) ≠ 1 := fun h1 =>
        hk.2.2.2 ((div_eq_one_iff_eq hden_ne).mp h1)
      exact cr_fourth_root_ge_one h4 hne1
    have hlim_norm : Tendsto (fun k => ‖Rfun (ys (ns k)) - 1‖) atTop (𝓝 ‖Rfun ystar - 1‖) :=
      ((hR_cont.sub continuousAt_const).norm.tendsto).comp (hys_lim.comp hns_mono.tendsto_atTop)
    have hge1 : (1 : ℝ) ≤ ‖Rfun ystar - 1‖ := ge_of_tendsto hlim_norm (Filter.Eventually.of_forall hnorm_ge)
    intro heq
    have hR1 : Rfun ystar = 1 := by
      dsimp only [Rfun]; rw [heq, div_self (hratio4 ystar hy_Km hgraph.1 hφstar_Kn).1]
    rw [hR1, sub_self, norm_zero] at hge1; linarith
  have hC_disj_line : ∀ m n : Ix, ∀ a ζ, AtlasInChart O₁ (ℓ₁ 0 a ζ) (mi m) →
      atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m) ∉ C m n := by
    intro m n a ζ hi_m ⟨hKm, hO, hKn, hne⟩
    have hcoord_n : AtlasInChart O₁ (ℓ₁ 0 a ζ) (mi n) ∧
        φ₁ (mi m) (mi n) (atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m)) = atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi n) := by
      have h := hA₁.2.2.2.2.2.2.1 (ℓ₁ 0 a ζ).1 (mi m) (mi n) (ℓ₁ 0 a ζ).2 hi_m hO
      exact ⟨h.1, h.2⟩
    have hm_line := hpe_line m.1.1 m.1.2 a ζ hi_m hKm
    have hn_line := hpe_line n.1.1 n.1.2 a ζ hcoord_n.1 (hcoord_n.2 ▸ hKn)
    have hκ1_tr := cr_unl_κ_tr hUnl₁ a ζ (mi m) (mi n) hi_m hcoord_n.1
    have hκ2_tr := cr_unl_κ_tr hUnl₂ a ζ (mi' m) (mi' n) hm_line.1 hn_line.1
    have hD_m := hmR_sub_D m (hmK_sub_R m hKm)
    have hf_same := cr_atlasMapsTo_eval hA₁ hA₂ hf (p₁ := (mi m, atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m)))
      (hlines0 a ζ) ⟨hi_m, rfl⟩ hD_m.1
    have hcoord_f : atlasCoord φ₂ (f (mi m, atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m))) (mi' m) =
        atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m) := (cr_atlasSame_inChart hA₂ hf_same hD_m.2).2.symm
    have hlam1_ne : lam₁ (mi m) (mi n) (atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m)) ≠ 0 :=
      cr_lam_ne_zero hA₁ hLB₁ hO
    have hlam2_ne : lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m)) ≠ 0 :=
      cr_lam_ne_zero hA₂ hLB₂ (cr_atlasCoord_mem_O hA₂ hm_line.1 hn_line.1).1
    have hn_eq : me n (atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi n)) = κ₁ a ζ (mi n) / κ₂ a ζ (mi' n) := hn_line.2
    have hm_eq : me m (atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m)) = κ₁ a ζ (mi m) / κ₂ a ζ (mi' m) := hm_line.2
    apply hne
    rw [hcoord_n.2, hn_eq, hm_eq, hκ1_tr, hκ2_tr, hcoord_f]
    calc ((lam₁ (mi m) (mi n) (atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m)))⁻¹ * κ₁ a ζ (mi m)) /
            ((lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m)))⁻¹ * κ₂ a ζ (mi' m)) *
            lam₁ (mi m) (mi n) (atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m))
        = (lam₁ (mi m) (mi n) (atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m)) *
            (lam₁ (mi m) (mi n) (atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m)))⁻¹) *
            (κ₁ a ζ (mi m) / κ₂ a ζ (mi' m)) /
            (lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m)))⁻¹ := by ring
      _ = 1 * (κ₁ a ζ (mi m) / κ₂ a ζ (mi' m)) *
            lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m)) := by
              rw [mul_inv_cancel₀ hlam1_ne, div_inv_eq_mul]
      _ = lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m)) *
            (κ₁ a ζ (mi m) / κ₂ a ζ (mi' m)) := by ring
  -- Define shrunken open sets `Wm m` and `W i`
  let Wm : Ix → Set (Fin 3 → ℂ) := fun m => Metric.ball (my m) (mr m) \ ⋃ n : Ix, C m n
  have hWm_open : ∀ m : Ix, IsOpen (Wm m) := fun m =>
    Metric.isOpen_ball.sdiff (isClosed_iUnion_of_finite fun n => hC_closed m n)
  have hWm_sub_K : ∀ m : Ix, Wm m ⊆ mK m := fun m y hy => Metric.ball_subset_closedBall hy.1
  have hWm_sub_D : ∀ m : Ix, Wm m ⊆ {y | y ∈ V (mi m) ∧ AtlasInChart O₂ (f (mi m, y)) (mi' m)} :=
    fun m y hy => hmR_sub_D m (hmK_sub_R m (hWm_sub_K m hy))
  let W : ι → Set (Fin 3 → ℂ) := fun i => ⋃ (m : Ix) (_ : mi m = i), Wm m
  have hW_sub_V : ∀ i, W i ⊆ V i := by
    intro i y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨m, rfl, hm⟩
    exact (hWm_sub_D m hm).1
  have hW_nbhd : IsAtlasNbhd U₁ O₁ φ₁ W {p | ∃ a ζ, p = ℓ₁ 0 a ζ} := by
    refine ⟨fun i => ⟨isOpen_biUnion fun m _ => hWm_open m, (hW_sub_V i).trans (hV.1 i).2⟩, ?_⟩
    rintro p ⟨a, ζ, rfl⟩
    obtain ⟨b, w, hw_cb, hp1⟩ := cr_p1_normalize a ζ
    have hcov_b : ∃ m : Ix, AtlasInChart O₁ (ℓ₁ 0 b w) (mi m) ∧
        atlasCoord φ₁ (ℓ₁ 0 b w) (mi m) ∈ Metric.ball (my m) (mr m) := by
      cases b
      · obtain ⟨ζ₀, hζ₀_tf, hball⟩ := Set.mem_iUnion₂.mp (htf hw_cb)
        have hmem : (false, ζ₀) ∈ idxSet :=
          Finset.mem_union_left _ (Finset.mem_map.mpr ⟨ζ₀, hζ₀_tf, rfl⟩)
        exact ⟨⟨(false, ζ₀), hmem⟩, hpcov false ζ₀ w hball⟩
      · obtain ⟨ζ₀, hζ₀_tt, hball⟩ := Set.mem_iUnion₂.mp (htt hw_cb)
        have hmem : (true, ζ₀) ∈ idxSet :=
          Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ζ₀, hζ₀_tt, rfl⟩)
        exact ⟨⟨(true, ζ₀), hmem⟩, hpcov true ζ₀ w hball⟩
    obtain ⟨m, hm_in, hm_ball⟩ := hcov_b
    have hsame_ab := hℓ₁_emb0.1 a ζ b w hp1
    have ha_in := cr_atlasSame_inChart hA₁ (cr_atlasSame_symm hA₁ hsame_ab) hm_in
    refine ⟨(mi m, atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m)), ⟨ha_in.1, rfl⟩,
      Set.mem_iUnion₂.mpr ⟨m, rfl, by rw [ha_in.2]; exact hm_ball, ?_⟩⟩
    intro hU
    rcases Set.mem_iUnion.mp hU with ⟨n, hn⟩
    exact hC_disj_line m n a ζ ha_in.1 hn
  -- Pairwise compatibility between any two patches `m, n` on `Wm m` and `Wm n`
  have hpatch_compat : ∀ (m n : Ix) (i' i₂' : κ') (y y₂ : Fin 3 → ℂ),
      y ∈ Wm m → y₂ ∈ Wm n → AtlasSame O₁ φ₁ (mi m, y) (mi n, y₂) →
      AtlasInChart O₂ (f (mi m, y)) i' → AtlasInChart O₂ (f (mi n, y₂)) i₂' →
      (lam₂ (mi' n) i₂' (atlasCoord φ₂ (f (mi n, y₂)) (mi' n)) * me n y₂) * lam₁ (mi m) (mi n) y =
        lam₂ i' i₂' (atlasCoord φ₂ (f (mi m, y)) i') *
          (lam₂ (mi' m) i' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) * me m y) := by
    intro m n i' i₂' y y₂ hym hyn hsame hi' hi₂'
    have hsame_c : φ₁ (mi m) (mi n) y = y₂ := hsame.2
    have hnotC : y ∉ C m n := fun hC => hym.2 (Set.mem_iUnion.mpr ⟨n, hC⟩)
    have hme_eq : me n y₂ * lam₁ (mi m) (mi n) y =
        lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, y)) (mi' m)) * me m y := by
      by_contra hne
      apply hnotC
      exact ⟨hWm_sub_K m hym, hsame.1, by rw [hsame_c]; exact hWm_sub_K n hyn,
        by rw [hsame_c]; exact hne⟩
    have hf_same : AtlasSame O₂ φ₂ (f (mi m, y)) (f (mi n, y₂)) :=
      hf.1 (mi m, y) (mi n, y₂) (hWm_sub_D m hym).1 (hWm_sub_D n hyn).1 hsame
    have h_mn_in := cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hf_same) (hWm_sub_D n hyn).2
    have h_i2_in := cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hf_same) hi₂'
    have hO_m_n := cr_atlasCoord_mem_O hA₂ (hWm_sub_D m hym).2 h_mn_in.1
    have hO_n_2 := cr_atlasCoord_mem_O hA₂ h_mn_in.1 h_i2_in.1
    have hO_m_1 := cr_atlasCoord_mem_O hA₂ (hWm_sub_D m hym).2 hi'
    have hO_1_2 := cr_atlasCoord_mem_O hA₂ hi' h_i2_in.1
    have hcoc1 : lam₂ (mi' n) i₂' (atlasCoord φ₂ (f (mi n, y₂)) (mi' n)) *
        lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, y)) (mi' m)) =
        lam₂ (mi' m) i₂' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) := by
      have h := hLB₂.2.2 (mi' m) (mi' n) i₂' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) hO_m_n.1
        (by rw [hO_m_n.2]; exact hO_n_2.1)
      rwa [hO_m_n.2, h_mn_in.2] at h
    have hcoc2 : lam₂ i' i₂' (atlasCoord φ₂ (f (mi m, y)) i') *
        lam₂ (mi' m) i' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) =
        lam₂ (mi' m) i₂' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) := by
      have h := hLB₂.2.2 (mi' m) i' i₂' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) hO_m_1.1
        (by rw [hO_m_1.2]; exact hO_1_2.1)
      rwa [hO_m_1.2] at h
    calc (lam₂ (mi' n) i₂' (atlasCoord φ₂ (f (mi n, y₂)) (mi' n)) * me n y₂) * lam₁ (mi m) (mi n) y
        = lam₂ (mi' n) i₂' (atlasCoord φ₂ (f (mi n, y₂)) (mi' n)) * (me n y₂ * lam₁ (mi m) (mi n) y) := by ring
      _ = lam₂ (mi' n) i₂' (atlasCoord φ₂ (f (mi n, y₂)) (mi' n)) *
            (lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, y)) (mi' m)) * me m y) := by rw [hme_eq]
      _ = (lam₂ (mi' n) i₂' (atlasCoord φ₂ (f (mi n, y₂)) (mi' n)) *
            lam₂ (mi' m) (mi' n) (atlasCoord φ₂ (f (mi m, y)) (mi' m))) * me m y := by ring
      _ = lam₂ (mi' m) i₂' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) * me m y := by rw [hcoc1]
      _ = (lam₂ i' i₂' (atlasCoord φ₂ (f (mi m, y)) i') *
            lam₂ (mi' m) i' (atlasCoord φ₂ (f (mi m, y)) (mi' m))) * me m y := by rw [← hcoc2]
      _ = lam₂ i' i₂' (atlasCoord φ₂ (f (mi m, y)) i') *
            (lam₂ (mi' m) i' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) * me m y) := by ring
  -- Define global `E` on `W`
  let E : ι → κ' → (Fin 3 → ℂ) → ℂ := fun i i' y =>
    if h : ∃ m : Ix, mi m = i ∧ y ∈ Wm m then
      let m := Classical.choose h
      lam₂ (mi' m) i' (atlasCoord φ₂ (f (i, y)) (mi' m)) * me m y
    else 0
  have hE_eq_patch : ∀ (m : Ix) (i' : κ') (y : Fin 3 → ℂ),
      y ∈ Wm m → AtlasInChart O₂ (f (mi m, y)) i' →
      E (mi m) i' y = lam₂ (mi' m) i' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) * me m y := by
    intro m i' y hym hi'
    have hex : ∃ n : Ix, mi n = mi m ∧ y ∈ Wm n := ⟨m, rfl, hym⟩
    dsimp only [E]
    split_ifs
    set n := Classical.choose hex
    have ⟨hn_i, hn_W⟩ := Classical.choose_spec hex
    have hsame_self : AtlasSame O₁ φ₁ (mi m, y) (mi n, y) := by
      rw [hn_i]; exact cr_atlasSame_refl hA₁ ((hV.1 (mi m)).2 (hWm_sub_D m hym).1)
    have hcompat := hpatch_compat m n i' i' y y hym hn_W hsame_self hi' (by rwa [hn_i])
    have hlam1_1 : lam₁ (mi m) (mi n) y = 1 := by
      rw [hn_i]; exact hLB₁.2.1 (mi m) y ((hV.1 (mi m)).2 (hWm_sub_D m hym).1)
    have hlam2_1 : lam₂ i' i' (atlasCoord φ₂ (f (mi m, y)) i') = 1 :=
      hLB₂.2.1 i' _ ((hA₂.2.1 i' _).2 (hA₂.2.2.2.2.1 _ i' hi'))
    rw [hlam1_1, mul_one, hlam2_1, one_mul, hn_i] at hcompat
    exact hcompat
  refine ⟨W, E, hW_nbhd, hW_sub_V, ?_, ?_, ?_, ?_⟩
  · -- Differentiability on `{y | y ∈ W i ∧ AtlasInChart O₂ (f (i, y)) i'}`
    intro i i' y hy
    rcases Set.mem_iUnion₂.mp hy.1 with ⟨m, rfl, hym⟩
    have ⟨hDm_open, hDm_diff⟩ := cr_isOpen_map_chart hA₂ (fun j => (hV.1 j).1) hf (mi m) (mi' m)
    have ⟨hDi'_open, _⟩ := cr_isOpen_map_chart hA₂ (fun j => (hV.1 j).1) hf (mi m) i'
    have hO2_y := (cr_atlasCoord_mem_O hA₂ (hWm_sub_D m hym).2 hy.2).1
    have hfc_d : DifferentiableAt ℂ (fun z => atlasCoord φ₂ (f (mi m, z)) (mi' m)) y :=
      hDm_diff.differentiableAt (hDm_open.mem_nhds (hWm_sub_D m hym))
    have hlam2_d : DifferentiableAt ℂ (fun z => lam₂ (mi' m) i' (atlasCoord φ₂ (f (mi m, z)) (mi' m))) y :=
      DifferentiableAt.comp (g := lam₂ (mi' m) i')
        (f := fun z => atlasCoord φ₂ (f (mi m, z)) (mi' m)) y
        ((hLB₂.1 (mi' m) i').differentiableAt ((hA₂.2.1 (mi' m) i').1.mem_nhds hO2_y)) hfc_d
    have hem_d : DifferentiableAt ℂ (me m) y :=
      (hpe_diff m.1.1 m.1.2).differentiableAt (Metric.isOpen_ball.mem_nhds (hmK_sub_R m (hWm_sub_K m hym)))
    have hev : E (mi m) i' =ᶠ[𝓝 y] fun z => lam₂ (mi' m) i' (atlasCoord φ₂ (f (mi m, z)) (mi' m)) * me m z := by
      filter_upwards [(hWm_open m).mem_nhds hym, hDi'_open.mem_nhds ⟨(hWm_sub_D m hym).1, hy.2⟩]
        with z hzm hzi'
      exact hE_eq_patch m i' z hzm hzi'.2
    exact ((hlam2_d.fun_mul hem_d).congr_of_eventuallyEq hev).differentiableWithinAt
  · -- Transition compatibility on `W`
    intro i i₂ i' i₂' y y₂ hy hy₂ hsame hi' hi₂'
    rcases Set.mem_iUnion₂.mp hy with ⟨m, rfl, hym⟩
    rcases Set.mem_iUnion₂.mp hy₂ with ⟨n, rfl, hyn⟩
    rw [hE_eq_patch m i' y hym hi', hE_eq_patch n i₂' y₂ hyn hi₂']
    exact hpatch_compat m n i' i₂' y y₂ hym hyn hsame hi' hi₂'
  · -- Nonvanishing and `aK₂ · det(Df) = E^4 · aK₁`
    intro i i' y hy hi'
    rcases Set.mem_iUnion₂.mp hy with ⟨m, rfl, hym⟩
    rw [hE_eq_patch m i' y hym hi']
    have hO2 := (cr_atlasCoord_mem_O hA₂ (hWm_sub_D m hym).2 hi').1
    have hlam2_ne : lam₂ (mi' m) i' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) ≠ 0 :=
      cr_lam_ne_zero hA₂ hLB₂ hO2
    have hm_prop := hpe_prop m.1.1 m.1.2 y (hmK_sub_R m (hWm_sub_K m hym))
    refine ⟨mul_ne_zero hlam2_ne hm_prop.1, ?_⟩
    have hφ_self : φ₁ (mi m) (mi m) y = y := (hA₁.2.2.1 (mi m)).2 y ((hV.1 (mi m)).2 (hWm_sub_D m hym).1)
    have hQtr := cr_Q_trans hA₁ hA₂ (fun j => (cr_unl_aK_diff hUnl₁ j).2)
      (cr_unl_aK_tr hUnl₁) (cr_unl_aK_tr hUnl₂) (fun j => (hV.1 j).1) (fun j => (hV.1 j).2) hf
      ((hA₁.2.2.1 (mi m)).1.symm ▸ (hV.1 (mi m)).2 (hWm_sub_D m hym).1) (hWm_sub_D m hym).1
      (by rw [hφ_self]; exact (hWm_sub_D m hym).1) (hWm_sub_D m hym).2
      (by rw [hφ_self]; exact hi')
    rw [hφ_self, hLB₁.2.1 (mi m) y ((hV.1 (mi m)).2 (hWm_sub_D m hym).1), one_pow, mul_one] at hQtr
    have haK1_ne : aK₁ (mi m) y ≠ 0 := (cr_unl_aK_diff hUnl₁ (mi m)).2 y ((hV.1 (mi m)).2 (hWm_sub_D m hym).1)
    rw [mul_pow, hm_prop.2]
    have hQ_eq : Q (mi m) i' y =
        lam₂ (mi' m) i' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) ^ 4 * Q (mi m) (mi' m) y := hQtr
    calc aK₂ i' (atlasCoord φ₂ (f (mi m, y)) i') *
          (transJac (fun y' => atlasCoord φ₂ (f (mi m, y')) i') y).det
        = Q (mi m) i' y * aK₁ (mi m) y := by dsimp only [Q]; exact (div_mul_cancel₀ _ haK1_ne).symm
      _ = lam₂ (mi' m) i' (atlasCoord φ₂ (f (mi m, y)) (mi' m)) ^ 4 * Q (mi m) (mi' m) y *
            aK₁ (mi m) y := by rw [hQ_eq]
  · -- `κ` calibration along `ℓ₁ 0`
    intro a ζ i i' hi hyW hfi' hi'2
    rcases Set.mem_iUnion₂.mp hyW with ⟨m, rfl, hym⟩
    rw [hE_eq_patch m i' _ hym hfi']
    have hm_line := hpe_line m.1.1 m.1.2 a ζ hi (hWm_sub_K m hym)
    have hκ2_tr := cr_unl_κ_tr hUnl₂ a ζ (mi' m) i' hm_line.1 hi'2
    have hf_same := cr_atlasMapsTo_eval hA₁ hA₂ hf (p₁ := (mi m, atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m)))
      (hlines0 a ζ) ⟨hi, rfl⟩ (hWm_sub_D m hym).1
    have hcoord_f : atlasCoord φ₂ (f (mi m, atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m))) (mi' m) =
        atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m) := (cr_atlasSame_inChart hA₂ hf_same (hWm_sub_D m hym).2).2.symm
    have hlam2_ne : lam₂ (mi' m) i' (atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m)) ≠ 0 :=
      cr_lam_ne_zero hA₂ hLB₂ (cr_atlasCoord_mem_O hA₂ hm_line.1 hi'2).1
    have hκ2_ne : κ₂ a ζ (mi' m) ≠ 0 := cr_unl_κ_ne hUnl₂ a ζ (mi' m) hm_line.1
    have hm_eq : me m (atlasCoord φ₁ (ℓ₁ 0 a ζ) (mi m)) = κ₁ a ζ (mi m) / κ₂ a ζ (mi' m) := hm_line.2
    rw [hm_eq, hκ2_tr, hcoord_f]
    calc κ₁ a ζ (mi m)
        = (κ₁ a ζ (mi m) / κ₂ a ζ (mi' m)) * κ₂ a ζ (mi' m) := (div_mul_cancel₀ _ hκ2_ne).symm
      _ = (lam₂ (mi' m) i' (atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m)) *
            (lam₂ (mi' m) i' (atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m)))⁻¹) *
            ((κ₁ a ζ (mi m) / κ₂ a ζ (mi' m)) * κ₂ a ζ (mi' m)) := by
              rw [mul_inv_cancel₀ hlam2_ne, one_mul]
      _ = lam₂ (mi' m) i' (atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m)) *
            (κ₁ a ζ (mi m) / κ₂ a ζ (mi' m)) *
            ((lam₂ (mi' m) i' (atlasCoord φ₂ (ℓ₂ 0 a ζ) (mi' m)))⁻¹ * κ₂ a ζ (mi' m)) := by ring

/-! ### Part D: Uniqueness of Root- and `κ`-Calibrated Lift `f_L` (`E`) -/

private theorem cr_root_lift_unique
    {ι κ' : Type}
    {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
    {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
    {τ₁ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → ι → ℂ}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
    {τ₂ : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → κ' → ℂ}
    {V : ι → Set (Fin 3 → ℂ)} {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)}
    (hUnl₁ : IsOrdinaryUnlabeled U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁)
    (hUnl₂ : IsOrdinaryUnlabeled U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂)
    (hV : IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a ζ, p = ℓ₁ 0 a ζ})
    (hf : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f)
    (hlines0 : ∀ a ζ, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ 0 a ζ) (ℓ₂ 0 a ζ))
    {W₁ W₂ : ι → Set (Fin 3 → ℂ)} {E₁ E₂ : ι → κ' → (Fin 3 → ℂ) → ℂ}
    (hW₁ : IsAtlasNbhd U₁ O₁ φ₁ W₁ {p | ∃ a ζ, p = ℓ₁ 0 a ζ})
    (hW₂ : IsAtlasNbhd U₁ O₁ φ₁ W₂ {p | ∃ a ζ, p = ℓ₁ 0 a ζ})
    (hW₁_sub : ∀ i, W₁ i ⊆ V i) (hW₂_sub : ∀ i, W₂ i ⊆ V i)
    (hE₁_diff : ∀ i i', DifferentiableOn ℂ (E₁ i i') {y | y ∈ W₁ i ∧ AtlasInChart O₂ (f (i, y)) i'})
    (hE₂_diff : ∀ i i', DifferentiableOn ℂ (E₂ i i') {y | y ∈ W₂ i ∧ AtlasInChart O₂ (f (i, y)) i'})
    (hE₁_tr : ∀ i i₂ i' i₂' y y₂, y ∈ W₁ i → y₂ ∈ W₁ i₂ → AtlasSame O₁ φ₁ (i, y) (i₂, y₂) →
      AtlasInChart O₂ (f (i, y)) i' → AtlasInChart O₂ (f (i₂, y₂)) i₂' →
      E₁ i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E₁ i i' y)
    (hE₂_tr : ∀ i i₂ i' i₂' y y₂, y ∈ W₂ i → y₂ ∈ W₂ i₂ → AtlasSame O₁ φ₁ (i, y) (i₂, y₂) →
      AtlasInChart O₂ (f (i, y)) i' → AtlasInChart O₂ (f (i₂, y₂)) i₂' →
      E₂ i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E₂ i i' y)
    (hE₁_cal : ∀ i i' y, y ∈ W₁ i → AtlasInChart O₂ (f (i, y)) i' →
      E₁ i i' y ≠ 0 ∧
      aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
          (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det =
        E₁ i i' y ^ 4 * aK₁ i y)
    (hE₂_cal : ∀ i i' y, y ∈ W₂ i → AtlasInChart O₂ (f (i, y)) i' →
      E₂ i i' y ≠ 0 ∧
      aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
          (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det =
        E₂ i i' y ^ 4 * aK₁ i y)
    (hE₁_κ : ∀ a ζ i i', AtlasInChart O₁ (ℓ₁ 0 a ζ) i → atlasCoord φ₁ (ℓ₁ 0 a ζ) i ∈ W₁ i →
      AtlasInChart O₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a ζ) i)) i' → AtlasInChart O₂ (ℓ₂ 0 a ζ) i' →
      κ₁ a ζ i = E₁ i i' (atlasCoord φ₁ (ℓ₁ 0 a ζ) i) * κ₂ a ζ i')
    (hE₂_κ : ∀ a ζ i i', AtlasInChart O₁ (ℓ₁ 0 a ζ) i → atlasCoord φ₁ (ℓ₁ 0 a ζ) i ∈ W₂ i →
      AtlasInChart O₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a ζ) i)) i' → AtlasInChart O₂ (ℓ₂ 0 a ζ) i' →
      κ₁ a ζ i = E₂ i i' (atlasCoord φ₁ (ℓ₁ 0 a ζ) i) * κ₂ a ζ i') :
    ∃ W₀ : ι → Set (Fin 3 → ℂ),
      IsAtlasNbhd U₁ O₁ φ₁ W₀ {p | ∃ a ζ, p = ℓ₁ 0 a ζ} ∧
      (∀ i, W₀ i ⊆ W₁ i) ∧
      (∀ i i₂ i' i₂' y y₂, y ∈ W₁ i → y₂ ∈ W₂ i₂ →
        AtlasIn O₁ φ₁ W₀ (i, y) → AtlasSame O₁ φ₁ (i, y) (i₂, y₂) →
        AtlasInChart O₂ (f (i, y)) i' → AtlasInChart O₂ (f (i₂, y₂)) i₂' →
        E₂ i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E₁ i i' y) := by
  have hA₁ := hUnl₁.1.1
  have hLB₁ := hUnl₁.1.2.1
  have hA₂ := hUnl₂.1.1
  have hLB₂ := hUnl₂.1.2.1
  let W₀ : ι → Set (Fin 3 → ℂ) := fun i =>
    {y | y ∈ W₁ i ∧ ∃ (i₂ : ι) (i' : κ'),
      y ∈ O₁ i i₂ ∧ φ₁ i i₂ y ∈ W₂ i₂ ∧ AtlasInChart O₂ (f (i, y)) i' ∧
      E₂ i₂ i' (φ₁ i i₂ y) * lam₁ i i₂ y = E₁ i i' y}
  have hW₀_sub : ∀ i, W₀ i ⊆ W₁ i := fun _ _ hy => hy.1
  have hW₀_nbhd : IsAtlasNbhd U₁ O₁ φ₁ W₀ {p | ∃ a ζ, p = ℓ₁ 0 a ζ} := by
    refine ⟨fun i => ⟨?_, (hW₀_sub i).trans (hW₁.1 i).2⟩, ?_⟩
    · rw [isOpen_iff_mem_nhds]
      intro y₀ ⟨hy₀1, i₂, i', hy₀O, hφ₀2, hi'₀, heq₀⟩
      have ⟨hDi'_open, _⟩ := cr_isOpen_map_chart hA₂ (fun j => (hV.1 j).1) hf i i'
      have ⟨hDi₂'_open, _⟩ := cr_isOpen_map_chart hA₂ (fun j => (hV.1 j).1) hf i₂ i'
      have hφ_c : ContinuousAt (φ₁ i i₂) y₀ :=
        (hA₁.2.2.2.1 i i₂).continuousOn.continuousAt ((hA₁.2.1 i i₂).1.mem_nhds hy₀O)
      have hS_ev : ∀ᶠ y in 𝓝 y₀, y ∈ W₁ i ∧ y ∈ O₁ i i₂ ∧ φ₁ i i₂ y ∈ W₂ i₂ ∧
          AtlasInChart O₂ (f (i, y)) i' := by
        filter_upwards [(hW₁.1 i).1.mem_nhds hy₀1, (hA₁.2.1 i i₂).1.mem_nhds hy₀O,
          hφ_c.preimage_mem_nhds ((hW₂.1 i₂).1.mem_nhds hφ₀2),
          Filter.mem_of_superset (hDi'_open.mem_nhds ⟨hW₁_sub i hy₀1, hi'₀⟩) fun _ h => h.2] with y h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      let Rfun : (Fin 3 → ℂ) → ℂ := fun y => (E₂ i₂ i' (φ₁ i i₂ y) * lam₁ i i₂ y) / E₁ i i' y
      have hR_cont : ContinuousAt Rfun y₀ := by
        have hf_same0 := hf.1 (i, y₀) (i₂, φ₁ i i₂ y₀) (hW₁_sub i hy₀1) (hW₂_sub i₂ hφ₀2) ⟨hy₀O, rfl⟩
        have hi'2_0 := (cr_atlasSame_inChart hA₂ hf_same0 hi'₀).1
        have hE1_o : IsOpen {y | y ∈ W₁ i ∧ AtlasInChart O₂ (f (i, y)) i'} := by
          have : {y | y ∈ W₁ i ∧ AtlasInChart O₂ (f (i, y)) i'} =
              W₁ i ∩ {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'} := by
            ext y; exact ⟨fun h => ⟨h.1, hW₁_sub i h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
          rw [this]; exact (hW₁.1 i).1.inter hDi'_open
        have hE2_o : IsOpen {y | y ∈ W₂ i₂ ∧ AtlasInChart O₂ (f (i₂, y)) i'} := by
          have : {y | y ∈ W₂ i₂ ∧ AtlasInChart O₂ (f (i₂, y)) i'} =
              W₂ i₂ ∩ {y | y ∈ V i₂ ∧ AtlasInChart O₂ (f (i₂, y)) i'} := by
            ext y; exact ⟨fun h => ⟨h.1, hW₂_sub i₂ h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
          rw [this]; exact (hW₂.1 i₂).1.inter hDi₂'_open
        have hE2_c : ContinuousAt (fun y => E₂ i₂ i' (φ₁ i i₂ y)) y₀ :=
          ContinuousAt.comp (g := E₂ i₂ i') (f := φ₁ i i₂)
            ((hE₂_diff i₂ i').continuousOn.continuousAt (hE2_o.mem_nhds ⟨hφ₀2, hi'2_0⟩)) hφ_c
        have hlam_c : ContinuousAt (lam₁ i i₂) y₀ :=
          (hLB₁.1 i i₂).continuousOn.continuousAt ((hA₁.2.1 i i₂).1.mem_nhds hy₀O)
        have hE1_c : ContinuousAt (E₁ i i') y₀ :=
          (hE₁_diff i i').continuousOn.continuousAt (hE1_o.mem_nhds ⟨hy₀1, hi'₀⟩)
        exact (hE2_c.mul hlam_c).div hE1_c (hE₁_cal i i' y₀ hy₀1 hi'₀).1
      have hR0 : Rfun y₀ = 1 := by
        dsimp only [Rfun]; rw [heq₀, div_self (hE₁_cal i i' y₀ hy₀1 hi'₀).1]
      have hclose_ev : ∀ᶠ y in 𝓝 y₀, ‖Rfun y - 1‖ < 1 := by
        have hcont : ContinuousAt (fun y => ‖Rfun y - 1‖) y₀ :=
          (hR_cont.sub (continuousAt_const : ContinuousAt (fun _ => (1 : ℂ)) y₀)).norm
        exact hcont.tendsto.eventually (by
          change Set.Iio (1 : ℝ) ∈ 𝓝 ‖Rfun y₀ - 1‖
          rw [hR0, sub_self, norm_zero]
          exact Iio_mem_nhds zero_lt_one)
      filter_upwards [hS_ev, hclose_ev] with y ⟨hy1, hyO, hφ2, hi'y⟩ hcl
      refine ⟨hy1, i₂, i', hyO, hφ2, hi'y, ?_⟩
      have hf_same := hf.1 (i, y) (i₂, φ₁ i i₂ y) (hW₁_sub i hy1) (hW₂_sub i₂ hφ2) ⟨hyO, rfl⟩
      have hi'2 := (cr_atlasSame_inChart hA₂ hf_same hi'y).1
      have hQtr := cr_Q_trans hA₁ hA₂ (fun j => (cr_unl_aK_diff hUnl₁ j).2)
        (cr_unl_aK_tr hUnl₁) (cr_unl_aK_tr hUnl₂) (fun j => (hV.1 j).1) (fun j => (hV.1 j).2) hf
        hyO (hW₁_sub i hy1) (hW₂_sub i₂ hφ2) hi'y hi'2
      have hlam2_1 : lam₂ i' i' (atlasCoord φ₂ (f (i, y)) i') = 1 :=
        hLB₂.2.1 i' _ ((hA₂.2.1 i' _).2 (hA₂.2.2.2.2.1 _ i' hi'y))
      rw [hlam2_1, one_pow, one_mul] at hQtr
      have ha1_ne : aK₁ i y ≠ 0 := (cr_unl_aK_diff hUnl₁ i).2 y ((hW₁.1 i).2 hy1)
      have ha2_ne : aK₁ i₂ (φ₁ i i₂ y) ≠ 0 := (cr_unl_aK_diff hUnl₁ i₂).2 _ ((hW₂.1 i₂).2 hφ2)
      have hE1_ne : E₁ i i' y ≠ 0 := (hE₁_cal i i' y hy1 hi'y).1
      have hE1_4 : aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
          (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det / aK₁ i y = E₁ i i' y ^ 4 := by
        rw [(hE₁_cal i i' y hy1 hi'y).2, mul_div_cancel_right₀ _ ha1_ne]
      have hE2_4 : aK₂ i' (atlasCoord φ₂ (f (i₂, φ₁ i i₂ y)) i') *
          (transJac (fun y' => atlasCoord φ₂ (f (i₂, y')) i') (φ₁ i i₂ y)).det / aK₁ i₂ (φ₁ i i₂ y) =
          E₂ i₂ i' (φ₁ i i₂ y) ^ 4 := by
        rw [(hE₂_cal i₂ i' (φ₁ i i₂ y) hφ2 hi'2).2, mul_div_cancel_right₀ _ ha2_ne]
      rw [hE1_4, hE2_4] at hQtr
      have hR4 : Rfun y ^ 4 = 1 := by
        dsimp only [Rfun]
        rw [div_pow, mul_pow, hQtr, div_self (pow_ne_zero 4 hE1_ne)]
      exact (div_eq_one_iff_eq hE1_ne).mp (cr_fourth_root_eq_one hR4 hcl)
    · rintro p ⟨a, ζ, rfl⟩
      obtain ⟨⟨i, y⟩, hsy1, hyW1⟩ := hW₁.2 (ℓ₁ 0 a ζ) ⟨a, ζ, rfl⟩
      obtain ⟨⟨i₂, y₂⟩, hsy2, hyW2⟩ := hW₂.2 (ℓ₁ 0 a ζ) ⟨a, ζ, rfl⟩
      have hsy1_c : atlasCoord φ₁ (ℓ₁ 0 a ζ) i = y := hsy1.2
      have hsy2_c : atlasCoord φ₁ (ℓ₁ 0 a ζ) i₂ = y₂ := hsy2.2
      obtain ⟨i', hi'_ev, _⟩ := hf.2 (i, y) (hW₁_sub i hyW1)
      have hi' : AtlasInChart O₂ (f (i, y)) i' := hi'_ev.self_of_nhds
      have hsame12 : AtlasSame O₁ φ₁ (i, y) (i₂, y₂) :=
        cr_atlasSame_trans hA₁ (cr_atlasSame_symm hA₁ hsy1) hsy2
      have hsame12_c : φ₁ i i₂ y = y₂ := hsame12.2
      have hf_same1 := cr_atlasMapsTo_eval hA₁ hA₂ hf (hlines0 a ζ) hsy1 (hW₁_sub i hyW1)
      have hf_same2 := cr_atlasMapsTo_eval hA₁ hA₂ hf (hlines0 a ζ) hsy2 (hW₂_sub i₂ hyW2)
      have hi'_l2 := (cr_atlasSame_inChart hA₂ hf_same1 hi').1
      have hi'_2 := (cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hf_same2) hi'_l2).1
      have hκ1 := hE₁_κ a ζ i i' hsy1.1 (by rw [hsy1_c]; exact hyW1) (by rw [hsy1_c]; exact hi') hi'_l2
      have hκ2 := hE₂_κ a ζ i₂ i' hsy2.1 (by rw [hsy2_c]; exact hyW2) (by rw [hsy2_c]; exact hi'_2) hi'_l2
      rw [hsy1_c] at hκ1; rw [hsy2_c] at hκ2
      have hκ1_tr := cr_unl_κ_tr hUnl₁ a ζ i i₂ hsy1.1 hsy2.1
      rw [hsy1_c] at hκ1_tr
      have hlam_ne : lam₁ i i₂ y ≠ 0 := cr_lam_ne_zero hA₁ hLB₁ hsame12.1
      have hκ2_ne : κ₂ a ζ i' ≠ 0 := cr_unl_κ_ne hUnl₂ a ζ i' hi'_l2
      have heq_E : E₂ i₂ i' (φ₁ i i₂ y) * lam₁ i i₂ y = E₁ i i' y := by
        rw [hsame12_c]
        apply mul_right_cancel₀ hκ2_ne
        calc E₂ i₂ i' y₂ * lam₁ i i₂ y * κ₂ a ζ i'
            = lam₁ i i₂ y * (E₂ i₂ i' y₂ * κ₂ a ζ i') := by ring
          _ = lam₁ i i₂ y * κ₁ a ζ i₂ := by rw [← hκ2]
          _ = lam₁ i i₂ y * ((lam₁ i i₂ y)⁻¹ * κ₁ a ζ i) := by rw [hκ1_tr]
          _ = κ₁ a ζ i := by rw [← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
          _ = E₁ i i' y * κ₂ a ζ i' := hκ1
      exact ⟨(i, y), hsy1, hyW1, i₂, i', hsame12.1, by rw [hsame12_c]; exact hyW2, hi', heq_E⟩
  refine ⟨W₀, hW₀_nbhd, hW₀_sub, ?_⟩
  intro i i₂ i' i₂' y y₂ hy1 hy2 ⟨⟨j, z⟩, hsz, hzW1, j₂, j', hzO, hφz2, hj', heq_j⟩ hsame hi' hi₂'
  have hsz_c : φ₁ i j y = z := hsz.2
  have hsame_2j2 : AtlasSame O₁ φ₁ (j₂, φ₁ j j₂ z) (i₂, y₂) :=
    cr_atlasSame_trans hA₁ (cr_atlasSame_symm hA₁ ⟨hzO, rfl⟩)
      (cr_atlasSame_trans hA₁ (cr_atlasSame_symm hA₁ hsz) hsame)
  have hf_ij := hf.1 (i, y) (j, z) (hW₁_sub i hy1) (hW₁_sub j hzW1) hsz
  have hf_jj2 := hf.1 (j, z) (j₂, φ₁ j j₂ z) (hW₁_sub j hzW1) (hW₂_sub j₂ hφz2) ⟨hzO, rfl⟩
  have hj'_2 := (cr_atlasSame_inChart hA₂ hf_jj2 hj').1
  have htr1 := hE₁_tr i j i' j' y z hy1 hzW1 hsz hi' hj'
  have htr2 := hE₂_tr j₂ i₂ j' i₂' (φ₁ j j₂ z) y₂ hφz2 hy2 hsame_2j2 hj'_2 hi₂'
  have hcoc1a : lam₁ j j₂ z * lam₁ i j y = lam₁ i j₂ y := by
    have h := hLB₁.2.2 i j j₂ y hsz.1 (by rw [hsz_c]; exact hzO)
    rwa [hsz_c] at h
  have hcoc1b : lam₁ j₂ i₂ (φ₁ j j₂ z) * lam₁ i j₂ y = lam₁ i i₂ y := by
    have hsame_ij2 : AtlasSame O₁ φ₁ (i, y) (j₂, φ₁ j j₂ z) :=
      cr_atlasSame_trans hA₁ hsz ⟨hzO, rfl⟩
    have hsame_ij2_c : φ₁ i j₂ y = φ₁ j j₂ z := hsame_ij2.2
    have h := hLB₁.2.2 i j₂ i₂ y hsame_ij2.1 (by rw [hsame_ij2_c]; exact hsame_2j2.1)
    rwa [hsame_ij2_c] at h
  have hsame_f12 : AtlasSame O₂ φ₂ (f (i, y)) (f (i₂, y₂)) :=
    hf.1 (i, y) (i₂, y₂) (hW₁_sub i hy1) (hW₂_sub i₂ hy2) hsame
  have hj'_at_i := cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hf_ij) hj'
  have hi₂'_at_i := cr_atlasSame_inChart hA₂ (cr_atlasSame_symm hA₂ hsame_f12) hi₂'
  have hO2_1 := cr_atlasCoord_mem_O hA₂ hi' hj'_at_i.1
  have hO2_2 := cr_atlasCoord_mem_O hA₂ hj'_at_i.1 hi₂'_at_i.1
  have hcoc2 : lam₂ j' i₂' (atlasCoord φ₂ (f (j₂, φ₁ j j₂ z)) j') *
      lam₂ i' j' (atlasCoord φ₂ (f (i, y)) i') =
      lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') := by
    have hcoord_j2 : atlasCoord φ₂ (f (j₂, φ₁ j j₂ z)) j' = atlasCoord φ₂ (f (i, y)) j' := by
      have h1 := (cr_atlasSame_inChart hA₂ hf_jj2 hj').2
      exact h1.trans hj'_at_i.2.symm
    rw [hcoord_j2]
    have h := hLB₂.2.2 i' j' i₂' (atlasCoord φ₂ (f (i, y)) i') hO2_1.1 (by rw [hO2_1.2]; exact hO2_2.1)
    rwa [hO2_1.2] at h
  calc E₂ i₂ i₂' y₂ * lam₁ i i₂ y
      = E₂ i₂ i₂' y₂ * (lam₁ j₂ i₂ (φ₁ j j₂ z) * (lam₁ j j₂ z * lam₁ i j y)) := by
          rw [← hcoc1b, ← hcoc1a]
    _ = (E₂ i₂ i₂' y₂ * lam₁ j₂ i₂ (φ₁ j j₂ z)) * lam₁ j j₂ z * lam₁ i j y := by ring
    _ = (lam₂ j' i₂' (atlasCoord φ₂ (f (j₂, φ₁ j j₂ z)) j') * E₂ j₂ j' (φ₁ j j₂ z)) *
          lam₁ j j₂ z * lam₁ i j y := by rw [htr2]
    _ = lam₂ j' i₂' (atlasCoord φ₂ (f (j₂, φ₁ j j₂ z)) j') *
          (E₂ j₂ j' (φ₁ j j₂ z) * lam₁ j j₂ z) * lam₁ i j y := by ring
    _ = lam₂ j' i₂' (atlasCoord φ₂ (f (j₂, φ₁ j j₂ z)) j') * (E₁ j j' z * lam₁ i j y) := by
          rw [heq_j]; ring
    _ = lam₂ j' i₂' (atlasCoord φ₂ (f (j₂, φ₁ j j₂ z)) j') *
          (lam₂ i' j' (atlasCoord φ₂ (f (i, y)) i') * E₁ i i' y) := by rw [htr1]
    _ = (lam₂ j' i₂' (atlasCoord φ₂ (f (j₂, φ₁ j j₂ z)) j') *
          lam₂ i' j' (atlasCoord φ₂ (f (i, y)) i')) * E₁ i i' y := by ring
    _ = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E₁ i i' y := by rw [hcoc2]

/-! ### Part E: Main Theorem -/

/-- Proof of `T_7_1_comparison_naturality_and_root_lift`. -/
theorem S_7_1_comparison_naturality_and_root_lift_v1
    (hOsg : T_holo_osgood) (hUniq : T_7_1_physical_scale_unique)
    (hMob : T_7_1_p1_line_mobius) (hRoot : T_7_1_holo_root_near_one) :
    T_7_1_comparison_naturality_and_root_lift := by
  have hnat : ∀ {ι κ' : Type}
      {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
      {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
      {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
      {τ₁ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι → ι → (Fin 3 → ℂ) → ℂ}
      {κ₁ : Bool → ℂ → ι → ℂ}
      {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
      {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
      {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
      {τ₂ : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ}
      {κ₂ : Bool → ℂ → κ' → ℂ}
      {g₁ g₂ : MetricField}
      {ψ : MPt → MPt} {V : ι → Set (Fin 3 → ℂ)} {V' : κ' → Set (Fin 3 → ℂ)}
      {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)} {f' : κ' × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)}
      {E : ι → κ' → (Fin 3 → ℂ) → ℂ},
      IsOrdinaryUnlabeled U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ →
      IsOrdinaryUnlabeled U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ →
      IsOrdinaryPhysicalScale O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ g₁ →
      IsOrdinaryPhysicalScale O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ g₂ →
      AnalyticAt ℂ ψ 0 → ψ 0 = 0 → HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0 →
      IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a ζ, p = ℓ₁ 0 a ζ} →
      IsAtlasNbhd U₂ O₂ φ₂ V' {q | ∃ a ζ, q = ℓ₂ 0 a ζ} →
      IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f → IsAtlasMapOn O₂ φ₂ O₁ φ₁ V' f' →
      (∀ p q, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q → AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p) →
      (∀ p q, AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p → AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q) →
      (∀ᶠ x in 𝓝 (0 : MPt), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
        AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ x a ζ) (ℓ₂ (ψ x) (r a ζ).1 (r a ζ).2)) →
      (∀ a ζ, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ 0 a ζ) (ℓ₂ 0 a ζ)) →
      (∀ (i : ι) (i' : κ'), DifferentiableOn ℂ (fun y => E i i' y)
        {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'}) →
      (∀ (i i₂ : ι) (i' i₂' : κ') (y y₂ : Fin 3 → ℂ), y ∈ V i → y₂ ∈ V i₂ →
        AtlasSame O₁ φ₁ (i, y) (i₂, y₂) → AtlasInChart O₂ (f (i, y)) i' →
        AtlasInChart O₂ (f (i₂, y₂)) i₂' →
        E i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E i i' y) →
      (∀ (i : ι) (i' : κ') (y : Fin 3 → ℂ), y ∈ V i → AtlasInChart O₂ (f (i, y)) i' →
        E i i' y ≠ 0 ∧
        aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
            (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det =
          E i i' y ^ 4 * aK₁ i y ∧
        ∀ w, τ₂ i' (atlasCoord φ₂ (f (i, y)) i')
            (fderiv ℂ (fun y' => atlasCoord φ₂ (f (i, y')) i') y w) = E i i' y ^ 2 * τ₁ i y w) →
      ActualNonlinearMetricPullback.pullback ψ g₂ =ᶠ[𝓝 (0 : MPt)] g₁ := by
    intro ι κ' U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ g₁ g₂
      ψ V V' f f' E hU1 hU2 hg1 hg2 hψ_an hψ0 hDψ0 hV hV' hf hf' hff' hf'f hlines _
      hE_diff hE_tr hE_cal
    have hpb := cr_pullback_is_physical_scale hOsg hMob hU1 hU2 hg2 hψ_an hψ0 hDψ0
      hV hV' hf hf' hff' hf'f hlines hE_diff hE_tr hE_cal
    exact (hUniq.1 hU1 hpb hg1).1
  refine ⟨hnat, ?_, ?_⟩
  · intro ι κ' U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ g₁ g₂
      hU1 hU2 hg1 hg2 hcomp
    obtain ⟨ψ, V, V', f, f', E, _, hψ_an, hψ0, hDψ0, hV, hV', hf, hf', hff', hf'f,
      hlines, hlines0, hEb_diff, hE_tr, hE_cal, _, _⟩ := hcomp
    exact ⟨ψ, hψ_an, hψ0, hDψ0, hnat hU1 hU2 hg1 hg2 hψ_an hψ0 hDψ0 hV hV' hf hf' hff' hf'f
      hlines hlines0 (fun i i' => (hEb_diff i i').1) hE_tr hE_cal⟩
  · intro ι κ' U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂
      ψ V V' f f' hU1 hU2 hψ_an hψ0 hDψ0 hV _ hf _ _ _ hlines hlines0
    exact ⟨cr_root_lift_exists hOsg hMob hRoot hU1 hU2 hψ_an hψ0 hDψ0 hV hf hlines hlines0,
      fun W₁ W₂ E₁ E₂ hW1 hW2 hW1s hW2s hE1d hE2d hE1t hE2t hE1c hE2c hE1k hE2k =>
        cr_root_lift_unique hU1 hU2 hV hf hlines0 hW1 hW2 hW1s hW2s hE1d hE2d hE1t hE2t hE1c hE2c hE1k hE2k⟩

end ProjectiveTwistorEinsteinGerms.Cards
