module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_3_ordinary_comparable_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Topology.Sequences

/-!
# Proof of `T_2_3_ordinary_comparable_equiv`

1. Twisted `L^{-6}` saturation extends any coboundary on an atlas neighborhood `V` to a saturated
   open neighborhood `W` canonically via `a_i(y) = lam_{ik}(y)^6 b_k(φ_{ik}(y)) - c_{ik}(y)`,
   yielding reflexivity, symmetry, and transitivity of `OrdinaryClassEquiv`.
2. Comparison saturation lifts any `OrdinaryComparable` witness `(ψ, V, V', f, f', E, b)` to
   saturated open neighborhoods `(W, W')` with exact inverse round-trips on chart overlaps.
3. Analytic local inversion (via `HasStrictFDerivAt.toOpenPartialHomeomorph` + `T_holo_osgood`)
   and clopenness in `ℂ` (via compactness of `closedBall 0 1` + atlas Hausdorffness + 1D local
   inversion) prove surjectivity of the induced `ℙ¹` line maps, giving symmetry of
   `OrdinaryComparable`, while composition on saturated neighborhoods gives transitivity.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

section AtlasHelpers

private theorem atlasSame_mk {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {i j : ι} {y : Fin n → ℂ} (h : y ∈ O i j) :
    AtlasSame O φ (i, y) (j, φ i j y) :=
  ⟨h, rfl⟩

private theorem atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private theorem atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← h2]; exact hA.2.2.2.2.1 p.1 q.1 h1
  · rw [← h2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h1

private theorem atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp, he⟩ := h1
  obtain ⟨hq, hf⟩ := h2
  obtain ⟨hm, hcomp⟩ := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm, hcomp.symm.trans (by rwa [he])⟩

private theorem atlasCoord_mem_U {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {j : ι}
    (hp : AtlasInChart O p j) : atlasCoord φ p j ∈ U j :=
  (hA.2.1 j p.1).2 (hA.2.2.2.2.1 p.1 j hp)

private theorem atlasSame_atlasCoord {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {p : ι × (Fin n → ℂ)} {j : ι}
    (hp : AtlasInChart O p j) : AtlasSame O φ p (j, atlasCoord φ p j) :=
  ⟨hp, rfl⟩

private theorem atlasCoord_eq_of_same {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (h : AtlasSame O φ p q) (hp : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hq : AtlasSame O φ q (j, atlasCoord φ p j) :=
    atlasSame_trans hA (atlasSame_symm hA h) (atlasSame_atlasCoord hp)
  exact ⟨hq.1, hq.2.symm⟩

private theorem isAtlasHolAt_change_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {g : E → ι × (Fin n → ℂ)} {y₀ : E} {m j : ι}
    (hm : IsAtlasHolAt O φ g y₀ m) (hj : AtlasInChart O (g y₀) j) :
    IsAtlasHolAt O φ g y₀ j := by
  have hm0 : AtlasInChart O (g y₀) m := hm.1.self_of_nhds
  have hmj : atlasCoord φ (g y₀) m ∈ O m j :=
    (atlasCoord_eq_of_same hA (atlasSame_atlasCoord hm0) hj).1
  have hcont : ContinuousAt (fun y => atlasCoord φ (g y) m) y₀ := hm.2.continuousAt
  have hmem : ∀ᶠ y in 𝓝 y₀, atlasCoord φ (g y) m ∈ O m j :=
    hcont.eventually ((hA.2.1 m j).1.mem_nhds hmj)
  have hev : ∀ᶠ y in 𝓝 y₀,
      AtlasInChart O (g y) j ∧ atlasCoord φ (g y) j = φ m j (atlasCoord φ (g y) m) := by
    filter_upwards [hm.1, hmem] with y hym hymj
    obtain ⟨hin, hcomp⟩ := hA.2.2.2.2.2.2.1 (g y).1 m j (g y).2 hym hymj
    exact ⟨hin, hcomp.symm⟩
  have hdiff_φ : DifferentiableAt ℂ (φ m j) (atlasCoord φ (g y₀) m) :=
    (hA.2.2.2.1 m j).differentiableAt ((hA.2.1 m j).1.mem_nhds hmj)
  have hdiff_comp : DifferentiableAt ℂ (fun y => φ m j (atlasCoord φ (g y) m)) y₀ :=
    DifferentiableAt.comp (f := fun y => atlasCoord φ (g y) m) (g := φ m j) y₀ hdiff_φ hm.2
  have heq : (fun y => atlasCoord φ (g y) j) =ᶠ[𝓝 y₀] (fun y => φ m j (atlasCoord φ (g y) m)) :=
    hev.mono fun _ hy => hy.2
  exact ⟨hev.mono fun _ hy => hy.1, hdiff_comp.congr_of_eventuallyEq heq⟩

private theorem isAtlasHolAt_atlasIn_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {V : ι → Set (Fin n → ℂ)} (hV : ∀ i, IsOpen (V i))
    {g : E → ι × (Fin n → ℂ)} {y₀ : E} {m : ι}
    (hm : IsAtlasHolAt O φ g y₀ m) (hin : AtlasIn O φ V (g y₀)) :
    ∀ᶠ y in 𝓝 y₀, AtlasIn O φ V (g y) := by
  obtain ⟨q, hq, hqV⟩ := hin
  have hj : IsAtlasHolAt O φ g y₀ q.1 := isAtlasHolAt_change_chart hA hm hq.1
  have hmem : atlasCoord φ (g y₀) q.1 ∈ V q.1 := by
    change φ (g y₀).1 q.1 (g y₀).2 ∈ V q.1
    rw [hq.2]
    exact hqV
  have hV_ev : ∀ᶠ y in 𝓝 y₀, atlasCoord φ (g y) q.1 ∈ V q.1 :=
    hj.2.continuousAt.eventually ((hV q.1).mem_nhds hmem)
  filter_upwards [hj.1, hV_ev] with y hy1 hy2
  exact ⟨(q.1, atlasCoord φ (g y) q.1), atlasSame_atlasCoord hy1, hy2⟩

private theorem lineBundle_ne_zero {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {lam : ι → ι → (Fin n → ℂ) → ℂ} (hA : IsHoloAtlas n U O φ)
    (hL : IsHoloLineBundle U O φ lam) {i j : ι} {y : Fin n → ℂ} (hy : y ∈ O i j) :
    lam i j y ≠ 0 := by
  have h1 : lam j i (φ i j y) * lam i j y = lam i i y :=
    hL.2.2 i j i y hy (hA.2.2.2.2.1 i j hy)
  rw [hL.2.1 i y ((hA.2.1 i j).2 hy)] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

private theorem cocycle_self_zero {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {lam : ι → ι → (Fin n → ℂ) → ℂ} {c : ι → ι → (Fin n → ℂ) → ℂ}
    (hA : IsHoloAtlas n U O φ) (hL : IsHoloLineBundle U O φ lam)
    (hc : ∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
      c i l y = c i j y + lam i j y ^ 6 * c j l (φ i j y))
    {i : ι} {y : Fin n → ℂ} (hy : y ∈ U i) : c i i y = 0 := by
  have hyO : y ∈ O i i := by rw [(hA.2.2.1 i).1]; exact hy
  have hφ : φ i i y = y := (hA.2.2.1 i).2 y hy
  have h1 := hc i i i y hyO (by rwa [hφ])
  rw [hφ, hL.2.1 i y hy, one_pow, one_mul] at h1
  have h2 : c i i y = c i i y - c i i y := by
    calc c i i y = (c i i y + c i i y) - c i i y := by ring
      _ = c i i y - c i i y := by rw [← h1]
  rw [sub_self] at h2
  exact h2

private theorem transJac_congr {n : ℕ} {f g : (Fin n → ℂ) → (Fin n → ℂ)} {y : Fin n → ℂ}
    (h : f =ᶠ[𝓝 y] g) : transJac f y = transJac g y := by
  unfold transJac
  rw [h.fderiv_eq]

private theorem transJac_comp {n : ℕ} {g f : (Fin n → ℂ) → (Fin n → ℂ)} {y : Fin n → ℂ}
    (hg : DifferentiableAt ℂ g (f y)) (hf : DifferentiableAt ℂ f y) :
    transJac (fun z => g (f z)) y = transJac g (f y) * transJac f y := by
  unfold transJac
  change LinearMap.toMatrix' (fderiv ℂ (g ∘ f) y).toLinearMap = _
  rw [fderiv_comp y hg hf]
  exact LinearMap.toMatrix'_comp (fderiv ℂ g (f y)).toLinearMap (fderiv ℂ f y).toLinearMap

private theorem transJac_id {n : ℕ} (y : Fin n → ℂ) :
    transJac (fun z : Fin n → ℂ => z) y = 1 := by
  unfold transJac
  change LinearMap.toMatrix' (fderiv ℂ id y).toLinearMap = 1
  rw [fderiv_id]
  exact LinearMap.toMatrix'_id

private theorem ord_ell_mem_U {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ} {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (hP : IsOrdinaryDataPartial U O φ ℓ lam aK τ β κ) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a ζ, (ℓ x a ζ).2 ∈ U (ℓ x a ζ).1 := by
  obtain ⟨hA, _, ⟨W, hW, hHol⟩, _⟩ := hP
  filter_upwards [hW] with x hx a ζ
  obtain ⟨j, hj⟩ := hHol a (x, ζ) ⟨hx, trivial⟩
  exact (hA.2.1 (ℓ x a ζ).1 j).2 hj.1.self_of_nhds

private theorem ord_ell_holOn_line {ι : Type} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {W : Set MPt} {x : MPt} (hx : x ∈ W)
    (hHol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × ℂ => ℓ y.1 a y.2)) (a : Bool) :
    IsAtlasHolOn O φ Set.univ (fun ζ : ℂ => ℓ x a ζ) := by
  intro ζ _
  obtain ⟨j, hj1, hj2⟩ := hHol a (x, ζ) ⟨hx, trivial⟩
  refine ⟨j, ?_, ?_⟩
  · have ht : Tendsto (fun ζ' : ℂ => (x, ζ')) (𝓝 ζ) (𝓝 (x, ζ)) :=
      (continuous_const.prodMk continuous_id).tendsto ζ
    exact ht.eventually hj1
  · exact DifferentiableAt.comp (f := fun ζ' : ℂ => (x, ζ'))
      (g := fun y : MPt × ℂ => atlasCoord φ (ℓ y.1 a y.2) j) ζ hj2
      ((differentiableAt_const x).prodMk differentiableAt_id)

end AtlasHelpers

section ClassEquiv

private theorem classEquiv_saturate {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {c : ι → ι → (Fin 3 → ℂ) → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hL : IsHoloLineBundle U O φ lam)
    (hc_hol : ∀ i j, DifferentiableOn ℂ (c i j) (O i j))
    (hc_coc : ∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
      c i l y = c i j y + lam i j y ^ 6 * c j l (φ i j y))
    {V : ι → Set (Fin 3 → ℂ)} {b : ι → (Fin 3 → ℂ) → ℂ}
    (hV : IsAtlasNbhd U O φ V {p | ∃ a ζ, p = ℓ 0 a ζ})
    (hb : ∀ i, DifferentiableOn ℂ (b i) (V i))
    (hcb : ∀ i j, ∀ y ∈ O i j, y ∈ V i → φ i j y ∈ V j →
      c i j y = lam i j y ^ 6 * b j (φ i j y) - b i y) :
    ∃ (W : ι → Set (Fin 3 → ℂ)) (a : ι → (Fin 3 → ℂ) → ℂ),
      IsAtlasNbhd U O φ W {p | ∃ a ζ, p = ℓ 0 a ζ} ∧
      (∀ i j, ∀ y ∈ W i, y ∈ O i j → φ i j y ∈ W j) ∧
      (∀ i, DifferentiableOn ℂ (a i) (W i)) ∧
      (∀ i j, ∀ y ∈ O i j, y ∈ W i → φ i j y ∈ W j →
        c i j y = lam i j y ^ 6 * a j (φ i j y) - a i y) := by
  classical
  let W : ι → Set (Fin 3 → ℂ) := fun i =>
    {y | y ∈ U i ∧ ∃ k, y ∈ O i k ∧ φ i k y ∈ V k}
  let a : ι → (Fin 3 → ℂ) → ℂ := fun i y =>
    if h : ∃ k, y ∈ O i k ∧ φ i k y ∈ V k then
      lam i h.choose y ^ 6 * b h.choose (φ i h.choose y) - c i h.choose y
    else 0
  have ha_eq : ∀ i y k, y ∈ O i k → φ i k y ∈ V k →
      a i y = lam i k y ^ 6 * b k (φ i k y) - c i k y := by
    intro i y k hyk hVk
    have hex : ∃ k', y ∈ O i k' ∧ φ i k' y ∈ V k' := ⟨k, hyk, hVk⟩
    let k' := hex.choose
    have hyk' : y ∈ O i k' := hex.choose_spec.1
    have hVk' : φ i k' y ∈ V k' := hex.choose_spec.2
    have hsame : AtlasSame O φ (k, φ i k y) (k', φ i k' y) :=
      atlasSame_trans hA (atlasSame_symm hA (atlasSame_mk hyk)) (atlasSame_mk hyk')
    have hkk' : φ i k y ∈ O k k' := hsame.1
    have hφkk' : φ k k' (φ i k y) = φ i k' y := hsame.2
    have hcb' := hcb k k' (φ i k y) hkk' hVk (by rwa [hφkk'])
    have hcoc_c := hc_coc i k k' y hyk hkk'
    have hcoc_l := hL.2.2 i k k' y hyk hkk'
    rw [hφkk'] at hcb'
    have hval : a i y = lam i k' y ^ 6 * b k' (φ i k' y) - c i k' y := by
      show (if h : ∃ k'', y ∈ O i k'' ∧ φ i k'' y ∈ V k'' then _ else 0) = _
      split_ifs
      rfl
    rw [hval, hcoc_c, ← hcoc_l, hcb']
    ring
  have hW_open : ∀ i, IsOpen (W i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨_, k, hyk, hVk⟩ := hy
    have hcont : ContinuousAt (φ i k) y :=
      ((hA.2.2.2.1 i k).differentiableAt ((hA.2.1 i k).1.mem_nhds hyk)).continuousAt
    have h1 : ∀ᶠ z in 𝓝 y, z ∈ O i k := (hA.2.1 i k).1.mem_nhds hyk
    have h2 : ∀ᶠ z in 𝓝 y, φ i k z ∈ V k := hcont.eventually ((hV.1 k).1.mem_nhds hVk)
    filter_upwards [h1, h2] with z hz1 hz2
    exact ⟨(hA.2.1 i k).2 hz1, k, hz1, hz2⟩
  have hW_sat : ∀ i j, ∀ y ∈ W i, y ∈ O i j → φ i j y ∈ W j := by
    intro i j y hy hyij
    obtain ⟨_, k, hyk, hVk⟩ := hy
    have hji : φ i j y ∈ O j i := hA.2.2.2.2.1 i j hyij
    have hφji : φ j i (φ i j y) = y := hA.2.2.2.2.2.1 i j y hyij
    obtain ⟨hjk, hcomp⟩ := hA.2.2.2.2.2.2.1 j i k (φ i j y) hji (by rwa [hφji])
    refine ⟨(hA.2.1 j i).2 hji, k, hjk, ?_⟩
    rw [← hcomp, hφji]
    exact hVk
  refine ⟨W, a, ⟨fun i => ⟨hW_open i, fun _ hy => hy.1⟩, ?_⟩, hW_sat, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hqp, hqV⟩ := hV.2 p hp
    have hqU : q.2 ∈ U q.1 := (hV.1 q.1).2 hqV
    have hqO : q.2 ∈ O q.1 q.1 := by rw [(hA.2.2.1 q.1).1]; exact hqU
    have hqW : q.2 ∈ W q.1 := ⟨hqU, q.1, hqO, by rwa [(hA.2.2.1 q.1).2 q.2 hqU]⟩
    exact ⟨q, hqp, hqW⟩
  · intro i y hy
    obtain ⟨_, k, hyk, hVk⟩ := hy
    have hO_nhds : O i k ∈ 𝓝 y := (hA.2.1 i k).1.mem_nhds hyk
    have hφ_diff : DifferentiableAt ℂ (φ i k) y := (hA.2.2.2.1 i k).differentiableAt hO_nhds
    have hV_nhds : ∀ᶠ z in 𝓝 y, φ i k z ∈ V k :=
      hφ_diff.continuousAt.eventually ((hV.1 k).1.mem_nhds hVk)
    have hloc : a i =ᶠ[𝓝 y] fun z => lam i k z ^ 6 * b k (φ i k z) - c i k z := by
      filter_upwards [hO_nhds, hV_nhds] with z hz1 hz2
      exact ha_eq i z k hz1 hz2
    have hd1 : DifferentiableAt ℂ (fun z => lam i k z ^ 6) y :=
      ((hL.1 i k).differentiableAt hO_nhds).pow 6
    have hd2 : DifferentiableAt ℂ (fun z => b k (φ i k z)) y :=
      DifferentiableAt.comp (f := φ i k) (g := b k) y
        ((hb k).differentiableAt ((hV.1 k).1.mem_nhds hVk)) hφ_diff
    have hd3 : DifferentiableAt ℂ (c i k) y := (hc_hol i k).differentiableAt hO_nhds
    exact ((hd1.mul hd2).sub hd3).congr_of_eventuallyEq hloc |>.differentiableWithinAt
  · intro i j y hyij hyWi _
    obtain ⟨_, k, hyk, hVk⟩ := hyWi
    have hji : φ i j y ∈ O j i := hA.2.2.2.2.1 i j hyij
    have hφji : φ j i (φ i j y) = y := hA.2.2.2.2.2.1 i j y hyij
    obtain ⟨hjk, hcomp⟩ := hA.2.2.2.2.2.2.1 j i k (φ i j y) hji (by rwa [hφji])
    have hjk_eq : φ j k (φ i j y) = φ i k y := by rw [← hcomp, hφji]
    rw [ha_eq i y k hyk hVk, ha_eq j (φ i j y) k hjk (by rwa [hjk_eq]), hjk_eq]
    have hcoc_c := hc_coc i j k y hyij hjk
    have hcoc_l := hL.2.2 i j k y hyij hjk
    rw [hcoc_c, ← hcoc_l]
    ring

private theorem classEquiv_refl {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hℓ : ∀ a ζ, (ℓ 0 a ζ).2 ∈ U (ℓ 0 a ζ).1) :
    OrdinaryClassEquiv U O φ ℓ lam β β := by
  refine ⟨U, fun _ _ => 0, ⟨fun i => ⟨hA.1 i, Subset.rfl⟩, ?_⟩,
    fun _ => differentiableOn_const 0, fun i j y _ _ _ => by ring⟩
  rintro p ⟨a, ζ, rfl⟩
  exact ⟨ℓ 0 a ζ, atlasSame_refl hA (hℓ a ζ), hℓ a ζ⟩

private theorem classEquiv_symm {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {β β' : ι → ι → (Fin 3 → ℂ) → ℂ}
    (h : OrdinaryClassEquiv U O φ ℓ lam β β') :
    OrdinaryClassEquiv U O φ ℓ lam β' β := by
  obtain ⟨V, b, hV, hb, hcb⟩ := h
  refine ⟨V, fun i y => -b i y, hV, fun i => (hb i).neg, fun i j y hyO hyi hyj => ?_⟩
  have h1 := hcb i j y hyO hyi hyj
  calc β' i j y - β i j y = -(β i j y - β' i j y) := by ring
    _ = -(lam i j y ^ 6 * b j (φ i j y) - b i y) := by rw [h1]
    _ = lam i j y ^ 6 * -b j (φ i j y) - -b i y := by ring

private theorem classEquiv_trans {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)} {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {β₁ β₂ β₃ : ι → ι → (Fin 3 → ℂ) → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hL : IsHoloLineBundle U O φ lam)
    (hβ₁_hol : ∀ i j, DifferentiableOn ℂ (β₁ i j) (O i j))
    (hβ₁_coc : ∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
      β₁ i l y = β₁ i j y + lam i j y ^ 6 * β₁ j l (φ i j y))
    (hβ₂_hol : ∀ i j, DifferentiableOn ℂ (β₂ i j) (O i j))
    (hβ₂_coc : ∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
      β₂ i l y = β₂ i j y + lam i j y ^ 6 * β₂ j l (φ i j y))
    (hβ₃_hol : ∀ i j, DifferentiableOn ℂ (β₃ i j) (O i j))
    (hβ₃_coc : ∀ i j l, ∀ y ∈ O i j, φ i j y ∈ O j l →
      β₃ i l y = β₃ i j y + lam i j y ^ 6 * β₃ j l (φ i j y))
    (h12 : OrdinaryClassEquiv U O φ ℓ lam β₁ β₂)
    (h23 : OrdinaryClassEquiv U O φ ℓ lam β₂ β₃) :
    OrdinaryClassEquiv U O φ ℓ lam β₁ β₃ := by
  obtain ⟨V₁, b₁, hV₁, hb₁, hcb₁⟩ := h12
  obtain ⟨V₂, b₂, hV₂, hb₂, hcb₂⟩ := h23
  obtain ⟨W₁, a₁, hW₁, _, ha₁, hca₁⟩ := classEquiv_saturate hA hL
    (c := fun i j y => β₁ i j y - β₂ i j y)
    (fun i j => (hβ₁_hol i j).sub (hβ₂_hol i j))
    (fun i j l y hy hφ => by
      rw [hβ₁_coc i j l y hy hφ, hβ₂_coc i j l y hy hφ]; ring)
    hV₁ hb₁ hcb₁
  obtain ⟨W₂, a₂, hW₂, hW₂_sat, ha₂, hca₂⟩ := classEquiv_saturate hA hL
    (c := fun i j y => β₂ i j y - β₃ i j y)
    (fun i j => (hβ₂_hol i j).sub (hβ₃_hol i j))
    (fun i j l y hy hφ => by
      rw [hβ₂_coc i j l y hy hφ, hβ₃_coc i j l y hy hφ]; ring)
    hV₂ hb₂ hcb₂
  refine ⟨fun i => W₁ i ∩ W₂ i, fun i y => a₁ i y + a₂ i y,
    ⟨fun i => ⟨(hW₁.1 i).1.inter (hW₂.1 i).1, Subset.trans inter_subset_left (hW₁.1 i).2⟩, ?_⟩,
    fun i => ((ha₁ i).mono inter_subset_left).add ((ha₂ i).mono inter_subset_right),
    fun i j y hyO hyi hyj => ?_⟩
  · intro p hp
    obtain ⟨q₁, hq₁, hq₁W⟩ := hW₁.2 p hp
    obtain ⟨q₂, hq₂, hq₂W⟩ := hW₂.2 p hp
    have hq₂₁ : AtlasSame O φ q₂ q₁ := atlasSame_trans hA (atlasSame_symm hA hq₂) hq₁
    have hq₁W₂ : q₁.2 ∈ W₂ q₁.1 := by
      rw [← hq₂₁.2]
      exact hW₂_sat q₂.1 q₁.1 q₂.2 hq₂W hq₂₁.1
    exact ⟨q₁, hq₁, hq₁W, hq₁W₂⟩
  · have e1 := hca₁ i j y hyO hyi.1 hyj.1
    have e2 := hca₂ i j y hyO hyi.2 hyj.2
    calc β₁ i j y - β₃ i j y = (β₁ i j y - β₂ i j y) + (β₂ i j y - β₃ i j y) := by ring
      _ = (lam i j y ^ 6 * a₁ j (φ i j y) - a₁ i y) +
            (lam i j y ^ 6 * a₂ j (φ i j y) - a₂ i y) := by rw [e1, e2]
      _ = lam i j y ^ 6 * (a₁ j (φ i j y) + a₂ j (φ i j y)) - (a₁ i y + a₂ i y) := by ring

end ClassEquiv

section LocalInverse

private theorem local_inverse_diffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : E → E} {x₀ : E} {L : E ≃L[ℂ] E}
    (hf : AnalyticAt ℂ f x₀) (hDf : HasFDerivAt f (L : E →L[ℂ] E) x₀) :
    ∃ (g : E → E) (U : Set E), IsOpen U ∧ f x₀ ∈ U ∧ DifferentiableOn ℂ g U ∧
      g (f x₀) = x₀ ∧ HasFDerivAt g (L.symm : E →L[ℂ] E) (f x₀) ∧
      (∀ᶠ y in 𝓝 (f x₀), f (g y) = y) ∧ (∀ᶠ x in 𝓝 x₀, g (f x) = x) := by
  have hstrict : HasStrictFDerivAt f (L : E →L[ℂ] E) x₀ := by
    have h1 := hf.hasStrictFDerivAt
    rwa [hDf.fderiv] at h1
  let e := hstrict.toOpenPartialHomeomorph f
  have hx0_src : x₀ ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hfx0_tgt : f x₀ ∈ e.target := e.map_source hx0_src
  have hinv0 : (fderiv ℂ f x₀).IsInvertible := ⟨L, hDf.fderiv.symm⟩
  have hgood_ev : ∀ᶠ x in 𝓝 x₀, AnalyticAt ℂ f x ∧ (fderiv ℂ f x).IsInvertible :=
    hf.eventually_analyticAt.and (hf.fderiv.continuousAt.eventually hinv0.eventually_nhds)
  obtain ⟨W₀, hW₀_sub, hW₀_open, hx₀_W₀⟩ := mem_nhds_iff.mp hgood_ev
  let U : Set E := e.target ∩ e.symm ⁻¹' W₀
  have hU_open : IsOpen U := e.continuousOn_symm.isOpen_inter_preimage e.open_target hW₀_open
  have hfx0_U : f x₀ ∈ U := by
    refine ⟨hfx0_tgt, ?_⟩
    show e.symm (f x₀) ∈ W₀
    change e.symm (e x₀) ∈ W₀
    rw [e.left_inv hx0_src]
    exact hx₀_W₀
  have hdiff_at : ∀ y (hy : y ∈ U), HasFDerivAt e.symm
      ((hW₀_sub hy.2).2.choose.symm : E →L[ℂ] E) y := by
    intro y hy
    let x := e.symm y
    have hxW : x ∈ W₀ := hy.2
    have hfx_an : AnalyticAt ℂ f x := (hW₀_sub hxW).1
    have hfx_inv : (fderiv ℂ f x).IsInvertible := (hW₀_sub hxW).2
    let Lx : E ≃L[ℂ] E := hfx_inv.choose
    have hLx : (Lx : E →L[ℂ] E) = fderiv ℂ f x := hfx_inv.choose_spec
    have hx_strict : HasStrictFDerivAt f (Lx : E →L[ℂ] E) x := by
      have h1 := hfx_an.hasStrictFDerivAt
      rwa [← hLx] at h1
    let gx := hx_strict.localInverse f Lx x
    have hfx_eq : f x = y := e.right_inv hy.1
    have hgx_fderiv : HasFDerivAt gx (Lx.symm : E →L[ℂ] E) y := by
      rw [← hfx_eq]
      exact hx_strict.to_localInverse.hasFDerivAt
    have hcont_symm : ContinuousAt e.symm y :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hy.1)
    have hleft : ∀ᶠ z in 𝓝 y, gx (f (e.symm z)) = e.symm z :=
      hcont_symm.tendsto.eventually hx_strict.eventually_left_inverse
    have hright : ∀ᶠ z in 𝓝 y, f (e.symm z) = z := by
      filter_upwards [e.open_target.mem_nhds hy.1] with z hz
      exact e.right_inv hz
    have heq : e.symm =ᶠ[𝓝 y] gx := by
      filter_upwards [hleft, hright] with z hz1 hz2
      rw [← hz1, hz2]
    exact hgx_fderiv.congr_of_eventuallyEq heq
  refine ⟨e.symm, U, hU_open, hfx0_U,
    fun y hy => (hdiff_at y hy).differentiableAt.differentiableWithinAt,
    ?_, ?_, ?_, ?_⟩
  · change e.symm (e x₀) = x₀
    exact e.left_inv hx0_src
  · have hstrict_inv : HasStrictFDerivAt (hstrict.localInverse f L x₀) (L.symm : E →L[ℂ] E) (f x₀) :=
      hstrict.to_localInverse
    exact hstrict_inv.hasFDerivAt
  · filter_upwards [e.open_target.mem_nhds hfx0_tgt] with y hy
    exact e.right_inv hy
  · filter_upwards [e.open_source.mem_nhds hx0_src] with x hx
    exact e.left_inv hx

private theorem analytic_local_inverse_pi {α : Type} [Fintype α]
    (hOsgood : T_holo_osgood) {f : (α → ℂ) → (α → ℂ)} {x₀ : α → ℂ}
    {L : (α → ℂ) ≃L[ℂ] (α → ℂ)}
    (hf : AnalyticAt ℂ f x₀) (hDf : HasFDerivAt f (L : (α → ℂ) →L[ℂ] (α → ℂ)) x₀) :
    ∃ g : (α → ℂ) → (α → ℂ), AnalyticAt ℂ g (f x₀) ∧ g (f x₀) = x₀ ∧
      HasFDerivAt g (L.symm : (α → ℂ) →L[ℂ] (α → ℂ)) (f x₀) ∧
      (∀ᶠ y in 𝓝 (f x₀), f (g y) = y) ∧ (∀ᶠ x in 𝓝 x₀, g (f x) = x) := by
  obtain ⟨g, U, hU_open, hfx0_U, hg_diff, hg0, hDg, hright, hleft⟩ :=
    local_inverse_diffOn hf hDf
  have hg_an : AnalyticAt ℂ g (f x₀) := by
    refine AnalyticAt.pi fun a => ?_
    have hdiff_a : DifferentiableOn ℂ (fun y => g y a) U := fun y hy =>
      ((ContinuousLinearMap.proj a : (α → ℂ) →L[ℂ] ℂ).differentiableAt.comp y
        (hg_diff.differentiableAt (hU_open.mem_nhds hy))).differentiableWithinAt
    exact hOsgood (α → ℂ) U (fun y => g y a) hU_open hdiff_a (f x₀) hfx0_U
  exact ⟨g, hg_an, hg0, hDg, hright, hleft⟩

private theorem analytic_local_inverse_complex (hOsgood : T_holo_osgood)
    {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) (hd : deriv f z₀ ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f z₀) ∧ g (f z₀) = z₀ ∧
      (∀ᶠ w in 𝓝 (f z₀), f (g w) = w) ∧ (∀ᶠ z in 𝓝 z₀, g (f z) = z) := by
  let c := deriv f z₀
  let L : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z => c * z
      invFun := fun z => c⁻¹ * z
      map_add' := fun x y => mul_add c x y
      map_smul' := fun r x => by change c * (r * x) = r * (c * x); ring
      left_inv := fun z => by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]
      right_inv := fun z => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hDf : HasFDerivAt f (L : ℂ →L[ℂ] ℂ) z₀ := by
    have h1 := hf.differentiableAt.hasFDerivAt
    have hEq : fderiv ℂ f z₀ = (L : ℂ →L[ℂ] ℂ) := by
      ext
      change fderiv ℂ f z₀ 1 = c * 1
      rw [← hf.differentiableAt.hasFDerivAt.hasDerivAt.deriv, mul_one]
    rwa [hEq] at h1
  obtain ⟨g, U, hU_open, hfz0_U, hg_diff, hg0, _, hright, hleft⟩ :=
    local_inverse_diffOn hf hDf
  have hg_an : AnalyticAt ℂ g (f z₀) := hOsgood ℂ U g hU_open hg_diff (f z₀) hfz0_U
  exact ⟨g, hg_an, hg0, hright, hleft⟩

end LocalInverse

section SatCompDef

private structure SatComp {ι κ' : Type}
    (U : ι → Set (Fin 3 → ℂ)) (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ))
    (lam : ι → ι → (Fin 3 → ℂ) → ℂ) (aK : ι → (Fin 3 → ℂ) → ℂ)
    (τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)) (β : ι → ι → (Fin 3 → ℂ) → ℂ)
    (κ : Bool → ℂ → ι → ℂ)
    (U' : κ' → Set (Fin 3 → ℂ)) (O' : κ' → κ' → Set (Fin 3 → ℂ))
    (φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ℓ' : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ))
    (lam' : κ' → κ' → (Fin 3 → ℂ) → ℂ) (aK' : κ' → (Fin 3 → ℂ) → ℂ)
    (τ' : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)) (β' : κ' → κ' → (Fin 3 → ℂ) → ℂ)
    (κc' : Bool → ℂ → κ' → ℂ) where
  ψ : MPt → MPt
  W : ι → Set (Fin 3 → ℂ)
  W' : κ' → Set (Fin 3 → ℂ)
  f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)
  f' : κ' × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)
  E : ι → κ' → (Fin 3 → ℂ) → ℂ
  b : ι → κ' → (Fin 3 → ℂ) → ℂ
  hψ_an : AnalyticAt ℂ ψ 0
  hψ_0 : ψ 0 = 0
  hψ_d : HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0
  hW_nbhd : IsAtlasNbhd U O φ W {p | ∃ a ζ, p = ℓ 0 a ζ}
  hW'_nbhd : IsAtlasNbhd U' O' φ' W' {q | ∃ a ζ, q = ℓ' 0 a ζ}
  hW_sat : ∀ i j, ∀ y ∈ W i, y ∈ O i j → φ i j y ∈ W j
  hW'_sat : ∀ i' j', ∀ y' ∈ W' i', y' ∈ O' i' j' → φ' i' j' y' ∈ W' j'
  hf_map : IsAtlasMapOn O φ O' φ' W f
  hf'_map : IsAtlasMapOn O' φ' O φ W' f'
  hinv_fwd : ∀ p q, AtlasMapsTo O φ O' φ' W f p q → AtlasMapsTo O' φ' O φ W' f' q p
  hinv_bwd : ∀ p q, AtlasMapsTo O' φ' O φ W' f' q p → AtlasMapsTo O φ O' φ' W f p q
  hf_in_W' : ∀ i y, y ∈ W i → AtlasIn O' φ' W' (f (i, y))
  hf'_in_W : ∀ i' y', y' ∈ W' i' → AtlasIn O φ W (f' (i', y'))
  hline : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
    AtlasMapsTo O φ O' φ' W f (ℓ x a ζ) (ℓ' (ψ x) (r a ζ).1 (r a ζ).2)
  hline0 : ∀ a ζ, AtlasMapsTo O φ O' φ' W f (ℓ 0 a ζ) (ℓ' 0 a ζ)
  hEb_hol : ∀ (i : ι) (i' : κ'),
    DifferentiableOn ℂ (fun y => E i i' y) {y | y ∈ W i ∧ AtlasInChart O' (f (i, y)) i'} ∧
    DifferentiableOn ℂ (fun y => b i i' y) {y | y ∈ W i ∧ AtlasInChart O' (f (i, y)) i'}
  hE_compat : ∀ (i i₂ : ι) (i' i₂' : κ') (y y₂ : Fin 3 → ℂ), y ∈ W i → y₂ ∈ W i₂ →
    AtlasSame O φ (i, y) (i₂, y₂) → AtlasInChart O' (f (i, y)) i' →
    AtlasInChart O' (f (i₂, y₂)) i₂' →
    E i₂ i₂' y₂ * lam i i₂ y = lam' i' i₂' (atlasCoord φ' (f (i, y)) i') * E i i' y
  hE_pres : ∀ (i : ι) (i' : κ') (y : Fin 3 → ℂ), y ∈ W i → AtlasInChart O' (f (i, y)) i' →
    E i i' y ≠ 0 ∧
    aK' i' (atlasCoord φ' (f (i, y)) i') *
        (transJac (fun y' => atlasCoord φ' (f (i, y')) i') y).det =
      E i i' y ^ 4 * aK i y ∧
    ∀ w, τ' i' (atlasCoord φ' (f (i, y)) i')
        (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) i') y w) = E i i' y ^ 2 * τ i y w
  hκ_pres : ∀ a ζ (i : ι) (i' : κ'), AtlasInChart O (ℓ 0 a ζ) i →
    atlasCoord φ (ℓ 0 a ζ) i ∈ W i →
    AtlasInChart O' (f (i, atlasCoord φ (ℓ 0 a ζ) i)) i' →
    AtlasInChart O' (ℓ' 0 a ζ) i' →
    κ a ζ i = E i i' (atlasCoord φ (ℓ 0 a ζ) i) * κc' a ζ i'
  hβ_pres : ∀ (i j : ι) (i' j' : κ') (y : Fin 3 → ℂ), y ∈ O i j → y ∈ W i → φ i j y ∈ W j →
    AtlasInChart O' (f (i, y)) i' → AtlasInChart O' (f (j, φ i j y)) j' →
    β i j y - E i i' y ^ 6 * β' i' j' (atlasCoord φ' (f (i, y)) i') =
      lam i j y ^ 6 * b j j' (φ i j y) - b i i' y

private theorem atlasIn_sat_mem {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {W : ι → Set (Fin n → ℂ)} (hA : IsHoloAtlas n U O φ)
    (hW_sat : ∀ i j, ∀ y ∈ W i, y ∈ O i j → φ i j y ∈ W j)
    {p : ι × (Fin n → ℂ)} (hp : AtlasIn O φ W p) {j : ι} (hj : AtlasInChart O p j) :
    atlasCoord φ p j ∈ W j := by
  obtain ⟨q, hqp, hqW⟩ := hp
  have hqj : AtlasSame O φ q (j, atlasCoord φ p j) :=
    atlasSame_trans hA (atlasSame_symm hA hqp) (atlasSame_atlasCoord hj)
  have hEq : φ q.1 j q.2 = atlasCoord φ p j := hqj.2
  rw [← hEq]
  exact hW_sat q.1 j q.2 hqW hqj.1

private theorem atlasIn_sat_self {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {W : ι → Set (Fin n → ℂ)} (hA : IsHoloAtlas n U O φ)
    (hW_sat : ∀ i j, ∀ y ∈ W i, y ∈ O i j → φ i j y ∈ W j)
    {p : ι × (Fin n → ℂ)} (hp : AtlasIn O φ W p) : p.2 ∈ W p.1 := by
  obtain ⟨q, hqp, hqW⟩ := hp
  have hqp' := atlasSame_symm hA hqp
  rw [← hqp'.2]
  exact hW_sat q.1 p.1 q.2 hqW hqp'.1

private theorem satComp_roundtrip_bwd {ι κ' : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ}
    {U' : κ' → Set (Fin 3 → ℂ)} {O' : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ' : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam' : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK' : κ' → (Fin 3 → ℂ) → ℂ}
    {τ' : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β' : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κc' : Bool → ℂ → κ' → ℂ}
    (hA : IsHoloAtlas 3 U O φ) (hA' : IsHoloAtlas 3 U' O' φ')
    (S : SatComp U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam' aK' τ' β' κc')
    {i' : κ'} {y' : Fin 3 → ℂ} {i : ι}
    (hy' : y' ∈ S.W' i') (hi : AtlasInChart O (S.f' (i', y')) i) :
    atlasCoord φ (S.f' (i', y')) i ∈ S.W i ∧
    AtlasInChart O' (S.f (i, atlasCoord φ (S.f' (i', y')) i)) i' ∧
    atlasCoord φ' (S.f (i, atlasCoord φ (S.f' (i', y')) i)) i' = y' := by
  set y := atlasCoord φ (S.f' (i', y')) i
  have hyW : y ∈ S.W i := atlasIn_sat_mem hA S.hW_sat (S.hf'_in_W i' y' hy') hi
  have hmaps' : AtlasMapsTo O' φ' O φ S.W' S.f' (i', y') (i, y) :=
    ⟨(i', y'), atlasSame_refl hA' ((S.hW'_nbhd.1 i').2 hy'), hy', atlasSame_atlasCoord hi⟩
  obtain ⟨p₀, hp₀_same, hp₀W, hf_same⟩ := S.hinv_bwd (i, y) (i', y') hmaps'
  have hf_eq : AtlasSame O' φ' (S.f (i, y)) (S.f p₀) :=
    S.hf_map.1 (i, y) p₀ hyW hp₀W hp₀_same
  have hfinal : AtlasSame O' φ' (S.f (i, y)) (i', y') := atlasSame_trans hA' hf_eq hf_same
  exact ⟨hyW, hfinal.1, hfinal.2⟩

private theorem saturate_comparison {ι κ' : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ}
    {U' : κ' → Set (Fin 3 → ℂ)} {O' : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ' : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam' : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK' : κ' → (Fin 3 → ℂ) → ℂ}
    {τ' : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β' : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κc' : Bool → ℂ → κ' → ℂ}
    (hP : IsOrdinaryDataPartial U O φ ℓ lam aK τ β κ)
    (hP' : IsOrdinaryDataPartial U' O' φ' ℓ' lam' aK' τ' β' κc')
    (hComp : OrdinaryComparable U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam' aK' τ' β' κc') :
    Nonempty (SatComp U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam' aK' τ' β' κc') := by
  classical
  obtain ⟨hA, hL, _, _, _, _, haK_tr, _, hτ_tr, hβ_hol, hβ_coc, _, hκ_tr, _, _, _⟩ := hP
  obtain ⟨hA', hL', _, _, _, _, _, _, _, _, hβ'_coc, _, _, _, _, _⟩ := hP'
  obtain ⟨ψ, V, V', f, f', E, b, hψ_an, hψ_0, hψ_d, hV, hV', hf_map, hf'_map,
    hinv_fwd, hinv_bwd, hline, hline0, hEb_hol, hE_compat, hE_pres, hκ_pres, hβ_pres⟩ := hComp
  let W : ι → Set (Fin 3 → ℂ) := fun i =>
    {y | y ∈ U i ∧ ∃ k, y ∈ O i k ∧ φ i k y ∈ V k ∧ AtlasIn O' φ' V' (f (k, φ i k y))}
  let W' : κ' → Set (Fin 3 → ℂ) := fun i' =>
    {y' | y' ∈ U' i' ∧ ∃ k', y' ∈ O' i' k' ∧ φ' i' k' y' ∈ V' k' ∧
      AtlasIn O φ V (f' (k', φ' i' k' y'))}
  let f_s : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ) := fun p =>
    if h : ∃ k, p.2 ∈ O p.1 k ∧ φ p.1 k p.2 ∈ V k ∧ AtlasIn O' φ' V' (f (k, φ p.1 k p.2)) then
      f (h.choose, φ p.1 h.choose p.2)
    else ℓ' 0 false 0
  let f'_s : κ' × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ) := fun q =>
    if h : ∃ k', q.2 ∈ O' q.1 k' ∧ φ' q.1 k' q.2 ∈ V' k' ∧
        AtlasIn O φ V (f' (k', φ' q.1 k' q.2)) then
      f' (h.choose, φ' q.1 h.choose q.2)
    else ℓ 0 false 0
  let E_s : ι → κ' → (Fin 3 → ℂ) → ℂ := fun i i' y =>
    if h : ∃ k, y ∈ O i k ∧ φ i k y ∈ V k ∧ AtlasIn O' φ' V' (f (k, φ i k y)) then
      E h.choose i' (φ i h.choose y) * lam i h.choose y
    else 0
  let b_s : ι → κ' → (Fin 3 → ℂ) → ℂ := fun i i' y =>
    if h : ∃ k, y ∈ O i k ∧ φ i k y ∈ V k ∧ AtlasIn O' φ' V' (f (k, φ i k y)) then
      lam i h.choose y ^ 6 * b h.choose i' (φ i h.choose y) - β i h.choose y
    else 0
  have hfs_same : ∀ i y k, y ∈ O i k → φ i k y ∈ V k → AtlasIn O' φ' V' (f (k, φ i k y)) →
      AtlasSame O' φ' (f_s (i, y)) (f (k, φ i k y)) := by
    intro i y k hyk hVk hV'f
    have hex : ∃ k', y ∈ O i k' ∧ φ i k' y ∈ V k' ∧ AtlasIn O' φ' V' (f (k', φ i k' y)) :=
      ⟨k, hyk, hVk, hV'f⟩
    have hval : f_s (i, y) = f (hex.choose, φ i hex.choose y) := by
      show (if h : ∃ k', y ∈ O i k' ∧ φ i k' y ∈ V k' ∧ AtlasIn O' φ' V' (f (k', φ i k' y))
        then _ else _) = _
      split_ifs
      rfl
    rw [hval]
    have hsame : AtlasSame O φ (hex.choose, φ i hex.choose y) (k, φ i k y) :=
      atlasSame_trans hA (atlasSame_symm hA (atlasSame_mk hex.choose_spec.1)) (atlasSame_mk hyk)
    exact hf_map.1 _ _ hex.choose_spec.2.1 hVk hsame
  have hf's_same : ∀ i' y' k', y' ∈ O' i' k' → φ' i' k' y' ∈ V' k' →
      AtlasIn O φ V (f' (k', φ' i' k' y')) →
      AtlasSame O φ (f'_s (i', y')) (f' (k', φ' i' k' y')) := by
    intro i' y' k' hyk' hVk' hVf'
    have hex : ∃ k'', y' ∈ O' i' k'' ∧ φ' i' k'' y' ∈ V' k'' ∧
        AtlasIn O φ V (f' (k'', φ' i' k'' y')) := ⟨k', hyk', hVk', hVf'⟩
    have hval : f'_s (i', y') = f' (hex.choose, φ' i' hex.choose y') := by
      show (if h : ∃ k'', y' ∈ O' i' k'' ∧ φ' i' k'' y' ∈ V' k'' ∧
        AtlasIn O φ V (f' (k'', φ' i' k'' y')) then _ else _) = _
      split_ifs
      rfl
    rw [hval]
    have hsame : AtlasSame O' φ' (hex.choose, φ' i' hex.choose y') (k', φ' i' k' y') :=
      atlasSame_trans hA' (atlasSame_symm hA' (atlasSame_mk hex.choose_spec.1)) (atlasSame_mk hyk')
    exact hf'_map.1 _ _ hex.choose_spec.2.1 hVk' hsame
  have hEs_eq : ∀ i i' y k, y ∈ O i k → φ i k y ∈ V k → AtlasIn O' φ' V' (f (k, φ i k y)) →
      AtlasInChart O' (f (k, φ i k y)) i' →
      E_s i i' y = E k i' (φ i k y) * lam i k y := by
    intro i i' y k hyk hVk hV'f hi'
    have hex : ∃ k', y ∈ O i k' ∧ φ i k' y ∈ V k' ∧ AtlasIn O' φ' V' (f (k', φ i k' y)) :=
      ⟨k, hyk, hVk, hV'f⟩
    let k' := hex.choose
    have hyk' := hex.choose_spec.1
    have hVk' := hex.choose_spec.2.1
    have hsame : AtlasSame O φ (k, φ i k y) (k', φ i k' y) :=
      atlasSame_trans hA (atlasSame_symm hA (atlasSame_mk hyk)) (atlasSame_mk hyk')
    have hfs := hf_map.1 _ _ hVk hVk' hsame
    have hi'' := (atlasCoord_eq_of_same hA' hfs hi').1
    have hEc := hE_compat k k' i' i' (φ i k y) (φ i k' y) hVk hVk' hsame hi' hi''
    rw [hL'.2.1 i' _ (atlasCoord_mem_U hA' hi'), one_mul] at hEc
    have hval : E_s i i' y = E k' i' (φ i k' y) * lam i k' y := by
      show (if h : ∃ k'', y ∈ O i k'' ∧ φ i k'' y ∈ V k'' ∧
        AtlasIn O' φ' V' (f (k'', φ i k'' y)) then _ else 0) = _
      split_ifs
      rfl
    have hcoc_l := hL.2.2 i k k' y hyk hsame.1
    rw [hval, ← hcoc_l, ← mul_assoc, hEc]
  have hbs_eq : ∀ i i' y k, y ∈ O i k → φ i k y ∈ V k → AtlasIn O' φ' V' (f (k, φ i k y)) →
      AtlasInChart O' (f (k, φ i k y)) i' →
      b_s i i' y = lam i k y ^ 6 * b k i' (φ i k y) - β i k y := by
    intro i i' y k hyk hVk hV'f hi'
    have hex : ∃ k', y ∈ O i k' ∧ φ i k' y ∈ V k' ∧ AtlasIn O' φ' V' (f (k', φ i k' y)) :=
      ⟨k, hyk, hVk, hV'f⟩
    let k' := hex.choose
    have hyk' := hex.choose_spec.1
    have hVk' := hex.choose_spec.2.1
    have hsame : AtlasSame O φ (k, φ i k y) (k', φ i k' y) :=
      atlasSame_trans hA (atlasSame_symm hA (atlasSame_mk hyk)) (atlasSame_mk hyk')
    have hφkk' : φ k k' (φ i k y) = φ i k' y := hsame.2
    have hfs := hf_map.1 _ _ hVk hVk' hsame
    have hi'' := (atlasCoord_eq_of_same hA' hfs hi').1
    have hbp := hβ_pres k k' i' i' (φ i k y) hsame.1 hVk (by rwa [hφkk']) hi' (by rwa [hφkk'])
    rw [hφkk', cocycle_self_zero hA' hL' hβ'_coc (atlasCoord_mem_U hA' hi'),
      mul_zero, sub_zero] at hbp
    have hcoc_b := hβ_coc i k k' y hyk hsame.1
    have hcoc_l := hL.2.2 i k k' y hyk hsame.1
    have hval : b_s i i' y = lam i k' y ^ 6 * b k' i' (φ i k' y) - β i k' y := by
      show (if h : ∃ k'', y ∈ O i k'' ∧ φ i k'' y ∈ V k'' ∧
        AtlasIn O' φ' V' (f (k'', φ i k'' y)) then _ else 0) = _
      split_ifs
      rfl
    rw [hval, hcoc_b, ← hcoc_l, hbp]
    ring
  have hW_open : ∀ i, IsOpen (W i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨_, k, hyk, hVk, hV'f⟩ := hy
    have hcont : ContinuousAt (φ i k) y :=
      ((hA.2.2.2.1 i k).differentiableAt ((hA.2.1 i k).1.mem_nhds hyk)).continuousAt
    obtain ⟨m', hm'⟩ := hf_map.2 (k, φ i k y) hVk
    have hV'_ev : ∀ᶠ w in 𝓝 (φ i k y), AtlasIn O' φ' V' (f (k, w)) :=
      isAtlasHolAt_atlasIn_open hA' (fun j' => (hV'.1 j').1) hm' hV'f
    filter_upwards [(hA.2.1 i k).1.mem_nhds hyk,
      hcont.eventually ((hV.1 k).1.mem_nhds hVk), hcont.eventually hV'_ev] with z hz1 hz2 hz3
    exact ⟨(hA.2.1 i k).2 hz1, k, hz1, hz2, hz3⟩
  have hW'_open : ∀ i', IsOpen (W' i') := by
    intro i'
    rw [isOpen_iff_mem_nhds]
    intro y' hy'
    obtain ⟨_, k', hyk', hVk', hVf'⟩ := hy'
    have hcont : ContinuousAt (φ' i' k') y' :=
      ((hA'.2.2.2.1 i' k').differentiableAt ((hA'.2.1 i' k').1.mem_nhds hyk')).continuousAt
    obtain ⟨m, hm⟩ := hf'_map.2 (k', φ' i' k' y') hVk'
    have hV_ev : ∀ᶠ w' in 𝓝 (φ' i' k' y'), AtlasIn O φ V (f' (k', w')) :=
      isAtlasHolAt_atlasIn_open hA (fun j => (hV.1 j).1) hm hVf'
    filter_upwards [(hA'.2.1 i' k').1.mem_nhds hyk',
      hcont.eventually ((hV'.1 k').1.mem_nhds hVk'), hcont.eventually hV_ev] with z' hz1 hz2 hz3
    exact ⟨(hA'.2.1 i' k').2 hz1, k', hz1, hz2, hz3⟩
  have hW_sat : ∀ i j, ∀ y ∈ W i, y ∈ O i j → φ i j y ∈ W j := by
    intro i j y hy hyij
    obtain ⟨_, k, hyk, hVk, hV'f⟩ := hy
    have hji := hA.2.2.2.2.1 i j hyij
    have hφji := hA.2.2.2.2.2.1 i j y hyij
    obtain ⟨hjk, hcomp⟩ := hA.2.2.2.2.2.2.1 j i k (φ i j y) hji (by rwa [hφji])
    have heq : φ j k (φ i j y) = φ i k y := by rw [← hcomp, hφji]
    exact ⟨(hA.2.1 j i).2 hji, k, hjk, by rwa [heq], by rwa [heq]⟩
  have hW'_sat : ∀ i' j', ∀ y' ∈ W' i', y' ∈ O' i' j' → φ' i' j' y' ∈ W' j' := by
    intro i' j' y' hy' hyij'
    obtain ⟨_, k', hyk', hVk', hVf'⟩ := hy'
    have hji' := hA'.2.2.2.2.1 i' j' hyij'
    have hφji' := hA'.2.2.2.2.2.1 i' j' y' hyij'
    obtain ⟨hjk', hcomp'⟩ := hA'.2.2.2.2.2.2.1 j' i' k' (φ' i' j' y') hji' (by rwa [hφji'])
    have heq' : φ' j' k' (φ' i' j' y') = φ' i' k' y' := by rw [← hcomp', hφji']
    exact ⟨(hA'.2.1 j' i').2 hji', k', hjk', by rwa [heq'], by rwa [heq']⟩
  have hmaps_iff : ∀ p q, AtlasMapsTo O φ O' φ' V f p q ↔ AtlasMapsTo O φ O' φ' W f_s p q := by
    intro p q
    constructor
    · intro h
      obtain ⟨p₀, hp₀_same, hp₀V, hf_same⟩ := h
      obtain ⟨q₀, hq₀_same, hq₀V', _⟩ := hinv_fwd p q ⟨p₀, hp₀_same, hp₀V, hf_same⟩
      have hp₀U : p₀.2 ∈ U p₀.1 := (hV.1 p₀.1).2 hp₀V
      have hp₀O : p₀.2 ∈ O p₀.1 p₀.1 := by rw [(hA.2.2.1 p₀.1).1]; exact hp₀U
      have hφ0 : φ p₀.1 p₀.1 p₀.2 = p₀.2 := (hA.2.2.1 p₀.1).2 p₀.2 hp₀U
      have hV'f : AtlasIn O' φ' V' (f (p₀.1, φ p₀.1 p₀.1 p₀.2)) := by
        rw [hφ0]
        exact ⟨q₀, atlasSame_trans hA' hf_same hq₀_same, hq₀V'⟩
      have hp₀W : p₀.2 ∈ W p₀.1 := ⟨hp₀U, p₀.1, hp₀O, by rwa [hφ0], hV'f⟩
      have hfs := hfs_same p₀.1 p₀.2 p₀.1 hp₀O (by rwa [hφ0]) hV'f
      rw [hφ0] at hfs
      exact ⟨p₀, hp₀_same, hp₀W, atlasSame_trans hA' hfs hf_same⟩
    · intro h
      obtain ⟨p₀, hp₀_same, hp₀W, hfs_q⟩ := h
      obtain ⟨_, k, hyk, hVk, hV'f⟩ := hp₀W
      have hfs := hfs_same p₀.1 p₀.2 k hyk hVk hV'f
      exact ⟨(k, φ p₀.1 k p₀.2), atlasSame_trans hA hp₀_same (atlasSame_mk hyk), hVk,
        atlasSame_trans hA' (atlasSame_symm hA' hfs) hfs_q⟩
  have hmaps'_iff : ∀ q p,
      AtlasMapsTo O' φ' O φ V' f' q p ↔ AtlasMapsTo O' φ' O φ W' f'_s q p := by
    intro q p
    constructor
    · intro h
      obtain ⟨q₀, hq₀_same, hq₀V', hf'_same⟩ := h
      obtain ⟨p₀, hp₀_same, hp₀V, _⟩ := hinv_bwd p q ⟨q₀, hq₀_same, hq₀V', hf'_same⟩
      have hq₀U : q₀.2 ∈ U' q₀.1 := (hV'.1 q₀.1).2 hq₀V'
      have hq₀O : q₀.2 ∈ O' q₀.1 q₀.1 := by rw [(hA'.2.2.1 q₀.1).1]; exact hq₀U
      have hφ0 : φ' q₀.1 q₀.1 q₀.2 = q₀.2 := (hA'.2.2.1 q₀.1).2 q₀.2 hq₀U
      have hVf' : AtlasIn O φ V (f' (q₀.1, φ' q₀.1 q₀.1 q₀.2)) := by
        rw [hφ0]
        exact ⟨p₀, atlasSame_trans hA hf'_same hp₀_same, hp₀V⟩
      have hq₀W' : q₀.2 ∈ W' q₀.1 := ⟨hq₀U, q₀.1, hq₀O, by rwa [hφ0], hVf'⟩
      have hf's := hf's_same q₀.1 q₀.2 q₀.1 hq₀O (by rwa [hφ0]) hVf'
      rw [hφ0] at hf's
      exact ⟨q₀, hq₀_same, hq₀W', atlasSame_trans hA hf's hf'_same⟩
    · intro h
      obtain ⟨q₀, hq₀_same, hq₀W', hf's_p⟩ := h
      obtain ⟨_, k', hyk', hVk', hVf'⟩ := hq₀W'
      have hf's := hf's_same q₀.1 q₀.2 k' hyk' hVk' hVf'
      exact ⟨(k', φ' q₀.1 k' q₀.2), atlasSame_trans hA' hq₀_same (atlasSame_mk hyk'), hVk',
        atlasSame_trans hA (atlasSame_symm hA hf's) hf's_p⟩
  have hf_s_map : IsAtlasMapOn O φ O' φ' W f_s := by
    refine ⟨?_, ?_⟩
    · intro p q hpW hqW hpq
      obtain ⟨_, kp, hpk, hVp, hV'p⟩ := hpW
      obtain ⟨_, kq, hqk, hVq, hV'q⟩ := hqW
      have h1 := hfs_same p.1 p.2 kp hpk hVp hV'p
      have h2 := hfs_same q.1 q.2 kq hqk hVq hV'q
      have hpkq : AtlasSame O φ (kp, φ p.1 kp p.2) (kq, φ q.1 kq q.2) :=
        atlasSame_trans hA (atlasSame_symm hA (atlasSame_mk hpk))
          (atlasSame_trans hA hpq (atlasSame_mk hqk))
      exact atlasSame_trans hA' h1
        (atlasSame_trans hA' (hf_map.1 _ _ hVp hVq hpkq) (atlasSame_symm hA' h2))
    · intro p hpW
      obtain ⟨_, k, hpk, hVk, hV'p⟩ := hpW
      obtain ⟨m', hm'⟩ := hf_map.2 (k, φ p.1 k p.2) hVk
      have hφ_diff : DifferentiableAt ℂ (φ p.1 k) p.2 :=
        (hA.2.2.2.1 p.1 k).differentiableAt ((hA.2.1 p.1 k).1.mem_nhds hpk)
      have hV'_ev : ∀ᶠ w in 𝓝 (φ p.1 k p.2), AtlasIn O' φ' V' (f (k, w)) :=
        isAtlasHolAt_atlasIn_open hA' (fun j' => (hV'.1 j').1) hm' hV'p
      have hev : ∀ᶠ z in 𝓝 p.2,
          AtlasInChart O' (f_s (p.1, z)) m' ∧
          atlasCoord φ' (f_s (p.1, z)) m' = atlasCoord φ' (f (k, φ p.1 k z)) m' := by
        filter_upwards [(hA.2.1 p.1 k).1.mem_nhds hpk,
          hφ_diff.continuousAt.eventually ((hV.1 k).1.mem_nhds hVk),
          hφ_diff.continuousAt.eventually hV'_ev,
          hφ_diff.continuousAt.eventually hm'.1] with z hz1 hz2 hz3 hz4
        have hs := hfs_same p.1 z k hz1 hz2 hz3
        have hc := atlasCoord_eq_of_same hA' (atlasSame_symm hA' hs) hz4
        exact ⟨hc.1, hc.2.symm⟩
      have hcomp_diff : DifferentiableAt ℂ (fun z => atlasCoord φ' (f (k, φ p.1 k z)) m') p.2 :=
        DifferentiableAt.comp (f := φ p.1 k)
          (g := fun w => atlasCoord φ' (f (k, w)) m') p.2 hm'.2 hφ_diff
      exact ⟨m', hev.mono fun _ h => h.1,
        hcomp_diff.congr_of_eventuallyEq (hev.mono fun _ h => h.2)⟩
  have hf'_s_map : IsAtlasMapOn O' φ' O φ W' f'_s := by
    refine ⟨?_, ?_⟩
    · intro p q hpW hqW hpq
      obtain ⟨_, kp, hpk, hVp, hV'p⟩ := hpW
      obtain ⟨_, kq, hqk, hVq, hV'q⟩ := hqW
      have h1 := hf's_same p.1 p.2 kp hpk hVp hV'p
      have h2 := hf's_same q.1 q.2 kq hqk hVq hV'q
      have hpkq : AtlasSame O' φ' (kp, φ' p.1 kp p.2) (kq, φ' q.1 kq q.2) :=
        atlasSame_trans hA' (atlasSame_symm hA' (atlasSame_mk hpk))
          (atlasSame_trans hA' hpq (atlasSame_mk hqk))
      exact atlasSame_trans hA h1
        (atlasSame_trans hA (hf'_map.1 _ _ hVp hVq hpkq) (atlasSame_symm hA h2))
    · intro p hpW
      obtain ⟨_, k', hpk', hVk', hVp⟩ := hpW
      obtain ⟨m, hm⟩ := hf'_map.2 (k', φ' p.1 k' p.2) hVk'
      have hφ'_diff : DifferentiableAt ℂ (φ' p.1 k') p.2 :=
        (hA'.2.2.2.1 p.1 k').differentiableAt ((hA'.2.1 p.1 k').1.mem_nhds hpk')
      have hV_ev : ∀ᶠ w' in 𝓝 (φ' p.1 k' p.2), AtlasIn O φ V (f' (k', w')) :=
        isAtlasHolAt_atlasIn_open hA (fun j => (hV.1 j).1) hm hVp
      have hev : ∀ᶠ z' in 𝓝 p.2,
          AtlasInChart O (f'_s (p.1, z')) m ∧
          atlasCoord φ (f'_s (p.1, z')) m = atlasCoord φ (f' (k', φ' p.1 k' z')) m := by
        filter_upwards [(hA'.2.1 p.1 k').1.mem_nhds hpk',
          hφ'_diff.continuousAt.eventually ((hV'.1 k').1.mem_nhds hVk'),
          hφ'_diff.continuousAt.eventually hV_ev,
          hφ'_diff.continuousAt.eventually hm.1] with z' hz1 hz2 hz3 hz4
        have hs := hf's_same p.1 z' k' hz1 hz2 hz3
        have hc := atlasCoord_eq_of_same hA (atlasSame_symm hA hs) hz4
        exact ⟨hc.1, hc.2.symm⟩
      have hcomp_diff : DifferentiableAt ℂ (fun z' => atlasCoord φ (f' (k', φ' p.1 k' z')) m) p.2 :=
        DifferentiableAt.comp (f := φ' p.1 k')
          (g := fun w' => atlasCoord φ (f' (k', w')) m) p.2 hm.2 hφ'_diff
      exact ⟨m, hev.mono fun _ h => h.1,
        hcomp_diff.congr_of_eventuallyEq (hev.mono fun _ h => h.2)⟩
  have hinv_s_fwd : ∀ p q, AtlasMapsTo O φ O' φ' W f_s p q → AtlasMapsTo O' φ' O φ W' f'_s q p :=
    fun p q h => (hmaps'_iff q p).1 (hinv_fwd p q ((hmaps_iff p q).2 h))
  have hinv_s_bwd : ∀ p q, AtlasMapsTo O' φ' O φ W' f'_s q p → AtlasMapsTo O φ O' φ' W f_s p q :=
    fun p q h => (hmaps_iff p q).1 (hinv_bwd p q ((hmaps'_iff q p).2 h))
  refine ⟨⟨ψ, W, W', f_s, f'_s, E_s, b_s, hψ_an, hψ_0, hψ_d,
    ⟨fun i => ⟨hW_open i, fun _ hy => hy.1⟩, ?_⟩,
    ⟨fun i' => ⟨hW'_open i', fun _ hy' => hy'.1⟩, ?_⟩,
    hW_sat, hW'_sat, hf_s_map, hf'_s_map, hinv_s_fwd, hinv_s_bwd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro p ⟨a, ζ, rfl⟩
    obtain ⟨p₀, hp₀_same, hp₀W, _⟩ := (hmaps_iff (ℓ 0 a ζ) (ℓ' 0 a ζ)).1 (hline0 a ζ)
    exact ⟨p₀, hp₀_same, hp₀W⟩
  · rintro q ⟨a, ζ, rfl⟩
    obtain ⟨q₀, hq₀_same, hq₀W', _⟩ :=
      hinv_s_fwd (ℓ 0 a ζ) (ℓ' 0 a ζ) ((hmaps_iff (ℓ 0 a ζ) (ℓ' 0 a ζ)).1 (hline0 a ζ))
    exact ⟨q₀, hq₀_same, hq₀W'⟩
  · intro i y hyW
    have hmaps : AtlasMapsTo O φ O' φ' W f_s (i, y) (f_s (i, y)) := by
      have ⟨_, k, hyk, hVk, hV'f⟩ := hyW
      have hs := hfs_same i y k hyk hVk hV'f
      obtain ⟨q, hq, _⟩ := hV'f
      have hq' := atlasSame_trans hA' hs hq
      exact ⟨(i, y), atlasSame_refl hA hyW.1, hyW,
        atlasSame_refl hA' ((hA'.2.1 (f_s (i, y)).1 q.1).2 hq'.1)⟩
    obtain ⟨q₀, hq₀_same, hq₀W', _⟩ := hinv_s_fwd _ _ hmaps
    exact ⟨q₀, hq₀_same, hq₀W'⟩
  · intro i' y' hy'W
    have hmaps' : AtlasMapsTo O' φ' O φ W' f'_s (i', y') (f'_s (i', y')) := by
      have ⟨_, k', hyk', hVk', hVf'⟩ := hy'W
      have hs := hf's_same i' y' k' hyk' hVk' hVf'
      obtain ⟨p, hp, _⟩ := hVf'
      have hp' := atlasSame_trans hA hs hp
      exact ⟨(i', y'), atlasSame_refl hA' hy'W.1, hy'W,
        atlasSame_refl hA ((hA.2.1 (f'_s (i', y')).1 p.1).2 hp'.1)⟩
    obtain ⟨p₀, hp₀_same, hp₀W, _⟩ := hinv_s_bwd _ _ hmaps'
    exact ⟨p₀, hp₀_same, hp₀W⟩
  · filter_upwards [hline] with x ⟨r, hr⟩
    exact ⟨r, fun a ζ => (hmaps_iff _ _).1 (hr a ζ)⟩
  · exact fun a ζ => (hmaps_iff _ _).1 (hline0 a ζ)
  · intro i i'
    have hloc_open : ∀ y, y ∈ W i → AtlasInChart O' (f_s (i, y)) i' →
        ∃ k, y ∈ O i k ∧ φ i k y ∈ V k ∧ AtlasIn O' φ' V' (f (k, φ i k y)) ∧
          AtlasInChart O' (f (k, φ i k y)) i' ∧
          (∀ᶠ z in 𝓝 y, z ∈ O i k ∧ φ i k z ∈ V k ∧
            AtlasIn O' φ' V' (f (k, φ i k z)) ∧ AtlasInChart O' (f (k, φ i k z)) i') := by
      intro y hyW hi'
      obtain ⟨_, k, hyk, hVk, hV'f⟩ := hyW
      have hs := hfs_same i y k hyk hVk hV'f
      have hfk_i' := (atlasCoord_eq_of_same hA' hs hi').1
      obtain ⟨m', hm'⟩ := hf_map.2 (k, φ i k y) hVk
      have hi'_hol : IsAtlasHolAt O' φ' (fun w => f (k, w)) (φ i k y) i' :=
        isAtlasHolAt_change_chart hA' hm' hfk_i'
      have hφ_diff : DifferentiableAt ℂ (φ i k) y :=
        (hA.2.2.2.1 i k).differentiableAt ((hA.2.1 i k).1.mem_nhds hyk)
      have hV'_ev := isAtlasHolAt_atlasIn_open hA' (fun j' => (hV'.1 j').1) hm' hV'f
      refine ⟨k, hyk, hVk, hV'f, hfk_i', ?_⟩
      filter_upwards [(hA.2.1 i k).1.mem_nhds hyk,
        hφ_diff.continuousAt.eventually ((hV.1 k).1.mem_nhds hVk),
        hφ_diff.continuousAt.eventually hV'_ev,
        hφ_diff.continuousAt.eventually hi'_hol.1] with z hz1 hz2 hz3 hz4
      exact ⟨hz1, hz2, hz3, hz4⟩
    have hD_open : ∀ k, IsOpen {w | w ∈ V k ∧ AtlasInChart O' (f (k, w)) i'} := by
      intro k
      rw [isOpen_iff_mem_nhds]
      intro w hw
      obtain ⟨m', hm'⟩ := hf_map.2 (k, w) hw.1
      have hi'_hol := isAtlasHolAt_change_chart hA' hm' hw.2
      filter_upwards [(hV.1 k).1.mem_nhds hw.1, hi'_hol.1] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨k, hyk, hVk, _, hfk_i', hev⟩ := hloc_open y hy.1 hy.2
      have hloc : (fun z => E_s i i' z) =ᶠ[𝓝 y] fun z => E k i' (φ i k z) * lam i k z :=
        hev.mono fun z ⟨hz1, hz2, hz3, hz4⟩ => hEs_eq i i' z k hz1 hz2 hz3 hz4
      have hφ_diff : DifferentiableAt ℂ (φ i k) y :=
        (hA.2.2.2.1 i k).differentiableAt ((hA.2.1 i k).1.mem_nhds hyk)
      have hE_diff : DifferentiableAt ℂ (fun w => E k i' w) (φ i k y) :=
        (hEb_hol k i').1.differentiableAt ((hD_open k).mem_nhds ⟨hVk, hfk_i'⟩)
      have hlam_diff : DifferentiableAt ℂ (lam i k) y :=
        (hL.1 i k).differentiableAt ((hA.2.1 i k).1.mem_nhds hyk)
      exact ((DifferentiableAt.comp (f := φ i k) (g := fun w => E k i' w) y hE_diff hφ_diff).mul
        hlam_diff).congr_of_eventuallyEq hloc |>.differentiableWithinAt
    · obtain ⟨k, hyk, hVk, _, hfk_i', hev⟩ := hloc_open y hy.1 hy.2
      have hloc : (fun z => b_s i i' z) =ᶠ[𝓝 y]
          fun z => lam i k z ^ 6 * b k i' (φ i k z) - β i k z :=
        hev.mono fun z ⟨hz1, hz2, hz3, hz4⟩ => hbs_eq i i' z k hz1 hz2 hz3 hz4
      have hφ_diff : DifferentiableAt ℂ (φ i k) y :=
        (hA.2.2.2.1 i k).differentiableAt ((hA.2.1 i k).1.mem_nhds hyk)
      have hb_diff : DifferentiableAt ℂ (fun w => b k i' w) (φ i k y) :=
        (hEb_hol k i').2.differentiableAt ((hD_open k).mem_nhds ⟨hVk, hfk_i'⟩)
      have hlam_diff : DifferentiableAt ℂ (fun z => lam i k z ^ 6) y :=
        ((hL.1 i k).differentiableAt ((hA.2.1 i k).1.mem_nhds hyk)).pow 6
      have hβ_diff : DifferentiableAt ℂ (β i k) y :=
        (hβ_hol i k).differentiableAt ((hA.2.1 i k).1.mem_nhds hyk)
      exact ((hlam_diff.mul
        (DifferentiableAt.comp (f := φ i k) (g := fun w => b k i' w) y hb_diff hφ_diff)).sub
        hβ_diff).congr_of_eventuallyEq hloc |>.differentiableWithinAt
  · intro i i₂ i' i₂' y y₂ hyW hy₂W hsame hi' hi₂'
    obtain ⟨_, k₁, hyk₁, hVk₁, hV'f₁⟩ := hyW
    obtain ⟨_, k₂, hyk₂, hVk₂, hV'f₂⟩ := hy₂W
    have hs₁ := hfs_same i y k₁ hyk₁ hVk₁ hV'f₁
    have hs₂ := hfs_same i₂ y₂ k₂ hyk₂ hVk₂ hV'f₂
    obtain ⟨hfk₁_i', hcoord₁⟩ := atlasCoord_eq_of_same hA' hs₁ hi'
    have hfk₂_i₂' := (atlasCoord_eq_of_same hA' hs₂ hi₂').1
    have hk₁k₂ : AtlasSame O φ (k₁, φ i k₁ y) (k₂, φ i₂ k₂ y₂) :=
      atlasSame_trans hA (atlasSame_symm hA (atlasSame_mk hyk₁))
        (atlasSame_trans hA hsame (atlasSame_mk hyk₂))
    have hEc := hE_compat k₁ k₂ i' i₂' (φ i k₁ y) (φ i₂ k₂ y₂) hVk₁ hVk₂ hk₁k₂ hfk₁_i' hfk₂_i₂'
    rw [hEs_eq i i' y k₁ hyk₁ hVk₁ hV'f₁ hfk₁_i',
      hEs_eq i₂ i₂' y₂ k₂ hyk₂ hVk₂ hV'f₂ hfk₂_i₂', hcoord₁]
    have hy₂_eq : φ i i₂ y = y₂ := hsame.2
    have hl1 : lam k₁ k₂ (φ i k₁ y) * lam i k₁ y = lam i k₂ y :=
      hL.2.2 i k₁ k₂ y hyk₁ hk₁k₂.1
    have hl2 : lam i₂ k₂ (φ i i₂ y) * lam i i₂ y = lam i k₂ y :=
      hL.2.2 i i₂ k₂ y hsame.1 (by rwa [hy₂_eq])
    have hl : lam i₂ k₂ y₂ * lam i i₂ y = lam k₁ k₂ (φ i k₁ y) * lam i k₁ y := by
      rw [← hy₂_eq, hl2, hl1]
    calc E k₂ i₂' (φ i₂ k₂ y₂) * lam i₂ k₂ y₂ * lam i i₂ y
        = E k₂ i₂' (φ i₂ k₂ y₂) * (lam i₂ k₂ y₂ * lam i i₂ y) := by ring
      _ = E k₂ i₂' (φ i₂ k₂ y₂) * (lam k₁ k₂ (φ i k₁ y) * lam i k₁ y) := by rw [hl]
      _ = (E k₂ i₂' (φ i₂ k₂ y₂) * lam k₁ k₂ (φ i k₁ y)) * lam i k₁ y := by ring
      _ = (lam' i' i₂' (atlasCoord φ' (f (k₁, φ i k₁ y)) i') * E k₁ i' (φ i k₁ y)) *
            lam i k₁ y := by rw [hEc]
      _ = lam' i' i₂' (atlasCoord φ' (f (k₁, φ i k₁ y)) i') *
            (E k₁ i' (φ i k₁ y) * lam i k₁ y) := by ring
  · intro i i' y hyW hi'
    obtain ⟨_, k, hyk, hVk, hV'f⟩ := hyW
    have hs := hfs_same i y k hyk hVk hV'f
    obtain ⟨hfk_i', hcoord⟩ := atlasCoord_eq_of_same hA' hs hi'
    obtain ⟨m', hm'⟩ := hf_map.2 (k, φ i k y) hVk
    have hi'_hol := isAtlasHolAt_change_chart hA' hm' hfk_i'
    have hφ_diff : DifferentiableAt ℂ (φ i k) y :=
      (hA.2.2.2.1 i k).differentiableAt ((hA.2.1 i k).1.mem_nhds hyk)
    have hV'_ev := isAtlasHolAt_atlasIn_open hA' (fun j' => (hV'.1 j').1) hm' hV'f
    have hcoord_ev : (fun z => atlasCoord φ' (f_s (i, z)) i') =ᶠ[𝓝 y]
        (fun z => atlasCoord φ' (f (k, φ i k z)) i') := by
      filter_upwards [(hA.2.1 i k).1.mem_nhds hyk,
        hφ_diff.continuousAt.eventually ((hV.1 k).1.mem_nhds hVk),
        hφ_diff.continuousAt.eventually hV'_ev,
        hφ_diff.continuousAt.eventually hi'_hol.1] with z hz1 hz2 hz3 hz4
      exact (atlasCoord_eq_of_same hA' (atlasSame_symm hA' (hfs_same i z k hz1 hz2 hz3)) hz4).2.symm
    obtain ⟨hEnz, haKp, hτp⟩ := hE_pres k i' (φ i k y) hVk hfk_i'
    rw [hEs_eq i i' y k hyk hVk hV'f hfk_i']
    refine ⟨mul_ne_zero hEnz (lineBundle_ne_zero hA hL hyk), ?_, ?_⟩
    · rw [hcoord, transJac_congr hcoord_ev,
        transJac_comp (f := φ i k) (g := fun w => atlasCoord φ' (f (k, w)) i') hi'_hol.2 hφ_diff,
        Matrix.det_mul, ← mul_assoc, haKp, mul_assoc, haK_tr i k y hyk]
      ring
    · intro w
      rw [hcoord, hcoord_ev.fderiv_eq]
      change τ' i' (atlasCoord φ' (f (k, φ i k y)) i')
        (fderiv ℂ ((fun u => atlasCoord φ' (f (k, u)) i') ∘ φ i k) y w) = _
      rw [fderiv_comp y hi'_hol.2 hφ_diff, ContinuousLinearMap.comp_apply,
        hτp (fderiv ℂ (φ i k) y w), hτ_tr i k y hyk w]
      ring
  · intro a ζ i i' hi hyW hi' hℓ'i'
    obtain ⟨_, k, hyk, hVk, hV'f⟩ := hyW
    have hs := hfs_same i (atlasCoord φ (ℓ 0 a ζ) i) k hyk hVk hV'f
    have hfk_i' := (atlasCoord_eq_of_same hA' hs hi').1
    have hℓ_same : AtlasSame O φ (ℓ 0 a ζ) (k, φ i k (atlasCoord φ (ℓ 0 a ζ) i)) :=
      atlasSame_trans hA (atlasSame_atlasCoord hi) (atlasSame_mk hyk)
    have hℓk : AtlasInChart O (ℓ 0 a ζ) k := hℓ_same.1
    have hℓk_coord : atlasCoord φ (ℓ 0 a ζ) k = φ i k (atlasCoord φ (ℓ 0 a ζ) i) := hℓ_same.2
    have hκk := hκ_pres a ζ k i' hℓk (by rwa [hℓk_coord]) (by rwa [hℓk_coord]) hℓ'i'
    rw [hℓk_coord] at hκk
    have hκ_tr' := hκ_tr a ζ i k hi hℓk
    have hlam_nz := lineBundle_ne_zero hA hL hyk
    rw [hEs_eq i i' (atlasCoord φ (ℓ 0 a ζ) i) k hyk hVk hV'f hfk_i']
    calc κ a ζ i = (lam i k (atlasCoord φ (ℓ 0 a ζ) i) *
            (lam i k (atlasCoord φ (ℓ 0 a ζ) i))⁻¹) * κ a ζ i := by
          rw [mul_inv_cancel₀ hlam_nz, one_mul]
      _ = lam i k (atlasCoord φ (ℓ 0 a ζ) i) *
            ((lam i k (atlasCoord φ (ℓ 0 a ζ) i))⁻¹ * κ a ζ i) := by ring
      _ = lam i k (atlasCoord φ (ℓ 0 a ζ) i) * κ a ζ k := by rw [← hκ_tr']
      _ = lam i k (atlasCoord φ (ℓ 0 a ζ) i) * (E k i' (φ i k (atlasCoord φ (ℓ 0 a ζ) i)) *
            κc' a ζ i') := by rw [hκk]
      _ = E k i' (φ i k (atlasCoord φ (ℓ 0 a ζ) i)) * lam i k (atlasCoord φ (ℓ 0 a ζ) i) *
            κc' a ζ i' := by ring
  · intro i j i' j' y hyij hyW hφyW hi' hj'
    obtain ⟨_, k₁, hyk₁, hVk₁, hV'f₁⟩ := hyW
    obtain ⟨_, k₂, hyk₂, hVk₂, hV'f₂⟩ := hφyW
    have hs₁ := hfs_same i y k₁ hyk₁ hVk₁ hV'f₁
    have hs₂ := hfs_same j (φ i j y) k₂ hyk₂ hVk₂ hV'f₂
    obtain ⟨hfk₁_i', hcoord₁⟩ := atlasCoord_eq_of_same hA' hs₁ hi'
    have hfk₂_j' := (atlasCoord_eq_of_same hA' hs₂ hj').1
    have hk₁k₂ : AtlasSame O φ (k₁, φ i k₁ y) (k₂, φ j k₂ (φ i j y)) :=
      atlasSame_trans hA (atlasSame_symm hA (atlasSame_mk hyk₁))
        (atlasSame_trans hA (atlasSame_mk hyij) (atlasSame_mk hyk₂))
    have hbp := hβ_pres k₁ k₂ i' j' (φ i k₁ y) hk₁k₂.1 hVk₁ (by rwa [hk₁k₂.2]) hfk₁_i'
      (by rwa [hk₁k₂.2])
    rw [hk₁k₂.2] at hbp
    rw [hEs_eq i i' y k₁ hyk₁ hVk₁ hV'f₁ hfk₁_i', hcoord₁,
      hbs_eq i i' y k₁ hyk₁ hVk₁ hV'f₁ hfk₁_i',
      hbs_eq j j' (φ i j y) k₂ hyk₂ hVk₂ hV'f₂ hfk₂_j']
    have hcoc_l1 := hL.2.2 i k₁ k₂ y hyk₁ hk₁k₂.1
    have hcoc_l2 := hL.2.2 i j k₂ y hyij hyk₂
    have hcoc_b1 := hβ_coc i k₁ k₂ y hyk₁ hk₁k₂.1
    have hcoc_b2 := hβ_coc i j k₂ y hyij hyk₂
    have hlam_eq : lam k₁ k₂ (φ i k₁ y) * lam i k₁ y = lam j k₂ (φ i j y) * lam i j y := by
      rw [hcoc_l1, hcoc_l2]
    have hβ_eq : lam i k₁ y ^ 6 * β k₁ k₂ (φ i k₁ y) =
        β i j y + lam i j y ^ 6 * β j k₂ (φ i j y) - β i k₁ y := by
      have h1 : β i k₁ y + lam i k₁ y ^ 6 * β k₁ k₂ (φ i k₁ y) =
          β i j y + lam i j y ^ 6 * β j k₂ (φ i j y) := by
        rw [← hcoc_b1, ← hcoc_b2]
      calc lam i k₁ y ^ 6 * β k₁ k₂ (φ i k₁ y)
          = (β i k₁ y + lam i k₁ y ^ 6 * β k₁ k₂ (φ i k₁ y)) - β i k₁ y := by ring
        _ = β i j y + lam i j y ^ 6 * β j k₂ (φ i j y) - β i k₁ y := by rw [h1]
    have hbp_mul : lam i k₁ y ^ 6 * (β k₁ k₂ (φ i k₁ y) -
        E k₁ i' (φ i k₁ y) ^ 6 * β' i' j' (atlasCoord φ' (f (k₁, φ i k₁ y)) i')) =
        lam i k₁ y ^ 6 * (lam k₁ k₂ (φ i k₁ y) ^ 6 * b k₂ j' (φ j k₂ (φ i j y)) -
          b k₁ i' (φ i k₁ y)) := congrArg (lam i k₁ y ^ 6 * ·) hbp
    calc β i j y - (E k₁ i' (φ i k₁ y) * lam i k₁ y) ^ 6 *
            β' i' j' (atlasCoord φ' (f (k₁, φ i k₁ y)) i')
        = (lam i k₁ y ^ 6 * (β k₁ k₂ (φ i k₁ y) -
            E k₁ i' (φ i k₁ y) ^ 6 * β' i' j' (atlasCoord φ' (f (k₁, φ i k₁ y)) i'))) -
            lam i j y ^ 6 * β j k₂ (φ i j y) + β i k₁ y := by
          rw [mul_sub, hβ_eq]; ring
      _ = lam i k₁ y ^ 6 * (lam k₁ k₂ (φ i k₁ y) ^ 6 * b k₂ j' (φ j k₂ (φ i j y)) -
            b k₁ i' (φ i k₁ y)) - lam i j y ^ 6 * β j k₂ (φ i j y) + β i k₁ y := by
          rw [hbp_mul]
      _ = (lam k₁ k₂ (φ i k₁ y) * lam i k₁ y) ^ 6 * b k₂ j' (φ j k₂ (φ i j y)) -
            lam i k₁ y ^ 6 * b k₁ i' (φ i k₁ y) - lam i j y ^ 6 * β j k₂ (φ i j y) +
            β i k₁ y := by ring
      _ = (lam j k₂ (φ i j y) * lam i j y) ^ 6 * b k₂ j' (φ j k₂ (φ i j y)) -
            lam i k₁ y ^ 6 * b k₁ i' (φ i k₁ y) - lam i j y ^ 6 * β j k₂ (φ i j y) +
            β i k₁ y := by rw [hlam_eq]
      _ = lam i j y ^ 6 * (lam j k₂ (φ i j y) ^ 6 * b k₂ j' (φ j k₂ (φ i j y)) -
            β j k₂ (φ i j y)) - (lam i k₁ y ^ 6 * b k₁ i' (φ i k₁ y) - β i k₁ y) := by ring

end SatCompDef

section P1Surjectivity

private theorem p1_normalize (a : Bool) (ζ : ℂ) :
    ∃ a₁ : Bool, ∃ ζ₁ : ℂ, ‖ζ₁‖ ≤ 1 ∧ P1Same a ζ a₁ ζ₁ := by
  by_cases h : ‖ζ‖ ≤ 1
  · exact ⟨a, ζ, h, Or.inl ⟨rfl, rfl⟩⟩
  · have hgt : 1 < ‖ζ‖ := lt_of_not_ge h
    have hne : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hgt
      linarith
    refine ⟨!a, ζ⁻¹, ?_, Or.inr ⟨by cases a <;> decide, hne, rfl⟩⟩
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt hgt)

private theorem nat_bool_subseq (a : ℕ → Bool) :
    ∃ (b : Bool) (s : ℕ → ℕ), StrictMono s ∧ ∀ n, a (s n) = b := by
  by_cases h : ∃ᶠ n in atTop, a n = false
  · obtain ⟨s, hs_mono, hs⟩ := extraction_of_frequently_atTop h
    exact ⟨false, s, hs_mono, hs⟩
  · have hev : ∀ᶠ n in atTop, a n = true := by
      rw [Filter.not_frequently] at h
      exact h.mono fun n hn => by
        cases hEq : a n
        · exact False.elim (hn hEq)
        · rfl
    obtain ⟨s, hs_mono, hs⟩ := extraction_of_frequently_atTop hev.frequently
    exact ⟨true, s, hs_mono, hs⟩

private theorem p1_line_map_surjective {ι κ' : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {U' : κ' → Set (Fin 3 → ℂ)} {O' : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {W : ι → Set (Fin 3 → ℂ)} {W' : κ' → Set (Fin 3 → ℂ)}
    {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)} {f' : κ' × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)}
    {σ : Bool → ℂ → ι × (Fin 3 → ℂ)} {σ' : Bool → ℂ → κ' × (Fin 3 → ℂ)}
    (hOsgood : T_holo_osgood)
    (hA : IsHoloAtlas 3 U O φ) (hA' : IsHoloAtlas 3 U' O' φ')
    (hW_open : ∀ i, IsOpen (W i)) (hW_sub : ∀ i, W i ⊆ U i)
    (hW'_sat : ∀ i' j', ∀ y' ∈ W' i', y' ∈ O' i' j' → φ' i' j' y' ∈ W' j')
    (hf_map : IsAtlasMapOn O φ O' φ' W f) (hf'_map : IsAtlasMapOn O' φ' O φ W' f')
    (hinv_fwd : ∀ p q, AtlasMapsTo O φ O' φ' W f p q → AtlasMapsTo O' φ' O φ W' f' q p)
    (hσ_hol : ∀ a, IsAtlasHolOn O φ Set.univ (σ a)) (hσ_emb : IsLineEmbedding O φ σ)
    (hσ'_hol : ∀ a', IsAtlasHolOn O' φ' Set.univ (σ' a')) (hσ'_emb : IsLineEmbedding O' φ' σ')
    {r : Bool → ℂ → Bool × ℂ}
    (hr : ∀ a ζ, AtlasMapsTo O φ O' φ' W f (σ a ζ) (σ' (r a ζ).1 (r a ζ).2)) :
    ∃ r' : Bool → ℂ → Bool × ℂ,
      ∀ a' ζ', AtlasMapsTo O' φ' O φ W' f' (σ' a' ζ') (σ (r' a' ζ').1 (r' a' ζ').2) := by
  classical
  let S : Bool → Set ℂ := fun a' =>
    {ζ' | ∃ a ζ, AtlasMapsTo O φ O' φ' W f (σ a ζ) (σ' a' ζ')}
  have hS_closed : ∀ a', IsClosed (S a') := by
    intro a'
    rw [← isSeqClosed_iff_isClosed]
    intro u ζ'lim hu_mem hu_tend
    have hnorm : ∀ n, ∃ a₁ : Bool, ∃ ζ₁ : ℂ, ‖ζ₁‖ ≤ 1 ∧
        AtlasMapsTo O φ O' φ' W f (σ a₁ ζ₁) (σ' a' (u n)) := by
      intro n
      obtain ⟨a, ζ, hmap⟩ := hu_mem n
      obtain ⟨a₁, ζ₁, hle, hp1⟩ := p1_normalize a ζ
      obtain ⟨p₀, hp₀, hp₀W, hfp₀⟩ := hmap
      have hsame := hσ_emb.1 a ζ a₁ ζ₁ hp1
      exact ⟨a₁, ζ₁, hle, p₀, atlasSame_trans hA (atlasSame_symm hA hsame) hp₀, hp₀W, hfp₀⟩
    choose a_seq ζ_seq hle_seq hmap_seq using hnorm
    obtain ⟨a₀, s₁, hs₁_mono, ha_eq⟩ := nat_bool_subseq a_seq
    have hcomp_ball : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
    obtain ⟨ζ₀, _, s₂, hs₂_mono, hζ_tend⟩ := hcomp_ball.tendsto_subseq
      (x := fun n => ζ_seq (s₁ n))
      (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact hle_seq (s₁ n))
    let sub : ℕ → ℕ := fun n => s₁ (s₂ n)
    have hsub_mono : StrictMono sub := hs₁_mono.comp hs₂_mono
    have hu_sub : Tendsto (fun n => u (sub n)) atTop (𝓝 ζ'lim) :=
      hu_tend.comp hsub_mono.tendsto_atTop
    have hmap_sub : ∀ n, AtlasMapsTo O φ O' φ' W f (σ a₀ (ζ_seq (sub n))) (σ' a' (u (sub n))) := by
      intro n
      have h := hmap_seq (sub n)
      rwa [ha_eq (s₂ n)] at h
    obtain ⟨p₀, hp₀_same, hp₀W, _⟩ := hr a₀ ζ₀
    let i := p₀.1
    let y₀ := p₀.2
    obtain ⟨m, hm⟩ := hσ_hol a₀ ζ₀ trivial
    have hσ_i : IsAtlasHolAt O φ (σ a₀) ζ₀ i := isAtlasHolAt_change_chart hA hm hp₀_same.1
    have hy₀_eq : atlasCoord φ (σ a₀ ζ₀) i = y₀ := hp₀_same.2
    obtain ⟨j', hj'⟩ := hf_map.2 (i, y₀) hp₀W
    obtain ⟨k', hk'⟩ := hσ'_hol a' ζ'lim trivial
    have hσ_ev : ∀ᶠ n in atTop,
        AtlasInChart O (σ a₀ (ζ_seq (sub n))) i ∧
        atlasCoord φ (σ a₀ (ζ_seq (sub n))) i ∈ W i ∧
        AtlasInChart O' (f (i, atlasCoord φ (σ a₀ (ζ_seq (sub n))) i)) j' := by
      have hy_tend : Tendsto (fun n => atlasCoord φ (σ a₀ (ζ_seq (sub n))) i) atTop (𝓝 y₀) := by
        rw [← hy₀_eq]
        exact hσ_i.2.continuousAt.tendsto.comp hζ_tend
      filter_upwards [hζ_tend.eventually hσ_i.1,
        hy_tend.eventually ((hW_open i).mem_nhds hp₀W),
        hy_tend.eventually hj'.1] with n hn1 hn2 hn3
      exact ⟨hn1, hn2, hn3⟩
    have hσ'_ev : ∀ᶠ n in atTop, AtlasInChart O' (σ' a' (u (sub n))) k' :=
      hu_sub.eventually hk'.1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hσ_ev.and hσ'_ev)
    let w_seq : ℕ → Fin 3 → ℂ := fun m =>
      atlasCoord φ' (f (i, atlasCoord φ (σ a₀ (ζ_seq (sub (N + m)))) i)) j'
    have hw_O : ∀ m, w_seq m ∈ O' j' k' ∧
        φ' j' k' (w_seq m) = atlasCoord φ' (σ' a' (u (sub (N + m)))) k' := by
      intro m
      obtain ⟨⟨hi_n, hW_n, hj'_n⟩, hk'_n⟩ := hN (N + m) (Nat.le_add_right N m)
      obtain ⟨q, hq_same, hqW, hfq⟩ := hmap_sub (N + m)
      have hsame_i : AtlasSame O φ (i, atlasCoord φ (σ a₀ (ζ_seq (sub (N + m)))) i) q :=
        atlasSame_trans hA (atlasSame_symm hA (atlasSame_atlasCoord hi_n)) hq_same
      have hf_same : AtlasSame O' φ' (f (i, atlasCoord φ (σ a₀ (ζ_seq (sub (N + m)))) i))
          (σ' a' (u (sub (N + m)))) :=
        atlasSame_trans hA'
          (hf_map.1 (i, atlasCoord φ (σ a₀ (ζ_seq (sub (N + m)))) i) q hW_n hqW hsame_i) hfq
      have hjk : AtlasSame O' φ' (j', w_seq m)
          (k', atlasCoord φ' (σ' a' (u (sub (N + m)))) k') :=
        atlasSame_trans hA' (atlasSame_symm hA' (atlasSame_atlasCoord hj'_n))
          (atlasSame_trans hA' hf_same (atlasSame_atlasCoord hk'_n))
      exact ⟨hjk.1, hjk.2⟩
    have hshift : Tendsto (fun m => N + m) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun m hm => le_trans hm (Nat.le_add_left m N)⟩
    have hw_tend : Tendsto w_seq atTop (𝓝 (atlasCoord φ' (f (i, y₀)) j')) := by
      have hy_tend : Tendsto (fun n => atlasCoord φ (σ a₀ (ζ_seq (sub n))) i) atTop (𝓝 y₀) := by
        rw [← hy₀_eq]
        exact hσ_i.2.continuousAt.tendsto.comp hζ_tend
      exact (hj'.2.continuousAt.tendsto.comp hy_tend).comp hshift
    have hz_tend : Tendsto (fun m => φ' j' k' (w_seq m)) atTop
        (𝓝 (atlasCoord φ' (σ' a' ζ'lim) k')) := by
      have heq : (fun m => φ' j' k' (w_seq m)) =
          fun m => atlasCoord φ' (σ' a' (u (sub (N + m)))) k' := funext fun m => (hw_O m).2
      rw [heq]
      exact (hk'.2.continuousAt.tendsto.comp hu_sub).comp hshift
    have hhaus := hA'.2.2.2.2.2.2.2 j' k'
      (atlasCoord φ' (f (i, y₀)) j') (atlasCoord_mem_U hA' hj'.1.self_of_nhds)
      (atlasCoord φ' (σ' a' ζ'lim) k') (atlasCoord_mem_U hA' hk'.1.self_of_nhds)
      ⟨w_seq, fun m => (hw_O m).1, hw_tend, hz_tend⟩
    have hhaus_same : AtlasSame O' φ' (j', atlasCoord φ' (f (i, y₀)) j')
        (k', atlasCoord φ' (σ' a' ζ'lim) k') := ⟨hhaus.1, hhaus.2⟩
    have hf_lim : AtlasSame O' φ' (f (i, y₀)) (σ' a' ζ'lim) :=
      atlasSame_trans hA' (atlasSame_atlasCoord hj'.1.self_of_nhds)
        (atlasSame_trans hA' hhaus_same
          (atlasSame_symm hA' (atlasSame_atlasCoord hk'.1.self_of_nhds)))
    exact ⟨a₀, ζ₀, (i, y₀), hp₀_same, hp₀W, hf_lim⟩
  have hS_open : ∀ a', IsOpen (S a') := by
    intro a'
    rw [isOpen_iff_mem_nhds]
    intro ζ'₀ hζ'₀
    obtain ⟨a₀, ζ₀, p₀, hp₀_same, hp₀W, hfp₀⟩ := hζ'₀
    let i := p₀.1
    let y₀ := p₀.2
    obtain ⟨m, hm⟩ := hσ_hol a₀ ζ₀ trivial
    have hσ_i : IsAtlasHolAt O φ (σ a₀) ζ₀ i := isAtlasHolAt_change_chart hA hm hp₀_same.1
    have hy₀_eq : atlasCoord φ (σ a₀ ζ₀) i = y₀ := hp₀_same.2
    obtain ⟨k', hk'_raw⟩ := hσ'_hol a' ζ'₀ trivial
    have hfk'_i : AtlasInChart O' (f (i, y₀)) k' :=
      (atlasCoord_eq_of_same hA' (atlasSame_symm hA' hfp₀) hk'_raw.1.self_of_nhds).1
    obtain ⟨m', hm'⟩ := hf_map.2 (i, y₀) hp₀W
    have hf_k' : IsAtlasHolAt O' φ' (fun y => f (i, y)) y₀ k' :=
      isAtlasHolAt_change_chart hA' hm' hfk'_i
    have hloc_p1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ ζ in 𝓝 ζ₀,
        ∃ ζ' ∈ Metric.ball ζ'₀ ε, P1Same (r a₀ ζ).1 (r a₀ ζ).2 a' ζ' := by
      intro ε hε
      by_contra hnot
      have hfreq : ∀ n : ℕ, ∃ ζ, dist ζ ζ₀ < (1 : ℝ) / ((n : ℝ) + 1) ∧
          ¬ ∃ ζ' ∈ Metric.ball ζ'₀ ε, P1Same (r a₀ ζ).1 (r a₀ ζ).2 a' ζ' := by
        intro n
        by_contra hall
        apply hnot
        refine Metric.eventually_nhds_iff.mpr
          ⟨1 / ((n : ℝ) + 1), div_pos one_pos (by have := Nat.cast_nonneg (α := ℝ) n; linarith),
            fun ζ hζ => ?_⟩
        by_contra hbad
        exact hall ⟨ζ, hζ, hbad⟩
      choose ζ_seq hdist hbad using hfreq
      have hζ_tend : Tendsto ζ_seq atTop (𝓝 ζ₀) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
        refine ⟨N, fun n hn => lt_trans (hdist n) ?_⟩
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
        rw [div_lt_iff₀ hpos]
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h1 : 1 / δ < (n : ℝ) + 1 := by linarith
        have h2 := (div_lt_iff₀ hδ).mp h1
        linarith
      have hnorm : ∀ n, ∃ b₁ : Bool, ∃ w₁ : ℂ, ‖w₁‖ ≤ 1 ∧
          P1Same (r a₀ (ζ_seq n)).1 (r a₀ (ζ_seq n)).2 b₁ w₁ :=
        fun n => p1_normalize (r a₀ (ζ_seq n)).1 (r a₀ (ζ_seq n)).2
      choose b_seq w_seq hwle hp1_seq using hnorm
      obtain ⟨b₀, s₁, hs₁_mono, hb_eq⟩ := nat_bool_subseq b_seq
      obtain ⟨w₀, _, s₂, hs₂_mono, hw_tend⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
        (x := fun n => w_seq (s₁ n))
        (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact hwle (s₁ n))
      let sub : ℕ → ℕ := fun n => s₁ (s₂ n)
      have hsub_mono : StrictMono sub := hs₁_mono.comp hs₂_mono
      have hζ_sub : Tendsto (fun n => ζ_seq (sub n)) atTop (𝓝 ζ₀) :=
        hζ_tend.comp hsub_mono.tendsto_atTop
      obtain ⟨l', hl'⟩ := hσ'_hol b₀ w₀ trivial
      have hy_tend : Tendsto (fun n => atlasCoord φ (σ a₀ (ζ_seq (sub n))) i) atTop (𝓝 y₀) := by
        rw [← hy₀_eq]
        exact hσ_i.2.continuousAt.tendsto.comp hζ_sub
      have hev_all : ∀ᶠ n in atTop,
          AtlasInChart O (σ a₀ (ζ_seq (sub n))) i ∧
          atlasCoord φ (σ a₀ (ζ_seq (sub n))) i ∈ W i ∧
          AtlasInChart O' (f (i, atlasCoord φ (σ a₀ (ζ_seq (sub n))) i)) k' ∧
          AtlasInChart O' (σ' b₀ (w_seq (sub n))) l' := by
        filter_upwards [hζ_sub.eventually hσ_i.1,
          hy_tend.eventually ((hW_open i).mem_nhds hp₀W),
          hy_tend.eventually hf_k'.1,
          hw_tend.eventually hl'.1] with n h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
      let z_seq : ℕ → Fin 3 → ℂ := fun m =>
        atlasCoord φ' (f (i, atlasCoord φ (σ a₀ (ζ_seq (sub (N + m)))) i)) k'
      have hz_O : ∀ m, z_seq m ∈ O' k' l' ∧
          φ' k' l' (z_seq m) = atlasCoord φ' (σ' b₀ (w_seq (sub (N + m)))) l' := by
        intro m
        obtain ⟨hi_n, hW_n, hk'_n, hl'_n⟩ := hN (N + m) (Nat.le_add_right N m)
        obtain ⟨q, hq_same, hqW, hfq⟩ := hr a₀ (ζ_seq (sub (N + m)))
        have hsame_i := atlasSame_trans hA (atlasSame_symm hA (atlasSame_atlasCoord hi_n)) hq_same
        have hf_same := atlasSame_trans hA'
          (hf_map.1 (i, atlasCoord φ (σ a₀ (ζ_seq (sub (N + m)))) i) q hW_n hqW hsame_i) hfq
        have hp1_n : P1Same (r a₀ (ζ_seq (sub (N + m)))).1 (r a₀ (ζ_seq (sub (N + m)))).2
            b₀ (w_seq (sub (N + m))) := by
          have h := hp1_seq (sub (N + m))
          rwa [hb_eq (s₂ (N + m))] at h
        have hσ'_same := hσ'_emb.1 _ _ _ _ hp1_n
        have hkl := atlasSame_trans hA' (atlasSame_symm hA' (atlasSame_atlasCoord hk'_n))
          (atlasSame_trans hA' (atlasSame_trans hA' hf_same hσ'_same) (atlasSame_atlasCoord hl'_n))
        exact ⟨hkl.1, hkl.2⟩
      have hshift : Tendsto (fun m => N + m) atTop atTop :=
        Filter.tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun m hm => le_trans hm (Nat.le_add_left m N)⟩
      have hz_tend : Tendsto z_seq atTop (𝓝 (atlasCoord φ' (f (i, y₀)) k')) :=
        (hf_k'.2.continuousAt.tendsto.comp hy_tend).comp hshift
      have hl_tend : Tendsto (fun m => φ' k' l' (z_seq m)) atTop
          (𝓝 (atlasCoord φ' (σ' b₀ w₀) l')) := by
        have heq : (fun m => φ' k' l' (z_seq m)) =
            fun m => atlasCoord φ' (σ' b₀ (w_seq (sub (N + m)))) l' :=
          funext fun m => (hz_O m).2
        rw [heq]
        exact (hl'.2.continuousAt.tendsto.comp hw_tend).comp hshift
      have hhaus := hA'.2.2.2.2.2.2.2 k' l'
        (atlasCoord φ' (f (i, y₀)) k') (atlasCoord_mem_U hA' hfk'_i)
        (atlasCoord φ' (σ' b₀ w₀) l') (atlasCoord_mem_U hA' hl'.1.self_of_nhds)
        ⟨z_seq, fun m => (hz_O m).1, hz_tend, hl_tend⟩
      have hhaus_same : AtlasSame O' φ' (k', atlasCoord φ' (f (i, y₀)) k')
          (l', atlasCoord φ' (σ' b₀ w₀) l') := ⟨hhaus.1, hhaus.2⟩
      have hsame_lim : AtlasSame O' φ' (σ' a' ζ'₀) (σ' b₀ w₀) :=
        atlasSame_trans hA' (atlasSame_symm hA' hfp₀)
          (atlasSame_trans hA' (atlasSame_atlasCoord hfk'_i)
            (atlasSame_trans hA' hhaus_same
              (atlasSame_symm hA' (atlasSame_atlasCoord hl'.1.self_of_nhds))))
      have hp1_lim := hσ'_emb.2.1 a' ζ'₀ b₀ w₀ hsame_lim
      rcases hp1_lim with ⟨rfl, rfl⟩ | ⟨hne_b, hζ'0_ne, hw0_eq⟩
      · obtain ⟨m, hm_ball⟩ := (hw_tend.eventually (Metric.ball_mem_nhds ζ'₀ hε)).exists
        apply hbad (sub m)
        refine ⟨w_seq (sub m), hm_ball, ?_⟩
        have h := hp1_seq (sub m)
        rwa [hb_eq (s₂ m)] at h
      · have hw0_ne : w₀ ≠ 0 := by rw [hw0_eq]; exact inv_ne_zero hζ'0_ne
        have hinv_tend : Tendsto (fun m => (w_seq (sub m))⁻¹) atTop (𝓝 ζ'₀) := by
          have h1 : Tendsto (fun m => (w_seq (sub m))⁻¹) atTop (𝓝 w₀⁻¹) :=
            hw_tend.inv₀ hw0_ne
          rw [hw0_eq, inv_inv] at h1
          exact h1
        have hne_ev : ∀ᶠ m in atTop, w_seq (sub m) ≠ 0 :=
          hw_tend.eventually (isOpen_ne.mem_nhds hw0_ne)
        obtain ⟨m, hm_ne, hm_ball⟩ :=
          (hne_ev.and (hinv_tend.eventually (Metric.ball_mem_nhds ζ'₀ hε))).exists
        apply hbad (sub m)
        refine ⟨(w_seq (sub m))⁻¹, hm_ball, ?_⟩
        have h1 : P1Same (r a₀ (ζ_seq (sub m))).1 (r a₀ (ζ_seq (sub m))).2
            b₀ (w_seq (sub m)) := by
          have h := hp1_seq (sub m)
          rwa [hb_eq (s₂ m)] at h
        have h2 : P1Same b₀ (w_seq (sub m)) a' (w_seq (sub m))⁻¹ :=
          Or.inr ⟨hne_b.symm, hm_ne, rfl⟩
        rcases h1 with ⟨heq1, heq2⟩ | ⟨hne1, _, heq2⟩
        · rw [heq1, heq2]; exact h2
        · have hb_eq_a' : (r a₀ (ζ_seq (sub m))).1 = a' := by
            cases hA1 : (r a₀ (ζ_seq (sub m))).1 <;> cases hB : b₀ <;> cases hA' : a' <;>
              first | rfl | exact False.elim (hne1 (hA1.trans hB.symm)) |
                exact False.elim (hne_b (hA'.trans hB.symm))
          exact Or.inl ⟨hb_eq_a', by rw [heq2, inv_inv]⟩
    have hvel' : curveVel φ' σ' a' ζ'₀ k' ≠ 0 := hσ'_emb.2.2 a' ζ'₀ k' hk'_raw.1.self_of_nhds
    have hex_coord : ∃ coord : Fin 3, curveVel φ' σ' a' ζ'₀ k' coord ≠ 0 := by
      by_contra hall
      apply hvel'
      funext c
      by_contra hc
      exact hall ⟨c, hc⟩
    obtain ⟨coord, hcoord_ne⟩ := hex_coord
    let g' : ℂ → Fin 3 → ℂ := fun ζ' => atlasCoord φ' (σ' a' ζ') k'
    let G : ℂ → ℂ := fun ζ' => g' ζ' coord
    have hg'_open : ∃ U', IsOpen U' ∧ ζ'₀ ∈ U' ∧ ∀ ζ' ∈ U', IsAtlasHolAt O' φ' (σ' a') ζ' k' := by
      obtain ⟨U', hU'_sub, hU'_open, hζ'₀_U'⟩ := mem_nhds_iff.mp hk'_raw.1
      refine ⟨U', hU'_open, hζ'₀_U', fun ζ' hζ' => ?_⟩
      obtain ⟨m', hm'⟩ := hσ'_hol a' ζ' trivial
      exact isAtlasHolAt_change_chart hA' hm' (hU'_sub hζ')
    obtain ⟨U', hU'_open, hζ'₀_U', hU'_hol⟩ := hg'_open
    have hG_an : AnalyticAt ℂ G ζ'₀ := by
      have hG_diff : DifferentiableOn ℂ G U' := fun ζ' hζ' =>
        ((ContinuousLinearMap.proj coord : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp ζ'
          (hU'_hol ζ' hζ').2).differentiableWithinAt
      exact hOsgood ℂ U' G hU'_open hG_diff ζ'₀ hζ'₀_U'
    have hG_deriv : deriv G ζ'₀ ≠ 0 := by
      have h1 : HasFDerivAt G
          ((ContinuousLinearMap.proj coord : (Fin 3 → ℂ) →L[ℂ] ℂ).comp (fderiv ℂ g' ζ'₀)) ζ'₀ :=
        (ContinuousLinearMap.proj coord : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp ζ'₀
          hk'_raw.2.hasFDerivAt
      have h2 : deriv G ζ'₀ = curveVel φ' σ' a' ζ'₀ k' coord := by
        rw [h1.hasDerivAt.deriv]
        change (fderiv ℂ g' ζ'₀ 1) coord = deriv g' ζ'₀ coord
        rw [hk'_raw.2.hasFDerivAt.hasDerivAt.deriv]
      rw [h2]
      exact hcoord_ne
    obtain ⟨G_inv, hG_inv_an, _, _, hG_left⟩ := analytic_local_inverse_complex hOsgood hG_an hG_deriv
    have hU'_ev : ∀ᶠ z in 𝓝 ζ'₀, z ∈ U' := hU'_open.mem_nhds hζ'₀_U'
    obtain ⟨ε, hε, hε_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hU'_ev.and hG_left)
    let γ : ℂ → Fin 3 → ℂ := fun ζ => atlasCoord φ (σ a₀ ζ) i
    let F_map : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun y => atlasCoord φ' (f (i, y)) k'
    let h_map : ℂ → Fin 3 → ℂ := fun ζ => F_map (γ ζ)
    have hγ_y0 : γ ζ₀ = y₀ := hy₀_eq
    have hγ_open : ∃ U₀, IsOpen U₀ ∧ ζ₀ ∈ U₀ ∧
        ∀ ζ ∈ U₀, IsAtlasHolAt O φ (σ a₀) ζ i ∧ γ ζ ∈ W i ∧
          IsAtlasHolAt O' φ' (fun y => f (i, y)) (γ ζ) k' := by
      have hγ_ev : ∀ᶠ ζ in 𝓝 ζ₀,
          AtlasInChart O (σ a₀ ζ) i ∧ γ ζ ∈ W i ∧ AtlasInChart O' (f (i, γ ζ)) k' := by
        have hγ_cont : ContinuousAt γ ζ₀ := hσ_i.2.continuousAt
        filter_upwards [hσ_i.1,
          hγ_cont.eventually (by rw [hγ_y0]; exact (hW_open i).mem_nhds hp₀W),
          hγ_cont.eventually (by rw [hγ_y0]; exact hf_k'.1)] with ζ h1 h2 h3
        exact ⟨h1, h2, h3⟩
      obtain ⟨U₀, hU₀_sub, hU₀_open, hζ₀_U₀⟩ := mem_nhds_iff.mp hγ_ev
      refine ⟨U₀, hU₀_open, hζ₀_U₀, fun ζ hζ => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hU₀_sub hζ
      obtain ⟨m1, hm1⟩ := hσ_hol a₀ ζ trivial
      obtain ⟨m2, hm2⟩ := hf_map.2 (i, γ ζ) h2
      exact ⟨isAtlasHolAt_change_chart hA hm1 h1, h2, isAtlasHolAt_change_chart hA' hm2 h3⟩
    obtain ⟨U₀, hU₀_open, hζ₀_U₀, hU₀_hol⟩ := hγ_open
    have hh_coord_an : AnalyticAt ℂ (fun ζ => h_map ζ coord) ζ₀ := by
      have hh_diff : DifferentiableOn ℂ (fun ζ => h_map ζ coord) U₀ := fun ζ hζ => by
        obtain ⟨h1, _, h3⟩ := hU₀_hol ζ hζ
        have hcomp : DifferentiableAt ℂ h_map ζ :=
          DifferentiableAt.comp (f := γ) (g := F_map) ζ h3.2 h1.2
        exact ((ContinuousLinearMap.proj coord : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt.comp ζ
          hcomp).differentiableWithinAt
      exact hOsgood ℂ U₀ (fun ζ => h_map ζ coord) hU₀_open hh_diff ζ₀ hζ₀_U₀
    have hh_deriv_ne : deriv h_map ζ₀ ≠ 0 := by
      have hmaps_y0 : AtlasMapsTo O φ O' φ' W f (i, y₀) (k', F_map y₀) :=
        ⟨(i, y₀), atlasSame_refl hA (hW_sub i hp₀W), hp₀W, atlasSame_atlasCoord hfk'_i⟩
      obtain ⟨q₀, hq₀_same, hq₀W', hf'q₀⟩ := hinv_fwd _ _ hmaps_y0
      have hFy0_W' : F_map y₀ ∈ W' k' := by
        have hq₀k' := atlasSame_symm hA' hq₀_same
        have hEq : φ' q₀.1 k' q₀.2 = F_map y₀ := hq₀k'.2
        rw [← hEq]
        exact hW'_sat q₀.1 k' q₀.2 hq₀W' hq₀k'.1
      have hf'_k'y0 : AtlasSame O φ (f' (k', F_map y₀)) (i, y₀) :=
        atlasSame_trans hA (hf'_map.1 (k', F_map y₀) q₀ hFy0_W' hq₀W' hq₀_same) hf'q₀
      obtain ⟨m_inv, hm_inv⟩ := hf'_map.2 (k', F_map y₀) hFy0_W'
      have hf'_i : IsAtlasHolAt O φ (fun y' => f' (k', y')) (F_map y₀) i :=
        isAtlasHolAt_change_chart hA hm_inv hf'_k'y0.1
      let F_inv : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun y' => atlasCoord φ (f' (k', y')) i
      have hround : (fun ζ => F_inv (h_map ζ)) =ᶠ[𝓝 ζ₀] γ := by
        filter_upwards [hU₀_open.mem_nhds hζ₀_U₀] with ζ hζ
        obtain ⟨_, hγW, hFk'⟩ := hU₀_hol ζ hζ
        have hm1 : AtlasMapsTo O φ O' φ' W f (i, γ ζ) (k', h_map ζ) :=
          ⟨(i, γ ζ), atlasSame_refl hA (hW_sub i hγW), hγW,
            atlasSame_atlasCoord hFk'.1.self_of_nhds⟩
        obtain ⟨q1, hq1_same, hq1W', hf'q1⟩ := hinv_fwd _ _ hm1
        have hW'1 : h_map ζ ∈ W' k' := by
          have hs1 := atlasSame_symm hA' hq1_same
          have hEq : φ' q1.1 k' q1.2 = h_map ζ := hs1.2
          rw [← hEq]
          exact hW'_sat q1.1 k' q1.2 hq1W' hs1.1
        have hf'1 : AtlasSame O φ (f' (k', h_map ζ)) (i, γ ζ) :=
          atlasSame_trans hA (hf'_map.1 (k', h_map ζ) q1 hW'1 hq1W' hq1_same) hf'q1
        exact hf'1.2
      have hf_k'_at : DifferentiableAt ℂ F_map (γ ζ₀) := by
        rw [hγ_y0]
        exact hf_k'.2
      have hcomp_diff : DifferentiableAt ℂ h_map ζ₀ :=
        DifferentiableAt.comp (f := γ) (g := F_map) ζ₀ hf_k'_at hσ_i.2
      have hFinv_diff : DifferentiableAt ℂ F_inv (h_map ζ₀) := by
        show DifferentiableAt ℂ F_inv (F_map (γ ζ₀))
        rw [hγ_y0]
        exact hf'_i.2
      have hd_eq : (fderiv ℂ F_inv (h_map ζ₀)) (deriv h_map ζ₀) = curveVel φ σ a₀ ζ₀ i := by
        have h1 : HasFDerivAt (fun ζ => F_inv (h_map ζ))
            ((fderiv ℂ F_inv (h_map ζ₀)).comp (fderiv ℂ h_map ζ₀)) ζ₀ :=
          hFinv_diff.hasFDerivAt.comp ζ₀ hcomp_diff.hasFDerivAt
        have h2 : deriv (fun ζ => F_inv (h_map ζ)) ζ₀ = deriv γ ζ₀ := hround.deriv_eq
        rw [h1.hasDerivAt.deriv] at h2
        change (fderiv ℂ F_inv (h_map ζ₀)) (fderiv ℂ h_map ζ₀ 1) = curveVel φ σ a₀ ζ₀ i at h2
        rwa [← hcomp_diff.hasFDerivAt.hasDerivAt.deriv] at h2
      intro h0
      rw [h0, map_zero] at hd_eq
      exact hσ_emb.2.2 a₀ ζ₀ i hp₀_same.1 hd_eq.symm
    let ρ : ℂ → ℂ := fun ζ => G_inv (h_map ζ coord)
    have hh0_eq : h_map ζ₀ = g' ζ'₀ := by
      show atlasCoord φ' (f (i, γ ζ₀)) k' = atlasCoord φ' (σ' a' ζ'₀) k'
      rw [hγ_y0]
      exact (atlasCoord_eq_of_same hA' hfp₀ hfk'_i).2
    have hρ_an : AnalyticAt ℂ ρ ζ₀ := by
      have hG_at : AnalyticAt ℂ G_inv (h_map ζ₀ coord) := by
        rw [hh0_eq]; exact hG_inv_an
      exact AnalyticAt.comp (f := fun ζ => h_map ζ coord) (g := G_inv) hG_at hh_coord_an
    have hρ_mem : ∀ᶠ ζ in 𝓝 ζ₀, ρ ζ ∈ S a' ∧ g' (ρ ζ) = h_map ζ := by
      filter_upwards [hU₀_open.mem_nhds hζ₀_U₀, hloc_p1 ε hε] with ζ hζ ⟨ζ', hζ'_ball, hp1⟩
      obtain ⟨hσζ, hγW, hFk'⟩ := hU₀_hol ζ hζ
      obtain ⟨_, hG_ζ'⟩ := hε_ball ζ' hζ'_ball
      obtain ⟨q, hq_same, hqW, hfq⟩ := hr a₀ ζ
      have hsame_i := atlasSame_trans hA
        (atlasSame_symm hA (atlasSame_atlasCoord hσζ.1.self_of_nhds)) hq_same
      have hf_same := atlasSame_trans hA' (hf_map.1 (i, γ ζ) q hγW hqW hsame_i) hfq
      have hσ'_same := hσ'_emb.1 _ _ _ _ hp1
      have hfull : AtlasSame O' φ' (f (i, γ ζ)) (σ' a' ζ') :=
        atlasSame_trans hA' hf_same hσ'_same
      have hcoord_eq : h_map ζ = g' ζ' :=
        (atlasCoord_eq_of_same hA' hfull hFk'.1.self_of_nhds).2
      have hρ_eq : ρ ζ = ζ' := by
        show G_inv (h_map ζ coord) = ζ'
        rw [hcoord_eq]
        exact hG_ζ'
      rw [hρ_eq]
      exact ⟨⟨a₀, ζ, (i, γ ζ), atlasSame_atlasCoord hσζ.1.self_of_nhds, hγW, hfull⟩,
        hcoord_eq.symm⟩
    have hρ_z0 : ρ ζ₀ = ζ'₀ := by
      show G_inv (h_map ζ₀ coord) = ζ'₀
      rw [hh0_eq]
      exact (hε_ball ζ'₀ (Metric.mem_ball_self hε)).2
    have hρ_deriv_ne : deriv ρ ζ₀ ≠ 0 := by
      have hg'_at : HasFDerivAt g' (fderiv ℂ g' (ρ ζ₀)) (ρ ζ₀) := by
        rw [hρ_z0]; exact hk'_raw.2.hasFDerivAt
      have hd1 : HasFDerivAt (fun ζ => g' (ρ ζ))
          ((fderiv ℂ g' (ρ ζ₀)).comp (fderiv ℂ ρ ζ₀)) ζ₀ :=
        hg'_at.comp ζ₀ hρ_an.differentiableAt.hasFDerivAt
      have hd_eq : (fderiv ℂ g' (ρ ζ₀)) (deriv ρ ζ₀) = deriv h_map ζ₀ := by
        have hρ_ev : (fun ζ => g' (ρ ζ)) =ᶠ[𝓝 ζ₀] h_map := hρ_mem.mono fun _ h => h.2
        have h1 := hρ_ev.deriv_eq
        rw [hd1.hasDerivAt.deriv] at h1
        change (fderiv ℂ g' (ρ ζ₀)) (fderiv ℂ ρ ζ₀ 1) = deriv h_map ζ₀ at h1
        rwa [← hρ_an.differentiableAt.hasFDerivAt.hasDerivAt.deriv] at h1
      intro h0
      rw [h0, map_zero] at hd_eq
      exact hh_deriv_ne hd_eq.symm
    obtain ⟨ρ_inv, hρ_inv_an, hρ_inv0, hρ_right, _⟩ :=
      analytic_local_inverse_complex hOsgood hρ_an hρ_deriv_ne
    rw [hρ_z0] at hρ_inv_an hρ_inv0 hρ_right
    have hinv_mem : ∀ᶠ ζ' in 𝓝 ζ'₀, ρ (ρ_inv ζ') ∈ S a' := by
      have ht : Tendsto ρ_inv (𝓝 ζ'₀) (𝓝 ζ₀) := by
        have ht0 := hρ_inv_an.continuousAt.tendsto
        rw [hρ_inv0] at ht0
        exact ht0
      exact ht.eventually (hρ_mem.mono fun _ h => h.1)
    filter_upwards [hinv_mem, hρ_right] with ζ' h1 h2
    rwa [h2] at h1
  have hS_dich : ∀ a', S a' = ∅ ∨ S a' = Set.univ := fun a' =>
    isClopen_iff.mp ⟨hS_closed a', hS_open a'⟩
  have hS_univ : ∀ a', S a' = Set.univ := by
    have hne : (S (r false 0).1).Nonempty := ⟨(r false 0).2, false, 0, hr false 0⟩
    have h1 : S (r false 0).1 = Set.univ :=
      (hS_dich (r false 0).1).resolve_left hne.ne_empty
    have hone_other : (1 : ℂ) ∈ S (!(r false 0).1) := by
      have h1_mem : (1 : ℂ) ∈ S (r false 0).1 := by rw [h1]; trivial
      obtain ⟨a, ζ, p₀, hp₀, hp₀W, hfp₀⟩ := h1_mem
      have hp1 : P1Same (r false 0).1 1 (!(r false 0).1) 1 :=
        Or.inr ⟨by cases (r false 0).1 <;> decide, one_ne_zero, inv_one.symm⟩
      exact ⟨a, ζ, p₀, hp₀, hp₀W, atlasSame_trans hA' hfp₀ (hσ'_emb.1 _ _ _ _ hp1)⟩
    have h2 : S (!(r false 0).1) = Set.univ :=
      (hS_dich (!(r false 0).1)).resolve_left (Set.nonempty_of_mem hone_other).ne_empty
    intro a'
    cases hR : (r false 0).1 <;> cases a'
    · rw [hR] at h1; exact h1
    · rw [hR] at h2; exact h2
    · rw [hR] at h2; exact h2
    · rw [hR] at h1; exact h1
  have hsurj : ∀ a' ζ', ∃ p : Bool × ℂ,
      AtlasMapsTo O' φ' O φ W' f' (σ' a' ζ') (σ p.1 p.2) := by
    intro a' ζ'
    have hmem : ζ' ∈ S a' := by rw [hS_univ a']; trivial
    obtain ⟨a, ζ, hmap⟩ := hmem
    exact ⟨(a, ζ), hinv_fwd (σ a ζ) (σ' a' ζ') hmap⟩
  choose r' hr' using hsurj
  exact ⟨r', hr'⟩

end P1Surjectivity

section ComparableEquiv

private theorem comparable_refl {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ}
    (hP : IsOrdinaryDataPartial U O φ ℓ lam aK τ β κ) :
    OrdinaryComparable U O φ ℓ lam aK τ β κ U O φ ℓ lam aK τ β κ := by
  have hℓU := ord_ell_mem_U hP
  have hℓ0U := hℓU.self_of_nhds
  obtain ⟨hA, hL, _, _, _, _, haK_tr, _, hτ_tr, hβ_hol, hβ_coc, _, hκ_tr, _, _, _⟩ := hP
  have hNbhd : IsAtlasNbhd U O φ U {p | ∃ a ζ, p = ℓ 0 a ζ} :=
    ⟨fun i => ⟨hA.1 i, Subset.rfl⟩, by
      rintro p ⟨a, ζ, rfl⟩
      exact ⟨ℓ 0 a ζ, atlasSame_refl hA (hℓ0U a ζ), hℓ0U a ζ⟩⟩
  have hMap : IsAtlasMapOn O φ O φ U id := by
    refine ⟨fun _ _ _ _ h => h, fun p hpU => ⟨p.1, ?_, ?_⟩⟩
    · filter_upwards [(hA.1 p.1).mem_nhds hpU] with x hx
      show x ∈ O p.1 p.1
      rw [(hA.2.2.1 p.1).1]
      exact hx
    · have heq : (fun x => atlasCoord φ (p.1, x) p.1) =ᶠ[𝓝 p.2] id := by
        filter_upwards [(hA.1 p.1).mem_nhds hpU] with x hx
        exact (hA.2.2.1 p.1).2 x hx
      exact differentiableAt_id.congr_of_eventuallyEq heq
  have hInv : ∀ p q, AtlasMapsTo O φ O φ U id p q → AtlasMapsTo O φ O φ U id q p := by
    intro p q ⟨p₀, hp₀, hp₀U, hq⟩
    exact ⟨p₀, atlasSame_symm hA hq, hp₀U, atlasSame_symm hA hp₀⟩
  refine ⟨id, U, U, id, id, lam, fun i j y => -β i j y,
    analyticAt_id, rfl, hasFDerivAt_id 0, hNbhd, hNbhd, hMap, hMap, hInv, fun p q => hInv q p,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hℓU] with x hx
    exact ⟨fun a ζ => (a, ζ), fun a ζ =>
      ⟨ℓ x a ζ, atlasSame_refl hA (hx a ζ), hx a ζ, atlasSame_refl hA (hx a ζ)⟩⟩
  · intro a ζ
    exact ⟨ℓ 0 a ζ, atlasSame_refl hA (hℓ0U a ζ), hℓ0U a ζ, atlasSame_refl hA (hℓ0U a ζ)⟩
  · intro i i'
    have hsub : {y | y ∈ U i ∧ AtlasInChart O (id (i, y)) i'} ⊆ O i i' := fun _ hy => hy.2
    exact ⟨(hL.1 i i').mono hsub, ((hβ_hol i i').neg).mono hsub⟩
  · intro i i₂ i' i₂' y y₂ _ _ hsame hi' hi₂'
    have hy₂_eq : φ i i₂ y = y₂ := hsame.2
    have h1 : lam i₂ i₂' y₂ * lam i i₂ y = lam i i₂' y := by
      rw [← hy₂_eq]
      exact hL.2.2 i i₂ i₂' y hsame.1 (by rwa [hy₂_eq])
    have hy_ii₂' : y ∈ O i i₂' := (hA.2.2.2.2.2.2.1 i i₂ i₂' y hsame.1 (by rwa [hy₂_eq])).1
    have hφ_i'i₂' : φ i i' y ∈ O i' i₂' :=
      (hA.2.2.2.2.2.2.1 i' i i₂' (φ i i' y) (hA.2.2.2.2.1 i i' hi')
        (by rw [hA.2.2.2.2.2.1 i i' y hi']; exact hy_ii₂')).1
    have h2 : lam i' i₂' (φ i i' y) * lam i i' y = lam i i₂' y :=
      hL.2.2 i i' i₂' y hi' hφ_i'i₂'
    exact h1.trans h2.symm
  · intro i i' y _ hi'
    exact ⟨lineBundle_ne_zero hA hL hi', haK_tr i i' y hi', hτ_tr i i' y hi'⟩
  · intro a ζ i i' hi _ hi' hℓi'
    have htr := hκ_tr a ζ i i' hi hℓi'
    have hnz : lam i i' (atlasCoord φ (ℓ 0 a ζ) i) ≠ 0 := lineBundle_ne_zero hA hL hi'
    calc κ a ζ i = (lam i i' (atlasCoord φ (ℓ 0 a ζ) i) *
            (lam i i' (atlasCoord φ (ℓ 0 a ζ) i))⁻¹) * κ a ζ i := by
          rw [mul_inv_cancel₀ hnz, one_mul]
      _ = lam i i' (atlasCoord φ (ℓ 0 a ζ) i) *
            ((lam i i' (atlasCoord φ (ℓ 0 a ζ) i))⁻¹ * κ a ζ i) := by ring
      _ = lam i i' (atlasCoord φ (ℓ 0 a ζ) i) * κ a ζ i' := by rw [← htr]
  · intro i j i' j' y hyij _ _ hi' hj'
    have hy_ij' : y ∈ O i j' := (hA.2.2.2.2.2.2.1 i j j' y hyij hj').1
    have hφ_i'j' : φ i i' y ∈ O i' j' :=
      (hA.2.2.2.2.2.2.1 i' i j' (φ i i' y) (hA.2.2.2.2.1 i i' hi')
        (by rw [hA.2.2.2.2.2.1 i i' y hi']; exact hy_ij')).1
    have hc1 := hβ_coc i j j' y hyij hj'
    have hc2 := hβ_coc i i' j' y hi' hφ_i'j'
    have heq : β i j y + lam i j y ^ 6 * β j j' (φ i j y) =
        β i i' y + lam i i' y ^ 6 * β i' j' (φ i i' y) := by rw [← hc1, ← hc2]
    calc β i j y - lam i i' y ^ 6 * β i' j' (φ i i' y)
        = (β i j y + lam i j y ^ 6 * β j j' (φ i j y)) - lam i j y ^ 6 * β j j' (φ i j y) -
            lam i i' y ^ 6 * β i' j' (φ i i' y) := by ring
      _ = (β i i' y + lam i i' y ^ 6 * β i' j' (φ i i' y)) - lam i j y ^ 6 * β j j' (φ i j y) -
            lam i i' y ^ 6 * β i' j' (φ i i' y) := by rw [heq]
      _ = lam i j y ^ 6 * -β j j' (φ i j y) - -β i i' y := by ring

private theorem comparable_symm {ι κ' : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ}
    {U' : κ' → Set (Fin 3 → ℂ)} {O' : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ' : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam' : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK' : κ' → (Fin 3 → ℂ) → ℂ}
    {τ' : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β' : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κc' : Bool → ℂ → κ' → ℂ}
    (hOsgood : T_holo_osgood)
    (hP : IsOrdinaryDataPartial U O φ ℓ lam aK τ β κ)
    (hP' : IsOrdinaryDataPartial U' O' φ' ℓ' lam' aK' τ' β' κc')
    (hComp : OrdinaryComparable U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam' aK' τ' β' κc') :
    OrdinaryComparable U' O' φ' ℓ' lam' aK' τ' β' κc' U O φ ℓ lam aK τ β κ := by
  obtain ⟨S⟩ := saturate_comparison hP hP' hComp
  obtain ⟨hA, _, ⟨W_ℓ, hW_ℓ, hHol_ℓ⟩, hEmb_ℓ, _⟩ := hP
  obtain ⟨hA', _, ⟨W'_ℓ, hW'_ℓ, hHol'_ℓ⟩, hEmb'_ℓ, _⟩ := hP'
  obtain ⟨ψ_inv, hψi_an, hψi_0, hψi_d, hψ_right, _⟩ :=
    analytic_local_inverse_pi hOsgood (L := ContinuousLinearEquiv.refl ℂ MPt) S.hψ_an S.hψ_d
  rw [S.hψ_0] at hψi_an hψi_0 hψi_d hψ_right
  let E_inv : κ' → ι → (Fin 3 → ℂ) → ℂ := fun i' i y' =>
    (S.E i i' (atlasCoord φ (S.f' (i', y')) i))⁻¹
  let b_inv : κ' → ι → (Fin 3 → ℂ) → ℂ := fun i' i y' =>
    -(S.E i i' (atlasCoord φ (S.f' (i', y')) i))⁻¹ ^ 6 *
      S.b i i' (atlasCoord φ (S.f' (i', y')) i)
  have hDom_open : ∀ (i : ι) (i' : κ'),
      IsOpen {y | y ∈ S.W i ∧ AtlasInChart O' (S.f (i, y)) i'} := by
    intro i i'
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨m', hm'⟩ := S.hf_map.2 (i, y) hy.1
    have hi'_hol := isAtlasHolAt_change_chart hA' hm' hy.2
    filter_upwards [(S.hW_nbhd.1 i).1.mem_nhds hy.1, hi'_hol.1] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hDom'_open : ∀ (i' : κ') (i : ι),
      IsOpen {y' | y' ∈ S.W' i' ∧ AtlasInChart O (S.f' (i', y')) i} := by
    intro i' i
    rw [isOpen_iff_mem_nhds]
    intro y' hy'
    obtain ⟨m, hm⟩ := S.hf'_map.2 (i', y') hy'.1
    have hi_hol := isAtlasHolAt_change_chart hA hm hy'.2
    filter_upwards [(S.hW'_nbhd.1 i').1.mem_nhds hy'.1, hi_hol.1] with z' hz1 hz2
    exact ⟨hz1, hz2⟩
  refine ⟨ψ_inv, S.W', S.W, S.f', S.f, E_inv, b_inv,
    hψi_an, hψi_0, hψi_d, S.hW'_nbhd, S.hW_nbhd, S.hf'_map, S.hf_map,
    fun q p h => S.hinv_bwd p q h, fun q p h => S.hinv_fwd p q h,
    ?_, fun a ζ => S.hinv_fwd _ _ (S.hline0 a ζ), ?_, ?_, ?_, ?_, ?_⟩
  · have ht : Tendsto ψ_inv (𝓝 (0 : MPt)) (𝓝 0) := by
      have ht0 := hψi_an.continuousAt.tendsto
      rw [hψi_0] at ht0
      exact ht0
    filter_upwards [hψ_right, hW'_ℓ, hEmb'_ℓ,
      ht.eventually hW_ℓ, ht.eventually hEmb_ℓ, ht.eventually S.hline]
      with x' hrx' hx'W hEmb' hxW hEmb ⟨r, hr⟩
    rw [hrx'] at hr
    exact p1_line_map_surjective hOsgood hA hA'
      (fun i => (S.hW_nbhd.1 i).1) (fun i => (S.hW_nbhd.1 i).2)
      S.hW'_sat S.hf_map S.hf'_map S.hinv_fwd
      (ord_ell_holOn_line hxW hHol_ℓ) hEmb.1
      (ord_ell_holOn_line hx'W hHol'_ℓ) hEmb'.1 hr
  · intro i' i
    refine ⟨fun y' hy' => ?_, fun y' hy' => ?_⟩
    · obtain ⟨hyW, hfi', _⟩ := satComp_roundtrip_bwd hA hA' S hy'.1 hy'.2
      obtain ⟨m, hm⟩ := S.hf'_map.2 (i', y') hy'.1
      have hi_hol := isAtlasHolAt_change_chart hA hm hy'.2
      have hE_diff : DifferentiableAt ℂ (S.E i i') (atlasCoord φ (S.f' (i', y')) i) :=
        (S.hEb_hol i i').1.differentiableAt ((hDom_open i i').mem_nhds ⟨hyW, hfi'⟩)
      have hEnz := (S.hE_pres i i' (atlasCoord φ (S.f' (i', y')) i) hyW hfi').1
      exact (DifferentiableAt.comp (f := fun z' => atlasCoord φ (S.f' (i', z')) i)
        (g := S.E i i') y' hE_diff hi_hol.2).inv hEnz |>.differentiableWithinAt
    · obtain ⟨hyW, hfi', _⟩ := satComp_roundtrip_bwd hA hA' S hy'.1 hy'.2
      obtain ⟨m, hm⟩ := S.hf'_map.2 (i', y') hy'.1
      have hi_hol := isAtlasHolAt_change_chart hA hm hy'.2
      have hE_diff : DifferentiableAt ℂ (S.E i i') (atlasCoord φ (S.f' (i', y')) i) :=
        (S.hEb_hol i i').1.differentiableAt ((hDom_open i i').mem_nhds ⟨hyW, hfi'⟩)
      have hb_diff : DifferentiableAt ℂ (S.b i i') (atlasCoord φ (S.f' (i', y')) i) :=
        (S.hEb_hol i i').2.differentiableAt ((hDom_open i i').mem_nhds ⟨hyW, hfi'⟩)
      have hEnz := (S.hE_pres i i' (atlasCoord φ (S.f' (i', y')) i) hyW hfi').1
      have h1 : DifferentiableAt ℂ (fun z' => -(S.E i i' (atlasCoord φ (S.f' (i', z')) i))⁻¹ ^ 6) y' :=
        (((DifferentiableAt.comp (f := fun z' => atlasCoord φ (S.f' (i', z')) i)
          (g := S.E i i') y' hE_diff hi_hol.2).inv hEnz).pow 6).neg
      have h2 : DifferentiableAt ℂ (fun z' => S.b i i' (atlasCoord φ (S.f' (i', z')) i)) y' :=
        DifferentiableAt.comp (f := fun z' => atlasCoord φ (S.f' (i', z')) i)
          (g := S.b i i') y' hb_diff hi_hol.2
      exact (h1.mul h2).differentiableWithinAt
  · intro i' i₂' i i₂ y' y₂' hy'W hy₂'W hsame' hi hi₂
    set y := atlasCoord φ (S.f' (i', y')) i
    set y₂ := atlasCoord φ (S.f' (i₂', y₂')) i₂
    obtain ⟨hyW, hfi', hrt⟩ := satComp_roundtrip_bwd hA hA' S hy'W hi
    obtain ⟨hy₂W, hfi₂', _⟩ := satComp_roundtrip_bwd hA hA' S hy₂'W hi₂
    have hsame : AtlasSame O φ (i, y) (i₂, y₂) :=
      atlasSame_trans hA (atlasSame_symm hA (atlasSame_atlasCoord hi))
        (atlasSame_trans hA (S.hf'_map.1 _ _ hy'W hy₂'W hsame') (atlasSame_atlasCoord hi₂))
    have hEc := S.hE_compat i i₂ i' i₂' y y₂ hyW hy₂W hsame hfi' hfi₂'
    rw [hrt] at hEc
    have hnz1 := (S.hE_pres i i' y hyW hfi').1
    have hnz2 := (S.hE_pres i₂ i₂' y₂ hy₂W hfi₂').1
    change (S.E i₂ i₂' y₂)⁻¹ * lam' i' i₂' y' = lam i i₂ y * (S.E i i' y)⁻¹
    calc (S.E i₂ i₂' y₂)⁻¹ * lam' i' i₂' y'
        = (S.E i₂ i₂' y₂)⁻¹ * (lam' i' i₂' y' * S.E i i' y) * (S.E i i' y)⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hnz1, mul_one]
      _ = (S.E i₂ i₂' y₂)⁻¹ * (S.E i₂ i₂' y₂ * lam i i₂ y) * (S.E i i' y)⁻¹ := by rw [← hEc]
      _ = ((S.E i₂ i₂' y₂)⁻¹ * S.E i₂ i₂' y₂) * lam i i₂ y * (S.E i i' y)⁻¹ := by ring
      _ = lam i i₂ y * (S.E i i' y)⁻¹ := by rw [inv_mul_cancel₀ hnz2, one_mul]
  · intro i' i y' hy'W hi
    set y := atlasCoord φ (S.f' (i', y')) i
    obtain ⟨hyW, hfi', hrt⟩ := satComp_roundtrip_bwd hA hA' S hy'W hi
    obtain ⟨hEnz, haKp, hτp⟩ := S.hE_pres i i' y hyW hfi'
    rw [hrt] at haKp hτp
    let g_loc : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z => atlasCoord φ' (S.f (i, z)) i'
    let h_loc : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z' => atlasCoord φ (S.f' (i', z')) i
    obtain ⟨m, hm⟩ := S.hf'_map.2 (i', y') hy'W
    have hh_diff : DifferentiableAt ℂ h_loc y' := (isAtlasHolAt_change_chart hA hm hi).2
    obtain ⟨m', hm'⟩ := S.hf_map.2 (i, y) hyW
    have hg_diff : DifferentiableAt ℂ g_loc y := (isAtlasHolAt_change_chart hA' hm' hfi').2
    have hgh : (fun z' => g_loc (h_loc z')) =ᶠ[𝓝 y'] id := by
      filter_upwards [(hDom'_open i' i).mem_nhds ⟨hy'W, hi⟩] with z' hz'
      exact (satComp_roundtrip_bwd hA hA' S hz'.1 hz'.2).2.2
    have hjac_mul : transJac g_loc y * transJac h_loc y' = 1 := by
      calc transJac g_loc y * transJac h_loc y'
          = transJac (fun z' => g_loc (h_loc z')) y' :=
            (transJac_comp (f := h_loc) (g := g_loc) hg_diff hh_diff).symm
        _ = transJac (fun z' : Fin 3 → ℂ => z') y' := transJac_congr hgh
        _ = 1 := transJac_id y'
    have hdet_mul : (transJac g_loc y).det * (transJac h_loc y').det = 1 := by
      rw [← Matrix.det_mul, hjac_mul, Matrix.det_one]
    have hcomp_deriv : (fderiv ℂ g_loc y).comp (fderiv ℂ h_loc y') =
        ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
      have h1 : fderiv ℂ (g_loc ∘ h_loc) y' = fderiv ℂ id y' := hgh.fderiv_eq
      rw [fderiv_comp y' hg_diff hh_diff, fderiv_id] at h1
      exact h1
    refine ⟨inv_ne_zero hEnz, ?_, ?_⟩
    · change aK i y * (transJac h_loc y').det = (S.E i i' y)⁻¹ ^ 4 * aK' i' y'
      have hmul : S.E i i' y ^ 4 * (aK i y * (transJac h_loc y').det) = aK' i' y' := by
        calc S.E i i' y ^ 4 * (aK i y * (transJac h_loc y').det)
            = (S.E i i' y ^ 4 * aK i y) * (transJac h_loc y').det := by ring
          _ = (aK' i' y' * (transJac g_loc y).det) * (transJac h_loc y').det := by rw [haKp]
          _ = aK' i' y' * ((transJac g_loc y).det * (transJac h_loc y').det) := by ring
          _ = aK' i' y' := by rw [hdet_mul, mul_one]
      have hinv4 : (S.E i i' y)⁻¹ ^ 4 * S.E i i' y ^ 4 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hEnz, one_pow]
      calc aK i y * (transJac h_loc y').det
          = ((S.E i i' y)⁻¹ ^ 4 * S.E i i' y ^ 4) * (aK i y * (transJac h_loc y').det) := by
            rw [hinv4, one_mul]
        _ = (S.E i i' y)⁻¹ ^ 4 * (S.E i i' y ^ 4 * (aK i y * (transJac h_loc y').det)) := by ring
        _ = (S.E i i' y)⁻¹ ^ 4 * aK' i' y' := by rw [hmul]
    · intro w
      change τ i y (fderiv ℂ h_loc y' w) = (S.E i i' y)⁻¹ ^ 2 * τ' i' y' w
      have hw := hτp (fderiv ℂ h_loc y' w)
      have hid : fderiv ℂ g_loc y (fderiv ℂ h_loc y' w) = w := by
        have h := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L w) hcomp_deriv
        exact h
      rw [hid] at hw
      have hinv2 : (S.E i i' y)⁻¹ ^ 2 * S.E i i' y ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hEnz, one_pow]
      calc τ i y (fderiv ℂ h_loc y' w)
          = ((S.E i i' y)⁻¹ ^ 2 * S.E i i' y ^ 2) * τ i y (fderiv ℂ h_loc y' w) := by
            rw [hinv2, one_mul]
        _ = (S.E i i' y)⁻¹ ^ 2 * (S.E i i' y ^ 2 * τ i y (fderiv ℂ h_loc y' w)) := by ring
        _ = (S.E i i' y)⁻¹ ^ 2 * τ' i' y' w := by rw [← hw]
  · intro a ζ i' i hℓ'i' hy'W hi hℓi
    set y' := atlasCoord φ' (ℓ' 0 a ζ) i'
    have hmaps' := S.hinv_fwd (ℓ 0 a ζ) (ℓ' 0 a ζ) (S.hline0 a ζ)
    obtain ⟨q₀, hq₀_same, hq₀W', hf'q₀⟩ := hmaps'
    have hsame_q₀ : AtlasSame O' φ' (i', y') q₀ :=
      atlasSame_trans hA' (atlasSame_symm hA' (atlasSame_atlasCoord hℓ'i')) hq₀_same
    have hf'_ℓ : AtlasSame O φ (S.f' (i', y')) (ℓ 0 a ζ) :=
      atlasSame_trans hA (S.hf'_map.1 _ _ hy'W hq₀W' hsame_q₀) hf'q₀
    have hy_eq : atlasCoord φ (S.f' (i', y')) i = atlasCoord φ (ℓ 0 a ζ) i :=
      (atlasCoord_eq_of_same hA hf'_ℓ hi).2
    obtain ⟨hyW, hfi', _⟩ := satComp_roundtrip_bwd hA hA' S hy'W hi
    rw [hy_eq] at hyW hfi'
    have hκp := S.hκ_pres a ζ i i' hℓi hyW hfi' hℓ'i'
    have hEnz := (S.hE_pres i i' (atlasCoord φ (ℓ 0 a ζ) i) hyW hfi').1
    change κc' a ζ i' = (S.E i i' (atlasCoord φ (S.f' (i', y')) i))⁻¹ * κ a ζ i
    rw [hy_eq, hκp, ← mul_assoc, inv_mul_cancel₀ hEnz, one_mul]
  · intro i' j' i j y' hy'ij' hy'W hφy'W hi hj
    set y := atlasCoord φ (S.f' (i', y')) i
    set z := atlasCoord φ (S.f' (j', φ' i' j' y')) j
    obtain ⟨hyW, hfi', hrty⟩ := satComp_roundtrip_bwd hA hA' S hy'W hi
    obtain ⟨hzW, hfj', _⟩ := satComp_roundtrip_bwd hA hA' S hφy'W hj
    have hsame : AtlasSame O φ (i, y) (j, z) :=
      atlasSame_trans hA (atlasSame_symm hA (atlasSame_atlasCoord hi))
        (atlasSame_trans hA (S.hf'_map.1 _ _ hy'W hφy'W (atlasSame_mk hy'ij'))
          (atlasSame_atlasCoord hj))
    have hbp := S.hβ_pres i j i' j' y hsame.1 hyW (by rwa [hsame.2]) hfi' (by rwa [hsame.2])
    rw [hrty, hsame.2] at hbp
    have hEc := S.hE_compat i j i' j' y z hyW hzW hsame hfi' hfj'
    rw [hrty] at hEc
    have hnz1 := (S.hE_pres i i' y hyW hfi').1
    have hnz2 := (S.hE_pres j j' z hzW hfj').1
    change β' i' j' y' - (S.E i i' y)⁻¹ ^ 6 * β i j y =
      lam' i' j' y' ^ 6 * (-(S.E j j' z)⁻¹ ^ 6 * S.b j j' z) -
        (-(S.E i i' y)⁻¹ ^ 6 * S.b i i' y)
    have hratio : (S.E i i' y)⁻¹ * lam i j y = lam' i' j' y' * (S.E j j' z)⁻¹ := by
      calc (S.E i i' y)⁻¹ * lam i j y
          = (S.E i i' y)⁻¹ * ((S.E j j' z)⁻¹ * S.E j j' z) * lam i j y := by
            rw [inv_mul_cancel₀ hnz2, mul_one]
        _ = (S.E i i' y)⁻¹ * (S.E j j' z)⁻¹ * (S.E j j' z * lam i j y) := by ring
        _ = (S.E i i' y)⁻¹ * (S.E j j' z)⁻¹ * (lam' i' j' y' * S.E i i' y) := by rw [hEc]
        _ = ((S.E i i' y)⁻¹ * S.E i i' y) * (lam' i' j' y' * (S.E j j' z)⁻¹) := by ring
        _ = lam' i' j' y' * (S.E j j' z)⁻¹ := by rw [inv_mul_cancel₀ hnz1, one_mul]
    have hratio6 : (S.E i i' y)⁻¹ ^ 6 * lam i j y ^ 6 =
        lam' i' j' y' ^ 6 * (S.E j j' z)⁻¹ ^ 6 := by
      calc (S.E i i' y)⁻¹ ^ 6 * lam i j y ^ 6
          = ((S.E i i' y)⁻¹ * lam i j y) ^ 6 := by ring
        _ = (lam' i' j' y' * (S.E j j' z)⁻¹) ^ 6 := by rw [hratio]
        _ = lam' i' j' y' ^ 6 * (S.E j j' z)⁻¹ ^ 6 := by ring
    have hbp_mul := congrArg (fun t => -(S.E i i' y)⁻¹ ^ 6 * t) hbp
    have h1 : -(S.E i i' y)⁻¹ ^ 6 * (β i j y - S.E i i' y ^ 6 * β' i' j' y') =
        β' i' j' y' - (S.E i i' y)⁻¹ ^ 6 * β i j y := by
      have hpow : (S.E i i' y)⁻¹ ^ 6 * S.E i i' y ^ 6 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hnz1, one_pow]
      calc -(S.E i i' y)⁻¹ ^ 6 * (β i j y - S.E i i' y ^ 6 * β' i' j' y')
          = ((S.E i i' y)⁻¹ ^ 6 * S.E i i' y ^ 6) * β' i' j' y' -
              (S.E i i' y)⁻¹ ^ 6 * β i j y := by ring
        _ = β' i' j' y' - (S.E i i' y)⁻¹ ^ 6 * β i j y := by rw [hpow, one_mul]
    rw [h1] at hbp_mul
    rw [hbp_mul]
    calc -(S.E i i' y)⁻¹ ^ 6 * (lam i j y ^ 6 * S.b j j' z - S.b i i' y)
        = -((S.E i i' y)⁻¹ ^ 6 * lam i j y ^ 6) * S.b j j' z -
            (-(S.E i i' y)⁻¹ ^ 6 * S.b i i' y) := by ring
      _ = -(lam' i' j' y' ^ 6 * (S.E j j' z)⁻¹ ^ 6) * S.b j j' z -
            (-(S.E i i' y)⁻¹ ^ 6 * S.b i i' y) := by rw [hratio6]
      _ = lam' i' j' y' ^ 6 * (-(S.E j j' z)⁻¹ ^ 6 * S.b j j' z) -
            (-(S.E i i' y)⁻¹ ^ 6 * S.b i i' y) := by ring

private theorem comparable_trans {ι₁ ι₂ ι₃ : Type}
    {U₁ : ι₁ → Set (Fin 3 → ℂ)} {O₁ : ι₁ → ι₁ → Set (Fin 3 → ℂ)}
    {φ₁ : ι₁ → ι₁ → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι₁ × (Fin 3 → ℂ)}
    {lam₁ : ι₁ → ι₁ → (Fin 3 → ℂ) → ℂ} {aK₁ : ι₁ → (Fin 3 → ℂ) → ℂ}
    {τ₁ : ι₁ → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι₁ → ι₁ → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → ι₁ → ℂ}
    {U₂ : ι₂ → Set (Fin 3 → ℂ)} {O₂ : ι₂ → ι₂ → Set (Fin 3 → ℂ)}
    {φ₂ : ι₂ → ι₂ → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → ι₂ × (Fin 3 → ℂ)}
    {lam₂ : ι₂ → ι₂ → (Fin 3 → ℂ) → ℂ} {aK₂ : ι₂ → (Fin 3 → ℂ) → ℂ}
    {τ₂ : ι₂ → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : ι₂ → ι₂ → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → ι₂ → ℂ}
    {U₃ : ι₃ → Set (Fin 3 → ℂ)} {O₃ : ι₃ → ι₃ → Set (Fin 3 → ℂ)}
    {φ₃ : ι₃ → ι₃ → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₃ : MPt → Bool → ℂ → ι₃ × (Fin 3 → ℂ)}
    {lam₃ : ι₃ → ι₃ → (Fin 3 → ℂ) → ℂ} {aK₃ : ι₃ → (Fin 3 → ℂ) → ℂ}
    {τ₃ : ι₃ → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₃ : ι₃ → ι₃ → (Fin 3 → ℂ) → ℂ}
    {κ₃ : Bool → ℂ → ι₃ → ℂ}
    (hP₁ : IsOrdinaryDataPartial U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁)
    (hP₂ : IsOrdinaryDataPartial U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂)
    (hP₃ : IsOrdinaryDataPartial U₃ O₃ φ₃ ℓ₃ lam₃ aK₃ τ₃ β₃ κ₃)
    (hC₁₂ : OrdinaryComparable U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂)
    (hC₂₃ : OrdinaryComparable U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ U₃ O₃ φ₃ ℓ₃ lam₃ aK₃ τ₃ β₃ κ₃) :
    OrdinaryComparable U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ U₃ O₃ φ₃ ℓ₃ lam₃ aK₃ τ₃ β₃ κ₃ := by
  obtain ⟨S₁⟩ := saturate_comparison hP₁ hP₂ hC₁₂
  obtain ⟨S₂⟩ := saturate_comparison hP₂ hP₃ hC₂₃
  obtain ⟨hA₁, hL₁, _, _, _, _, _, _, _, _, hβ₁_coc, _, _, _, _, _⟩ := hP₁
  obtain ⟨hA₂, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP₂
  obtain ⟨hA₃, hL₃, _, _, _, _, _, _, _, _, hβ₃_coc, _, _, _, _, _⟩ := hP₃
  let W₁₂ : ι₁ → Set (Fin 3 → ℂ) := fun i =>
    {y | y ∈ S₁.W i ∧ AtlasIn O₂ φ₂ S₂.W (S₁.f (i, y))}
  let W₁₂' : ι₃ → Set (Fin 3 → ℂ) := fun i'' =>
    {y'' | y'' ∈ S₂.W' i'' ∧ AtlasIn O₂ φ₂ S₁.W' (S₂.f' (i'', y''))}
  let f₁₂ : ι₁ × (Fin 3 → ℂ) → ι₃ × (Fin 3 → ℂ) := fun p => S₂.f (S₁.f p)
  let f₁₂' : ι₃ × (Fin 3 → ℂ) → ι₁ × (Fin 3 → ℂ) := fun r => S₁.f' (S₂.f' r)
  let E₁₂ : ι₁ → ι₃ → (Fin 3 → ℂ) → ℂ := fun i i'' y =>
    S₂.E (S₁.f (i, y)).1 i'' (S₁.f (i, y)).2 * S₁.E i (S₁.f (i, y)).1 y
  let b₁₂ : ι₁ → ι₃ → (Fin 3 → ℂ) → ℂ := fun i i'' y =>
    S₁.b i (S₁.f (i, y)).1 y +
      S₁.E i (S₁.f (i, y)).1 y ^ 6 * S₂.b (S₁.f (i, y)).1 i'' (S₁.f (i, y)).2
  have hf1_self_in_W2 : ∀ i y, y ∈ W₁₂ i → (S₁.f (i, y)).2 ∈ S₂.W (S₁.f (i, y)).1 :=
    fun i y hy => atlasIn_sat_self hA₂ S₂.hW_sat hy.2
  have hf1_self_in_chart : ∀ i y, y ∈ W₁₂ i → AtlasInChart O₂ (S₁.f (i, y)) (S₁.f (i, y)).1 := by
    intro i y hy
    have hmem := hf1_self_in_W2 i y hy
    show (S₁.f (i, y)).2 ∈ O₂ (S₁.f (i, y)).1 (S₁.f (i, y)).1
    rw [(hA₂.2.2.1 (S₁.f (i, y)).1).1]
    exact (S₂.hW_nbhd.1 _).2 hmem
  have hf2'_self_in_W1' : ∀ i'' y'', y'' ∈ W₁₂' i'' → (S₂.f' (i'', y'')).2 ∈ S₁.W' (S₂.f' (i'', y'')).1 :=
    fun i'' y'' hy'' => atlasIn_sat_self hA₂ S₁.hW'_sat hy''.2
  have hW₁₂_open : ∀ i, IsOpen (W₁₂ i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨m', hm'⟩ := S₁.hf_map.2 (i, y) hy.1
    filter_upwards [(S₁.hW_nbhd.1 i).1.mem_nhds hy.1,
      isAtlasHolAt_atlasIn_open hA₂ (fun j => (S₂.hW_nbhd.1 j).1) hm' hy.2] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hW₁₂'_open : ∀ i'', IsOpen (W₁₂' i'') := by
    intro i''
    rw [isOpen_iff_mem_nhds]
    intro y'' hy''
    obtain ⟨m', hm'⟩ := S₂.hf'_map.2 (i'', y'') hy''.1
    filter_upwards [(S₂.hW'_nbhd.1 i'').1.mem_nhds hy''.1,
      isAtlasHolAt_atlasIn_open hA₂ (fun j => (S₁.hW'_nbhd.1 j).1) hm' hy''.2] with z'' hz1 hz2
    exact ⟨hz1, hz2⟩
  have hE₁₂_eq : ∀ i i'' y k', y ∈ W₁₂ i → AtlasInChart O₂ (S₁.f (i, y)) k' →
      AtlasInChart O₃ (f₁₂ (i, y)) i'' →
      E₁₂ i i'' y = S₂.E k' i'' (atlasCoord φ₂ (S₁.f (i, y)) k') * S₁.E i k' y := by
    intro i i'' y k' hyW hk' hi''
    let k₁' := (S₁.f (i, y)).1
    let y₁' := (S₁.f (i, y)).2
    let y' := atlasCoord φ₂ (S₁.f (i, y)) k'
    have hy₁'W₂ : y₁' ∈ S₂.W k₁' := hf1_self_in_W2 i y hyW
    have hk₁' : AtlasInChart O₂ (S₁.f (i, y)) k₁' := hf1_self_in_chart i y hyW
    have hy'W₂ : y' ∈ S₂.W k' := atlasIn_sat_mem hA₂ S₂.hW_sat hyW.2 hk'
    have hsame_k : AtlasSame O₂ φ₂ (k₁', y₁') (k', y') := ⟨hk', rfl⟩
    have hf₂_same : AtlasSame O₃ φ₃ (S₂.f (k₁', y₁')) (S₂.f (k', y')) :=
      S₂.hf_map.1 _ _ hy₁'W₂ hy'W₂ hsame_k
    have hi''_k' := (atlasCoord_eq_of_same hA₃ hf₂_same hi'').1
    have hE1c := S₁.hE_compat i i k₁' k' y y hyW.1 hyW.1
      (atlasSame_refl hA₁ ((S₁.hW_nbhd.1 i).2 hyW.1)) hk₁' hk'
    rw [hL₁.2.1 i y ((S₁.hW_nbhd.1 i).2 hyW.1), mul_one] at hE1c
    have hcoord_k1 : atlasCoord φ₂ (S₁.f (i, y)) k₁' = y₁' :=
      (hA₂.2.2.1 k₁').2 y₁' ((S₂.hW_nbhd.1 k₁').2 hy₁'W₂)
    rw [hcoord_k1] at hE1c
    have hE2c := S₂.hE_compat k₁' k' i'' i'' y₁' y' hy₁'W₂ hy'W₂ hsame_k hi'' hi''_k'
    rw [hL₃.2.1 i'' _ (atlasCoord_mem_U hA₃ hi''), one_mul] at hE2c
    show S₂.E k₁' i'' y₁' * S₁.E i k₁' y = S₂.E k' i'' y' * S₁.E i k' y
    rw [hE1c, ← mul_assoc, hE2c]
  have hb₁₂_eq : ∀ i i'' y k', y ∈ W₁₂ i → AtlasInChart O₂ (S₁.f (i, y)) k' →
      AtlasInChart O₃ (f₁₂ (i, y)) i'' →
      b₁₂ i i'' y = S₁.b i k' y +
        S₁.E i k' y ^ 6 * S₂.b k' i'' (atlasCoord φ₂ (S₁.f (i, y)) k') := by
    intro i i'' y k' hyW hk' hi''
    let k₁' := (S₁.f (i, y)).1
    let y₁' := (S₁.f (i, y)).2
    let y' := atlasCoord φ₂ (S₁.f (i, y)) k'
    have hy₁'W₂ : y₁' ∈ S₂.W k₁' := hf1_self_in_W2 i y hyW
    have hk₁' : AtlasInChart O₂ (S₁.f (i, y)) k₁' := hf1_self_in_chart i y hyW
    have hy'W₂ : y' ∈ S₂.W k' := atlasIn_sat_mem hA₂ S₂.hW_sat hyW.2 hk'
    have hsame_k : AtlasSame O₂ φ₂ (k₁', y₁') (k', y') := ⟨hk', rfl⟩
    have hf₂_same := S₂.hf_map.1 _ _ hy₁'W₂ hy'W₂ hsame_k
    have hi''_k' := (atlasCoord_eq_of_same hA₃ hf₂_same hi'').1
    have hcoord_k1 : atlasCoord φ₂ (S₁.f (i, y)) k₁' = y₁' :=
      (hA₂.2.2.1 k₁').2 y₁' ((S₂.hW_nbhd.1 k₁').2 hy₁'W₂)
    have hE1c := S₁.hE_compat i i k₁' k' y y hyW.1 hyW.1
      (atlasSame_refl hA₁ ((S₁.hW_nbhd.1 i).2 hyW.1)) hk₁' hk'
    rw [hL₁.2.1 i y ((S₁.hW_nbhd.1 i).2 hyW.1), mul_one, hcoord_k1] at hE1c
    have hyO1 : y ∈ O₁ i i := by rw [(hA₁.2.2.1 i).1]; exact (S₁.hW_nbhd.1 i).2 hyW.1
    have hφ1 : φ₁ i i y = y := (hA₁.2.2.1 i).2 y ((S₁.hW_nbhd.1 i).2 hyW.1)
    have hbp1 := S₁.hβ_pres i i k₁' k' y hyO1 hyW.1 (by rw [hφ1]; exact hyW.1) hk₁'
      (by rw [hφ1]; exact hk')
    rw [hφ1, hcoord_k1, cocycle_self_zero hA₁ hL₁ hβ₁_coc ((S₁.hW_nbhd.1 i).2 hyW.1),
      hL₁.2.1 i y ((S₁.hW_nbhd.1 i).2 hyW.1), one_pow, one_mul] at hbp1
    have hbp2 := S₂.hβ_pres k₁' k' i'' i'' y₁' hk' hy₁'W₂ hy'W₂ hi'' hi''_k'
    rw [cocycle_self_zero hA₃ hL₃ hβ₃_coc (atlasCoord_mem_U hA₃ hi''), mul_zero, sub_zero] at hbp2
    have hy'_def : φ₂ k₁' k' y₁' = y' := rfl
    rw [hy'_def] at hbp2
    show S₁.b i k₁' y + S₁.E i k₁' y ^ 6 * S₂.b k₁' i'' y₁' =
      S₁.b i k' y + S₁.E i k' y ^ 6 * S₂.b k' i'' y'
    have hE1c6 : S₁.E i k' y ^ 6 = lam₂ k₁' k' y₁' ^ 6 * S₁.E i k₁' y ^ 6 := by
      rw [hE1c]; ring
    rw [hE1c6]
    have hmul2 := congrArg (S₁.E i k₁' y ^ 6 * ·) hbp2
    calc S₁.b i k₁' y + S₁.E i k₁' y ^ 6 * S₂.b k₁' i'' y₁'
        = S₁.b i k' y - (S₁.b i k' y - S₁.b i k₁' y) +
            S₁.E i k₁' y ^ 6 * S₂.b k₁' i'' y₁' := by ring
      _ = S₁.b i k' y - (0 - S₁.E i k₁' y ^ 6 * β₂ k₁' k' y₁') +
            S₁.E i k₁' y ^ 6 * S₂.b k₁' i'' y₁' := by rw [← hbp1]
      _ = S₁.b i k' y + (S₁.E i k₁' y ^ 6 * β₂ k₁' k' y₁') +
            S₁.E i k₁' y ^ 6 * S₂.b k₁' i'' y₁' := by ring
      _ = S₁.b i k' y + S₁.E i k₁' y ^ 6 * (lam₂ k₁' k' y₁' ^ 6 * S₂.b k' i'' y' -
            S₂.b k₁' i'' y₁') + S₁.E i k₁' y ^ 6 * S₂.b k₁' i'' y₁' := by rw [hmul2]
      _ = S₁.b i k' y + lam₂ k₁' k' y₁' ^ 6 * S₁.E i k₁' y ^ 6 * S₂.b k' i'' y' := by ring
  have hmaps_comp : ∀ p r,
      AtlasMapsTo O₁ φ₁ O₃ φ₃ W₁₂ f₁₂ p r ↔
        ∃ q, AtlasMapsTo O₁ φ₁ O₂ φ₂ S₁.W S₁.f p q ∧
             AtlasMapsTo O₂ φ₂ O₃ φ₃ S₂.W S₂.f q r := by
    intro p r
    constructor
    · intro ⟨p₀, hp₀_same, hp₀W, hf₁₂_r⟩
      refine ⟨S₁.f p₀, ⟨p₀, hp₀_same, hp₀W.1, atlasSame_refl hA₂
          ((S₂.hW_nbhd.1 _).2 (hf1_self_in_W2 p₀.1 p₀.2 hp₀W))⟩,
        ⟨S₁.f p₀, atlasSame_refl hA₂ ((S₂.hW_nbhd.1 _).2 (hf1_self_in_W2 p₀.1 p₀.2 hp₀W)),
          hf1_self_in_W2 p₀.1 p₀.2 hp₀W, hf₁₂_r⟩⟩
    · intro ⟨q, ⟨p₀, hp₀_same, hp₀W₁, hf₁_q⟩, ⟨q₀, hq₀_same, hq₀W₂, hf₂_r⟩⟩
      have hq_in_W2 : AtlasIn O₂ φ₂ S₂.W (S₁.f p₀) :=
        ⟨q₀, atlasSame_trans hA₂ hf₁_q hq₀_same, hq₀W₂⟩
      have hp₀W₁₂ : p₀.2 ∈ W₁₂ p₀.1 := ⟨hp₀W₁, hq_in_W2⟩
      have hf₂_eq := S₂.hf_map.1 (S₁.f p₀) q₀ (hf1_self_in_W2 p₀.1 p₀.2 hp₀W₁₂) hq₀W₂
        (atlasSame_trans hA₂ hf₁_q hq₀_same)
      exact ⟨p₀, hp₀_same, hp₀W₁₂, atlasSame_trans hA₃ hf₂_eq hf₂_r⟩
  have hmaps'_comp : ∀ r p,
      AtlasMapsTo O₃ φ₃ O₁ φ₁ W₁₂' f₁₂' r p ↔
        ∃ q, AtlasMapsTo O₃ φ₃ O₂ φ₂ S₂.W' S₂.f' r q ∧
             AtlasMapsTo O₂ φ₂ O₁ φ₁ S₁.W' S₁.f' q p := by
    intro r p
    constructor
    · intro ⟨r₀, hr₀_same, hr₀W', hf'₁₂_p⟩
      refine ⟨S₂.f' r₀, ⟨r₀, hr₀_same, hr₀W'.1, atlasSame_refl hA₂
          ((S₁.hW'_nbhd.1 _).2 (hf2'_self_in_W1' r₀.1 r₀.2 hr₀W'))⟩,
        ⟨S₂.f' r₀, atlasSame_refl hA₂ ((S₁.hW'_nbhd.1 _).2 (hf2'_self_in_W1' r₀.1 r₀.2 hr₀W')),
          hf2'_self_in_W1' r₀.1 r₀.2 hr₀W', hf'₁₂_p⟩⟩
    · intro ⟨q, ⟨r₀, hr₀_same, hr₀W₂', hf₂'_q⟩, ⟨q₀, hq₀_same, hq₀W₁', hf₁'_p⟩⟩
      have hq_in_W1' : AtlasIn O₂ φ₂ S₁.W' (S₂.f' r₀) :=
        ⟨q₀, atlasSame_trans hA₂ hf₂'_q hq₀_same, hq₀W₁'⟩
      have hr₀W₁₂' : r₀.2 ∈ W₁₂' r₀.1 := ⟨hr₀W₂', hq_in_W1'⟩
      have hf₁'_eq := S₁.hf'_map.1 (S₂.f' r₀) q₀ (hf2'_self_in_W1' r₀.1 r₀.2 hr₀W₁₂') hq₀W₁'
        (atlasSame_trans hA₂ hf₂'_q hq₀_same)
      exact ⟨r₀, hr₀_same, hr₀W₁₂', atlasSame_trans hA₁ hf₁'_eq hf₁'_p⟩
  have hinv_fwd : ∀ p r,
      AtlasMapsTo O₁ φ₁ O₃ φ₃ W₁₂ f₁₂ p r → AtlasMapsTo O₃ φ₃ O₁ φ₁ W₁₂' f₁₂' r p := by
    intro p r h
    obtain ⟨q, h1, h2⟩ := (hmaps_comp p r).1 h
    exact (hmaps'_comp r p).2 ⟨q, S₂.hinv_fwd q r h2, S₁.hinv_fwd p q h1⟩
  have hinv_bwd : ∀ p r,
      AtlasMapsTo O₃ φ₃ O₁ φ₁ W₁₂' f₁₂' r p → AtlasMapsTo O₁ φ₁ O₃ φ₃ W₁₂ f₁₂ p r := by
    intro p r h
    obtain ⟨q, h1, h2⟩ := (hmaps'_comp r p).1 h
    exact (hmaps_comp p r).2 ⟨q, S₁.hinv_bwd p q h2, S₂.hinv_bwd q r h1⟩
  have hline0 : ∀ a ζ, AtlasMapsTo O₁ φ₁ O₃ φ₃ W₁₂ f₁₂ (ℓ₁ 0 a ζ) (ℓ₃ 0 a ζ) := fun a ζ =>
    (hmaps_comp _ _).2 ⟨ℓ₂ 0 a ζ, S₁.hline0 a ζ, S₂.hline0 a ζ⟩
  have hDom1_open : ∀ (i : ι₁) (k' : ι₂),
      IsOpen {y | y ∈ S₁.W i ∧ AtlasInChart O₂ (S₁.f (i, y)) k'} := by
    intro i k'
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨m, hm⟩ := S₁.hf_map.2 (i, y) hy.1
    have hk'_hol := isAtlasHolAt_change_chart hA₂ hm hy.2
    filter_upwards [(S₁.hW_nbhd.1 i).1.mem_nhds hy.1, hk'_hol.1] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hDom2_open : ∀ (k' : ι₂) (i'' : ι₃),
      IsOpen {y' | y' ∈ S₂.W k' ∧ AtlasInChart O₃ (S₂.f (k', y')) i''} := by
    intro k' i''
    rw [isOpen_iff_mem_nhds]
    intro y' hy'
    obtain ⟨m, hm⟩ := S₂.hf_map.2 (k', y') hy'.1
    have hi''_hol := isAtlasHolAt_change_chart hA₃ hm hy'.2
    filter_upwards [(S₂.hW_nbhd.1 k').1.mem_nhds hy'.1, hi''_hol.1] with z' hz1 hz2
    exact ⟨hz1, hz2⟩
  refine ⟨S₂.ψ ∘ S₁.ψ, W₁₂, W₁₂', f₁₂, f₁₂', E₁₂, b₁₂,
    ?_, ?_, ?_,
    ⟨fun i => ⟨hW₁₂_open i, Subset.trans (fun _ hy => hy.1) (S₁.hW_nbhd.1 i).2⟩, ?_⟩,
    ⟨fun i'' => ⟨hW₁₂'_open i'', Subset.trans (fun _ hy => hy.1) (S₂.hW'_nbhd.1 i'').2⟩, ?_⟩,
    ?_, ?_, hinv_fwd, hinv_bwd, ?_, hline0, ?_, ?_, ?_, ?_, ?_⟩
  · exact AnalyticAt.comp (f := S₁.ψ) (g := S₂.ψ) (by rw [S₁.hψ_0]; exact S₂.hψ_an) S₁.hψ_an
  · simp [S₁.hψ_0, S₂.hψ_0]
  · have h1 := (by rw [S₁.hψ_0]; exact S₂.hψ_d : HasFDerivAt S₂.ψ _ (S₁.ψ 0)).comp 0 S₁.hψ_d
    simpa only [ContinuousLinearMap.id_comp] using h1
  · rintro p ⟨a, ζ, rfl⟩
    obtain ⟨p₀, hp₀, hp₀W, _⟩ := hline0 a ζ
    exact ⟨p₀, hp₀, hp₀W⟩
  · rintro r ⟨a, ζ, rfl⟩
    obtain ⟨r₀, hr₀, hr₀W', _⟩ := hinv_fwd _ _ (hline0 a ζ)
    exact ⟨r₀, hr₀, hr₀W'⟩
  · refine ⟨?_, ?_⟩
    · intro p q hpW hqW hpq
      exact S₂.hf_map.1 _ _ (hf1_self_in_W2 p.1 p.2 hpW) (hf1_self_in_W2 q.1 q.2 hqW)
        (S₁.hf_map.1 p q hpW.1 hqW.1 hpq)
    · intro p hpW
      obtain ⟨k', hk'⟩ := S₁.hf_map.2 p hpW.1
      have hcoord_W2 : atlasCoord φ₂ (S₁.f p) k' ∈ S₂.W k' :=
        atlasIn_sat_mem hA₂ S₂.hW_sat hpW.2 hk'.1.self_of_nhds
      obtain ⟨m'', hm''⟩ := S₂.hf_map.2 (k', atlasCoord φ₂ (S₁.f p) k') hcoord_W2
      have hev : ∀ᶠ z in 𝓝 p.2,
          AtlasInChart O₃ (f₁₂ (p.1, z)) m'' ∧
          atlasCoord φ₃ (f₁₂ (p.1, z)) m'' =
            atlasCoord φ₃ (S₂.f (k', atlasCoord φ₂ (S₁.f (p.1, z)) k')) m'' := by
        filter_upwards [(hW₁₂_open p.1).mem_nhds hpW, hk'.1,
          hk'.2.continuousAt.eventually ((S₂.hW_nbhd.1 k').1.mem_nhds hcoord_W2),
          hk'.2.continuousAt.eventually hm''.1] with z hzW hzk' hzkW hzm''
        have hfs2 := S₂.hf_map.1 (S₁.f (p.1, z)) (k', atlasCoord φ₂ (S₁.f (p.1, z)) k')
          (hf1_self_in_W2 p.1 z hzW) hzkW (atlasSame_atlasCoord hzk')
        have hc := atlasCoord_eq_of_same hA₃ (atlasSame_symm hA₃ hfs2) hzm''
        exact ⟨hc.1, hc.2.symm⟩
      have hdiff := DifferentiableAt.comp (f := fun z => atlasCoord φ₂ (S₁.f (p.1, z)) k')
        (g := fun w => atlasCoord φ₃ (S₂.f (k', w)) m'') p.2 hm''.2 hk'.2
      exact ⟨m'', hev.mono fun _ h => h.1, hdiff.congr_of_eventuallyEq (hev.mono fun _ h => h.2)⟩
  · refine ⟨?_, ?_⟩
    · intro p q hpW hqW hpq
      exact S₁.hf'_map.1 _ _ (hf2'_self_in_W1' p.1 p.2 hpW) (hf2'_self_in_W1' q.1 q.2 hqW)
        (S₂.hf'_map.1 p q hpW.1 hqW.1 hpq)
    · intro p hpW
      obtain ⟨k', hk'⟩ := S₂.hf'_map.2 p hpW.1
      have hcoord_W1' : atlasCoord φ₂ (S₂.f' p) k' ∈ S₁.W' k' :=
        atlasIn_sat_mem hA₂ S₁.hW'_sat hpW.2 hk'.1.self_of_nhds
      obtain ⟨m, hm⟩ := S₁.hf'_map.2 (k', atlasCoord φ₂ (S₂.f' p) k') hcoord_W1'
      have hev : ∀ᶠ z in 𝓝 p.2,
          AtlasInChart O₁ (f₁₂' (p.1, z)) m ∧
          atlasCoord φ₁ (f₁₂' (p.1, z)) m =
            atlasCoord φ₁ (S₁.f' (k', atlasCoord φ₂ (S₂.f' (p.1, z)) k')) m := by
        filter_upwards [(hW₁₂'_open p.1).mem_nhds hpW, hk'.1,
          hk'.2.continuousAt.eventually ((S₁.hW'_nbhd.1 k').1.mem_nhds hcoord_W1'),
          hk'.2.continuousAt.eventually hm.1] with z hzW hzk' hzkW hzm
        have hfs1 := S₁.hf'_map.1 (S₂.f' (p.1, z)) (k', atlasCoord φ₂ (S₂.f' (p.1, z)) k')
          (hf2'_self_in_W1' p.1 z hzW) hzkW (atlasSame_atlasCoord hzk')
        have hc := atlasCoord_eq_of_same hA₁ (atlasSame_symm hA₁ hfs1) hzm
        exact ⟨hc.1, hc.2.symm⟩
      have hdiff := DifferentiableAt.comp (f := fun z => atlasCoord φ₂ (S₂.f' (p.1, z)) k')
        (g := fun w => atlasCoord φ₁ (S₁.f' (k', w)) m) p.2 hm.2 hk'.2
      exact ⟨m, hev.mono fun _ h => h.1, hdiff.congr_of_eventuallyEq (hev.mono fun _ h => h.2)⟩
  · have ht : Tendsto S₁.ψ (𝓝 (0 : MPt)) (𝓝 0) := by
      have ht0 := S₁.hψ_an.continuousAt.tendsto
      rw [S₁.hψ_0] at ht0
      exact ht0
    filter_upwards [S₁.hline, ht.eventually S₂.hline] with x ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
    refine ⟨fun a ζ => r₂ (r₁ a ζ).1 (r₁ a ζ).2, fun a ζ => ?_⟩
    exact (hmaps_comp _ _).2 ⟨ℓ₂ (S₁.ψ x) (r₁ a ζ).1 (r₁ a ζ).2, hr₁ a ζ, hr₂ _ _⟩
  · intro i i''
    have hloc_k' : ∀ y, y ∈ W₁₂ i → AtlasInChart O₃ (f₁₂ (i, y)) i'' →
        ∃ k', IsAtlasHolAt O₂ φ₂ (fun z => S₁.f (i, z)) y k' ∧
          atlasCoord φ₂ (S₁.f (i, y)) k' ∈ S₂.W k' ∧
          AtlasInChart O₃ (S₂.f (k', atlasCoord φ₂ (S₁.f (i, y)) k')) i'' ∧
          (∀ᶠ z in 𝓝 y, z ∈ W₁₂ i ∧ AtlasInChart O₂ (S₁.f (i, z)) k' ∧
            AtlasInChart O₃ (f₁₂ (i, z)) i'') := by
      intro y hyW hi''
      obtain ⟨k', hk'⟩ := S₁.hf_map.2 (i, y) hyW.1
      have hcoord_W2 : atlasCoord φ₂ (S₁.f (i, y)) k' ∈ S₂.W k' :=
        atlasIn_sat_mem hA₂ S₂.hW_sat hyW.2 hk'.1.self_of_nhds
      have hf₂_same := S₂.hf_map.1 (S₁.f (i, y)) (k', atlasCoord φ₂ (S₁.f (i, y)) k')
        (hf1_self_in_W2 i y hyW) hcoord_W2 (atlasSame_atlasCoord hk'.1.self_of_nhds)
      have hi''_k' := (atlasCoord_eq_of_same hA₃ hf₂_same hi'').1
      obtain ⟨m'', hm''⟩ := S₂.hf_map.2 (k', atlasCoord φ₂ (S₁.f (i, y)) k') hcoord_W2
      have hi''_hol := isAtlasHolAt_change_chart hA₃ hm'' hi''_k'
      refine ⟨k', hk', hcoord_W2, hi''_k', ?_⟩
      filter_upwards [(hW₁₂_open i).mem_nhds hyW, hk'.1,
        hk'.2.continuousAt.eventually ((S₂.hW_nbhd.1 k').1.mem_nhds hcoord_W2),
        hk'.2.continuousAt.eventually hi''_hol.1] with z hzW hzk' hzkW hzi''
      have hfs2 := S₂.hf_map.1 (S₁.f (i, z)) (k', atlasCoord φ₂ (S₁.f (i, z)) k')
        (hf1_self_in_W2 i z hzW) hzkW (atlasSame_atlasCoord hzk')
      exact ⟨hzW, hzk', (atlasCoord_eq_of_same hA₃ (atlasSame_symm hA₃ hfs2) hzi'').1⟩
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨k', hk', hcoord_W2, hi''_k', hev⟩ := hloc_k' y hy.1 hy.2
      have hloc : E₁₂ i i'' =ᶠ[𝓝 y] fun z =>
          S₂.E k' i'' (atlasCoord φ₂ (S₁.f (i, z)) k') * S₁.E i k' z :=
        hev.mono fun z ⟨h1, h2, h3⟩ => hE₁₂_eq i i'' z k' h1 h2 h3
      have hE1_d : DifferentiableAt ℂ (S₁.E i k') y :=
        (S₁.hEb_hol i k').1.differentiableAt
          ((hDom1_open i k').mem_nhds ⟨hy.1.1, hk'.1.self_of_nhds⟩)
      have hE2_d : DifferentiableAt ℂ (S₂.E k' i'') (atlasCoord φ₂ (S₁.f (i, y)) k') :=
        (S₂.hEb_hol k' i'').1.differentiableAt
          ((hDom2_open k' i'').mem_nhds ⟨hcoord_W2, hi''_k'⟩)
      exact ((DifferentiableAt.comp (f := fun z => atlasCoord φ₂ (S₁.f (i, z)) k')
        (g := S₂.E k' i'') y hE2_d hk'.2).mul hE1_d).congr_of_eventuallyEq hloc
        |>.differentiableWithinAt
    · obtain ⟨k', hk', hcoord_W2, hi''_k', hev⟩ := hloc_k' y hy.1 hy.2
      have hloc : b₁₂ i i'' =ᶠ[𝓝 y] fun z =>
          S₁.b i k' z + S₁.E i k' z ^ 6 * S₂.b k' i'' (atlasCoord φ₂ (S₁.f (i, z)) k') :=
        hev.mono fun z ⟨h1, h2, h3⟩ => hb₁₂_eq i i'' z k' h1 h2 h3
      have hb1_d : DifferentiableAt ℂ (S₁.b i k') y :=
        (S₁.hEb_hol i k').2.differentiableAt
          ((hDom1_open i k').mem_nhds ⟨hy.1.1, hk'.1.self_of_nhds⟩)
      have hE1_d : DifferentiableAt ℂ (fun z => S₁.E i k' z ^ 6) y :=
        ((S₁.hEb_hol i k').1.differentiableAt
          ((hDom1_open i k').mem_nhds ⟨hy.1.1, hk'.1.self_of_nhds⟩)).pow 6
      have hb2_d : DifferentiableAt ℂ (S₂.b k' i'') (atlasCoord φ₂ (S₁.f (i, y)) k') :=
        (S₂.hEb_hol k' i'').2.differentiableAt
          ((hDom2_open k' i'').mem_nhds ⟨hcoord_W2, hi''_k'⟩)
      exact (hb1_d.add (hE1_d.mul (DifferentiableAt.comp
        (f := fun z => atlasCoord φ₂ (S₁.f (i, z)) k') (g := S₂.b k' i'') y hb2_d hk'.2)))
        |>.congr_of_eventuallyEq hloc |>.differentiableWithinAt
  · intro i i₂ i'' i₂'' y y₂ hyW hy₂W hsame hi'' hi₂''
    let k₁' := (S₁.f (i, y)).1
    let y₁' := (S₁.f (i, y)).2
    let k₂' := (S₁.f (i₂, y₂)).1
    let y₂' := (S₁.f (i₂, y₂)).2
    have hy₁'W : y₁' ∈ S₂.W k₁' := hf1_self_in_W2 i y hyW
    have hy₂'W : y₂' ∈ S₂.W k₂' := hf1_self_in_W2 i₂ y₂ hy₂W
    have hk₁' : AtlasInChart O₂ (S₁.f (i, y)) k₁' := hf1_self_in_chart i y hyW
    have hk₂' : AtlasInChart O₂ (S₁.f (i₂, y₂)) k₂' := hf1_self_in_chart i₂ y₂ hy₂W
    have hcoord1 : atlasCoord φ₂ (S₁.f (i, y)) k₁' = y₁' :=
      (hA₂.2.2.1 k₁').2 y₁' ((S₂.hW_nbhd.1 k₁').2 hy₁'W)
    have hE1c := S₁.hE_compat i i₂ k₁' k₂' y y₂ hyW.1 hy₂W.1 hsame hk₁' hk₂'
    rw [hcoord1] at hE1c
    have hsame2 : AtlasSame O₂ φ₂ (k₁', y₁') (k₂', y₂') := S₁.hf_map.1 _ _ hyW.1 hy₂W.1 hsame
    have hE2c := S₂.hE_compat k₁' k₂' i'' i₂'' y₁' y₂' hy₁'W hy₂'W hsame2 hi'' hi₂''
    show (S₂.E k₂' i₂'' y₂' * S₁.E i₂ k₂' y₂) * lam₁ i i₂ y =
      lam₃ i'' i₂'' (atlasCoord φ₃ (S₂.f (k₁', y₁')) i'') * (S₂.E k₁' i'' y₁' * S₁.E i k₁' y)
    calc (S₂.E k₂' i₂'' y₂' * S₁.E i₂ k₂' y₂) * lam₁ i i₂ y
        = S₂.E k₂' i₂'' y₂' * (S₁.E i₂ k₂' y₂ * lam₁ i i₂ y) := by ring
      _ = S₂.E k₂' i₂'' y₂' * (lam₂ k₁' k₂' y₁' * S₁.E i k₁' y) := by rw [hE1c]
      _ = (S₂.E k₂' i₂'' y₂' * lam₂ k₁' k₂' y₁') * S₁.E i k₁' y := by ring
      _ = (lam₃ i'' i₂'' (atlasCoord φ₃ (S₂.f (k₁', y₁')) i'') * S₂.E k₁' i'' y₁') *
            S₁.E i k₁' y := by rw [hE2c]
      _ = lam₃ i'' i₂'' (atlasCoord φ₃ (S₂.f (k₁', y₁')) i'') *
            (S₂.E k₁' i'' y₁' * S₁.E i k₁' y) := by ring
  · intro i i'' y hyW hi''
    obtain ⟨k', hk'⟩ := S₁.hf_map.2 (i, y) hyW.1
    have hcoord_W2 : atlasCoord φ₂ (S₁.f (i, y)) k' ∈ S₂.W k' :=
      atlasIn_sat_mem hA₂ S₂.hW_sat hyW.2 hk'.1.self_of_nhds
    have hf₂_same := S₂.hf_map.1 (S₁.f (i, y)) (k', atlasCoord φ₂ (S₁.f (i, y)) k')
      (hf1_self_in_W2 i y hyW) hcoord_W2 (atlasSame_atlasCoord hk'.1.self_of_nhds)
    obtain ⟨hi''_k', hcoord3⟩ := atlasCoord_eq_of_same hA₃ hf₂_same hi''
    obtain ⟨m'', hm''⟩ := S₂.hf_map.2 (k', atlasCoord φ₂ (S₁.f (i, y)) k') hcoord_W2
    have hi''_hol := isAtlasHolAt_change_chart hA₃ hm'' hi''_k'
    have hev_coord : (fun z => atlasCoord φ₃ (f₁₂ (i, z)) i'') =ᶠ[𝓝 y]
        (fun z => atlasCoord φ₃ (S₂.f (k', atlasCoord φ₂ (S₁.f (i, z)) k')) i'') := by
      filter_upwards [(hW₁₂_open i).mem_nhds hyW, hk'.1,
        hk'.2.continuousAt.eventually ((S₂.hW_nbhd.1 k').1.mem_nhds hcoord_W2),
        hk'.2.continuousAt.eventually hi''_hol.1] with z hzW hzk' hzkW hzi''
      have hfs2 := S₂.hf_map.1 (S₁.f (i, z)) (k', atlasCoord φ₂ (S₁.f (i, z)) k')
        (hf1_self_in_W2 i z hzW) hzkW (atlasSame_atlasCoord hzk')
      exact (atlasCoord_eq_of_same hA₃ (atlasSame_symm hA₃ hfs2) hzi'').2.symm
    obtain ⟨hE1nz, haK1, hτ1⟩ := S₁.hE_pres i k' y hyW.1 hk'.1.self_of_nhds
    obtain ⟨hE2nz, haK2, hτ2⟩ := S₂.hE_pres k' i'' (atlasCoord φ₂ (S₁.f (i, y)) k') hcoord_W2 hi''_k'
    rw [hE₁₂_eq i i'' y k' hyW hk'.1.self_of_nhds hi'']
    refine ⟨mul_ne_zero hE2nz hE1nz, ?_, ?_⟩
    · rw [hcoord3, transJac_congr hev_coord,
        transJac_comp (f := fun z => atlasCoord φ₂ (S₁.f (i, z)) k')
          (g := fun w => atlasCoord φ₃ (S₂.f (k', w)) i'') hi''_hol.2 hk'.2,
        Matrix.det_mul, ← mul_assoc, haK2, mul_assoc, haK1]
      ring
    · intro w
      rw [hcoord3, hev_coord.fderiv_eq]
      change τ₃ i'' (atlasCoord φ₃ (S₂.f (k', atlasCoord φ₂ (S₁.f (i, y)) k')) i'')
        (fderiv ℂ ((fun u => atlasCoord φ₃ (S₂.f (k', u)) i'') ∘
          (fun z => atlasCoord φ₂ (S₁.f (i, z)) k')) y w) = _
      rw [fderiv_comp y hi''_hol.2 hk'.2, ContinuousLinearMap.comp_apply,
        hτ2 (fderiv ℂ (fun z => atlasCoord φ₂ (S₁.f (i, z)) k') y w), hτ1 w]
      ring
  · intro a ζ i i'' hℓ₁i hyW hi'' hℓ₃i''
    set y := atlasCoord φ₁ (ℓ₁ 0 a ζ) i
    let k' := (S₁.f (i, y)).1
    let y' := (S₁.f (i, y)).2
    have hy'W₂ : y' ∈ S₂.W k' := hf1_self_in_W2 i y hyW
    have hk' : AtlasInChart O₂ (S₁.f (i, y)) k' := hf1_self_in_chart i y hyW
    obtain ⟨p₀, hp₀_same, hp₀W₁, hf₁_ℓ₂⟩ := S₁.hline0 a ζ
    have hsame_p₀ : AtlasSame O₁ φ₁ (i, y) p₀ :=
      atlasSame_trans hA₁ (atlasSame_symm hA₁ (atlasSame_atlasCoord hℓ₁i)) hp₀_same
    have hf₁_eq : AtlasSame O₂ φ₂ (S₁.f (i, y)) (ℓ₂ 0 a ζ) :=
      atlasSame_trans hA₂ (S₁.hf_map.1 _ _ hyW.1 hp₀W₁ hsame_p₀) hf₁_ℓ₂
    have hℓ₂k' : AtlasInChart O₂ (ℓ₂ 0 a ζ) k' :=
      (atlasCoord_eq_of_same hA₂ hf₁_eq hk').1
    have hcoord_k' : atlasCoord φ₂ (ℓ₂ 0 a ζ) k' = y' := by
      have h1 := (atlasCoord_eq_of_same hA₂ hf₁_eq hk').2
      have h2 : atlasCoord φ₂ (S₁.f (i, y)) k' = y' :=
        (hA₂.2.2.1 k').2 y' ((S₂.hW_nbhd.1 k').2 hy'W₂)
      exact h1.symm.trans h2
    have hκ1 := S₁.hκ_pres a ζ i k' hℓ₁i hyW.1 hk' hℓ₂k'
    have hκ2 := S₂.hκ_pres a ζ k' i'' hℓ₂k' (by rwa [hcoord_k']) (by rwa [hcoord_k']) hℓ₃i''
    rw [hcoord_k'] at hκ2
    show κ₁ a ζ i = (S₂.E k' i'' y' * S₁.E i k' y) * κ₃ a ζ i''
    rw [hκ1, hκ2]
    ring
  · intro i j i'' j'' y hyij hyW hφyW hi'' hj''
    let k₁' := (S₁.f (i, y)).1
    let y₁' := (S₁.f (i, y)).2
    let k₂' := (S₁.f (j, φ₁ i j y)).1
    let y₂' := (S₁.f (j, φ₁ i j y)).2
    have hy₁'W : y₁' ∈ S₂.W k₁' := hf1_self_in_W2 i y hyW
    have hy₂'W : y₂' ∈ S₂.W k₂' := hf1_self_in_W2 j (φ₁ i j y) hφyW
    have hk₁' : AtlasInChart O₂ (S₁.f (i, y)) k₁' := hf1_self_in_chart i y hyW
    have hk₂' : AtlasInChart O₂ (S₁.f (j, φ₁ i j y)) k₂' := hf1_self_in_chart j (φ₁ i j y) hφyW
    have hcoord1 : atlasCoord φ₂ (S₁.f (i, y)) k₁' = y₁' :=
      (hA₂.2.2.1 k₁').2 y₁' ((S₂.hW_nbhd.1 k₁').2 hy₁'W)
    have hsame2 : AtlasSame O₂ φ₂ (k₁', y₁') (k₂', y₂') :=
      S₁.hf_map.1 _ _ hyW.1 hφyW.1 (atlasSame_mk hyij)
    have hbp1 := S₁.hβ_pres i j k₁' k₂' y hyij hyW.1 hφyW.1 hk₁' hk₂'
    rw [hcoord1] at hbp1
    have hbp2 := S₂.hβ_pres k₁' k₂' i'' j'' y₁' hsame2.1 hy₁'W (by rwa [hsame2.2]) hi''
      (by rwa [hsame2.2])
    rw [hsame2.2] at hbp2
    have hE1c := S₁.hE_compat i j k₁' k₂' y (φ₁ i j y) hyW.1 hφyW.1 (atlasSame_mk hyij) hk₁' hk₂'
    rw [hcoord1] at hE1c
    have hE1c6 : S₁.E i k₁' y ^ 6 * lam₂ k₁' k₂' y₁' ^ 6 =
        lam₁ i j y ^ 6 * S₁.E j k₂' (φ₁ i j y) ^ 6 := by
      calc S₁.E i k₁' y ^ 6 * lam₂ k₁' k₂' y₁' ^ 6
          = (lam₂ k₁' k₂' y₁' * S₁.E i k₁' y) ^ 6 := by ring
        _ = (S₁.E j k₂' (φ₁ i j y) * lam₁ i j y) ^ 6 := by rw [← hE1c]
        _ = lam₁ i j y ^ 6 * S₁.E j k₂' (φ₁ i j y) ^ 6 := by ring
    show β₁ i j y - (S₂.E k₁' i'' y₁' * S₁.E i k₁' y) ^ 6 *
        β₃ i'' j'' (atlasCoord φ₃ (S₂.f (k₁', y₁')) i'') =
      lam₁ i j y ^ 6 * (S₁.b j k₂' (φ₁ i j y) + S₁.E j k₂' (φ₁ i j y) ^ 6 * S₂.b k₂' j'' y₂') -
        (S₁.b i k₁' y + S₁.E i k₁' y ^ 6 * S₂.b k₁' i'' y₁')
    have hmul2 := congrArg (S₁.E i k₁' y ^ 6 * ·) hbp2
    calc β₁ i j y - (S₂.E k₁' i'' y₁' * S₁.E i k₁' y) ^ 6 *
            β₃ i'' j'' (atlasCoord φ₃ (S₂.f (k₁', y₁')) i'')
        = (β₁ i j y - S₁.E i k₁' y ^ 6 * β₂ k₁' k₂' y₁') +
            S₁.E i k₁' y ^ 6 * (β₂ k₁' k₂' y₁' -
              S₂.E k₁' i'' y₁' ^ 6 * β₃ i'' j'' (atlasCoord φ₃ (S₂.f (k₁', y₁')) i'')) := by ring
      _ = (lam₁ i j y ^ 6 * S₁.b j k₂' (φ₁ i j y) - S₁.b i k₁' y) +
            S₁.E i k₁' y ^ 6 * (lam₂ k₁' k₂' y₁' ^ 6 * S₂.b k₂' j'' y₂' - S₂.b k₁' i'' y₁') := by
          rw [hbp1, hmul2]
      _ = lam₁ i j y ^ 6 * S₁.b j k₂' (φ₁ i j y) +
            (S₁.E i k₁' y ^ 6 * lam₂ k₁' k₂' y₁' ^ 6) * S₂.b k₂' j'' y₂' -
            (S₁.b i k₁' y + S₁.E i k₁' y ^ 6 * S₂.b k₁' i'' y₁') := by ring
      _ = lam₁ i j y ^ 6 * S₁.b j k₂' (φ₁ i j y) +
            (lam₁ i j y ^ 6 * S₁.E j k₂' (φ₁ i j y) ^ 6) * S₂.b k₂' j'' y₂' -
            (S₁.b i k₁' y + S₁.E i k₁' y ^ 6 * S₂.b k₁' i'' y₁') := by rw [hE1c6]
      _ = lam₁ i j y ^ 6 * (S₁.b j k₂' (φ₁ i j y) + S₁.E j k₂' (φ₁ i j y) ^ 6 * S₂.b k₂' j'' y₂') -
            (S₁.b i k₁' y + S₁.E i k₁' y ^ 6 * S₂.b k₁' i'' y₁') := by ring

end ComparableEquiv

/-- Equivalence relation properties of `OrdinaryClassEquiv` and `OrdinaryComparable`. -/
theorem S_2_3_ordinary_comparable_equiv_v1 (hOsgood : T_holo_osgood) :
    T_2_3_ordinary_comparable_equiv :=
  ⟨fun hA hℓ => classEquiv_refl hA hℓ,
   fun h => classEquiv_symm h,
   fun hA hL h1h h1c h2h h2c h3h h3c h12 h23 =>
     classEquiv_trans hA hL h1h h1c h2h h2c h3h h3c h12 h23,
   fun hP => comparable_refl hP,
   fun hP hP' hC => comparable_symm hOsgood hP hP' hC,
   fun hP₁ hP₂ hP₃ hC₁₂ hC₂₃ => comparable_trans hP₁ hP₂ hP₃ hC₁₂ hC₂₃⟩

end ProjectiveTwistorEinsteinGerms.Cards
