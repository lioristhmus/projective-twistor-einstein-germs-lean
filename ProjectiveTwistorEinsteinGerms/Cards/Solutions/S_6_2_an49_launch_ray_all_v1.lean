module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_launch_ray_all
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_object_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_holo_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_moser_overlap_atlas_same
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an19_conj_ray_object
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Proof solution for `T_6_2_an49_launch_ray_all` (Supplier #4, Section 6.2)

Self-contained proof of `AN49LaunchRayAll` (`T_6_2_an49_launch_ray_all`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-! ### Private helpers from `AN16Relabel` -/

private def s_an16Sg (k : ℤ) (a : Bool) : ℂ := if a then 1 else (-1 : ℂ) ^ k

private theorem s_an16Sg_ne (k : ℤ) (a : Bool) : s_an16Sg k a ≠ 0 := by
  cases a
  · exact zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  · exact one_ne_zero

private theorem s_an16Sg_zero (a : Bool) : s_an16Sg 0 a = 1 := by
  cases a
  · exact zpow_zero _
  · rfl

private def s_an16L : (MPt × (ℂ × ℂ)) ≃L[ℂ] (MPt × (ℂ × ℂ)) :=
  (ContinuousLinearEquiv.refl ℂ MPt).prodCongr (ContinuousLinearEquiv.neg ℂ)

private def s_an16N : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := ContinuousLinearEquiv.neg ℂ

private theorem s_an16_coef1 (k : ℤ) {z : ℂ} (hz : z ≠ 0) (c : ℂ) :
    s_an16Sg k false * c = z ^ k * (s_an16Sg k true * c) * (-z⁻¹) ^ k := by
  have hz' : z ^ k ≠ 0 := zpow_ne_zero _ hz
  have e : (-z⁻¹) ^ k = (-1) ^ k * (z ^ k)⁻¹ := by
    rw [← inv_zpow, ← mul_zpow, neg_one_mul]
  rw [e]
  show (-1) ^ k * c = z ^ k * (1 * c) * ((-1) ^ k * (z ^ k)⁻¹)
  calc (-1 : ℂ) ^ k * c = (-1) ^ k * c * (z ^ k * (z ^ k)⁻¹) := by
        rw [mul_inv_cancel₀ hz', mul_one]
    _ = z ^ k * (1 * c) * ((-1) ^ k * (z ^ k)⁻¹) := by ring

private theorem s_an16_coef2 (l : ℤ) {z : ℂ} (hz : z ≠ 0) (c : ℂ) :
    c * s_an16Sg l false = z ^ l * (c * s_an16Sg l true) * (-z⁻¹) ^ l := by
  have hz' : z ^ l ≠ 0 := zpow_ne_zero _ hz
  have e : (-z⁻¹) ^ l = (-1) ^ l * (z ^ l)⁻¹ := by
    rw [← inv_zpow, ← mul_zpow, neg_one_mul]
  rw [e]
  show c * (-1) ^ l = z ^ l * (c * 1) * ((-1) ^ l * (z ^ l)⁻¹)
  calc c * (-1 : ℂ) ^ l = c * (-1) ^ l * (z ^ l * (z ^ l)⁻¹) := by
        rw [mul_inv_cancel₀ hz', mul_one]
    _ = z ^ l * (c * 1) * ((-1) ^ l * (z ^ l)⁻¹) := by ring

private theorem s_an16_inv_neg_inv (z : ℂ) : (-z⁻¹)⁻¹ = -z := by
  rw [inv_neg, inv_inv]

private theorem s_an16_flip_vecSection {ι : Type} {n r : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {G : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ}
    {σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)} {k l : ℤ}
    {s : Bool → Bool → ℂ × ℂ → ι → (Fin r → ℂ)} (hs : IsSkyVecSection O φ G σ k l s) :
    IsSkyVecSection O φ G (fun a b z => σ (!a) (!b) (-z)) k l
      (fun a b z i => (s_an16Sg k a * s_an16Sg l b) • s (!a) (!b) (-z) i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨fun a b i => ?_, fun a b z i j hi hj => ?_, fun b z i hz hi hj => ?_,
    fun a z i hz hi hj => ?_⟩
  · have hc : DifferentiableOn ℂ (fun z => s (!a) (!b) (-z) i)
        {z | AtlasInChart O (σ (!a) (!b) (-z)) i} :=
      (h1 (!a) (!b) i).comp s_an16N.differentiableOn (fun z hz => hz)
    exact DifferentiableOn.const_smul hc (s_an16Sg k a * s_an16Sg l b)
  · show (s_an16Sg k a * s_an16Sg l b) • s (!a) (!b) (-z) j =
      (G i j (atlasCoord φ (σ (!a) (!b) (-z)) i)).mulVec
        ((s_an16Sg k a * s_an16Sg l b) • s (!a) (!b) (-z) i)
    rw [h2 (!a) (!b) (-z) i j hi hj, Matrix.mulVec_smul]
  · have hi' : AtlasInChart O (σ true (!b) ((-z.1⁻¹)⁻¹, -z.2)) i := by
      rw [s_an16_inv_neg_inv]
      exact hi
    have key := h3 (!b) (-z.1⁻¹, -z.2) i (neg_ne_zero.mpr (inv_ne_zero hz)) hj hi'
    rw [s_an16_inv_neg_inv] at key
    show (s_an16Sg k false * s_an16Sg l b) • s true (!b) (-z.1, -z.2) i =
      z.1 ^ k • ((s_an16Sg k true * s_an16Sg l b) • s false (!b) (-z.1⁻¹, -z.2) i)
    rw [key, smul_smul, smul_smul, s_an16_coef1 k hz (s_an16Sg l b)]
  · have hi' : AtlasInChart O (σ (!a) true (-z.1, (-z.2⁻¹)⁻¹)) i := by
      rw [s_an16_inv_neg_inv]
      exact hi
    have key := h4 (!a) (-z.1, -z.2⁻¹) i (neg_ne_zero.mpr (inv_ne_zero hz)) hj hi'
    rw [s_an16_inv_neg_inv] at key
    show (s_an16Sg k a * s_an16Sg l false) • s (!a) true (-z.1, -z.2) i =
      z.2 ^ l • ((s_an16Sg k a * s_an16Sg l true) • s (!a) false (-z.1, -z.2⁻¹) i)
    rw [key, smul_smul, smul_smul, s_an16_coef2 l hz (s_an16Sg k a)]

private theorem s_an16_flip_lineSection {ι : Type} {n : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {lam : ι → ι → (Fin n → ℂ) → ℂ}
    {σ : Bool → Bool → ℂ × ℂ → ι × (Fin n → ℂ)} {k l : ℤ}
    {s : Bool → Bool → ℂ × ℂ → ι → ℂ} (hs : IsSkyLineSection O φ lam σ k l s) :
    IsSkyLineSection O φ lam (fun a b z => σ (!a) (!b) (-z)) k l
      (fun a b z i => s_an16Sg k a * s_an16Sg l b * s (!a) (!b) (-z) i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨fun a b i => ?_, fun a b z i j hi hj => ?_, fun b z i hz hi hj => ?_,
    fun a z i hz hi hj => ?_⟩
  · have hc : DifferentiableOn ℂ (fun z => s (!a) (!b) (-z) i)
        {z | AtlasInChart O (σ (!a) (!b) (-z)) i} :=
      (h1 (!a) (!b) i).comp s_an16N.differentiableOn (fun z hz => hz)
    exact DifferentiableOn.const_mul hc (s_an16Sg k a * s_an16Sg l b)
  · show s_an16Sg k a * s_an16Sg l b * s (!a) (!b) (-z) j =
      lam i j (atlasCoord φ (σ (!a) (!b) (-z)) i) *
        (s_an16Sg k a * s_an16Sg l b * s (!a) (!b) (-z) i)
    rw [h2 (!a) (!b) (-z) i j hi hj]
    ring
  · have hi' : AtlasInChart O (σ true (!b) ((-z.1⁻¹)⁻¹, -z.2)) i := by
      rw [s_an16_inv_neg_inv]
      exact hi
    have key := h3 (!b) (-z.1⁻¹, -z.2) i (neg_ne_zero.mpr (inv_ne_zero hz)) hj hi'
    rw [s_an16_inv_neg_inv] at key
    show s_an16Sg k false * s_an16Sg l b * s true (!b) (-z.1, -z.2) i =
      z.1 ^ k * (s_an16Sg k true * s_an16Sg l b * s false (!b) (-z.1⁻¹, -z.2) i)
    rw [key, s_an16_coef1 k hz (s_an16Sg l b)]
    ring
  · have hi' : AtlasInChart O (σ (!a) true (-z.1, (-z.2⁻¹)⁻¹)) i := by
      rw [s_an16_inv_neg_inv]
      exact hi
    have key := h4 (!a) (-z.1, -z.2⁻¹) i (neg_ne_zero.mpr (inv_ne_zero hz)) hj hi'
    rw [s_an16_inv_neg_inv] at key
    show s_an16Sg k a * s_an16Sg l false * s (!a) true (-z.1, -z.2) i =
      z.2 ^ l * (s_an16Sg k a * s_an16Sg l true * s (!a) false (-z.1, -z.2⁻¹) i)
    rw [key, s_an16_coef2 l hz (s_an16Sg k a)]
    ring

private theorem s_an16_p1Same {a a' : Bool} {z z' : ℂ} (h : P1Same a z a' z') :
    P1Same (!a) (-z) (!a') (-z') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨ha, hz, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨fun h => ha (by simpa using congrArg (fun t => !t) h), neg_ne_zero.mpr hz, ?_⟩
    rw [inv_neg]

private theorem s_an16_p1p1Same {a b a' b' : Bool} {z z' : ℂ × ℂ} (h : P1P1Same a b z a' b' z') :
    P1P1Same (!a) (!b) (-z) (!a') (!b') (-z') :=
  ⟨s_an16_p1Same h.1, s_an16_p1Same h.2⟩

private theorem s_an16_p1p1Same_back {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same (!a) (!b) (-z) (!a') (!b') (-z')) : P1P1Same a b z a' b' z' := by
  have h2 := s_an16_p1p1Same h
  simpa only [Bool.not_not, neg_neg] using h2

private theorem s_an16_fderiv_N {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (g : ℂ × ℂ → E)
    (z w : ℂ × ℂ) : fderiv ℂ (fun z' => g (-z')) z w = fderiv ℂ g (-z) (-w) := by
  have h := s_an16N.comp_right_fderiv (f := g) (x := z)
  have e : (fun z' => g (-z')) = g ∘ s_an16N := rfl
  rw [e, h]
  rfl

private theorem s_an16_fderiv_L {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : MPt × (ℂ × ℂ) → E) (p q : MPt × (ℂ × ℂ)) :
    fderiv ℂ (fun y : MPt × (ℂ × ℂ) => g (y.1, -y.2)) p q = fderiv ℂ g (p.1, -p.2) (q.1, -q.2) := by
  have h := s_an16L.comp_right_fderiv (f := g) (x := p)
  have e : (fun y : MPt × (ℂ × ℂ) => g (y.1, -y.2)) = g ∘ s_an16L := rfl
  rw [e, h]
  rfl

private theorem s_an16_differentiableAt_L {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : MPt × (ℂ × ℂ) → E} {p : MPt × (ℂ × ℂ)} (h : DifferentiableAt ℂ g (p.1, -p.2)) :
    DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => g (y.1, -y.2)) p :=
  (s_an16L.comp_right_differentiableAt_iff (f := g) (x := p)).2 h

private theorem s_an16_flip_skyAt {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)}
    {c : ι → ι → (Fin 5 → ℂ) → ℂ} {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {x : MPt}
    (h : IsSkyAt O φ α c Q x) : IsSkyAt O φ α c (an16Flip Q) x := by
  obtain ⟨h1, h2, h3, ⟨s, hs, hsz⟩, h5, h6, h7⟩ := h
  refine ⟨fun a b z a' b' z' hp => h1 (!a) (!b) (-z) (!a') (!b') (-z') (s_an16_p1p1Same hp),
    ⟨fun a b z a' b' z' hp =>
    s_an16_p1p1Same_back (h2.1 (!a) (!b) (-z) (!a') (!b') (-z') hp), fun a b z j hj => ?_⟩, fun a b z j hj w => ?_,
    ⟨_, s_an16_flip_lineSection hs, fun a b z i hi => mul_ne_zero
      (mul_ne_zero (s_an16Sg_ne _ _) (s_an16Sg_ne _ _)) (hsz _ _ _ _ hi)⟩, fun v hv => ?_,
    fun s' hs' => ?_, fun a b z j hj => ?_⟩
  · have hinj := h2.2 (!a) (!b) (-z) j hj
    have e : fderiv ℂ (fun z' => atlasCoord φ (an16Flip Q x a b z') j) z =
        (fderiv ℂ (fun z' => atlasCoord φ (Q x (!a) (!b) z') j) (-z)).comp
          (s_an16N : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :=
      s_an16N.comp_right_fderiv (f := fun z' => atlasCoord φ (Q x (!a) (!b) z') j) (x := z)
    rw [e]
    exact hinj.comp s_an16N.injective
  · show α j (atlasCoord φ (Q x (!a) (!b) (-z)) j)
      (fderiv ℂ (fun z' => atlasCoord φ (Q x (!a) (!b) (-z')) j) z w) = 0
    rw [s_an16_fderiv_N (fun z' => atlasCoord φ (Q x (!a) (!b) z') j) z w]
    exact h3 (!a) (!b) (-z) j hj (-w)
  · apply h5
    intro a b z j hj
    have hj' : AtlasInChart O (an16Flip Q x (!a) (!b) (-z)) j := by
      simp only [an16Flip, Bool.not_not, neg_neg]
      exact hj
    have h0 := hv (!a) (!b) (-z) j hj'
    simpa only [skyKod, an16Flip, Bool.not_not, neg_neg] using h0
  · have hs2 := s_an16_flip_lineSection hs'
    have hσ : (fun a b z => an16Flip Q x (!a) (!b) (-z)) = Q x := by
      funext a b z
      simp only [an16Flip, Bool.not_not, neg_neg]
    rw [hσ] at hs2
    obtain ⟨v, hv⟩ := h6 _ hs2
    refine ⟨v, fun a b z j hj => ?_⟩
    have h0 := hv (!a) (!b) (-z) j hj
    simp only [s_an16Sg_zero, one_mul, Bool.not_not, neg_neg] at h0
    exact h0
  · intro w
    obtain ⟨u, hu⟩ := h7 (!a) (!b) (-z) j hj w
    refine ⟨(u.1, -u.2), ?_⟩
    have e := s_an16_fderiv_L (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 (!a) (!b) y.2) j)
      (x, z) (u.1, -u.2)
    simp only [neg_neg] at e
    exact e.trans hu

private theorem s_an16_atlasHolAt_L {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {f : MPt × (ℂ × ℂ) → ι × (Fin 5 → ℂ)}
    {p : MPt × (ℂ × ℂ)} {j : ι} (h : IsAtlasHolAt O φ f (p.1, -p.2) j) :
    IsAtlasHolAt O φ (fun y : MPt × (ℂ × ℂ) => f (y.1, -y.2)) p j := by
  refine ⟨?_, s_an16_differentiableAt_L h.2⟩
  have ht : Tendsto s_an16L (𝓝 p) (𝓝 (p.1, -p.2)) := s_an16L.continuous.tendsto p
  exact ht.eventually h.1

private theorem s_an16_flip_rayObject {ι : Type} (Λ : ℂ) (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (h : IsRayObject Λ U O φ α c Q G H I Y T) :
    IsRayObject Λ U O φ α c (an16Flip Q) G H I Y T := by
  obtain ⟨⟨⟨atlas, cont, ⟨W, hW, fam⟩, skyEv⟩, bundle, quad, sect, line, vI, vals,
    ⟨E, hEs, hEi⟩, tEv⟩, ⟨Ef, A, ιI, ξ, Hm, frEv, metric⟩, K1, K2⟩ := h
  refine ⟨⟨⟨atlas, cont, ⟨W, hW, fun a b y hy => ?_⟩, skyEv.mono fun x hx => s_an16_flip_skyAt hx⟩,
    bundle, quad, sect, line, vI, vals, ⟨fun k a b z i => E k (!a) (!b) (-z) i, fun k => ?_,
      fun a b z i hi => hEi (!a) (!b) (-z) i hi⟩, tEv.mono fun x hx => ?_⟩,
    ⟨fun x k a b z i => Ef x k (!a) (!b) (-z) i, A, ιI, ξ, Hm, frEv.mono fun x hx => ?_, metric⟩,
    fun b z₂ => ?_, fun a z₁ => ?_⟩
  · obtain ⟨j, hj⟩ := fam (!a) (!b) (y.1, -y.2) ⟨hy.1, Set.mem_univ _⟩
    exact ⟨j, s_an16_atlasHolAt_L (f := fun y : MPt × (ℂ × ℂ) => Q y.1 (!a) (!b) y.2) hj⟩
  · have h0 := s_an16_flip_vecSection (hEs k)
    have e : (fun a b z i => (s_an16Sg 0 a * s_an16Sg 0 b) • E k (!a) (!b) (-z) i) =
        fun a b z i => E k (!a) (!b) (-z) i := by
      funext a b z i
      rw [s_an16Sg_zero, s_an16Sg_zero, one_mul, one_smul]
    rw [e] at h0
    exact h0
  · obtain ⟨t, ht, htz, htT⟩ := hx
    refine ⟨fun a b z i => (s_an16Sg 1 a * s_an16Sg 1 b) • t (!a) (!b) (-z) i,
      s_an16_flip_vecSection ht, fun a b z i hi => smul_ne_zero
        (mul_ne_zero (s_an16Sg_ne _ _) (s_an16Sg_ne _ _)) (htz _ _ _ _ hi), fun a b z i hi => ?_⟩
    obtain ⟨u, hu⟩ := htT (!a) (!b) (-z) i hi
    refine ⟨(s_an16Sg 1 a * s_an16Sg 1 b) * u, ?_⟩
    show (s_an16Sg 1 a * s_an16Sg 1 b) • t (!a) (!b) (-z) i =
      ((s_an16Sg 1 a * s_an16Sg 1 b) * u) • T i (atlasCoord φ (Q x (!a) (!b) (-z)) i)
    rw [hu, smul_smul]
  · obtain ⟨⟨hsec, hξ, hA, hpt⟩, hreg⟩ := hx
    refine ⟨⟨fun k => ?_, hξ, hA, fun a b z i hi => ?_⟩, hreg⟩
    · have h0 := s_an16_flip_vecSection (hsec k)
      have e : (fun a b z i => (s_an16Sg 0 a * s_an16Sg 0 b) • Ef x k (!a) (!b) (-z) i) =
          fun a b z i => Ef x k (!a) (!b) (-z) i := by
        funext a b z i
        rw [s_an16Sg_zero, s_an16Sg_zero, one_mul, one_smul]
      rw [e] at h0
      exact h0
    · obtain ⟨li, hd, hI, hY, hH, hder⟩ := hpt (!a) (!b) (-z) i hi
      refine ⟨li, fun k => s_an16_differentiableAt_L
        (g := fun y : MPt × (ℂ × ℂ) => Ef y.1 k (!a) (!b) y.2 i) (hd k), hI, hY, hH,
        fun v w hvw k => ?_⟩
      have e1 := s_an16_fderiv_L (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 (!a) (!b) y.2) i)
        (x, z) (v, w)
      have e2 := s_an16_fderiv_L (fun y : MPt × (ℂ × ℂ) => Ef y.1 k (!a) (!b) y.2 i) (x, z) (v, w)
      have hvw' : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 (!a) (!b) y.2) i)
          (x, -z) (v, -w) = 0 := e1.symm.trans hvw
      exact e2.trans (hder v (-w) hvw' k)
  · obtain ⟨π, hπ, hK⟩ := K1 (!b) (-z₂)
    exact ⟨π, hπ, fun a z₁ j hj => hK (!a) (-z₁) j hj⟩
  · obtain ⟨lam, hlam, hK⟩ := K2 (!a) (-z₁)
    exact ⟨lam, hlam, fun b z₂ j hj => hK (!b) (-z₂) j hj⟩

private theorem s_an16_flipRay_rayObjectT {ι : Type} (Λ : ℂ) (S : RayTuple ι)
    (h : IsRayObjectT Λ S) : IsRayObjectT Λ (an16FlipRay S) := by
  obtain ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩ := S
  exact s_an16_flip_rayObject Λ U O φ α c Q G H I Y T h

/-! ### Private helpers from `AN16RayComparison` and `AN16PulledTractor` -/

private theorem s_an16_localRight {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (F J : E → E) (a : E)
    (af : AnalyticAt ℂ F a) (aj : AnalyticAt ℂ J (F a))
    (left : ∀ᶠ x in 𝓝 a, J (F x) = x) :
    ∀ᶠ y in 𝓝 (F a), F (J y) = y := by
  have d := (aj.differentiableAt.hasFDerivAt.comp a af.differentiableAt.hasFDerivAt)
  have h : HasFDerivAt (id : E → E) ((fderiv ℂ J (F a)).comp (fderiv ℂ F a)) a :=
    d.congr_of_eventuallyEq (left.mono fun x hx => hx.symm)
  have e := h.unique (hasFDerivAt_id a)
  have inj : Function.Injective (fderiv ℂ F a) := by
    intro x y eq
    have l (v : E) : fderiv ℂ J (F a) (fderiv ℂ F a v) = v :=
      congrArg (fun L : E →L[ℂ] E => L v) e
    exact (l x).symm.trans ((congrArg (fderiv ℂ J (F a)) eq).trans (l y))
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℂ F a).toLinearMap) rfl).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ F a) (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj)
  have strict : HasStrictFDerivAt F (L : E →L[ℂ] E) a := af.hasStrictFDerivAt
  rw [← strict.map_nhds_eq_of_equiv]
  exact left.mono fun x hx => congrArg F hx

private theorem s_an16_imageOpen (V : Set P9Pt) (M J : P9Pt → P9Pt) (hV : IsOpen V)
    (forward : ∀ x ∈ V, AnalyticAt ℂ M x) (inverse : ∀ x ∈ V, AnalyticAt ℂ J (M x))
    (left : ∀ x ∈ V, J (M x) = x) : IsOpen (M '' V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have l : ∀ᶠ y in 𝓝 x, J (M y) = y :=
    Filter.mem_of_superset (hV.mem_nhds hx) (fun y hy => left y hy)
  have r := s_an16_localRight M J x (forward x hx) (inverse x hx) l
  have mem : J (M x) ∈ V := (left x hx).symm ▸ hx
  filter_upwards [r, (inverse x hx).continuousAt (hV.mem_nhds mem)] with y eq hy
  exact ⟨J y, hy, eq⟩

private theorem s_an16_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (h : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  obtain ⟨hp, he⟩ := hpq
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem s_an16_overlap_move {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (h : IsHoloAtlas n U O φ) {i j l : ι} {x : Fin n → ℂ} (hij : x ∈ O i j) (hil : x ∈ O i l) :
    φ i j x ∈ O j l := by
  have hy : φ i j x ∈ O j i := h.2.2.2.2.1 i j hij
  have hback : φ j i (φ i j x) = x := h.2.2.2.2.2.1 i j x hij
  have hx : φ j i (φ i j x) ∈ O i l := by
    rw [hback]
    exact hil
  exact (h.2.2.2.2.2.2.1 j i l (φ i j x) hy hx).1

private theorem s_an16_scale_ne {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {c : ι → ι → (Fin n → ℂ) → ℂ} (hA : IsHoloAtlas n U O φ) (hc : IsHoloLineBundle U O φ c)
    {i j : ι} {x : Fin n → ℂ} (hx : x ∈ O i j) : c i j x ≠ 0 := by
  intro h0
  have hcyc := hc.2.2 i j i x hx (hA.2.2.2.2.1 i j hx)
  rw [hc.2.1 i x ((hA.2.1 i j).2 hx), h0, mul_zero] at hcyc
  exact zero_ne_one hcyc

private theorem s_an16_rayComparison (hmoser : T_6_2_moser_overlap_atlas_same)
    (Λ : ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (U₀ : K5Chart → Set P9Pt) (O₀ : K5Chart → K5Chart → Set P9Pt)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt) (α₀ : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ))
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (G₀ : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H₀ : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I₀ X₀ T₀ : K5Chart → P9Pt → (Fin 6 → ℂ))
    (α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)) (c : K5Chart → K5Chart → P9Pt → ℂ)
    (data : IsRayData Λ U₀ O₀ φ₀ α₀ c₀ Q₀ G₀ H₀ I₀ X₀ T₀)
    (hpos : 0 < D.pointRadius) (hopen : ∀ i, IsOpen (D.chart i))
    (atlasN : IsHoloAtlas 5 D.chart (launchConjugateOverlap Y D.chart O₀ φ₀)
      (launchConjugateTransition Y φ₀))
    (into : ∀ i, MapsTo (storedMoser Y i false) (D.chart i) (U₀ i))
    (left : ∀ i, ∀ z ∈ D.chart i, storedMoser Y i true (storedMoser Y i false z) = z)
    (dM : ∀ i, ∀ z ∈ D.chart i, DifferentiableAt ℂ (storedMoser Y i false) z)
    (dJ : ∀ i, ∀ z ∈ D.chart i,
      DifferentiableAt ℂ (storedMoser Y i true) (storedMoser Y i false z))
    (imgOpen : ∀ i, IsOpen (storedMoser Y i false '' D.chart i))
    (contact : ∀ i, ∀ z ∈ D.chart i, ∃ m : ℂ, m ≠ 0 ∧ ∀ v,
      α₀ i (storedMoser Y i false z) (fderiv ℂ (storedMoser Y i false) z v) = m * α i z v)
    (push : IsPushedForwardSkies D Y (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀)
      (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀, launchConjugateTransition Y φ₀, α, c,
        launchPulledSky Y Q₀, fun i j z => G₀ i j (storedMoser Y i false z),
        fun i z => H₀ i (storedMoser Y i false z), fun i z => I₀ i (storedMoser Y i false z),
        fun i z => X₀ i (storedMoser Y i false z), fun i z => T₀ i (storedMoser Y i false z)))
    (ψan : AnalyticAt ℂ (storedEval Y true) 0) (ψ0 : storedEval Y true 0 = 0)
    (ψd : HasFDerivAt (storedEval Y true) (ContinuousLinearMap.id ℂ MPt) 0) :
    IsRayComparisonT
      (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀, launchConjugateTransition Y φ₀, α, c,
        launchPulledSky Y Q₀, fun i j z => G₀ i j (storedMoser Y i false z),
        fun i z => H₀ i (storedMoser Y i false z), fun i z => I₀ i (storedMoser Y i false z),
        fun i z => X₀ i (storedMoser Y i false z), fun i z => T₀ i (storedMoser Y i false z))
      (U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, X₀, T₀) (an49Comparison D Y G₀) ∧
    (RayHom.base (an49Comparison D Y G₀)) =ᶠ[𝓝 (0 : MPt)] storedEval Y true := by
  have hsameIff : ∀ (v w : K5Chart × P9Pt), v.2 ∈ D.chart v.1 → w.2 ∈ D.chart w.1 →
      (AtlasSame (launchConjugateOverlap Y D.chart O₀ φ₀) (launchConjugateTransition Y φ₀) v w ↔
        AtlasSame O₀ φ₀ (v.1, storedMoser Y v.1 false v.2) (w.1, storedMoser Y w.1 false w.2)) :=
    fun v w hv hw =>
      hmoser K5Chart D.chart O₀ φ₀ (fun i => storedMoser Y i false) (fun i => storedMoser Y i true)
        left v w hv hw
  refine ⟨?_, Filter.EventuallyEq.rfl⟩
  obtain ⟨sky, bundle, quad, sect, line, _⟩ := data
  have atlas0 : IsHoloAtlas 5 U₀ O₀ φ₀ := sky.1
  have cont0 : IsHoloContact U₀ O₀ φ₀ α₀ c₀ := sky.2.1
  unfold IsRayComparisonT IsRayComparison an49Comparison
  refine ⟨ψan, ψ0, ψd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => ⟨hopen i, subset_rfl⟩, ?_⟩
    rintro p ⟨a, b, u, rfl⟩
    obtain ⟨j, z, hz, _, _, hs⟩ := push 0 (Metric.mem_ball_self hpos) a b u
    exact ⟨(j, z), hs, hz⟩
  · refine ⟨fun i => ⟨imgOpen i, ?_⟩, ?_⟩
    · rintro w ⟨z, hz, rfl⟩
      exact into i hz
    · rintro q ⟨a, b, ⟨u₁, u₂⟩, rfl⟩
      obtain ⟨j, z, hz, hin, hcoord, _⟩ :=
        push 0 (Metric.mem_ball_self hpos) (!a) (!b) (-u₁, -u₂)
      simp only [ψ0, Bool.not_not, neg_neg] at hin hcoord
      exact ⟨(j, storedMoser Y j false z), ⟨hin, hcoord⟩, z, hz, rfl⟩
  · refine ⟨fun p q hp hq hpq => (hsameIff p q hp hq).1 hpq, fun p hp => ?_⟩
    refine ⟨p.1, ?_, ?_⟩
    · filter_upwards [(hopen p.1).mem_nhds hp] with x hx
      show storedMoser Y p.1 false x ∈ O₀ p.1 p.1
      rw [(atlas0.2.2.1 p.1).1]
      exact into p.1 hx
    · refine (dM p.1 p.2 hp).congr_of_eventuallyEq ?_
      filter_upwards [(hopen p.1).mem_nhds hp] with x hx
      exact (atlas0.2.2.1 p.1).2 _ (into p.1 hx)
  · refine ⟨fun p q hp hq hpq => ?_, fun p hp => ?_⟩
    · obtain ⟨z, hz, hpz⟩ := hp
      obtain ⟨z', hz', hqz⟩ := hq
      have e1 : storedMoser Y p.1 true p.2 = z := by
        rw [← hpz]
        exact left p.1 z hz
      have e2 : storedMoser Y q.1 true q.2 = z' := by
        rw [← hqz]
        exact left q.1 z' hz'
      show AtlasSame (launchConjugateOverlap Y D.chart O₀ φ₀) (launchConjugateTransition Y φ₀)
        (p.1, storedMoser Y p.1 true p.2) (q.1, storedMoser Y q.1 true q.2)
      rw [e1, e2]
      refine (hsameIff (p.1, z) (q.1, z') hz hz').2 ?_
      show AtlasSame O₀ φ₀ (p.1, storedMoser Y p.1 false z) (q.1, storedMoser Y q.1 false z')
      rw [hpz, hqz]
      exact hpq
    · obtain ⟨z, hz, hpz⟩ := hp
      have dJp : DifferentiableAt ℂ (storedMoser Y p.1 true) p.2 := by
        rw [← hpz]
        exact dJ p.1 z hz
      have hJp : storedMoser Y p.1 true p.2 ∈ D.chart p.1 := by
        rw [← hpz, left p.1 z hz]
        exact hz
      have hev : ∀ᶠ x in 𝓝 p.2, storedMoser Y p.1 true x ∈ D.chart p.1 :=
        dJp.continuousAt.preimage_mem_nhds ((hopen p.1).mem_nhds hJp)
      refine ⟨p.1, ?_, ?_⟩
      · filter_upwards [hev] with x hx
        have hU : storedMoser Y p.1 false (storedMoser Y p.1 true x) ∈ U₀ p.1 := into p.1 hx
        have hid := (atlas0.2.2.1 p.1).2 _ hU
        show storedMoser Y p.1 true x ∈ D.chart p.1 ∧
          storedMoser Y p.1 false (storedMoser Y p.1 true x) ∈ O₀ p.1 p.1 ∧
          φ₀ p.1 p.1 (storedMoser Y p.1 false (storedMoser Y p.1 true x)) ∈
            storedMoser Y p.1 false '' D.chart p.1
        refine ⟨hx, ?_, storedMoser Y p.1 true x, hx, hid.symm⟩
        rw [(atlas0.2.2.1 p.1).1]
        exact hU
      · refine dJp.congr_of_eventuallyEq ?_
        filter_upwards [hev] with x hx
        show storedMoser Y p.1 true
            (φ₀ p.1 p.1 (storedMoser Y p.1 false (storedMoser Y p.1 true x))) =
          storedMoser Y p.1 true x
        rw [(atlas0.2.2.1 p.1).2 _ (into p.1 hx), left p.1 _ hx]
  · rintro p q ⟨p₀, hpp, hp₀, hq⟩
    refine ⟨(p₀.1, storedMoser Y p₀.1 false p₀.2), s_an16_atlasSame_symm atlas0 hq,
      ⟨p₀.2, hp₀, rfl⟩, ?_⟩
    show AtlasSame (launchConjugateOverlap Y D.chart O₀ φ₀) (launchConjugateTransition Y φ₀)
      (p₀.1, storedMoser Y p₀.1 true (storedMoser Y p₀.1 false p₀.2)) p
    rw [left p₀.1 p₀.2 hp₀]
    exact s_an16_atlasSame_symm atlasN hpp
  · rintro p q ⟨q₀, hqq, ⟨z, hz, hqz⟩, hp⟩
    refine ⟨(q₀.1, z), ?_, hz, ?_⟩
    · have e : storedMoser Y q₀.1 true q₀.2 = z := by
        rw [← hqz]
        exact left q₀.1 z hz
      have hp' : AtlasSame (launchConjugateOverlap Y D.chart O₀ φ₀)
          (launchConjugateTransition Y φ₀) (q₀.1, storedMoser Y q₀.1 true q₀.2) p := hp
      rw [e] at hp'
      exact s_an16_atlasSame_symm atlasN hp'
    · show AtlasSame O₀ φ₀ (q₀.1, storedMoser Y q₀.1 false z) q
      rw [hqz]
      exact s_an16_atlasSame_symm atlas0 hqq
  · intro i y j hy hj
    obtain ⟨m, hm, hα⟩ := contact i y hy
    have hx : storedMoser Y i false y ∈ O₀ i j := hj
    have hφd : DifferentiableAt ℂ (φ₀ i j) (storedMoser Y i false y) :=
      (atlas0.2.2.2.1 i j).differentiableAt ((atlas0.2.1 i j).1.mem_nhds hx)
    refine ⟨c₀ i j (storedMoser Y i false y) * m,
      mul_ne_zero (s_an16_scale_ne atlas0 cont0.1 hx) hm, fun w => ?_⟩
    have hcomp : fderiv ℂ (fun y' => φ₀ i j (storedMoser Y i false y')) y =
        (fderiv ℂ (φ₀ i j) (storedMoser Y i false y)).comp
          (fderiv ℂ (storedMoser Y i false) y) :=
      fderiv_comp y hφd (dM i y hy)
    show α₀ j (φ₀ i j (storedMoser Y i false y))
        (fderiv ℂ (fun y' => φ₀ i j (storedMoser Y i false y')) y w) =
      c₀ i j (storedMoser Y i false y) * m * α i y w
    rw [hcomp, ContinuousLinearMap.comp_apply, cont0.2.2.2.2 i j _ hx, hα, mul_assoc]
  · filter_upwards [Metric.ball_mem_nhds (0 : MPt) hpos] with x hx
    refine ⟨fun a u => (!a, -u), fun b u => (!b, -u), fun a b u => ?_⟩
    obtain ⟨j, z, hz, hin, hcoord, hs⟩ := push x hx a b u
    have hold : AtlasSame O₀ φ₀ (Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2))
        (j, storedMoser Y j false z) := ⟨hin, hcoord⟩
    exact ⟨(j, z), hs, hz, s_an16_atlasSame_symm atlas0 hold⟩
  · intro i j a b
    have hM : DifferentiableOn ℂ (storedMoser Y i false)
        {y | y ∈ D.chart i ∧ storedMoser Y i false y ∈ O₀ i j} :=
      fun y hy => (dM i y hy.1).differentiableWithinAt
    exact (bundle.1 i j a b).comp hM (fun y hy => hy.2)
  · intro i i₂ j j₂ y y₂ hy hy₂ hsame hj hj₂
    have hphys := (hsameIff (i, y) (i₂, y₂) hy hy₂).1 hsame
    have hx2 : storedMoser Y i false y ∈ O₀ i i₂ := hphys.1
    have hxe : φ₀ i i₂ (storedMoser Y i false y) = storedMoser Y i₂ false y₂ := hphys.2
    have hxj : storedMoser Y i false y ∈ O₀ i j := hj
    have hyj2 : storedMoser Y i₂ false y₂ ∈ O₀ i₂ j₂ := hj₂
    rw [← hxe] at hyj2
    have hxj2 : storedMoser Y i false y ∈ O₀ i j₂ :=
      (atlas0.2.2.2.2.2.2.1 i i₂ j₂ _ hx2 hyj2).1
    have hφj : φ₀ i j (storedMoser Y i false y) ∈ O₀ j j₂ := s_an16_overlap_move atlas0 hxj hxj2
    show G₀ i₂ j₂ (storedMoser Y i₂ false y₂) * G₀ i i₂ (storedMoser Y i false y) =
      G₀ j j₂ (φ₀ i j (storedMoser Y i false y)) * G₀ i j (storedMoser Y i false y)
    rw [← hxe, bundle.2.2 i i₂ j₂ _ hx2 hyj2, bundle.2.2 i j j₂ _ hxj hφj]
  · intro i j y _ hj
    have hx : storedMoser Y i false y ∈ O₀ i j := hj
    have hU : storedMoser Y i false y ∈ U₀ i := (atlas0.2.1 i j).2 hx
    have hUj : φ₀ i j (storedMoser Y i false y) ∈ U₀ j :=
      (atlas0.2.1 j i).2 (atlas0.2.2.2.2.1 i j hx)
    have hH := quad.2.2 i j _ hx
    obtain ⟨a, e, he, hT, hY⟩ := line.2.2 i j _ hx
    refine ⟨hH, ?_, (sect.2 i j _ hx hU hUj).symm, ⟨e, he, hT⟩, ⟨a, hY⟩⟩
    intro h0
    have hdet := congrArg Matrix.det hH
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
    exact (quad.2.1 i _ hU).2 hdet.symm

/-! ### Private helpers from `AN19LaunchRayObject` -/

private theorem s_lra_imgLeft {ι : Type} {U V : ι → Set (Fin 5 → ℂ)}
    {M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (C : AN19Conj U V M J) {j : ι} {w : Fin 5 → ℂ}
    (hw : w ∈ M j '' V j) : J j w ∈ V j ∧ M j (J j w) = w := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨(C.left j z hz).symm ▸ hz, congrArg (M j) (C.left j z hz)⟩

private theorem s_lra_cover_of_same {ι : Type} {U V : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (atlas : IsHoloAtlas 5 U O φ) (C : AN19Conj U V M J)
    {p : ι × (Fin 5 → ℂ)} {j : ι} {z : Fin 5 → ℂ} (hin : AtlasInChart O p j)
    (hco : atlasCoord φ p j = M j z)
    (hs : AtlasSame (an19O V O φ M) (an19Phi φ M J) (an19Pt J p) (j, z)) :
    p.2 ∈ M p.1 '' V p.1 := by
  obtain ⟨⟨hV', hMO', hMimg'⟩, he'⟩ := hs
  have hV : J p.1 p.2 ∈ V p.1 := hV'
  have hMO : M p.1 (J p.1 p.2) ∈ O p.1 j := hMO'
  have hMimg : φ p.1 j (M p.1 (J p.1 p.2)) ∈ M j '' V j := hMimg'
  have he : J j (φ p.1 j (M p.1 (J p.1 p.2))) = z := he'
  have h1 : φ p.1 j (M p.1 (J p.1 p.2)) = M j z := by
    rw [← he]
    exact (s_lra_imgLeft C hMimg).2.symm
  have h2 : φ p.1 j (M p.1 (J p.1 p.2)) = φ p.1 j p.2 := h1.trans hco.symm
  have h3 := congrArg (φ j p.1) h2
  rw [atlas.2.2.2.2.2.1 p.1 j _ hMO, atlas.2.2.2.2.2.1 p.1 j _ hin] at h3
  exact ⟨J p.1 p.2, hV, h3⟩

private theorem s_lra_sign_sq (i : K5Chart) :
    generationHilbertFrameSign i * generationHilbertFrameSign i = 1 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

/-- Proof of `T_6_2_an49_launch_ray_all` (`AN49LaunchRayAll`) from
`T_4_3_ray_object_pullback`, `T_5_flat_charts_holo_contact`, `T_6_2_moser_overlap_atlas_same`,
and `T_6_2_an19_conj_ray_object`. -/
theorem S_6_2_an49_launch_ray_all_v1
    (hpb : T_4_3_ray_object_pullback)
    (hflat : T_5_flat_charts_holo_contact)
    (hmoser : T_6_2_moser_overlap_atlas_same)
    (hconj : T_6_2_an19_conj_ray_object) : T_6_2_an49_launch_ray_all := by
  unfold T_5_flat_charts_holo_contact at hflat
  unfold T_6_2_an19_conj_ray_object at hconj
  intro Λ P D Y U₀ O₀ φ₀ α₀ c₀ Q₀ G₀ H₀ I₀ X₀ T₀ hphys moser push anal
  obtain ⟨hpos, hopen, into, forward, inverse, hμd, ψan, ψ0, ψd⟩ := anal
  obtain ⟨flow, field, hM⟩ := moser
  have left : ∀ i, ∀ z ∈ D.chart i, storedMoser Y i true (storedMoser Y i false z) = z :=
    fun i z hz => (hM i z hz).2.2.1
  have C : AN19Conj U₀ D.chart (fun i => storedMoser Y i false) (fun i => storedMoser Y i true) :=
    ⟨hopen, into, forward, inverse, left⟩
  have hobj : IsRayObject Λ U₀ O₀ φ₀ α₀ c₀ Q₀ G₀ H₀ I₀ X₀ T₀ := hphys
  obtain ⟨hdata, -⟩ := hobj
  have hdata' := hdata
  obtain ⟨⟨atlas, -⟩, -⟩ := hdata'
  have hσ0 : ∀ i : K5Chart, generationHilbertFrameSign i ≠ 0 := fun i h0 => by
    have h := s_lra_sign_sq i
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  have hμ : ∀ i, ∀ z ∈ D.chart i,
      Y (.moserMultiplier i false) z * Y (.moserMultiplier i true) z = 1 :=
    fun i z hz => (hM i z hz).2.2.2.2.1
  have hrayObj : IsRayObjectT Λ (an49NormalizedRay D Y O₀ φ₀ c₀ Q₀
      (fun i j z => G₀ i j (storedMoser Y i false z)) (fun i z => H₀ i (storedMoser Y i false z))
      (fun i z => I₀ i (storedMoser Y i false z)) (fun i z => X₀ i (storedMoser Y i false z))
      (fun i z => T₀ i (storedMoser Y i false z))) := by
    have h1 := (hpb Λ K5Chart _ (storedEval Y true) ψan ψ0 ψd hphys).1
    have h2 : IsRayObjectT Λ (U₀, O₀, φ₀, α₀, c₀,
        fun x a b u => Q₀ (storedEval Y true x) (!a) (!b) (-u), G₀, H₀, I₀, X₀, T₀) :=
      s_an16_flipRay_rayObjectT Λ _ h1
    have hm : ∀ i, DifferentiableOn ℂ
        (fun z : P9Pt => generationHilbertFrameSign i * Y (.moserMultiplier i false) z)
          (D.chart i) :=
      fun i => (hμd i).const_mul (generationHilbertFrameSign i)
    have hm0 : ∀ i, ∀ z ∈ D.chart i,
        generationHilbertFrameSign i * Y (.moserMultiplier i false) z ≠ 0 := by
      intro i z hz
      refine mul_ne_zero (hσ0 i) fun h0 => ?_
      have h := hμ i z hz
      rw [h0, zero_mul] at h
      exact zero_ne_one h
    have hα : ∀ i, ∀ z ∈ D.chart i, ∀ v,
        α₀ i (storedMoser Y i false z) (fderiv ℂ (storedMoser Y i false) z v) =
          generationHilbertFrameSign i * Y (.moserMultiplier i false) z * k5AlphaCLM z v := by
      intro i z hz v
      have hαi := (hM i z hz).2.2.2.1 v
      calc α₀ i (storedMoser Y i false z) (fderiv ℂ (storedMoser Y i false) z v)
          = generationHilbertFrameSign i * (generationHilbertFrameSign i *
              α₀ i (storedMoser Y i false z) (fderiv ℂ (storedMoser Y i false) z v)) := by
            rw [← mul_assoc, s_lra_sign_sq i, one_mul]
        _ = generationHilbertFrameSign i * Y (.moserMultiplier i false) z * k5AlphaCLM z v := by
            rw [hαi, mul_assoc]
    have hc' : ∀ i j, ∀ z ∈ an19O D.chart O₀ φ₀ (fun i => storedMoser Y i false) i j,
        an49NormalizedMultiplier Y φ₀ c₀ i j z =
          c₀ i j (storedMoser Y i false z) *
            (generationHilbertFrameSign i * Y (.moserMultiplier i false) z) /
            (generationHilbertFrameSign j * Y (.moserMultiplier j false)
              (an19Phi φ₀ (fun i => storedMoser Y i false) (fun i => storedMoser Y i true) i j z)) := by
      intro i j z hz
      have hT := (s_lra_imgLeft C hz.2.2).1
      have hμj := hμ j _ hT
      have hden := hm0 j _ hT
      have hσj := s_lra_sign_sq j
      show generationHilbertFrameSign j / generationHilbertFrameSign i *
          c₀ i j (storedMoser Y i false z) * Y (.moserMultiplier i false) z *
          Y (.moserMultiplier j true)
            (an19Phi φ₀ (fun i => storedMoser Y i false) (fun i => storedMoser Y i true) i j z) = _
      dsimp only [an19Phi]
      rw [div_eq_mul_inv (generationHilbertFrameSign j),
        inv_eq_of_mul_eq_one_right (s_lra_sign_sq i), eq_div_iff hden]
      linear_combination (generationHilbertFrameSign i * c₀ i j (storedMoser Y i false z) *
          Y (.moserMultiplier i false) z * generationHilbertFrameSign j *
          generationHilbertFrameSign j) * hμj +
        (generationHilbertFrameSign i * c₀ i j (storedMoser Y i false z) *
          Y (.moserMultiplier i false) z) * hσj
    have cover : ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ a b u,
        (Q₀ (storedEval Y true x) (!a) (!b) (-u)).2 ∈
          storedMoser Y (Q₀ (storedEval Y true x) (!a) (!b) (-u)).1 false ''
            D.chart (Q₀ (storedEval Y true x) (!a) (!b) (-u)).1 := by
      intro x hx a b u
      obtain ⟨j, z, -, hin, hco, hs⟩ := push x hx a b u
      exact s_lra_cover_of_same atlas C hin hco hs
    exact hconj.2 Λ h2 C (fun _ z => k5AlphaCLM z) (an49NormalizedMultiplier Y φ₀ c₀)
      (fun i z => generationHilbertFrameSign i * Y (.moserMultiplier i false) z) hm hm0 hα
      (fun i => (hflat.2.1 i).mono (subset_univ _)) (fun i z _ => hflat.2.2.1 i z (mem_univ z))
      (fun i z _ => hflat.2.2.2.1 i z (mem_univ z)) hc' Metric.isOpen_ball
      (Metric.mem_ball_self hpos) cover
  refine ⟨hrayObj, ?_⟩
  have contact : ∀ i, ∀ z ∈ D.chart i, ∃ m : ℂ, m ≠ 0 ∧ ∀ v,
      α₀ i (storedMoser Y i false z) (fderiv ℂ (storedMoser Y i false) z v) =
        m * k5AlphaCLM z v := by
    intro i z hz
    obtain ⟨_, _, _, hαi, hμz, _⟩ := hM i z hz
    refine ⟨generationHilbertFrameSign i * Y (.moserMultiplier i false) z, ?_, fun v => ?_⟩
    · refine mul_ne_zero (hσ0 i) (fun h0 => ?_)
      rw [h0, zero_mul] at hμz
      exact zero_ne_one hμz
    · calc α₀ i (storedMoser Y i false z) (fderiv ℂ (storedMoser Y i false) z v)
          = generationHilbertFrameSign i * (generationHilbertFrameSign i *
              α₀ i (storedMoser Y i false z) (fderiv ℂ (storedMoser Y i false) z v)) := by
            rw [← mul_assoc, s_lra_sign_sq i, one_mul]
        _ = generationHilbertFrameSign i * Y (.moserMultiplier i false) z * k5AlphaCLM z v := by
            rw [hαi v, mul_assoc]
  exact s_an16_rayComparison hmoser Λ D Y U₀ O₀ φ₀ α₀ c₀ Q₀ G₀ H₀ I₀ X₀ T₀
    (fun _ z => k5AlphaCLM z) (an49NormalizedMultiplier Y φ₀ c₀) hdata hpos hopen
    (hconj.1 atlas C) into left
    (fun i z hz => (forward i z hz).differentiableAt)
    (fun i z hz => (inverse i z hz).differentiableAt)
    (fun i => s_an16_imageOpen (D.chart i) (storedMoser Y i false) (storedMoser Y i true)
      (hopen i) (forward i) (inverse i) (left i))
    contact push ψan ψ0 ψd

end ProjectiveTwistorEinsteinGerms.Cards
