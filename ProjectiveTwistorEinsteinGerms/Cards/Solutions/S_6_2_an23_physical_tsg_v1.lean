module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an23_physical_tsg
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an23_physical_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_wronskians
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_screen_tidal_symmetric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_sky_screen_evaluation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Proof of `T_6_2_an23_physical_tsg` (Section 6.2, block AN23)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

private theorem s_tsg_kernel_combination {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e f : Fin 2 → V) (P : V →ₗ[ℂ] (Fin 2 → ℂ)) (X Z : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.det ≠ 0) (hf : ∀ j, P (f j) = fun l => X l j)
    (he : ∀ j, P (e j) = fun l => -Z l j)
    (a b : Fin 2 → ℂ) (hP : P (∑ k, a k • e k + ∑ l, b l • f l) = 0) :
    ∑ k, a k • e k + ∑ l, b l • f l =
      ∑ k, a k • (e k + ∑ l, (X⁻¹ * Z) l k • f l) := by
  have hb : X.mulVec b = Z.mulVec a := by
    funext m
    have h := congrFun hP m
    simp only [map_add, map_smul, he, hf, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_two] at h
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination h
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have hb' : b = (X⁻¹ * Z).mulVec a := by
    calc
      b = (X⁻¹ * X).mulVec b := by rw [Matrix.nonsing_inv_mul X hu, Matrix.one_mulVec]
      _ = X⁻¹.mulVec (X.mulVec b) := (Matrix.mulVec_mulVec b X⁻¹ X).symm
      _ = (X⁻¹ * Z).mulVec a := by rw [hb, Matrix.mulVec_mulVec]
  rw [hb']
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_add, add_smul, smul_smul]
  module

private theorem s_tsg_mem_range_of_le {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (D : W →ₗ[ℂ] V) (g : Fin 2 → V) (hg : LinearIndependent ℂ g)
    (hle : ∀ t, ∃ c : Fin 2 → ℂ, D t = ∑ k, c k • g k)
    (hrank : 2 ≤ Module.finrank ℂ (LinearMap.range D)) (k : Fin 2) : ∃ t, D t = g k := by
  let G := Submodule.span ℂ (Set.range g)
  have hfin : FiniteDimensional ℂ G := Module.Finite.span_of_finite (R := ℂ) (Set.finite_range g)
  have hsub : LinearMap.range D ≤ G := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := hle t
    rw [hc]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hG : Module.finrank ℂ G = 2 := by
    rw [finrank_span_eq_card hg, Fintype.card_fin]
  have heq : LinearMap.range D = G := Submodule.eq_of_le_of_finrank_le hsub (by omega)
  have hk : g k ∈ LinearMap.range D := by
    rw [heq]
    exact Submodule.subset_span ⟨k, rfl⟩
  exact LinearMap.mem_range.mp hk

private theorem s_tsg_rank_nullity_comp {E₀ E F : Type*} [AddCommGroup E₀] [Module ℂ E₀]
    [FiniteDimensional ℂ E₀] [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F]
    (L : E →ₗ[ℂ] F) (hL : Function.Surjective L) (ψ : E₀ →ₗ[ℂ] E)
    (hψ : Function.Injective ψ) :
    Module.finrank ℂ E₀ + Module.finrank ℂ F ≤
      Module.finrank ℂ (LinearMap.range (L.comp ψ)) + Module.finrank ℂ E := by
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := LinearMap.finrank_range_add_finrank_ker (L.comp ψ)
  rw [LinearMap.range_eq_top.mpr hL, finrank_top] at h1
  have h3 : Module.finrank ℂ (LinearMap.ker (L.comp ψ)) ≤
      Module.finrank ℂ (LinearMap.ker L) := by
    rw [(Submodule.equivMapOfInjective ψ hψ (LinearMap.ker (L.comp ψ))).finrank_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  omega

private theorem s_tsg_two_le_finrank_sky {E₁ F : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [FiniteDimensional ℂ E₁] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (L : (E₁ × (ℂ × ℂ)) →ₗ[ℂ] F) (hL : Function.Surjective L)
    (D : (ℂ × ℂ) →ₗ[ℂ] F) (k : E₁) (hk : k ≠ 0)
    (hiff : ∀ (v : E₁) (w : ℂ × ℂ), (∃ u, D u = L (v, w)) ↔ ∃ c : ℂ, v = c • k)
    (hdim : Module.finrank ℂ F = Module.finrank ℂ E₁ + 1) :
    2 ≤ Module.finrank ℂ (LinearMap.range D) := by
  let ψ : (ℂ × (ℂ × ℂ)) →ₗ[ℂ] (E₁ × (ℂ × ℂ)) :=
    LinearMap.prodMap (LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) k) LinearMap.id
  have hψ : Function.Injective ψ := by
    rintro ⟨c, w⟩ ⟨c', w'⟩ h
    simp only [ψ, LinearMap.prodMap_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hc : (c - c') • k = 0 := by rw [sub_smul, h1, sub_self]
    have hc' : c = c' := by
      rcases smul_eq_zero.mp hc with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hk
    rw [hc', h2]
  have hrn := s_tsg_rank_nullity_comp L hL ψ hψ
  have hsub : LinearMap.range (L.comp ψ) ≤ LinearMap.range D := by
    rintro _ ⟨⟨c, w⟩, rfl⟩
    obtain ⟨u, hu⟩ := (hiff (c • k) w).2 ⟨c, rfl⟩
    exact ⟨u, by simpa [ψ] using hu⟩
  have hmono := Submodule.finrank_mono hsub
  have h3 : Module.finrank ℂ (ℂ × (ℂ × ℂ)) = 3 := by
    simp [Module.finrank_prod]
  have h6 : Module.finrank ℂ (E₁ × (ℂ × ℂ)) = Module.finrank ℂ E₁ + 2 := by
    simp [Module.finrank_prod]
  omega

private def s_an23SkyDeriv {ι : Type} (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (j : ι) (a b : Bool)
    (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (u : ℂ) : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ) :=
  fderiv ℂ (fun w' => atlasCoord φ (Q (x u) a b w') j) (w u)

private theorem s_an23_graph_linearIndependent (α : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (zc : Fin 5 → ℂ) (e f : Fin 2 → (Fin 5 → ℂ)) (μ : ℂ) (hμ : μ ≠ 0)
    (hsymp : ∀ k l, formDeriv α zc (e k) (e l) = 0 ∧ formDeriv α zc (f k) (f l) = 0 ∧
      formDeriv α zc (e k) (f l) = if k = l then μ else 0)
    (S : Fin 2 → Fin 2 → ℂ) :
    LinearIndependent ℂ (fun k => e k + ∑ l, S k l • f l) := by
  let Λ : Fin 2 → (Fin 5 → ℂ) →L[ℂ] ℂ := fun l =>
    (fderiv ℂ α zc).flip (f l) - fderiv ℂ α zc (f l)
  have hΛ : ∀ l v, Λ l v = formDeriv α zc v (f l) := by
    intro l v
    simp [Λ, formDeriv]
  have h1 : ∀ k l, formDeriv α zc (e k) (f l) = if k = l then μ else 0 :=
    fun k l => (hsymp k l).2.2
  have h2 : ∀ k l, formDeriv α zc (f k) (f l) = 0 := fun k l => (hsymp k l).2.1
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have h := congrArg (Λ l) hc
  rw [map_zero] at h
  have key : Λ l (∑ k, c k • (e k + ∑ m, S k m • f m)) = c l * μ := by
    fin_cases l <;>
    · simp only [Fin.sum_univ_two, map_add, map_smul]
      simp [hΛ, h1, h2]
  rw [key] at h
  exact (mul_eq_zero.mp h).resolve_right hμ

private theorem s_an23_tangentSkyGraph_of_kernel {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (j : ι) (zc : Fin 5 → ℂ)
    (a b : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → (Fin 5 → ℂ))
    (D : Set ℂ) (S : ℂ → Fin 2 → Fin 2 → ℂ)
    (P : ℂ → (Fin 5 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (X Z : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hframe : ∀ k, α j zc (e k) = 0 ∧ α j zc (f k) = 0)
    (μ : ℂ) (hμ : μ ≠ 0)
    (hsymp : ∀ k l, formDeriv (α j) zc (e k) (e l) = 0 ∧
      formDeriv (α j) zc (f k) (f l) = 0 ∧
      formDeriv (α j) zc (e k) (f l) = if k = l then μ else 0)
    (hD : IsOpen D) (hx : DifferentiableOn ℂ x D) (hw : DifferentiableOn ℂ w D)
    (hS : DifferentiableOn ℂ S D)
    (hpt : ∀ u ∈ D, AtlasInChart O (Q (x u) a b (w u)) j ∧
      atlasCoord φ (Q (x u) a b (w u)) j = zc)
    (hsym : ∀ u ∈ D, ∀ k l, S u k l = S u l k)
    (hreg : ∀ u ∈ D, (matDeriv 1 S u).det ≠ 0)
    (hSeq : ∀ u ∈ D, ∀ k l, S u k l = ((X u)⁻¹ * Z u) l k)
    (hX : ∀ u ∈ D, (X u).det ≠ 0)
    (hPf : ∀ u ∈ D, ∀ i, P u (f i) = fun l => X u l i)
    (hPe : ∀ u ∈ D, ∀ i, P u (e i) = fun l => -Z u l i)
    (hcontact : ∀ u ∈ D, ∀ t, ∃ p q : Fin 2 → ℂ,
      s_an23SkyDeriv φ Q j a b x w u t = ∑ k, p k • e k + ∑ l, q l • f l)
    (hker : ∀ u ∈ D, ∀ t, P u (s_an23SkyDeriv φ Q j a b x w u t) = 0)
    (hrank : ∀ u ∈ D, 2 ≤ Module.finrank ℂ
      (LinearMap.range ((s_an23SkyDeriv φ Q j a b x w u : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ)) :
        (ℂ × ℂ) →ₗ[ℂ] (Fin 5 → ℂ)))) :
    IsTangentSkyGraph O φ α Q j zc a b x w e f D S := by
  have hle : ∀ u ∈ D, ∀ t, ∃ c : Fin 2 → ℂ,
      s_an23SkyDeriv φ Q j a b x w u t = ∑ k, c k • (e k + ∑ l, S u k l • f l) := by
    intro u hu t
    obtain ⟨p, q, hpq⟩ := hcontact u hu t
    have hk := hker u hu t
    rw [hpq] at hk
    have hc := s_tsg_kernel_combination e f (P u) (X u) (Z u) (hX u hu) (hPf u hu) (hPe u hu)
      p q hk
    refine ⟨p, ?_⟩
    rw [hpq, hc]
    simp only [hSeq u hu]
  refine ⟨hframe, ⟨μ, hμ, hsymp⟩, hD, hx, hw, hS, fun u hu =>
    ⟨(hpt u hu).1, (hpt u hu).2, hsym u hu, hreg u hu, ?_, hle u hu⟩⟩
  intro k
  obtain ⟨t, ht⟩ := s_tsg_mem_range_of_le
    ((s_an23SkyDeriv φ Q j a b x w u : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ)) :
      (ℂ × ℂ) →ₗ[ℂ] (Fin 5 → ℂ))
    (fun k => e k + ∑ l, S u k l • f l)
    (s_an23_graph_linearIndependent (α j) zc e f μ hμ hsymp (S u)) (hle u hu) (hrank u hu) k
  exact ⟨t, ht⟩

private theorem s_an23_contact_mem_span (α : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (zc : Fin 5 → ℂ) (e f : Fin 2 → (Fin 5 → ℂ)) (μ : ℂ) (hμ : μ ≠ 0)
    (hframe : ∀ k, α zc (e k) = 0 ∧ α zc (f k) = 0)
    (hsymp : ∀ k l, formDeriv α zc (e k) (e l) = 0 ∧ formDeriv α zc (f k) (f l) = 0 ∧
      formDeriv α zc (e k) (f l) = if k = l then μ else 0)
    (ξ : Fin 5 → ℂ) (hξ : α zc ξ ≠ 0) (v : Fin 5 → ℂ) (hv : α zc v = 0) :
    ∃ p q : Fin 2 → ℂ, v = ∑ k, p k • e k + ∑ l, q l • f l := by
  let ω : (Fin 5 → ℂ) → (Fin 5 → ℂ) →L[ℂ] ℂ := fun w =>
    (fderiv ℂ α zc).flip w - fderiv ℂ α zc w
  have hω : ∀ w y, ω w y = formDeriv α zc y w := by
    intro w y
    simp [ω, formDeriv]
  have h0 : ∀ k l, formDeriv α zc (e k) (e l) = 0 := fun k l => (hsymp k l).1
  have h1 : ∀ k l, formDeriv α zc (e k) (f l) = if k = l then μ else 0 :=
    fun k l => (hsymp k l).2.2
  have h2 : ∀ k l, formDeriv α zc (f k) (f l) = 0 := fun k l => (hsymp k l).2.1
  have h3 : ∀ k l, formDeriv α zc (f k) (e l) = -(if l = k then μ else 0) := by
    intro k l
    rw [← h1 l k]
    simp only [formDeriv]
    ring
  have he : ∀ k, α zc (e k) = 0 := fun k => (hframe k).1
  have hf : ∀ k, α zc (f k) = 0 := fun k => (hframe k).2
  have pf : ∀ (a b : Fin 2 → ℂ) (l : Fin 2),
      ω (f l) (∑ k, a k • e k + ∑ k, b k • f k) = a l * μ := by
    intro a b l
    simp only [map_add, map_sum, map_smul]
    simp [hω, h1, h2]
  have pe : ∀ (a b : Fin 2 → ℂ) (l : Fin 2),
      ω (e l) (∑ k, a k • e k + ∑ k, b k • f k) = -(b l * μ) := by
    intro a b l
    simp only [map_add, map_sum, map_smul]
    simp [hω, h0, h3]
  have pα : ∀ (a b : Fin 2 → ℂ),
      α zc (∑ k, a k • e k + ∑ k, b k • f k) = 0 := by
    intro a b
    simp [he, hf]
  let fam : (Fin 2 ⊕ Fin 2) ⊕ Unit → (Fin 5 → ℂ) := Sum.elim (Sum.elim e f) fun _ => ξ
  have split : ∀ c : (Fin 2 ⊕ Fin 2) ⊕ Unit → ℂ, ∑ i, c i • fam i =
      (∑ k, c (Sum.inl (Sum.inl k)) • e k + ∑ k, c (Sum.inl (Sum.inr k)) • f k) +
        c (Sum.inr ()) • ξ := by
    intro c
    simp [fam, Fintype.sum_sum_type]
  have hind : LinearIndependent ℂ fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [split] at hc
    let a : Fin 2 → ℂ := fun k => c (Sum.inl (Sum.inl k))
    let b : Fin 2 → ℂ := fun k => c (Sum.inl (Sum.inr k))
    have hd : c (Sum.inr ()) = 0 := by
      have h := congrArg (α zc) hc
      rw [map_add, map_smul, map_zero, smul_eq_mul] at h
      rw [show α zc (∑ k, a k • e k + ∑ k, b k • f k) = 0 from pα a b, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hξ
    rw [hd, zero_smul, add_zero] at hc
    have ha : ∀ l, a l = 0 := by
      intro l
      have h := congrArg (ω (f l)) hc
      rw [map_zero] at h
      exact (mul_eq_zero.mp ((pf a b l).symm.trans h)).resolve_right hμ
    have hb : ∀ l, b l = 0 := by
      intro l
      have h := congrArg (ω (e l)) hc
      rw [map_zero] at h
      exact (mul_eq_zero.mp (neg_eq_zero.mp ((pe a b l).symm.trans h))).resolve_right hμ
    rintro ((k | k) | ⟨⟩)
    · exact ha k
    · exact hb k
    · exact hd
  have htop := hind.span_eq_top_of_card_eq_finrank' (by simp)
  have hmem : v ∈ Submodule.span ℂ (Set.range fam) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  rw [split] at hc
  have hd : c (Sum.inr ()) = 0 := by
    have h := congrArg (α zc) hc
    rw [map_add, map_smul, smul_eq_mul, hv] at h
    rw [show α zc (∑ k, c (Sum.inl (Sum.inl k)) • e k + ∑ k, c (Sum.inl (Sum.inr k)) • f k) = 0
      from pα _ _, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hξ
  rw [hd, zero_smul, add_zero] at hc
  exact ⟨fun k => c (Sum.inl (Sum.inl k)), fun k => c (Sum.inl (Sum.inr k)), hc.symm⟩

private theorem s_an23_tangentSkyGraph_of_contact_kernel {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (j : ι) (zc : Fin 5 → ℂ)
    (a b : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → (Fin 5 → ℂ))
    (D : Set ℂ) (S : ℂ → Fin 2 → Fin 2 → ℂ)
    (P : ℂ → (Fin 5 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (X Z : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hframe : ∀ k, α j zc (e k) = 0 ∧ α j zc (f k) = 0)
    (μ : ℂ) (hμ : μ ≠ 0)
    (hsymp : ∀ k l, formDeriv (α j) zc (e k) (e l) = 0 ∧
      formDeriv (α j) zc (f k) (f l) = 0 ∧
      formDeriv (α j) zc (e k) (f l) = if k = l then μ else 0)
    (ξ : Fin 5 → ℂ) (hξ : α j zc ξ ≠ 0)
    (hD : IsOpen D) (hx : DifferentiableOn ℂ x D) (hw : DifferentiableOn ℂ w D)
    (hS : DifferentiableOn ℂ S D)
    (hpt : ∀ u ∈ D, AtlasInChart O (Q (x u) a b (w u)) j ∧
      atlasCoord φ (Q (x u) a b (w u)) j = zc)
    (hsym : ∀ u ∈ D, ∀ k l, S u k l = S u l k)
    (hreg : ∀ u ∈ D, (matDeriv 1 S u).det ≠ 0)
    (hSeq : ∀ u ∈ D, ∀ k l, S u k l = ((X u)⁻¹ * Z u) l k)
    (hX : ∀ u ∈ D, (X u).det ≠ 0)
    (hPf : ∀ u ∈ D, ∀ i, P u (f i) = fun l => X u l i)
    (hPe : ∀ u ∈ D, ∀ i, P u (e i) = fun l => -Z u l i)
    (hα : ∀ u ∈ D, ∀ t, α j zc (s_an23SkyDeriv φ Q j a b x w u t) = 0)
    (hker : ∀ u ∈ D, ∀ t, P u (s_an23SkyDeriv φ Q j a b x w u t) = 0)
    (hrank : ∀ u ∈ D, 2 ≤ Module.finrank ℂ
      (LinearMap.range ((s_an23SkyDeriv φ Q j a b x w u : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ)) :
        (ℂ × ℂ) →ₗ[ℂ] (Fin 5 → ℂ)))) :
    IsTangentSkyGraph O φ α Q j zc a b x w e f D S :=
  s_an23_tangentSkyGraph_of_kernel O φ α Q j zc a b x w e f D S P X Z hframe μ hμ hsymp
    hD hx hw hS hpt hsym hreg hSeq hX hPf hPe
    (fun u hu t => s_an23_contact_mem_span (α j) zc e f μ hμ hframe hsymp ξ hξ _ (hα u hu t))
    hker hrank

private theorem s_an23_graph_symm (Y V Z W : Matrix (Fin 2) (Fin 2) ℂ)
    (w1 : Y.transpose * W - V.transpose * Z = 1) (w2 : Y.transpose * V = V.transpose * Y)
    (w3 : Z.transpose * W = W.transpose * Z) (hY : Y.det ≠ 0) :
    (Y⁻¹ * Z).transpose = Y⁻¹ * Z := by
  have ht : W.transpose * Y - Z.transpose * V = 1 := by
    have h := congrArg Matrix.transpose w1
    rwa [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.transpose_one] at h
  have hAΦ : Matrix.fromBlocks W.transpose (-Z.transpose) (-V.transpose) Y.transpose *
      Matrix.fromBlocks Y Z V W = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [neg_mul, ← sub_eq_add_neg]
      exact ht
    · rw [neg_mul, ← sub_eq_add_neg, w3, sub_self]
    · rw [neg_mul, w2, neg_add_cancel]
    · rw [neg_mul, neg_add_eq_sub, w1]
  have hΦA := mul_eq_one_comm.mp hAΦ
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hΦA
  obtain ⟨-, h12, -, -⟩ := Matrix.fromBlocks_inj.mp hΦA
  have hrow : Y * Z.transpose = Z * Y.transpose := by
    rw [mul_neg, neg_add_eq_sub, sub_eq_zero] at h12
    exact h12.symm
  have hu : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  have huT : IsUnit Y.transpose.det := by rwa [Matrix.det_transpose]
  calc (Y⁻¹ * Z).transpose = Z.transpose * Y.transpose⁻¹ := by
        rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    _ = Y⁻¹ * (Y * Z.transpose) * Y.transpose⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Y hu, Matrix.one_mul]
    _ = Y⁻¹ * (Z * Y.transpose) * Y.transpose⁻¹ := by rw [hrow]
    _ = Y⁻¹ * Z := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huT, Matrix.mul_one]

private theorem s_an23_physicalSky_rank (eval : T_5_3_sky_screen_evaluation)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hflow : IsHitFlowData g F γ ρ R K T) (hr : 0 < r) (hrR : r ≤ R) (hTm : 3 * r ≤ Tm)
    (hTmT : Tm ≤ T) (htrans : IsHitTransition F γ Tm r e φ)
    (x : MPt) (hx : ‖x‖ < r / 5) (a b : Bool) (z : ℂ × ℂ) (i : ι)
    (hin : AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
      (skyFamily F γ Tm r e x a b z) i)
    (hk : (F x).mulVec (nullDir (a, b) z) ≠ 0) :
    2 ≤ Module.finrank ℂ (LinearMap.range
      ((fderiv ℂ (fun y => atlasCoord φ (skyFamily F γ Tm r e x a b y) i) z :
        (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ)) : (ℂ × ℂ) →ₗ[ℂ] (Fin 5 → ℂ))) := by
  have h := eval g F γ ρ R K T r Tm ι e φ hflow hr hrR hTm hTmT
    htrans x hx a b z i hin
  let L : (MPt × (ℂ × ℂ)) →L[ℂ] (Fin 5 → ℂ) :=
    fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (skyFamily F γ Tm r e y.1 a b y.2) i) (x, z)
  let D : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ) :=
    fderiv ℂ (fun y => atlasCoord φ (skyFamily F γ Tm r e x a b y) i) z
  have hs : Function.Surjective (L : (MPt × (ℂ × ℂ)) →ₗ[ℂ] (Fin 5 → ℂ)) := h.1
  have hi : ∀ (v : MPt) (w : ℂ × ℂ),
      (∃ u, (D : (ℂ × ℂ) →ₗ[ℂ] (Fin 5 → ℂ)) u =
        (L : (MPt × (ℂ × ℂ)) →ₗ[ℂ] (Fin 5 → ℂ)) (v, w)) ↔
        ∃ c : ℂ, v = c • (F x).mulVec (nullDir (a, b) z) :=
    fun v w => (h.2 v w).2
  have hdim : Module.finrank ℂ (Fin 5 → ℂ) = Module.finrank ℂ MPt + 1 := by
    simp
  exact s_tsg_two_le_finrank_sky (L : (MPt × (ℂ × ℂ)) →ₗ[ℂ] (Fin 5 → ℂ)) hs
    (D : (ℂ × ℂ) →ₗ[ℂ] (Fin 5 → ℂ)) _ hk hi hdim

private theorem s_an23_time_implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (h : E × ℂ → ℂ) (h' : E × ℂ →L[ℂ] ℂ) (w₀ : E) (t₀ : ℂ)
    (hh : HasStrictFDerivAt h h' (w₀, t₀)) (hc : h' (0, 1) ≠ 0) :
    ∃ σ : E → ℂ, σ w₀ = t₀ ∧ DifferentiableAt ℂ σ w₀ ∧
      ∀ᶠ w in 𝓝 w₀, h (w, σ w) = h (w₀, t₀) := by
  let c := h' (0, 1)
  have hsplit : ∀ (a : E) (b : ℂ), h' (a, b) = h' (a, 0) + b * c := by
    intro a b
    have e : ((a, b) : E × ℂ) = (a, 0) + b • ((0 : E), (1 : ℂ)) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [e, map_add, map_smul, smul_eq_mul]
  let Gl : E × ℂ →L[ℂ] E × ℂ := (ContinuousLinearMap.fst ℂ E ℂ).prod h'
  let Ginv : E × ℂ →L[ℂ] E × ℂ := (ContinuousLinearMap.fst ℂ E ℂ).prod
    (c⁻¹ • (ContinuousLinearMap.snd ℂ E ℂ -
      h'.comp ((ContinuousLinearMap.inl ℂ E ℂ).comp (ContinuousLinearMap.fst ℂ E ℂ))))
  have eGl : ∀ (a : E) (b : ℂ), Gl (a, b) = (a, h' (a, b)) := fun _ _ => by simp [Gl]
  have eGinv : ∀ (a : E) (s : ℂ), Ginv (a, s) = (a, c⁻¹ * (s - h' (a, 0))) := fun _ _ => by
    simp [Ginv]
  have hl : Function.LeftInverse Ginv Gl := by
    rintro ⟨a, b⟩
    rw [eGl, eGinv, hsplit a b, add_sub_cancel_left, mul_comm b c, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]
  have hr : Function.RightInverse Ginv Gl := by
    rintro ⟨a, s⟩
    rw [eGinv, eGl, hsplit a (c⁻¹ * (s - h' (a, 0))), mul_right_comm, inv_mul_cancel₀ hc,
      one_mul]
    congr 1
    ring
  let Ge : (E × ℂ) ≃L[ℂ] (E × ℂ) := ContinuousLinearEquiv.equivOfInverse Gl Ginv hl hr
  let G : E × ℂ → E × ℂ := fun v => (v.1, h v)
  have hG : HasStrictFDerivAt G (Ge : (E × ℂ) →L[ℂ] (E × ℂ)) (w₀, t₀) :=
    hasStrictFDerivAt_fst.prodMk hh
  let L := hG.localInverse G Ge (w₀, t₀)
  let y₀ := h (w₀, t₀)
  have hpair : HasFDerivAt (fun w : E => (w, y₀))
      ((ContinuousLinearMap.id ℂ E).prod (0 : E →L[ℂ] ℂ)) w₀ :=
    (hasFDerivAt_id w₀).prodMk (hasFDerivAt_const y₀ w₀)
  refine ⟨fun w => (L (w, y₀)).2, ?_, ?_, ?_⟩
  · exact congrArg Prod.snd (hG.localInverse_apply_image)
  · have hL : DifferentiableAt ℂ L (G (w₀, t₀)) := hG.to_localInverse.differentiableAt
    exact differentiableAt_snd.comp w₀ (hL.comp w₀ hpair.differentiableAt)
  · have ht : Tendsto (fun w : E => (w, y₀)) (𝓝 w₀) (𝓝 (G (w₀, t₀))) :=
      hpair.continuousAt.tendsto
    filter_upwards [ht.eventually hG.eventually_right_inverse] with w hw
    have h1 : (L (w, y₀)).1 = w := congrArg Prod.fst hw
    have h2 : h (L (w, y₀)) = y₀ := congrArg Prod.snd hw
    have e : L (w, y₀) = (w, (L (w, y₀)).2) := Prod.ext h1 rfl
    rw [e] at h2
    exact h2

private theorem s_an23_jacobi_kernel (γ : Point → Point → ℂ → Point) (hb kd : (Fin 5 → ℂ) → Point)
    (w₀ : Fin 5 → ℂ) (t₀ : ℂ) (T : ℝ) (y : Point) (p : Index)
    (hX : AnalyticAt ℂ (fun v : Point × Point × ℂ => γ v.1 v.2.1 v.2.2) (hb w₀, kd w₀, t₀))
    (hbA : AnalyticAt ℂ hb w₀) (hkA : AnalyticAt ℂ kd w₀)
    (hy : γ (hb w₀) (kd w₀) t₀ = y) (ht₀ : ‖t₀‖ < T)
    (hp : deriv (γ (hb w₀) (kd w₀)) t₀ p ≠ 0)
    (hinj : ∀ᶠ w' in 𝓝 w₀, ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T →
      γ (hb w') (kd w') t p = γ (hb w') (kd w') t' p → t = t')
    (q : ℂ × ℂ → (Fin 5 → ℂ)) (ζ₀ : ℂ × ℂ) (hq : DifferentiableAt ℂ q ζ₀) (hq0 : q ζ₀ = w₀)
    (hinc : ∀ᶠ ζ in 𝓝 ζ₀, ∃ τ : ℂ, ‖τ‖ < T ∧ γ (hb (q ζ)) (kd (q ζ)) τ = y)
    (η : ℂ × ℂ) :
    ∃ a : ℂ, fderiv ℂ (fun v : Point × Point × ℂ => γ v.1 v.2.1 v.2.2) (hb w₀, kd w₀, t₀)
        (fderiv ℂ hb w₀ (fderiv ℂ q ζ₀ η), fderiv ℂ kd w₀ (fderiv ℂ q ζ₀ η), 0) =
      a • deriv (γ (hb w₀) (kd w₀)) t₀ := by
  subst hq0
  let X : Point × Point × ℂ → Point := fun v => γ v.1 v.2.1 v.2.2
  let X' := fderiv ℂ X (hb (q ζ₀), kd (q ζ₀), t₀)
  have hXs : HasStrictFDerivAt X X' (hb (q ζ₀), kd (q ζ₀), t₀) := hX.hasStrictFDerivAt
  have hdt : deriv (γ (hb (q ζ₀)) (kd (q ζ₀))) t₀ = X' (0, 0, 1) := by
    have hpair : HasFDerivAt (fun t : ℂ => (hb (q ζ₀), kd (q ζ₀), t))
        ((0 : ℂ →L[ℂ] Point).prod ((0 : ℂ →L[ℂ] Point).prod (ContinuousLinearMap.id ℂ ℂ))) t₀ :=
      (hasFDerivAt_const _ t₀).prodMk ((hasFDerivAt_const _ t₀).prodMk (hasFDerivAt_id t₀))
    have hγ : HasFDerivAt (γ (hb (q ζ₀)) (kd (q ζ₀))) (X'.comp ((0 : ℂ →L[ℂ] Point).prod
        ((0 : ℂ →L[ℂ] Point).prod (ContinuousLinearMap.id ℂ ℂ)))) t₀ :=
      HasFDerivAt.comp (g := X) t₀ hXs.hasFDerivAt hpair
    show fderiv ℂ (γ (hb (q ζ₀)) (kd (q ζ₀))) t₀ 1 = X' (0, 0, 1)
    rw [hγ.fderiv]
    simp
  let Ψ' : ((Fin 5 → ℂ) × ℂ) →L[ℂ] Point × Point × ℂ :=
    ((fderiv ℂ hb (q ζ₀)).comp (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) ℂ)).prod
      (((fderiv ℂ kd (q ζ₀)).comp (ContinuousLinearMap.fst ℂ (Fin 5 → ℂ) ℂ)).prod
        (ContinuousLinearMap.snd ℂ (Fin 5 → ℂ) ℂ))
  have hΨ : HasStrictFDerivAt (fun v : (Fin 5 → ℂ) × ℂ => (hb v.1, kd v.1, v.2)) Ψ'
      (q ζ₀, t₀) :=
    (HasStrictFDerivAt.comp (q ζ₀, t₀) hbA.hasStrictFDerivAt hasStrictFDerivAt_fst).prodMk
      ((HasStrictFDerivAt.comp (q ζ₀, t₀) hkA.hasStrictFDerivAt hasStrictFDerivAt_fst).prodMk
        hasStrictFDerivAt_snd)
  have hΦ : HasStrictFDerivAt (fun v : (Fin 5 → ℂ) × ℂ => γ (hb v.1) (kd v.1) v.2)
      (X'.comp Ψ') (q ζ₀, t₀) :=
    HasStrictFDerivAt.comp (q ζ₀, t₀) hXs hΨ
  let readout : (Fin 5 → ℂ) × ℂ → ℂ := fun v => γ (hb v.1) (kd v.1) v.2 p
  let R' : ((Fin 5 → ℂ) × ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).comp (X'.comp Ψ')
  have hR : HasStrictFDerivAt readout R' (q ζ₀, t₀) :=
    HasStrictFDerivAt.comp (q ζ₀, t₀)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).hasStrictFDerivAt hΦ
  have hRc : R' (0, 1) = deriv (γ (hb (q ζ₀)) (kd (q ζ₀))) t₀ p := by
    rw [hdt]
    simp [R', Ψ']
  obtain ⟨σ, hσ0, hσd, hσeq⟩ :=
    s_an23_time_implicit readout R' (q ζ₀) t₀ hR (by rw [hRc]; exact hp)
  have hy' : readout (q ζ₀, t₀) = y p := congrFun hy p
  have hqc : ContinuousAt q ζ₀ := hq.continuousAt
  have hσq : ContinuousAt (fun ζ => σ (q ζ)) ζ₀ :=
    ContinuousAt.comp (g := σ) (f := q) hσd.continuousAt hqc
  have hnorm : ∀ᶠ ζ in 𝓝 ζ₀, ‖σ (q ζ)‖ < T := by
    have h0 : ‖σ (q ζ₀)‖ < T := by rw [hσ0]; exact ht₀
    exact hσq.norm.eventually_lt continuousAt_const h0
  have hev : (fun ζ => γ (hb (q ζ)) (kd (q ζ)) (σ (q ζ))) =ᶠ[𝓝 ζ₀] fun _ => y := by
    filter_upwards [hqc.tendsto.eventually hσeq, hqc.tendsto.eventually hinj, hnorm, hinc]
      with ζ h1 h2 h3 h4
    obtain ⟨τ, hτ, hτy⟩ := h4
    have hread : readout (q ζ, σ (q ζ)) = y p := h1.trans hy'
    have he : σ (q ζ) = τ := h2 _ _ h3 hτ (hread.trans (congrFun hτy p).symm)
    rw [he, hτy]
  let dq := fderiv ℂ q ζ₀
  let pr : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ) × ℂ := dq.prod ((fderiv ℂ σ (q ζ₀)).comp dq)
  have hcomp : HasFDerivAt (fun ζ => γ (hb (q ζ)) (kd (q ζ)) (σ (q ζ)))
      ((X'.comp Ψ').comp pr) ζ₀ := by
    have hpair : HasFDerivAt (fun ζ => (q ζ, σ (q ζ))) pr ζ₀ :=
      hq.hasFDerivAt.prodMk (HasFDerivAt.comp ζ₀ hσd.hasFDerivAt hq.hasFDerivAt)
    have hΦ' : HasFDerivAt (fun v : (Fin 5 → ℂ) × ℂ => γ (hb v.1) (kd v.1) v.2) (X'.comp Ψ')
        (q ζ₀, σ (q ζ₀)) := by
      rw [hσ0]
      exact hΦ.hasFDerivAt
    exact HasFDerivAt.comp ζ₀ hΦ' hpair
  have hzero : HasFDerivAt (fun ζ => γ (hb (q ζ)) (kd (q ζ)) (σ (q ζ)))
      (0 : (ℂ × ℂ) →L[ℂ] Point) ζ₀ :=
    (hasFDerivAt_const y ζ₀).congr_of_eventuallyEq hev
  have h0 := congrArg (fun L : (ℂ × ℂ) →L[ℂ] Point => L η) (hcomp.unique hzero)
  let ds := fderiv ℂ σ (q ζ₀) (dq η)
  have h0' : X' (fderiv ℂ hb (q ζ₀) (dq η), fderiv ℂ kd (q ζ₀) (dq η), ds) = 0 := h0
  have hsplit : X' (fderiv ℂ hb (q ζ₀) (dq η), fderiv ℂ kd (q ζ₀) (dq η), ds) =
      X' (fderiv ℂ hb (q ζ₀) (dq η), fderiv ℂ kd (q ζ₀) (dq η), 0) + ds • X' (0, 0, 1) := by
    rw [← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  refine ⟨-ds, ?_⟩
  show X' (fderiv ℂ hb (q ζ₀) (dq η), fderiv ℂ kd (q ζ₀) (dq η), 0) =
    -ds • deriv (γ (hb (q ζ₀)) (kd (q ζ₀))) t₀
  rw [hdt, neg_smul, eq_neg_iff_add_eq_zero, ← hsplit]
  exact h0'

private def s_an23HitBaseCLM' (c : Bool × Bool) : (Fin 5 → ℂ) →L[ℂ] Point :=
  ContinuousLinearMap.pi fun q => hitCoordCLM c q

private theorem s_an23_hitBaseCLM_apply' (c : Bool × Bool) (v : Fin 5 → ℂ) :
    s_an23HitBaseCLM' c v = hitBase c v := by
  funext q
  simp only [s_an23HitBaseCLM', ContinuousLinearMap.pi_apply, hitCoordCLM, hitBase]
  split_ifs <;> simp

private def s_an23Pos' (γ : Point → Point → ℂ → Point) (F : Point → Matrix Index Index ℂ)
    (c : Bool × Bool) (w₀ : Fin 5 → ℂ) (H : ℂ → Matrix Index Index ℂ) (t : ℂ) :
    (Fin 5 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  (LinearMap.pi fun j : Fin 2 =>
      (LinearMap.proj ((1, j) : Index)).comp (Matrix.mulVecLin (H t)⁻¹)).comp
    ((fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2)
        (hitBase c w₀, canonDir F c w₀, t)).toLinearMap.comp
      ((s_an23HitBaseCLM' c).prod ((fderiv ℂ (canonDir F c) w₀).prod
        (0 : (Fin 5 → ℂ) →L[ℂ] ℂ))).toLinearMap)

private theorem s_an23_pos_apply' (γ : Point → Point → ℂ → Point) (F : Point → Matrix Index Index ℂ)
    (c : Bool × Bool) (w₀ : Fin 5 → ℂ) (H : ℂ → Matrix Index Index ℂ) (t : ℂ)
    (v : Fin 5 → ℂ) :
    s_an23Pos' γ F c w₀ H t v = cauchyScreenCoordinate (H t)
      (fderiv ℂ (fun a : Point × Point × ℂ => γ a.1 a.2.1 a.2.2)
        (hitBase c w₀, canonDir F c w₀, t) (hitBase c v, fderiv ℂ (canonDir F c) w₀ v, 0)) := by
  rw [← s_an23_hitBaseCLM_apply' c v]
  rfl

private theorem s_an23_hitBase_eq_clm (c : Bool × Bool) : hitBase c = ⇑(s_an23HitBaseCLM' c) :=
  funext fun v => (s_an23_hitBaseCLM_apply' c v).symm

private theorem s_an23_screen_of_velocity (H : Matrix Index Index ℂ) (hH : H.det ≠ 0) (a : ℂ) :
    cauchyScreenCoordinate H (a • H.col (0, 0)) = 0 := by
  have hu : IsUnit H.det := isUnit_iff_ne_zero.mpr hH
  have hcol : H.col (0, 0) = H.mulVec (Pi.single ((0, 0) : Index) (1 : ℂ)) := by
    rw [Matrix.mulVec_single_one]
  funext j
  simp only [cauchyScreenCoordinate]
  rw [hcol, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hu,
    Matrix.one_mulVec]
  simp

private theorem s_an23_pos_kernel (γ : Point → Point → ℂ → Point) (F : Point → Matrix Index Index ℂ)
    (c : Bool × Bool) (w₀ : Fin 5 → ℂ) (H : ℂ → Matrix Index Index ℂ) (t₀ : ℂ) (T : ℝ)
    (y : Point) (p : Index)
    (hX : AnalyticAt ℂ (fun v : Point × Point × ℂ => γ v.1 v.2.1 v.2.2)
      (hitBase c w₀, canonDir F c w₀, t₀))
    (hkA : AnalyticAt ℂ (canonDir F c) w₀)
    (hy : γ (hitBase c w₀) (canonDir F c w₀) t₀ = y) (ht₀ : ‖t₀‖ < T)
    (hp : deriv (γ (hitBase c w₀) (canonDir F c w₀)) t₀ p ≠ 0)
    (hinj : ∀ᶠ w' in 𝓝 w₀, ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T →
      γ (hitBase c w') (canonDir F c w') t p = γ (hitBase c w') (canonDir F c w') t' p → t = t')
    (q : ℂ × ℂ → (Fin 5 → ℂ)) (ζ₀ : ℂ × ℂ) (hq : DifferentiableAt ℂ q ζ₀) (hq0 : q ζ₀ = w₀)
    (hinc : ∀ᶠ ζ in 𝓝 ζ₀, ∃ τ : ℂ, ‖τ‖ < T ∧
      γ (hitBase c (q ζ)) (canonDir F c (q ζ)) τ = y)
    (hHc : (H t₀).col (0, 0) = deriv (γ (hitBase c w₀) (canonDir F c w₀)) t₀)
    (hHd : (H t₀).det ≠ 0) (η : ℂ × ℂ) :
    s_an23Pos' γ F c w₀ H t₀ (fderiv ℂ q ζ₀ η) = 0 := by
  have hbA : AnalyticAt ℂ (hitBase c) w₀ := by
    rw [s_an23_hitBase_eq_clm]
    exact (s_an23HitBaseCLM' c).analyticAt w₀
  obtain ⟨a, ha⟩ := s_an23_jacobi_kernel γ (hitBase c) (canonDir F c) w₀ t₀ T y p hX hbA hkA
    hy ht₀ hp hinj q ζ₀ hq hq0 hinc η
  have hfd : fderiv ℂ (hitBase c) w₀ = s_an23HitBaseCLM' c := by
    rw [s_an23_hitBase_eq_clm]
    exact (s_an23HitBaseCLM' c).fderiv
  rw [hfd, s_an23_hitBaseCLM_apply'] at ha
  rw [s_an23_pos_apply', ha, ← hHc]
  exact s_an23_screen_of_velocity (H t₀) hHd a

theorem S_6_2_an23_physical_tsg_v1
    (hpf : T_6_2_an23_physical_frame)
    (wr : T_5_3_normalized_jacobi_wronskians)
    (sym : T_5_3_screen_tidal_symmetric)
    (eval : T_5_3_sky_screen_evaluation) :
    T_6_2_an23_physical_tsg := by
  intro ι g F γ ρ R K T hflow r Tm hr hrR hTm hTmT e φ₀ htrans i w₀ hw hkA hk00 hF H hH
    T' hT' hT'T Y V Z W hpair D hD hDT a b lab hΓ hlab hY hM hM' hpt hxr hkne hα ξ hξ p hp hinj
    hqd hinc
  obtain ⟨ef, fr, hfr⟩ := hpf hflow e i w₀ hw hkA.differentiableAt hk00 hF H hH T' hT' hT'T
    Y V Z W hpair
  refine ⟨ef, fr, ?_⟩
  have hbR : ‖hitBase (e i) w₀‖ < R := hw.1
  have hkK : ‖canonDir F (e i) w₀‖ < K :=
    hflow.2.2.2.2.2.2.2.1 (e i) (hitBase (e i) w₀) (hitDir w₀) hbR hw.2.1 hw.2.2
  have hsymR : ∀ s : ℂ, ‖s‖ < T' →
      (opticalScreenCurvature g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) s)
        (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) s)
        (fun l => (H s).col (1, l))).transpose =
      opticalScreenCurvature g (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) s)
        (deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) s) (fun l => (H s).col (1, l)) := by
    intro s hs
    have hηρ : ‖γ (hitBase (e i) w₀) (canonDir F (e i) w₀) s‖ < ρ :=
      hflow.2.2.2.2.2.2.2.2.1 _ _ s hbR hkK (lt_of_lt_of_le hs hT'T)
    have hmet := hflow.2.2.2.2.1 _ hηρ
    have hev : ∀ᶠ y in 𝓝 (γ (hitBase (e i) w₀) (canonDir F (e i) w₀) s),
        ∀ a b, g y a b = g y b a := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hηρ)] with y hy
      exact (hflow.2.2.2.2.1 y (mem_ball_zero_iff.mp hy)).2.1
    exact sym g _ _ _ hmet.1 hmet.2.2 hev
  have hMsym : ∀ u ∈ D, ((Y u)⁻¹ * Z u).transpose = (Y u)⁻¹ * Z u := by
    intro u hu
    obtain ⟨w1, w2, w3⟩ := wr T' _ Y V Z W hT' hsymR hpair u (hDT u hu)
    exact s_an23_graph_symm (Y u) (V u) (Z u) (W u) w1 w2 w3 (hY u hu)
  refine s_an23_tangentSkyGraph_of_contact_kernel _ φ₀ (hilbertForm g F e) (skyFamily F γ Tm r e)
    i w₀ a b _ lab ef fr D (fun u => (Y u)⁻¹ * Z u) (fun u => s_an23Pos' γ F (e i) w₀ H u) Y Z
    (fun k => ⟨(hfr k k).1, (hfr k k).2.1⟩) (-1) (by norm_num)
    (fun k l => ⟨(hfr k l).2.2.1, (hfr k l).2.2.2.1, (hfr k l).2.2.2.2.1⟩) ξ hξ hD hΓ hlab hM
    hpt ?_ hM' ?_ hY ?_ ?_ hα ?_ ?_
  · intro u hu k l
    have h := congrFun (congrFun (hMsym u hu) l) k
    simpa [Matrix.transpose_apply] using h
  · intro u hu k l
    have h := congrFun (congrFun (hMsym u hu) l) k
    simpa [Matrix.transpose_apply] using h
  · intro u hu k
    rw [s_an23_pos_apply']
    exact ((hfr k k).2.2.2.2.2 u (hDT u hu)).1
  · intro u hu k
    rw [s_an23_pos_apply']
    exact ((hfr k k).2.2.2.2.2 u (hDT u hu)).2
  · intro u hu η
    have hu' : ‖u‖ < T := lt_of_lt_of_le (hDT u hu) hT'T
    have hX : AnalyticAt ℂ (fun v : Point × Point × ℂ => γ v.1 v.2.1 v.2.2)
        (hitBase (e i) w₀, canonDir F (e i) w₀, u) :=
      hflow.2.2.2.2.2.2.2.2.2.1 _ ⟨hbR, hkK, hu'⟩
    exact s_an23_pos_kernel γ F (e i) w₀ H u T _ p hX hkA rfl hu' (hp u hu) hinj _ (lab u)
      (hqd u hu) (hpt u hu).2 (hinc u hu) (hH u hu').1 (hH u hu').2.1 η
  · intro u hu
    exact s_an23_physicalSky_rank eval g F γ ρ R K T r Tm ι e φ₀ hflow hr hrR hTm hTmT htrans _
      (hxr u hu) a b (lab u) i (hpt u hu).1 (hkne u hu)

end ProjectiveTwistorEinsteinGerms.Cards
