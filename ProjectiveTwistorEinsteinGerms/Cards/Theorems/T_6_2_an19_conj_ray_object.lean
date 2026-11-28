module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an19_conj_defs_v1

/-!
# Statement card: chart conjugation preserves holomorphic atlases and ray objects (`an19_rayObjectT`, Section 6.2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1240–1242, L1274.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Chart conjugation preserves holomorphic atlases (`an19_atlas`) and ray objects
(`an19_rayObjectT`). -/
def T_6_2_an19_conj_ray_object : Prop :=
  (∀ {ι : Type} {U V : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
      {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)},
    IsHoloAtlas 5 U O φ → AN19Conj U V M J →
    IsHoloAtlas 5 V (an19O V O φ M) (an19Phi φ M J)) ∧
  (∀ {ι : Type} (Λ : ℂ) {U V : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
      {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {M J : ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
      {Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
      {α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
      {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
      {H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ} {I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)},
    IsRayObjectT Λ (U, O, φ, α, c, Q, G, H, I, Y, T) → AN19Conj U V M J →
    ∀ (α' : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c' : ι → ι → (Fin 5 → ℂ) → ℂ)
      (m : ι → (Fin 5 → ℂ) → ℂ),
      (∀ i, DifferentiableOn ℂ (m i) (V i)) →
      (∀ i, ∀ z ∈ V i, m i z ≠ 0) →
      (∀ i, ∀ z ∈ V i, ∀ v, α i (M i z) (fderiv ℂ (M i) z v) = m i z * α' i z v) →
      (∀ i, DifferentiableOn ℂ (α' i) (V i)) →
      (∀ i, ∀ z ∈ V i, α' i z ≠ 0) →
      (∀ i, ∀ z ∈ V i, ∀ v, α' i z v = 0 →
        (∀ w, α' i z w = 0 → formDeriv (α' i) z v w = 0) → v = 0) →
      (∀ i j, ∀ z ∈ an19O V O φ M i j,
        c' i j z = c i j (M i z) * m i z / m j (an19Phi φ M J i j z)) →
    ∀ {W₀ : Set MPt}, IsOpen W₀ → (0 : MPt) ∈ W₀ →
      (∀ x ∈ W₀, ∀ a b u, (Q x a b u).2 ∈ M (Q x a b u).1 '' V (Q x a b u).1) →
      IsRayObjectT Λ (an19Ray V M J α' c' (U, O, φ, α, c, Q, G, H, I, Y, T)))

end ProjectiveTwistorEinsteinGerms.Cards
