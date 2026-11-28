module

public import ProjectiveTwistorEinsteinGerms.Analysis.NormalFamilyPowerSeriesSum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.HeterogeneousMultilinearBlocks

open scoped BigOperators

variable {𝕜 I E F : Type*} [NontriviallyNormedField 𝕜] [Fintype I]
  {K : I → Type*} [∀ i, Fintype (K i)]
  {G : I → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace 𝕜 (G i)]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Independent original blocks retain their separate operator-norm factors. -/
theorem compose_bound (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, ContinuousMultilinearMap 𝕜 (fun _ : K i => E) (G i)) (v : (Σ i, K i) → E) :
    ‖C (fun i => P i (fun j => v ⟨i,j⟩))‖ ≤
      (‖C‖*∏ i, ‖P i‖)*∏ z : (Σ i, K i), ‖v z‖ := by
  classical
  calc
    _ ≤ ‖C‖*∏ i, ‖P i (fun j => v ⟨i,j⟩)‖ := C.le_opNorm _
    _ ≤ ‖C‖*∏ i, (‖P i‖*∏ j, ‖v ⟨i,j⟩‖) :=
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => (P i).le_opNorm _)) (norm_nonneg C)
    _ = (‖C‖*∏ i, ‖P i‖)*(∏ i, ∏ j, ‖v ⟨i,j⟩‖) := by
      rw [Finset.prod_mul_distrib,mul_assoc]
    _ = _ := by
      congr 1
      rw [← Finset.univ_sigma_univ,Finset.prod_sigma]

/-- A genuine continuous multilinear map on the disjoint union of ALL input slots. -/
def compose (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, ContinuousMultilinearMap 𝕜 (fun _ : K i => E) (G i)) :
    ContinuousMultilinearMap 𝕜 (fun _ : (Σ i, K i) => E) F :=
  (C.toMultilinearMap.compMultilinearMap (fun i => (P i).toMultilinearMap)).mkContinuous
    (‖C‖*∏ i, ‖P i‖) (compose_bound C P)

theorem compose_apply (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, ContinuousMultilinearMap 𝕜 (fun _ : K i => E) (G i)) (v : (Σ i, K i) → E) :
    compose C P v = C (fun i => P i (fun j => v ⟨i,j⟩)) := rfl

theorem compose_diagonal (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, ContinuousMultilinearMap 𝕜 (fun _ : K i => E) (G i)) (y : E) :
    compose C P (fun _ => y) = C (fun i => P i (fun _ => y)) := rfl

/-- No product-space max-norm replacement and no dimension/polarization factor. -/
theorem norm_compose_le (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, ContinuousMultilinearMap 𝕜 (fun _ : K i => E) (G i)) :
    ‖compose C P‖ ≤ ‖C‖*∏ i, ‖P i‖ := by
  exact (C.toMultilinearMap.compMultilinearMap (fun i => (P i).toMultilinearMap)).mkContinuous_norm_le
    (mul_nonneg (norm_nonneg C) (Finset.prod_nonneg (fun i _ => norm_nonneg (P i)))) (compose_bound C P)

section Reindex

variable {A B : Type*} [Fintype A] [Fintype B]

theorem reindex_bound (e : A ≃ B) (P : ContinuousMultilinearMap 𝕜 (fun _ : A => E) F) (v : B → E) :
    ‖P (fun i => v (e i))‖ ≤ ‖P‖*∏ j, ‖v j‖ := by
  calc
    _ ≤ ‖P‖*∏ i, ‖v (e i)‖ := P.le_opNorm _
    _ = _ := by
      congr 1
      exact e.prod_comp (fun j => ‖v j‖)

def reindex (e : A ≃ B) (P : ContinuousMultilinearMap 𝕜 (fun _ : A => E) F) :
    ContinuousMultilinearMap 𝕜 (fun _ : B => E) F :=
  (MultilinearMap.domDomCongr e P.toMultilinearMap).mkContinuous ‖P‖ (reindex_bound e P)

theorem reindex_apply (e : A ≃ B) (P : ContinuousMultilinearMap 𝕜 (fun _ : A => E) F) (v : B → E) :
    reindex e P v = P (fun i => v (e i)) := rfl

theorem norm_reindex_le (e : A ≃ B) (P : ContinuousMultilinearMap 𝕜 (fun _ : A => E) F) :
    ‖reindex e P‖ ≤ ‖P‖ := by
  exact (MultilinearMap.domDomCongr e P.toMultilinearMap).mkContinuous_norm_le (norm_nonneg P)
    (reindex_bound e P)

end Reindex

/-- Flatten the actual independent blocks into the coefficient's Fin n input positions. -/
def flatCompose {n : ℕ} (e : (Σ i, K i) ≃ Fin n) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, ContinuousMultilinearMap 𝕜 (fun _ : K i => E) (G i)) :
    ContinuousMultilinearMap 𝕜 (fun _ : Fin n => E) F := reindex e (compose C P)

theorem flatCompose_apply {n : ℕ} (e : (Σ i, K i) ≃ Fin n) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, ContinuousMultilinearMap 𝕜 (fun _ : K i => E) (G i)) (v : Fin n → E) :
    flatCompose e C P v = C (fun i => P i (fun j => v (e ⟨i,j⟩))) := rfl

theorem flatCompose_diagonal {n : ℕ} (e : (Σ i, K i) ≃ Fin n) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, ContinuousMultilinearMap 𝕜 (fun _ : K i => E) (G i)) (y : E) :
    flatCompose e C P (fun _ => y) = C (fun i => P i (fun _ => y)) := rfl

theorem norm_flatCompose_le {n : ℕ} (e : (Σ i, K i) ≃ Fin n) (C : ContinuousMultilinearMap 𝕜 G F)
    (P : ∀ i, ContinuousMultilinearMap 𝕜 (fun _ : K i => E) (G i)) :
    ‖flatCompose e C P‖ ≤ ‖C‖*∏ i, ‖P i‖ :=
  (norm_reindex_le e (compose C P)).trans (norm_compose_le C P)

end ProjectiveTwistorEinsteinGerms.HeterogeneousMultilinearBlocks
