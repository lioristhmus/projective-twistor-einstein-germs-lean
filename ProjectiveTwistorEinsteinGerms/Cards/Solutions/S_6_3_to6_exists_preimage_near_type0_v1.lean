module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_exists_preimage_near_type0
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter

open scoped Topology

private theorem to6_exists_preimage_near {Λ E F : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] [FiniteDimensional ℂ Λ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : Λ × E → F} {l₀ : Λ} {e₀ : E} (hf : AnalyticAt ℂ f (l₀, e₀))
    (hbij : Function.Bijective (fderiv ℂ (fun e => f (l₀, e)) e₀))
    {V : Set E} (hV : V ∈ 𝓝 e₀) :
    ∀ᶠ p : Λ × F in 𝓝 (l₀, f (l₀, e₀)), ∃ e ∈ V, f (p.1, e) = p.2 := by
  have hs : HasStrictFDerivAt f (fderiv ℂ f (l₀, e₀)) (l₀, e₀) := hf.hasStrictFDerivAt
  have hin : HasFDerivAt (fun e : E => ((l₀, e) : Λ × E))
      ((0 : E →L[ℂ] Λ).prod (ContinuousLinearMap.id ℂ E)) e₀ :=
    (hasFDerivAt_const l₀ e₀).prodMk (hasFDerivAt_id e₀)
  have hpart : fderiv ℂ (fun e => f (l₀, e)) e₀ =
      (fderiv ℂ f (l₀, e₀)).comp ((0 : E →L[ℂ] Λ).prod (ContinuousLinearMap.id ℂ E)) :=
    (hs.hasFDerivAt.comp e₀ hin).fderiv
  rw [hpart] at hbij
  have hpartApply : ∀ b : E,
      ((fderiv ℂ f (l₀, e₀)).comp ((0 : E →L[ℂ] Λ).prod (ContinuousLinearMap.id ℂ E))) b =
        fderiv ℂ f (l₀, e₀) (0, b) := fun _ => rfl
  have hsplit : ∀ (a : Λ) (b : E),
      fderiv ℂ f (l₀, e₀) (a, b) = fderiv ℂ f (l₀, e₀) (a, 0) + fderiv ℂ f (l₀, e₀) (0, b) := by
    intro a b
    rw [← map_add]
    simp
  let L : Λ × E →L[ℂ] Λ × F := (ContinuousLinearMap.fst ℂ Λ E).prod (fderiv ℂ f (l₀, e₀))
  have hLapply : ∀ v : Λ × E, L v = (v.1, fderiv ℂ f (l₀, e₀) v) := fun _ => rfl
  have hG : HasStrictFDerivAt (fun v : Λ × E => (v.1, f v)) L (l₀, e₀) :=
    hasStrictFDerivAt_fst.prodMk hs
  have hLinj : Function.Injective L := by
    intro v w hvw
    rw [hLapply, hLapply, Prod.mk.injEq] at hvw
    obtain ⟨h1, h2⟩ := hvw
    obtain ⟨a, b⟩ := v
    obtain ⟨a', b'⟩ := w
    dsimp only at h1 h2
    subst h1
    rw [hsplit, hsplit a b'] at h2
    have h3 : fderiv ℂ f (l₀, e₀) (0, b) = fderiv ℂ f (l₀, e₀) (0, b') := add_left_cancel h2
    rw [← hpartApply, ← hpartApply] at h3
    rw [hbij.1 h3]
  have hLsurj : Function.Surjective L := by
    intro y
    obtain ⟨b, hb⟩ := hbij.2 (y.2 - fderiv ℂ f (l₀, e₀) (y.1, 0))
    refine ⟨(y.1, b), ?_⟩
    rw [hLapply, hsplit, ← hpartApply, hb]
    simp
  let Le : (Λ × E) ≃L[ℂ] (Λ × F) :=
    (LinearEquiv.ofBijective (L : Λ × E →ₗ[ℂ] Λ × F) ⟨hLinj, hLsurj⟩).toContinuousLinearEquiv
  have hLe : (Le : Λ × E →L[ℂ] Λ × F) = L := ContinuousLinearMap.ext fun _ => rfl
  have hG' : HasStrictFDerivAt (fun v : Λ × E => (v.1, f v)) (Le : Λ × E →L[ℂ] Λ × F)
      (l₀, e₀) := by
    rw [hLe]
    exact hG
  have : CompleteSpace (Λ × E) := FiniteDimensional.complete ℂ (Λ × E)
  have hmap : Filter.map (fun v : Λ × E => (v.1, f v)) (𝓝 (l₀, e₀)) =
      𝓝 ((l₀, f (l₀, e₀)) : Λ × F) := hG'.map_nhds_eq_of_equiv
  have hmem : (fun v : Λ × E => (v.1, f v)) '' (Set.univ ×ˢ V) ∈
      𝓝 ((l₀, f (l₀, e₀)) : Λ × F) := by
    rw [← hmap]
    exact Filter.image_mem_map (prod_mem_nhds Filter.univ_mem hV)
  filter_upwards [hmem] with p hp
  obtain ⟨⟨l, e⟩, ⟨-, he⟩, hGe⟩ := hp
  refine ⟨e, he, ?_⟩
  have h1 : l = p.1 := congrArg Prod.fst hGe
  have h2 : f (l, e) = p.2 := congrArg Prod.snd hGe
  rw [← h1]
  exact h2

/-- The card `T_6_3_to6_exists_preimage_near_type0`. -/
theorem S_6_3_to6_exists_preimage_near_type0_v1 :
    T_6_3_to6_exists_preimage_near_type0 := by
  unfold T_6_3_to6_exists_preimage_near_type0
  intro Λ E F x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 f l₀ e₀ hf hbij V hV
  exact @to6_exists_preimage_near Λ E F x_4 x_5 x_6 x_7 x_8 x_9 x_10 x_11 x_12 f l₀ e₀ hf hbij V hV

end ProjectiveTwistorEinsteinGerms.Cards
