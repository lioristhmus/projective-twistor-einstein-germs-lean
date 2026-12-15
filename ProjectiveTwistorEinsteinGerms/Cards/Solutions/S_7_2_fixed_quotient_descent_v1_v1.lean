module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_fixed_quotient_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_alpha_form_descent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_universal_calibration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_polynomial_growth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped BigOperators Matrix Topology

/-! ### Part 1: Norm, atlas, and `3 × 3` matrix differentiability helpers -/

private def pToLp2CLM : Point →L[ℂ] EuclideanSpace ℂ Index :=
  ({ toFun := fun x => WithLp.toLp 2 x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Point →ₗ[ℂ] EuclideanSpace ℂ Index).toContinuousLinearMap

private theorem p_continuous_toLp2_norm :
    Continuous (fun x : Point => ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖) :=
  continuous_norm.comp pToLp2CLM.continuous

private theorem p_norm_le_norm_toLp2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i

private theorem p_l2_ball_mem_nhds (r : ℝ) (hr : 0 < r) :
    {x : Point | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r} ∈ 𝓝 (0 : Point) := by
  have hOpen : IsOpen {x : Point | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r} :=
    isOpen_lt p_continuous_toLp2_norm continuous_const
  exact hOpen.mem_nhds (by
    show ‖(WithLp.toLp 2 (0 : Point) : EuclideanSpace ℂ Index)‖ < r
    have hz : (WithLp.toLp 2 (0 : Point) : EuclideanSpace ℂ Index) = 0 := rfl
    rw [hz, norm_zero]
    exact hr)

private theorem p_one_ne_zero : (1 : SpinIndex) ≠ 0 := by decide

private theorem p_diff_id (z : ℂ) : DifferentiableAt ℂ (fun ζ : ℂ => ζ) z :=
  differentiableAt_id

private theorem p_hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  have h1 := hf.hasFDerivAt.prodMk hg.hasFDerivAt
  have h2 : ((ContinuousLinearMap.toSpanSingleton ℂ f').prod
      (ContinuousLinearMap.toSpanSingleton ℂ g')) (1 : ℂ) = (f', g') := by
    apply Prod.ext <;> simp
  simpa only [h2] using h1.hasDerivAt

private theorem p_atlasSame_inChart {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAtlas : IsHoloAtlas n U O φ)
    {p q : ι × (Fin n → ℂ)} {j : ι}
    (hsame : AtlasSame O φ p q) (hj : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hcoc := hAtlas.2.2.2.2.2.2.1 p.1 q.1 j p.2 hsame.1 (by rwa [hsame.2])
  exact ⟨hcoc.1, by unfold atlasCoord; rw [← hsame.2, hcoc.2]⟩

private theorem p_atlasInChart_transition {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAtlas : IsHoloAtlas n U O φ)
    {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : φ p.1 i p.2 ∈ O i p.1 := hAtlas.2.2.2.2.1 p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by
    rwa [hAtlas.2.2.2.2.2.1 p.1 i p.2 hi]
  have hcoc := hAtlas.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 h2
  refine ⟨hcoc.1, ?_⟩
  unfold atlasCoord
  rw [← hcoc.2, hAtlas.2.2.2.2.2.1 p.1 i p.2 hi]

private theorem p_deriv_atlasCoord_chart_change {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAtlas : IsHoloAtlas n U O φ)
    (σ : ℂ → ι × (Fin n → ℂ)) (t₀ : ℂ) (i j : ι)
    (hHol : IsAtlasHolAt O φ σ t₀ i) (hj : AtlasInChart O (σ t₀) j) :
    deriv (fun t => atlasCoord φ (σ t) j) t₀ =
      fderiv ℂ (φ i j) (atlasCoord φ (σ t₀) i) (deriv (fun t => atlasCoord φ (σ t) i) t₀) := by
  have hi : AtlasInChart O (σ t₀) i := hHol.1.self_of_nhds
  have htr := p_atlasInChart_transition hAtlas hi hj
  have hdφ := (hAtlas.2.2.2.1 i j).differentiableAt ((hAtlas.2.1 i j).1.mem_nhds htr.1)
  have hOpen : ∀ᶠ t in 𝓝 t₀, AtlasInChart O (σ t) i ∧ atlasCoord φ (σ t) i ∈ O i j :=
    Filter.inter_mem hHol.1 (hHol.2.continuousAt ((hAtlas.2.1 i j).1.mem_nhds htr.1))
  have hEq : (fun t => atlasCoord φ (σ t) j) =ᶠ[𝓝 t₀] (fun t => φ i j (atlasCoord φ (σ t) i)) := by
    filter_upwards [hOpen] with t ht
    have hcoc := hAtlas.2.2.2.2.2.2.1 (σ t).1 i j (σ t).2 ht.1 ht.2
    exact hcoc.2.symm
  have hdComp := hdφ.hasFDerivAt.comp_hasDerivAt t₀ hHol.2.hasDerivAt
  exact (hEq.deriv_eq).trans hdComp.deriv

private theorem p_differentiableAt_det3 (M : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (ζ₀ : ℂ)
    (hM : ∀ i j, DifferentiableAt ℂ (fun ζ => M ζ i j) ζ₀) :
    DifferentiableAt ℂ (fun ζ => (M ζ).det) ζ₀ := by
  have hf : (fun ζ => (M ζ).det) = fun ζ =>
      M ζ 0 0 * M ζ 1 1 * M ζ 2 2 - M ζ 0 0 * M ζ 1 2 * M ζ 2 1 -
      M ζ 0 1 * M ζ 1 0 * M ζ 2 2 + M ζ 0 1 * M ζ 1 2 * M ζ 2 0 +
      M ζ 0 2 * M ζ 1 0 * M ζ 2 1 - M ζ 0 2 * M ζ 1 1 * M ζ 2 0 := by
    funext ζ; exact Matrix.det_fin_three (M ζ)
  rw [hf]
  exact ((((((hM 0 0).fun_mul (hM 1 1)).fun_mul (hM 2 2)).fun_sub
    (((hM 0 0).fun_mul (hM 1 2)).fun_mul (hM 2 1))).fun_sub
    (((hM 0 1).fun_mul (hM 1 0)).fun_mul (hM 2 2))).fun_add
    (((hM 0 1).fun_mul (hM 1 2)).fun_mul (hM 2 0))).fun_add
    (((hM 0 2).fun_mul (hM 1 0)).fun_mul (hM 2 1)) |>.fun_sub
    (((hM 0 2).fun_mul (hM 1 1)).fun_mul (hM 2 0))

private theorem p_differentiableAt_inv3 (M : ℂ → Matrix (Fin 3) (Fin 3) ℂ) (ζ₀ : ℂ)
    (hdet : (M ζ₀).det ≠ 0) (hM : ∀ i j, DifferentiableAt ℂ (fun ζ => M ζ i j) ζ₀)
    (i j : Fin 3) :
    DifferentiableAt ℂ (fun ζ => (M ζ)⁻¹ i j) ζ₀ := by
  have hadj : DifferentiableAt ℂ (fun ζ => (M ζ).adjugate i j) ζ₀ := by
    have hf : (fun ζ => (M ζ).adjugate i j) =
        fun ζ => ((M ζ).updateRow j (Pi.single i 1)).det := by
      funext ζ; exact Matrix.adjugate_apply (M ζ) i j
    rw [hf]
    refine p_differentiableAt_det3 (fun ζ => (M ζ).updateRow j (Pi.single i 1)) ζ₀ (fun r c => ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne hr]; exact hM r c
  have hinv : (fun ζ => (M ζ)⁻¹ i j) = fun ζ => ((M ζ).det)⁻¹ * (M ζ).adjugate i j := by
    funext ζ; simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv]
  exact ((p_differentiableAt_det3 M ζ₀ hM).inv hdet).fun_mul hadj

/-! ### Part 2: Sky-line `curveVel` formulas, chart change, differentiability, and `ℙ¹` overlap -/

private theorem p_ell_out
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hgt : 3 / 4 < ‖ζ‖) :
    ζ ≠ 0 ∧ ‖ζ⁻¹‖ < 4 / 3 ∧ H (!a) (x, ζ⁻¹) ∈ U (!a) ∧
      AtlasInChart O (ℓ x a ζ) (!a) ∧ atlasCoord φ (ℓ x a ζ) (!a) = H (!a) (x, ζ⁻¹) := by
  obtain ⟨_, _, hAtlas, _, _, _, _, _, _, _, hEllIn, hLineProps, _, _⟩ := hQuot
  have hne : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hinv : ‖ζ⁻¹‖ < 4 / 3 := by
    rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.mpr hne) (by norm_num)]; linarith
  have hin := hEllIn x (!a) ζ⁻¹ hx hinv
  have hsame : AtlasSame O φ (ℓ x a ζ) (ℓ x (!a) ζ⁻¹) :=
    ((hLineProps x hx).1 a ζ (!a) ζ⁻¹).mp (Or.inr ⟨by cases a <;> decide, hne, rfl⟩)
  have hch := p_atlasSame_inChart hAtlas hsame hin.2.1
  exact ⟨hne, hinv, hin.1, hch.1, hch.2.trans hin.2.2⟩

private theorem p_hol_curve_lt
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hlt : ‖ζ‖ < 4 / 3) :
    IsAtlasHolAt O φ (ℓ x a) ζ a ∧
      curveVel φ (ℓ x) a ζ a = fderiv ℂ (H a) (x, ζ) (0, 1) := by
  obtain ⟨_, _, _, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, _, _, _, hEllIn, _, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((p_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  have hOpen : IsOpen {η : ℂ | ‖η‖ < 4 / 3} := isOpen_lt continuous_norm continuous_const
  have hEq : (fun η => atlasCoord φ (ℓ x a η) a) =ᶠ[𝓝 ζ] (fun η => H a (x, η)) := by
    filter_upwards [hOpen.mem_nhds hlt] with η hη
    exact (hEllIn x a η hx hη).2.2
  have hIn : ∀ᶠ η in 𝓝 ζ, AtlasInChart O (ℓ x a η) a := by
    filter_upwards [hOpen.mem_nhds hlt] with η hη
    exact (hEllIn x a η hx hη).2.1
  have hdH := ((hHSpec a).1 (x, ζ) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.hasFDerivAt
  have hd := hdH.comp_hasDerivAt ζ (p_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_id ζ))
  refine ⟨⟨hIn, hd.differentiableAt.congr_of_eventuallyEq hEq⟩, ?_⟩
  unfold curveVel
  exact hEq.deriv_eq.trans hd.deriv

private theorem p_hol_curve_gt
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (hgt : 3 / 4 < ‖ζ‖) :
    IsAtlasHolAt O φ (ℓ x a) ζ (!a) ∧
      curveVel φ (ℓ x) a ζ (!a) = (-((ζ ^ 2)⁻¹)) • fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, 1) := by
  have hOut := p_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a
  obtain ⟨hne, hinv, _, _, _⟩ := hOut ζ hgt
  obtain ⟨_, _, _, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, _, _, _, _, _, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((p_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  have hOpen : IsOpen {η : ℂ | 3 / 4 < ‖η‖} := isOpen_lt continuous_const continuous_norm
  have hEq : (fun η => atlasCoord φ (ℓ x a η) (!a)) =ᶠ[𝓝 ζ] (fun η => H (!a) (x, η⁻¹)) := by
    filter_upwards [hOpen.mem_nhds hgt] with η hη
    exact (hOut η hη).2.2.2.2
  have hIn : ∀ᶠ η in 𝓝 ζ, AtlasInChart O (ℓ x a η) (!a) := by
    filter_upwards [hOpen.mem_nhds hgt] with η hη
    exact (hOut η hη).2.2.2.1
  have hdH := ((hHSpec (!a)).1 (x, ζ⁻¹) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.hasFDerivAt
  have hd := hdH.comp_hasDerivAt ζ (p_hasDerivAt_prodMk (hasDerivAt_const ζ x) (hasDerivAt_inv hne))
  have hsm : ((0 : Point), -((ζ ^ 2)⁻¹)) = (-((ζ ^ 2)⁻¹)) • ((0 : Point), (1 : ℂ)) := by
    apply Prod.ext <;> simp
  rw [hsm, map_smul] at hd
  refine ⟨⟨hIn, hd.differentiableAt.congr_of_eventuallyEq hEq⟩, ?_⟩
  unfold curveVel
  exact hEq.deriv_eq.trans hd.deriv

private theorem p_curveVel_chart_change
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (a : Bool) (ζ : ℂ) (i j : Bool)
    (hi : AtlasInChart O (ℓ x a ζ) i) (hj : AtlasInChart O (ℓ x a ζ) j) :
    curveVel φ (ℓ x) a ζ j =
      (transJac (φ i j) (atlasCoord φ (ℓ x a ζ) i)).mulVec (curveVel φ (ℓ x) a ζ i) := by
  have hAtlas := hQuot.2.2.1
  have hHolI : IsAtlasHolAt O φ (ℓ x a) ζ i := by
    by_cases hlt : ‖ζ‖ < 4 / 3
    · have hHa := (p_hol_curve_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hlt).1
      have htr := p_atlasInChart_transition hAtlas hHa.1.self_of_nhds hi
      have hOpen : ∀ᶠ η in 𝓝 ζ, AtlasInChart O (ℓ x a η) a ∧ atlasCoord φ (ℓ x a η) a ∈ O a i :=
        Filter.inter_mem hHa.1 (hHa.2.continuousAt ((hAtlas.2.1 a i).1.mem_nhds htr.1))
      have hIn : ∀ᶠ η in 𝓝 ζ, AtlasInChart O (ℓ x a η) i := by
        filter_upwards [hOpen] with η hη
        exact (hAtlas.2.2.2.2.2.2.1 (ℓ x a η).1 a i (ℓ x a η).2 hη.1 hη.2).1
      have hEq : (fun η => atlasCoord φ (ℓ x a η) i) =ᶠ[𝓝 ζ]
          (fun η => φ a i (atlasCoord φ (ℓ x a η) a)) := by
        filter_upwards [hOpen] with η hη
        exact (hAtlas.2.2.2.2.2.2.1 (ℓ x a η).1 a i (ℓ x a η).2 hη.1 hη.2).2.symm
      have hdφ := (hAtlas.2.2.2.1 a i).differentiableAt ((hAtlas.2.1 a i).1.mem_nhds htr.1)
      exact ⟨hIn, (hdφ.comp ζ hHa.2).congr_of_eventuallyEq hEq⟩
    · have hgt : 3 / 4 < ‖ζ‖ := by linarith
      have hHa := (p_hol_curve_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hgt).1
      have htr := p_atlasInChart_transition hAtlas hHa.1.self_of_nhds hi
      have hOpen : ∀ᶠ η in 𝓝 ζ, AtlasInChart O (ℓ x a η) (!a) ∧ atlasCoord φ (ℓ x a η) (!a) ∈ O (!a) i :=
        Filter.inter_mem hHa.1 (hHa.2.continuousAt ((hAtlas.2.1 (!a) i).1.mem_nhds htr.1))
      have hIn : ∀ᶠ η in 𝓝 ζ, AtlasInChart O (ℓ x a η) i := by
        filter_upwards [hOpen] with η hη
        exact (hAtlas.2.2.2.2.2.2.1 (ℓ x a η).1 (!a) i (ℓ x a η).2 hη.1 hη.2).1
      have hEq : (fun η => atlasCoord φ (ℓ x a η) i) =ᶠ[𝓝 ζ]
          (fun η => φ (!a) i (atlasCoord φ (ℓ x a η) (!a))) := by
        filter_upwards [hOpen] with η hη
        exact (hAtlas.2.2.2.2.2.2.1 (ℓ x a η).1 (!a) i (ℓ x a η).2 hη.1 hη.2).2.symm
      have hdφ := (hAtlas.2.2.2.1 (!a) i).differentiableAt ((hAtlas.2.1 (!a) i).1.mem_nhds htr.1)
      exact ⟨hIn, (hdφ.comp ζ hHa.2).congr_of_eventuallyEq hEq⟩
  have hch := p_deriv_atlasCoord_chart_change hAtlas (ℓ x a) ζ i j hHolI hj
  change curveVel φ (ℓ x) a ζ j =
      fderiv ℂ (φ i j) (atlasCoord φ (ℓ x a ζ) i) (curveVel φ (ℓ x) a ζ i) at hch
  rw [hch]
  exact (LinearMap.toMatrix'_mulVec (fderiv ℂ (φ i j) (atlasCoord φ (ℓ x a ζ) i)).toLinearMap
    (curveVel φ (ℓ x) a ζ i)).symm

private theorem p_curveVel_p1_swap
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (ζ : ℂ) (hζ : ζ ≠ 0) (j : Bool)
    (h1 : AtlasInChart O (ℓ x false ζ) j) (h2 : AtlasInChart O (ℓ x true ζ⁻¹) j) :
    curveVel φ (ℓ x) false ζ j = (-((ζ ^ 2)⁻¹)) • curveVel φ (ℓ x) true ζ⁻¹ j := by
  have ⟨_, _, hAtlas, _, _, _, _, _, _, _, hEllIn, _, _, _⟩ := hQuot
  by_cases hle : ‖ζ‖ ≤ 1
  · have hlt : ‖ζ‖ < 4 / 3 := by linarith
    have hgt : 3 / 4 < ‖ζ⁻¹‖ := by
      rw [norm_inv]
      have hge1 : 1 ≤ ‖ζ‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hζ)).mpr hle
      linarith
    have hL := p_hol_curve_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx false ζ hlt
    have hR := p_hol_curve_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx true ζ⁻¹ hgt
    have hc1 := p_deriv_atlasCoord_chart_change hAtlas (ℓ x false) ζ false j hL.1 h1
    have hc2 := p_deriv_atlasCoord_chart_change hAtlas (ℓ x true) ζ⁻¹ false j hR.1 h2
    have hEll := hEllIn x false ζ hx hlt
    have hOut := p_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx true ζ⁻¹ hgt
    simp only [Bool.not_true, inv_inv] at hR hOut
    change curveVel φ (ℓ x) false ζ j =
      fderiv ℂ (φ false j) (atlasCoord φ (ℓ x false ζ) false) (curveVel φ (ℓ x) false ζ false) at hc1
    change curveVel φ (ℓ x) true ζ⁻¹ j =
      fderiv ℂ (φ false j) (atlasCoord φ (ℓ x true ζ⁻¹) false) (curveVel φ (ℓ x) true ζ⁻¹ false) at hc2
    rw [hc1, hc2, hEll.2.2, hOut.2.2.2.2, hL.2, hR.2, map_smul, smul_smul]
    have hfac : (-((ζ ^ 2)⁻¹)) * (-(((ζ⁻¹) ^ 2)⁻¹)) = 1 := by field_simp [hζ]
    rw [hfac, one_smul]
  · have hgt : 3 / 4 < ‖ζ‖ := by linarith
    have hlt : ‖ζ⁻¹‖ < 4 / 3 := by
      rw [norm_inv]
      linarith [inv_lt_one_of_one_lt₀ (a := ‖ζ‖) (by linarith)]
    have hL := p_hol_curve_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx false ζ hgt
    have hR := p_hol_curve_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx true ζ⁻¹ hlt
    have hc1 := p_deriv_atlasCoord_chart_change hAtlas (ℓ x false) ζ true j hL.1 h1
    have hc2 := p_deriv_atlasCoord_chart_change hAtlas (ℓ x true) ζ⁻¹ true j hR.1 h2
    have hEll := hEllIn x true ζ⁻¹ hx hlt
    have hOut := p_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx false ζ hgt
    simp only [Bool.not_false] at hL hOut
    change curveVel φ (ℓ x) false ζ j =
      fderiv ℂ (φ true j) (atlasCoord φ (ℓ x false ζ) true) (curveVel φ (ℓ x) false ζ true) at hc1
    change curveVel φ (ℓ x) true ζ⁻¹ j =
      fderiv ℂ (φ true j) (atlasCoord φ (ℓ x true ζ⁻¹) true) (curveVel φ (ℓ x) true ζ⁻¹ true) at hc2
    rw [hc1, hc2, hEll.2.2, hOut.2.2.2.2, hL.2, hR.2, map_smul]

/-! ### Part 3: Kodaira injectivity and surjectivity at every `x ∈ B_r^{L2}` -/

private theorem p_kodaira_injective
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (Ex : MPt →L[ℂ] MPt) (m : MPt → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (u : FixedTangent.SpinIndex → Bool → ℂ → Bool → (Fin 3 → ℂ))
    (hEx_inj : Function.Injective Ex)
    (hm_eq : ∀ y a ζ, m y a ζ = ℓ (x + Ex y) a ζ)
    (hMark : IsOrdinaryMarking O φ m u) :
    ∀ v : MPt, (∀ a ζ j, AtlasInChart O (ℓ x a ζ) j → ∃ t : ℂ,
      deriv (fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) j) 0 =
        t • curveVel φ (ℓ x) a ζ j) → v = 0 := by
  have ⟨_, _, _, _, _, _, _, _, _, _, hEllIn, _, _, _⟩ := hQuot
  have hm0 : m 0 = ℓ x := by
    funext a ζ; rw [hm_eq 0 a ζ, map_zero, add_zero]
  have hEx_surj : Function.Surjective Ex := by
    change Function.Surjective Ex.toLinearMap
    exact LinearMap.injective_iff_surjective.mp (show Function.Injective Ex.toLinearMap from hEx_inj)
  intro v hv
  obtain ⟨w, hw⟩ := hEx_surj v
  have hcoeff (a : Bool) (ζ : ℂ) (j : Bool) (hj : AtlasInChart O (ℓ x a ζ) j) (A : SpinIndex) :
      ∑ A' : SpinIndex, w (A, A') * p1LinearCoeff a ζ A' = 0 := by
    obtain ⟨t₁, ht₁⟩ := hv a ζ j hj
    obtain ⟨t₂, ht₂⟩ := hMark.2.2 w a ζ j (by rwa [hm0])
    have hmPath : (fun s : ℂ => atlasCoord φ (m (s • w) a ζ) j) =
        fun s : ℂ => atlasCoord φ (ℓ (x + s • v) a ζ) j := by
      funext s; rw [hm_eq (s • w) a ζ, map_smul, hw]
    rw [hmPath, ht₁, hm0] at ht₂
    have hcomb : (t₂ - t₁) • curveVel φ (ℓ x) a ζ j +
        (∑ A' : SpinIndex, w (0, A') * p1LinearCoeff a ζ A') • u 0 a ζ j +
        (∑ A' : SpinIndex, w (1, A') * p1LinearCoeff a ζ A') • u 1 a ζ j = 0 := by
      have hsub : t₁ • curveVel φ (ℓ x) a ζ j -
          ((∑ A' : SpinIndex, w (0, A') * p1LinearCoeff a ζ A') • u 0 a ζ j +
            (∑ A' : SpinIndex, w (1, A') * p1LinearCoeff a ζ A') • u 1 a ζ j) =
          t₂ • curveVel φ (ℓ x) a ζ j := by
        simpa only [Fin.sum_univ_two] using ht₂
      rw [sub_smul]
      ext k
      have hk := congrFun hsub k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
      linear_combination -hk
    have hLI := hMark.2.1 a ζ j (by rwa [hm0])
    rw [hm0] at hLI
    have hzero := Fintype.linearIndependent_iff.mp hLI
      ![t₂ - t₁, ∑ A' : SpinIndex, w (0, A') * p1LinearCoeff a ζ A',
        ∑ A' : SpinIndex, w (1, A') * p1LinearCoeff a ζ A'] (by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hcomb)
    fin_cases A
    · exact hzero 1
    · exact hzero 2
  have hInF : AtlasInChart O (ℓ x false 0) false :=
    (hEllIn x false 0 hx (by rw [norm_zero]; norm_num)).2.1
  have hInT : AtlasInChart O (ℓ x true 0) true :=
    (hEllIn x true 0 hx (by rw [norm_zero]; norm_num)).2.1
  have hw0 : w = 0 := by
    funext ⟨A, A'⟩
    change w (A, A') = 0
    fin_cases A'
    · have h0 := hcoeff false 0 false hInF A
      simp only [Fin.sum_univ_two, p1LinearCoeff, Bool.false_eq_true, ↓reduceIte,
        p_one_ne_zero, mul_one, mul_zero, add_zero] at h0
      exact h0
    · have h1 := hcoeff true 0 true hInT A
      simp only [Fin.sum_univ_two, p1LinearCoeff, ↓reduceIte,
        p_one_ne_zero, mul_zero, mul_one, zero_add] at h1
      exact h1
  rw [← hw, hw0, map_zero]

private theorem p_kodaira_surjective
    (hPoly : T_holo_entire_polynomial_growth)
    (h : MetricField) (E : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (aK : Bool → (Fin 3 → ℂ) → ℂ)
    (hQuot : IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ)
    (x : Point) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r)
    (Ex : MPt →L[ℂ] MPt) (m : MPt → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (k : Bool → ℂ → Bool → ℂ)
    (u : FixedTangent.SpinIndex → Bool → ℂ → Bool → (Fin 3 → ℂ))
    (hm_eq : ∀ y a ζ, m y a ζ = ℓ (x + Ex y) a ζ)
    (hMark : IsOrdinaryMarking O φ m u)
    (hRoot : IsOrdinaryRootCalibration O φ m aK k u)
    (s : Bool → ℂ → Bool → (Fin 3 → ℂ))
    (hs : IsCurveVecSection O φ (fun i j => transJac (φ i j)) (ℓ x) 0 s) :
    ∃ v : MPt, ∀ a ζ j, AtlasInChart O (ℓ x a ζ) j → ∃ t : ℂ,
      s a ζ j - deriv (fun τ : ℂ => atlasCoord φ (ℓ (x + τ • v) a ζ) j) 0 =
        t • curveVel φ (ℓ x) a ζ j := by
  have hm0 : m 0 = ℓ x := by
    funext a ζ; rw [hm_eq 0 a ζ, map_zero, add_zero]
  have ⟨_, _, hAtlas, _, _, _, ⟨rH, hr_rH, _, hHSpec⟩, _, _, _, hEllIn, hLineProps, _, _⟩ := hQuot
  have hxrH : x ∈ ball (0 : Point) rH :=
    mem_ball_zero_iff.mpr (((p_norm_le_norm_toLp2 x).trans_lt hx).trans hr_rH)
  -- Basis matrix with columns `curveVel`, `u 0`, `u 1`
  let M : Bool → ℂ → Bool → Matrix (Fin 3) (Fin 3) ℂ := fun a ζ j =>
    (Matrix.of ![curveVel φ (ℓ x) a ζ j, u 0 a ζ j, u 1 a ζ j])ᵀ
  let coords : Bool → ℂ → Bool → (Fin 3 → ℂ) := fun a ζ j =>
    (M a ζ j)⁻¹.mulVec (s a ζ j)
  have hMdet (a : Bool) (ζ : ℂ) (j : Bool) (hj : AtlasInChart O (ℓ x a ζ) j) :
      (M a ζ j).det ≠ 0 := by
    have hR := hRoot a ζ j (by rwa [hm0])
    rw [hm0] at hR
    have hDetS : (Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ (ℓ x) a ζ j,
        u 0 a ζ j, u 1 a ζ j]).det ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hR; exact zero_ne_one hR
    have hDiag : Matrix.of ![(if a then (1 : ℂ) else -1) • curveVel φ (ℓ x) a ζ j,
        u 0 a ζ j, u 1 a ζ j] =
        Matrix.diagonal ![(if a then (1 : ℂ) else -1), 1, 1] *
          Matrix.of ![curveVel φ (ℓ x) a ζ j, u 0 a ζ j, u 1 a ζ j] := by
      ext row col; rw [Matrix.diagonal_mul]; fin_cases row <;> cases a <;> simp
    rw [hDiag, Matrix.det_mul] at hDetS
    have hDet0 : (Matrix.of ![curveVel φ (ℓ x) a ζ j, u 0 a ζ j, u 1 a ζ j]).det ≠ 0 :=
      right_ne_zero_of_mul hDetS
    simpa only [M, Matrix.det_transpose] using hDet0
  have hExpand (a : Bool) (ζ : ℂ) (j : Bool) (hj : AtlasInChart O (ℓ x a ζ) j) :
      s a ζ j = coords a ζ j 0 • curveVel φ (ℓ x) a ζ j +
        coords a ζ j 1 • u 0 a ζ j + coords a ζ j 2 • u 1 a ζ j := by
    have hmul : (M a ζ j).mulVec (coords a ζ j) = s a ζ j := by
      dsimp only [coords]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hMdet a ζ j hj)),
        Matrix.one_mulVec]
    rw [← hmul]
    ext row
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hCoordsIndep (a : Bool) (ζ : ℂ) (i j : Bool)
      (hi : AtlasInChart O (ℓ x a ζ) i) (hj : AtlasInChart O (ℓ x a ζ) j) :
      coords a ζ j = coords a ζ i := by
    let J := transJac (φ i j) (atlasCoord φ (ℓ x a ζ) i)
    have hMJ : M a ζ j = J * M a ζ i := by
      ext row col
      have hcol (v : Fin 3 → ℂ) : (∑ k : Fin 3, J row k * v k) = (J.mulVec v) row := rfl
      fin_cases col
      · change curveVel φ (ℓ x) a ζ j row = ∑ k : Fin 3, J row k * curveVel φ (ℓ x) a ζ i k
        rw [hcol]
        exact congrFun (p_curveVel_chart_change h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ i j hi hj) row
      · change u 0 a ζ j row = ∑ k : Fin 3, J row k * u 0 a ζ i k
        rw [hcol]
        have hu0 := (hMark.1 0).2.1 a ζ i j (by rwa [hm0]) (by rwa [hm0])
        rw [hm0] at hu0; exact congrFun hu0 row
      · change u 1 a ζ j row = ∑ k : Fin 3, J row k * u 1 a ζ i k
        rw [hcol]
        have hu1 := (hMark.1 1).2.1 a ζ i j (by rwa [hm0]) (by rwa [hm0])
        rw [hm0] at hu1; exact congrFun hu1 row
    have hEq : (M a ζ j).mulVec (coords a ζ j) = (M a ζ j).mulVec (coords a ζ i) := by
      have hL : (M a ζ j).mulVec (coords a ζ j) = s a ζ j := by
        dsimp only [coords]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hMdet a ζ j hj)),
          Matrix.one_mulVec]
      have hR : (M a ζ i).mulVec (coords a ζ i) = s a ζ i := by
        dsimp only [coords]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hMdet a ζ i hi)),
          Matrix.one_mulVec]
      rw [hL, hMJ, ← Matrix.mulVec_mulVec, hR]
      exact hs.2.1 a ζ i j hi hj
    have hinv := congrArg (fun w => (M a ζ j)⁻¹.mulVec w) hEq
    simpa only [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hMdet a ζ j hj)),
      Matrix.one_mulVec] using hinv
  let f : SpinIndex → Bool → ℂ → ℂ := fun A a ζ =>
    coords a ζ (if ‖ζ‖ < 4 / 3 then a else !a) (if A = 0 then 1 else 2)
  have hf_eq (A : SpinIndex) (a : Bool) (ζ : ℂ) (j : Bool) (hj : AtlasInChart O (ℓ x a ζ) j) :
      f A a ζ = coords a ζ j (if A = 0 then 1 else 2) := by
    dsimp only [f]
    by_cases hlt : ‖ζ‖ < 4 / 3
    · simp only [hlt, ↓reduceIte]
      have ha : AtlasInChart O (ℓ x a ζ) a := (hEllIn x a ζ hx hlt).2.1
      exact congrFun (hCoordsIndep a ζ j a hj ha) _
    · simp only [hlt, ↓reduceIte]
      have hgt : 3 / 4 < ‖ζ‖ := by linarith
      have ha : AtlasInChart O (ℓ x a ζ) (!a) :=
        (p_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hgt).2.2.2.1
      exact congrFun (hCoordsIndep a ζ j (!a) hj ha) _
  have hf_diff (A : SpinIndex) (a : Bool) : Differentiable ℂ (f A a) := by
    intro ζ₀
    by_cases hlt : ‖ζ₀‖ < 4 / 3
    · have hOpen : IsOpen {ζ : ℂ | ‖ζ‖ < 4 / 3} := isOpen_lt continuous_norm continuous_const
      have hSub : {ζ : ℂ | ‖ζ‖ < 4 / 3} ⊆ {ζ : ℂ | AtlasInChart O (ℓ x a ζ) a} :=
        fun ζ hζ => (hEllIn x a ζ hx hζ).2.1
      have hNearEq : f A a =ᶠ[𝓝 ζ₀] (fun ζ => coords a ζ a (if A = 0 then 1 else 2)) := by
        filter_upwards [hOpen.mem_nhds hlt] with ζ hζ
        exact hf_eq A a ζ a (hSub hζ)
      have hVelDiff : DifferentiableAt ℂ (fun ζ => curveVel φ (ℓ x) a ζ a) ζ₀ := by
        have hEqV : (fun ζ => curveVel φ (ℓ x) a ζ a) =ᶠ[𝓝 ζ₀]
            (fun ζ => fderiv ℂ (H a) (x, ζ) (0, 1)) := by
          filter_upwards [hOpen.mem_nhds hlt] with ζ hζ
          exact (p_hol_curve_lt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hζ).2
        have hdFH : DifferentiableAt ℂ (fun ζ => fderiv ℂ (H a) (x, ζ)) ζ₀ :=
          ((hHSpec a).1.fderiv (x, ζ₀) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.comp
            (g := fderiv ℂ (H a)) ζ₀ ((differentiableAt_const x).prodMk (p_diff_id ζ₀))
        exact (hdFH.clm_apply (differentiableAt_const ((0 : Point), (1 : ℂ)))).congr_of_eventuallyEq hEqV
      have huDiff (B : SpinIndex) : DifferentiableAt ℂ (fun ζ => u B a ζ a) ζ₀ := by
        have huOn := (hMark.1 B).1 a a
        rw [hm0] at huOn
        exact huOn.differentiableAt (Filter.mem_of_superset (hOpen.mem_nhds hlt) hSub)
      have hsDiff : DifferentiableAt ℂ (fun ζ => s a ζ a) ζ₀ :=
        (hs.1 a a).differentiableAt (Filter.mem_of_superset (hOpen.mem_nhds hlt) hSub)
      have hMDiff (row col : Fin 3) : DifferentiableAt ℂ (fun ζ => M a ζ a row col) ζ₀ := by
        fin_cases col
        · exact differentiableAt_pi.mp hVelDiff row
        · exact differentiableAt_pi.mp (huDiff 0) row
        · exact differentiableAt_pi.mp (huDiff 1) row
      have hCoordsDiff : DifferentiableAt ℂ (fun ζ => coords a ζ a (if A = 0 then 1 else 2)) ζ₀ := by
        change DifferentiableAt ℂ (fun ζ => ∑ l : Fin 3,
          (M a ζ a)⁻¹ (if A = 0 then 1 else 2) l * s a ζ a l) ζ₀
        exact DifferentiableAt.fun_sum (fun l _ =>
          (p_differentiableAt_inv3 (fun ζ => M a ζ a) ζ₀ (hMdet a ζ₀ a (hSub hlt)) hMDiff _ l).fun_mul
            (differentiableAt_pi.mp hsDiff l))
      exact hCoordsDiff.congr_of_eventuallyEq hNearEq
    · have hgt : 3 / 4 < ‖ζ₀‖ := by linarith
      have hOpen : IsOpen {ζ : ℂ | 3 / 4 < ‖ζ‖} := isOpen_lt continuous_const continuous_norm
      have hSub : {ζ : ℂ | 3 / 4 < ‖ζ‖} ⊆ {ζ : ℂ | AtlasInChart O (ℓ x a ζ) (!a)} :=
        fun ζ hζ => (p_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hζ).2.2.2.1
      have hNearEq : f A a =ᶠ[𝓝 ζ₀] (fun ζ => coords a ζ (!a) (if A = 0 then 1 else 2)) := by
        filter_upwards [hOpen.mem_nhds hgt] with ζ hζ
        exact hf_eq A a ζ (!a) (hSub hζ)
      have hVelDiff : DifferentiableAt ℂ (fun ζ => curveVel φ (ℓ x) a ζ (!a)) ζ₀ := by
        obtain ⟨hne, hinv, _, _, _⟩ := p_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ₀ hgt
        have hEqV : (fun ζ => curveVel φ (ℓ x) a ζ (!a)) =ᶠ[𝓝 ζ₀]
            (fun ζ => (-((ζ ^ 2)⁻¹)) • fderiv ℂ (H (!a)) (x, ζ⁻¹) (0, 1)) := by
          filter_upwards [hOpen.mem_nhds hgt] with ζ hζ
          exact (p_hol_curve_gt h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx a ζ hζ).2
        have hdFH : DifferentiableAt ℂ (fun ζ => fderiv ℂ (H (!a)) (x, ζ⁻¹)) ζ₀ :=
          ((hHSpec (!a)).1.fderiv (x, ζ₀⁻¹) ⟨hxrH, mem_ball_zero_iff.mpr (by linarith)⟩).differentiableAt.comp
            (g := fderiv ℂ (H (!a))) ζ₀ ((differentiableAt_const x).prodMk ((p_diff_id ζ₀).inv hne))
        have hSq : DifferentiableAt ℂ (fun ζ : ℂ => ζ ^ 2) ζ₀ := by
          have hmul : DifferentiableAt ℂ (fun ζ : ℂ => ζ * ζ) ζ₀ :=
            (p_diff_id ζ₀).fun_mul (p_diff_id ζ₀)
          have heq : (fun ζ : ℂ => ζ * ζ) = (fun ζ : ℂ => ζ ^ 2) := by
            funext ζ; rw [sq]
          rwa [heq] at hmul
        have hInv : DifferentiableAt ℂ (fun ζ : ℂ => (ζ ^ 2)⁻¹) ζ₀ :=
          hSq.inv (pow_ne_zero 2 hne)
        have hSc : DifferentiableAt ℂ (fun ζ : ℂ => -((ζ ^ 2)⁻¹)) ζ₀ := by
          have h1 : DifferentiableAt ℂ (fun ζ : ℂ => (0 : ℂ) - (ζ ^ 2)⁻¹) ζ₀ :=
            (differentiableAt_const (0 : ℂ)).fun_sub hInv
          have heq : (fun ζ : ℂ => (0 : ℂ) - (ζ ^ 2)⁻¹) = (fun ζ : ℂ => -((ζ ^ 2)⁻¹)) := by
            funext ζ; rw [zero_sub]
          rwa [heq] at h1
        exact (hSc.smul (hdFH.clm_apply (differentiableAt_const ((0 : Point), (1 : ℂ))))).congr_of_eventuallyEq hEqV
      have huDiff (B : SpinIndex) : DifferentiableAt ℂ (fun ζ => u B a ζ (!a)) ζ₀ := by
        have huOn := (hMark.1 B).1 a (!a)
        rw [hm0] at huOn
        exact huOn.differentiableAt (Filter.mem_of_superset (hOpen.mem_nhds hgt) hSub)
      have hsDiff : DifferentiableAt ℂ (fun ζ => s a ζ (!a)) ζ₀ :=
        (hs.1 a (!a)).differentiableAt (Filter.mem_of_superset (hOpen.mem_nhds hgt) hSub)
      have hMDiff (row col : Fin 3) : DifferentiableAt ℂ (fun ζ => M a ζ (!a) row col) ζ₀ := by
        fin_cases col
        · exact differentiableAt_pi.mp hVelDiff row
        · exact differentiableAt_pi.mp (huDiff 0) row
        · exact differentiableAt_pi.mp (huDiff 1) row
      have hCoordsDiff : DifferentiableAt ℂ (fun ζ => coords a ζ (!a) (if A = 0 then 1 else 2)) ζ₀ := by
        change DifferentiableAt ℂ (fun ζ => ∑ l : Fin 3,
          (M a ζ (!a))⁻¹ (if A = 0 then 1 else 2) l * s a ζ (!a) l) ζ₀
        exact DifferentiableAt.fun_sum (fun l _ =>
          (p_differentiableAt_inv3 (fun ζ => M a ζ (!a)) ζ₀ (hMdet a ζ₀ (!a) (hSub hgt)) hMDiff _ l).fun_mul
            (differentiableAt_pi.mp hsDiff l))
      exact hCoordsDiff.congr_of_eventuallyEq hNearEq
  have hf_trans (A : SpinIndex) (ζ : ℂ) (hζ : ζ ≠ 0) :
      f A false ζ = ζ ^ 1 * f A true ζ⁻¹ := by
    have hCh : ∃ j : Bool, AtlasInChart O (ℓ x false ζ) j ∧ AtlasInChart O (ℓ x true ζ⁻¹) j := by
      by_cases hlt : ‖ζ‖ < 4 / 3
      · have h1 := (hEllIn x false ζ hx hlt).2.1
        have hsame : AtlasSame O φ (ℓ x true ζ⁻¹) (ℓ x false ζ) :=
          ((hLineProps x hx).1 true ζ⁻¹ false ζ).mp
            (Or.inr ⟨by decide, inv_ne_zero hζ, (inv_inv ζ).symm⟩)
        exact ⟨false, h1, (p_atlasSame_inChart hAtlas hsame h1).1⟩
      · have hgt : 3 / 4 < ‖ζ‖ := by linarith
        have h1 := (p_ell_out h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx false ζ hgt).2.2.2.1
        have hsame : AtlasSame O φ (ℓ x true ζ⁻¹) (ℓ x false ζ) :=
          ((hLineProps x hx).1 true ζ⁻¹ false ζ).mp
            (Or.inr ⟨by decide, inv_ne_zero hζ, (inv_inv ζ).symm⟩)
        exact ⟨true, h1, (p_atlasSame_inChart hAtlas hsame h1).1⟩
    obtain ⟨j, hj1, hj2⟩ := hCh
    have hsEq : s false ζ j = s true ζ⁻¹ j := by
      have h0 := hs.2.2 ζ j hζ hj1 hj2
      simpa only [zpow_zero, one_smul] using h0
    have huEq (B : SpinIndex) : u B false ζ j = ζ⁻¹ • u B true ζ⁻¹ j := by
      have h0 := (hMark.1 B).2.2 ζ j hζ (by rwa [hm0]) (by rwa [hm0])
      simpa only [zpow_neg_one] using h0
    have hvEq := p_curveVel_p1_swap h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx ζ hζ j hj1 hj2
    have hE1 := hExpand false ζ j hj1
    have hE2 := hExpand true ζ⁻¹ j hj2
    rw [hsEq, hE2, hvEq, huEq 0, huEq 1, smul_smul, smul_smul, smul_smul] at hE1
    have hcomb :
        (coords true ζ⁻¹ j 0 - coords false ζ j 0 * (-((ζ ^ 2)⁻¹))) • curveVel φ (ℓ x) true ζ⁻¹ j +
        (coords true ζ⁻¹ j 1 - coords false ζ j 1 * ζ⁻¹) • u 0 true ζ⁻¹ j +
        (coords true ζ⁻¹ j 2 - coords false ζ j 2 * ζ⁻¹) • u 1 true ζ⁻¹ j = 0 := by
      ext k
      have hk := congrFun hE1 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
      linear_combination hk
    have hLI := hMark.2.1 true ζ⁻¹ j (by rwa [hm0])
    rw [hm0] at hLI
    have hzero := Fintype.linearIndependent_iff.mp hLI
      ![coords true ζ⁻¹ j 0 - coords false ζ j 0 * (-((ζ ^ 2)⁻¹)),
        coords true ζ⁻¹ j 1 - coords false ζ j 1 * ζ⁻¹,
        coords true ζ⁻¹ j 2 - coords false ζ j 2 * ζ⁻¹] (by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hcomb)
    rw [hf_eq A false ζ j hj1, hf_eq A true ζ⁻¹ j hj2, pow_one]
    fin_cases A
    · have h1 : coords true ζ⁻¹ j 1 - coords false ζ j 1 * ζ⁻¹ = 0 := hzero 1
      have h2 : coords false ζ j 1 * ζ⁻¹ = coords true ζ⁻¹ j 1 := by linear_combination -h1
      calc coords false ζ j 1 = ζ * (coords false ζ j 1 * ζ⁻¹) := by field_simp [hζ]
        _ = ζ * coords true ζ⁻¹ j 1 := by rw [h2]
    · have h1 : coords true ζ⁻¹ j 2 - coords false ζ j 2 * ζ⁻¹ = 0 := hzero 2
      have h2 : coords false ζ j 2 * ζ⁻¹ = coords true ζ⁻¹ j 2 := by linear_combination -h1
      calc coords false ζ j 2 = ζ * (coords false ζ j 2 * ζ⁻¹) := by field_simp [hζ]
        _ = ζ * coords true ζ⁻¹ j 2 := by rw [h2]
  -- Apply `T_holo_entire_polynomial_growth` for `n = 1` to conclude `f A` is linear (`𝒪(1)`)
  let w : MPt := fun idx =>
    if idx.2 = 0 then (Nat.factorial 0 : ℂ)⁻¹ * iteratedDeriv 0 (f idx.1 false) 0
    else (Nat.factorial 1 : ℂ)⁻¹ * iteratedDeriv 1 (f idx.1 false) 0
  have hf_lin (A : SpinIndex) (a : Bool) (ζ : ℂ) :
      f A a ζ = ∑ A' : SpinIndex, w (A, A') * p1LinearCoeff a ζ A' := by
    have hFalse (z : ℂ) : f A false z = w (A, 0) + w (A, 1) * z := by
      have hP := hPoly 1 (f A false) (f A true) (hf_diff A false) (hf_diff A true).continuous
        (hf_trans A) z
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        mul_one] at hP
      simpa only [w, p_one_ne_zero, ↓reduceIte] using hP
    cases a
    · simp only [Fin.sum_univ_two, p1LinearCoeff, Bool.false_eq_true, ↓reduceIte, p_one_ne_zero, mul_one]
      exact hFalse ζ
    · have hTrue (ξ : ℂ) : f A true ξ = w (A, 0) * ξ + w (A, 1) := by
        have hTrueNe (z : ℂ) (hz : z ≠ 0) : f A true z = w (A, 0) * z + w (A, 1) := by
          have ht := hf_trans A z⁻¹ (inv_ne_zero hz)
          rw [inv_inv, pow_one, hFalse z⁻¹] at ht
          have hmul := congrArg (fun c => z * c) ht
          have h1 : z * (z⁻¹ * f A true z) = f A true z := by field_simp [hz]
          have h2 : z * (w (A, 0) + w (A, 1) * z⁻¹) = w (A, 0) * z + w (A, 1) := by field_simp [hz]
          rw [h1, h2] at hmul
          exact hmul.symm
        by_cases hξ : ξ = 0
        · subst hξ
          have hlim1 : Tendsto (f A true) (nhdsWithin 0 {0}ᶜ) (𝓝 (f A true 0)) :=
            ((hf_diff A true).continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
          have hlim2 : Tendsto (fun z : ℂ => w (A, 0) * z + w (A, 1))
              (nhdsWithin 0 {0}ᶜ) (𝓝 (w (A, 0) * 0 + w (A, 1))) :=
            (((continuous_const.mul continuous_id).add continuous_const).tendsto 0).mono_left
              (nhdsWithin_le_nhds (s := {0}ᶜ))
          have hev : f A true =ᶠ[nhdsWithin 0 {0}ᶜ] (fun z : ℂ => w (A, 0) * z + w (A, 1)) := by
            filter_upwards [self_mem_nhdsWithin] with z hz
            exact hTrueNe z hz
          exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
        · exact hTrueNe ξ hξ
      simp only [Fin.sum_univ_two, p1LinearCoeff, ↓reduceIte, p_one_ne_zero, mul_one]
      exact hTrue ζ
  refine ⟨Ex w, fun a ζ j hj => ?_⟩
  obtain ⟨t', ht'⟩ := hMark.2.2 w a ζ j (by rwa [hm0])
  have hmPath : (fun τ : ℂ => atlasCoord φ (m (τ • w) a ζ) j) =
      fun τ : ℂ => atlasCoord φ (ℓ (x + τ • Ex w) a ζ) j := by
    funext τ; rw [hm_eq (τ • w) a ζ, map_smul]
  rw [hmPath, hm0] at ht'
  refine ⟨coords a ζ j 0 - t', ?_⟩
  have hC1 : coords a ζ j 1 = f 0 a ζ := by
    simpa only [↓reduceIte] using (hf_eq 0 a ζ j hj).symm
  have hC2 : coords a ζ j 2 = f 1 a ζ := by
    simpa only [p_one_ne_zero, ↓reduceIte] using (hf_eq 1 a ζ j hj).symm
  have hS := hExpand a ζ j hj
  rw [hC1, hC2, hf_lin 0 a ζ, hf_lin 1 a ζ] at hS
  rw [hS]
  have hsum2 : (∑ A : SpinIndex, (∑ A' : SpinIndex, w (A, A') * p1LinearCoeff a ζ A') • u A a ζ j) =
      (∑ A' : SpinIndex, w (0, A') * p1LinearCoeff a ζ A') • u 0 a ζ j +
      (∑ A' : SpinIndex, w (1, A') * p1LinearCoeff a ζ A') • u 1 a ζ j := by
    rw [Fin.sum_univ_two]
  rw [hsum2] at ht'
  ext k
  have hk := congrFun ht' k
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
  linear_combination -hk

/-! ### Part 4: Scalar curvature label identity and core Lemma 7.2 assembly -/

private theorem p_label_eq_markScalarCurvature_div_four (Λ : ℂ) (h : MetricField) (ρ : ℝ)
    (hNorm : IsMarkedNormalEinsteinOn Λ h ρ) :
    Λ = markScalarCurvature h / 4 := by
  have h0ball : (0 : Point) ∈ ball (0 : Point) ρ := mem_ball_self hNorm.1
  have hRic0 := (hNorm.2.2 0 h0ball).2.2.2.1
  have hInv0 : ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h 0 = metric := by
    change (h 0)⁻¹ = metric
    rw [hNorm.2.1]
    exact Matrix.inv_eq_right_inv metric_mul_self
  have hScal : markScalarCurvature h = 4 * Λ := by
    unfold markScalarCurvature
    have hsum : (∑ b : Index, ∑ c : Index,
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h 0 b c *
          WaveMetricGeometry.ricci h (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h) 0 b c) =
        Λ * ∑ b : Index, (metric * metric) b b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      rw [hRic0 b c, hInv0, hNorm.2.1, metric_symmetric b c]
      ring
    rw [hsum, metric_mul_self]
    have htr : (∑ b : Index, (1 : Matrix Index Index ℂ) b b) = 4 := by
      simp only [Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_num
    rw [htr]; ring
  rw [hScal]; ring

private theorem slb_spinQuad_add (B₁ B₂ : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (B₁ + B₂) a ζ = alphaSpinQuad B₁ a ζ + alphaSpinQuad B₂ a ζ := by
  simp only [alphaSpinQuad, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem slb_spinQuad_smul (c : ℂ) (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (c • B) a ζ = c * alphaSpinQuad B a ζ := by
  simp only [alphaSpinQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem slb_spinQuad_sum {ι : Type} (s : Finset ι)
    (B : ι → Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (∑ i ∈ s, B i) a ζ = ∑ i ∈ s, alphaSpinQuad (B i) a ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alphaSpinQuad]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, slb_spinQuad_add, ih]

private theorem slb_alphaThetaForm_eq_sum (h : MetricField) (E : Point → Matrix Index Index ℂ)
    (a : Bool) (p W : Point × ℂ) :
    alphaThetaForm h E a p W =
      (if a then W.2 else -W.2) +
        ∑ m : Index, W.1 m * alphaSpinQuad (primedSpinConn h E p.1 m) a p.2 := by
  unfold alphaThetaForm primedSpinConnDir
  rw [slb_spinQuad_sum]
  congr 1
  exact Finset.sum_congr rfl fun m _ => slb_spinQuad_smul _ _ _ _

private theorem slb_alphaThetaForm_alphaFieldNorm_zero (h : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex) (p : Point × ℂ) :
    alphaThetaForm h E a p (alphaFieldNorm h E a A p) = 0 := by
  have hlin : ∀ W₁ W₂, alphaThetaForm h E a p (W₁ + W₂) =
      alphaThetaForm h E a p W₁ + alphaThetaForm h E a p W₂ := by
    intro W₁ W₂
    simp only [slb_alphaThetaForm_eq_sum, Prod.snd_add, Prod.fst_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    cases a <;> simp <;> ring
  have hsmul : ∀ (c : ℂ) W, alphaThetaForm h E a p (c • W) = c * alphaThetaForm h E a p W := by
    intro c W
    simp only [slb_alphaThetaForm_eq_sum, Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      mul_assoc, mul_add, Finset.mul_sum]
    cases a <;> simp
  have hfield : ∀ C : SpinIndex, alphaThetaForm h E a p (alphaField h E a C p) = 0 := by
    intro C
    dsimp only [alphaField, alphaHorizLift, alphaThetaForm]
    cases a <;> simp
  unfold alphaFieldNorm
  rw [Fin.sum_univ_two, hlin, hsmul, hsmul, hfield 0, hfield 1]
  ring


/-- Use the horizontal identity on the supplied flat commuting parent.
Then the Kodaira and calibration arguments of Lemma 7.2 apply to these lines. -/
theorem S_7_2_fixed_quotient_descent_v1_v1
    (hDescThm : T_7_2_alpha_form_descent)
    (hCalThm : T_7_2_universal_calibration)
    (hPoly : T_holo_entire_polynomial_growth) :
    T_7_2_fixed_quotient_descent_v1 := by
  intro Λ h ρ E R₀ r U O φ Ψ H Γ ℓ hNorm hRad hWeyl hR₀ρ hFlat hQuot
  have hR₀pos := hFlat.1
  obtain ⟨tFactor, lam, aK, τ, hTFDiff, hTFBase, hLamBundle, hLamSlice,
    hTauDiff, hTauTrans, hTauDescent, hAKDiff, hAKTrans, hAKDescent⟩ :=
    hDescThm Λ h ρ E R₀ r U O φ Ψ H Γ ℓ hNorm hRad hWeyl hR₀pos hR₀ρ (fun a p hp1 hp2 =>
      let hf := hFlat.2 a p hp1 hp2
      ⟨hf.1, fun A => ⟨(hf.2.1 A).1, (hf.2.1 A).2,
        slb_alphaThetaForm_alphaFieldNorm_zero h E a A p⟩,
        hf.2.2.2.1, hf.2.2.2.2⟩) hQuot
  have hCal := hCalThm Λ h ρ E R₀ r U O φ Ψ H Γ ℓ tFactor lam aK τ
    hNorm hRad hR₀pos hR₀ρ hQuot hTFDiff hTFBase hLamBundle hLamSlice
    hTauTrans hTauDescent hAKTrans hAKDescent
  have ⟨hr_pos, _, hAtlas, _, _, _, _, _, _, hEllHol, _, _, _, _⟩ := hQuot
  have h0in : ‖(WithLp.toLp 2 (0 : Point) : EuclideanSpace ℂ Index)‖ < r := by
    have hz : (WithLp.toLp 2 (0 : Point) : EuclideanSpace ℂ Index) = 0 := rfl
    rw [hz, norm_zero]; exact hr_pos
  obtain ⟨Ex₀, m₀, κ, u₀, hEx₀_eq, _, hm₀_eq, _, _, _, _, hMark₀, hCal₀, hRoot₀⟩ := hCal 0 h0in
  have hm₀_id : m₀ = ℓ := by
    funext y a ζ
    rw [hm₀_eq y a ζ, hEx₀_eq y, hRad.1, Matrix.one_mulVec, zero_add]
  rw [hm₀_id] at hMark₀ hCal₀ hRoot₀
  let β : Bool → Bool → (Fin 3 → ℂ) → ℂ := fun _ _ _ => 0
  have hNhds : {x : Point | ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r} ∈ 𝓝 (0 : MPt) :=
    p_l2_ball_mem_nhds r hr_pos
  have hDataPartial : IsOrdinaryDataPartial U O φ ℓ lam aK τ β κ := by
    refine ⟨hAtlas, hLamBundle, ⟨_, hNhds, hEllHol⟩, ?_,
      ⟨u₀ 0, u₀ 1, hMark₀.1 0, hMark₀.1 1, hMark₀.2.1⟩,
      hAKDiff, hAKTrans, hTauDiff, hTauTrans,
      fun i j => differentiableOn_const 0,
      fun i j l y _ _ => by simp [β],
      hCal₀.1, hCal₀.2.1, hCal₀.2.2.1, hCal₀.2.2.2.1, hCal₀.2.2.2.2⟩
    filter_upwards [hNhds] with x hx
    obtain ⟨Ex, m, k, u, _, hEx_inj, hm_eq, _, _, _, hEmb, hMark, _, hRoot⟩ := hCal x hx
    have hm0 : m 0 = ℓ x := by funext a ζ; rw [hm_eq 0 a ζ, map_zero, add_zero]
    rw [hm0] at hEmb
    refine ⟨hEmb, ?_, ?_⟩
    · exact p_kodaira_injective h E R₀ r U O φ Ψ H Γ ℓ hQuot x hx Ex m u hEx_inj hm_eq hMark
    · intro s hs
      exact p_kodaira_surjective hPoly h E R₀ r U O φ Ψ H Γ ℓ aK hQuot x hx Ex m k u hm_eq hMark hRoot s hs
  have hUnlabeled : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ :=
    ⟨hDataPartial, u₀, hMark₀, hRoot₀⟩
  have hPhysScale : IsOrdinaryPhysicalScale O φ ℓ lam aK τ h := by
    refine ⟨(hNorm.2.2 0 (mem_ball_self hNorm.1)).1, ?_⟩
    filter_upwards [hNhds] with x hx
    obtain ⟨Ex, m, k, u, _, _, _, hOrth, hHolM, hSameM, hEmb, hMark, hCalM, hRootM⟩ := hCal x hx
    exact ⟨Ex, m, k, u, hOrth, hHolM, hSameM, hEmb, hMark, hCalM, hRootM⟩
  have hLabel : IsOrdinaryLabel O φ ℓ lam aK τ Λ :=
    ⟨h, hPhysScale, p_label_eq_markScalarCurvature_div_four Λ h ρ hNorm⟩
  exact ⟨tFactor, lam, aK, τ, hTFDiff, hTFBase, hLamBundle, hLamSlice, hTauDescent,
    hAKDescent, κ, ⟨hUnlabeled, hLabel⟩, hPhysScale⟩

end ProjectiveTwistorEinsteinGerms.Cards
