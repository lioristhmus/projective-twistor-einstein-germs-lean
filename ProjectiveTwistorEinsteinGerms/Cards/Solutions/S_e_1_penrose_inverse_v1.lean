module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_complete_fiber_splitting
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_coboundary_contour_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_annulus_cauchy_integral
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_interval_integral_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_entire_negative_growth_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Proof of Theorem E.1 (Stage 3): Parallel line frame, radial primitive `u_a`, fixed `ℂ`-linear
# inverse `K_Z`, curved contour `P_Z`, §E.4 bounded coboundary, and `OrdinaryClassEquiv`
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Complex Set Metric Filter
open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators Matrix Topology

private theorem e1p_clm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L₁ L₂ : E →L[ℂ] F) (v : E) :
    (L₁ + L₂) v = L₁ v + L₂ v := rfl

private theorem e1p_clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (L : E →L[ℂ] F) (v : E) :
    (c • L) v = c • L v := rfl

private theorem e1p_two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

private theorem e1p_ci_add {c : ℂ} {R : ℝ} {f g : ℂ → ℂ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    CircleIntegrable (fun z => f z + g z) c R := hf.add hg

private theorem e1p_fin2_basis (lam : Fin 2 → ℂ) :
    lam = lam 0 • Pi.single (0 : Fin 2) (1 : ℂ) + lam 1 • Pi.single (1 : Fin 2) (1 : ℂ) := by
  funext i; fin_cases i <;> simp

private theorem e1p_fin2_single_comb {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (v : SpinIndex → E) (A : SpinIndex) :
    (Pi.single A (1 : ℂ) : Fin 2 → ℂ) 0 • v 0 + (Pi.single A (1 : ℂ) : Fin 2 → ℂ) 1 • v 1 = v A := by
  fin_cases A
  · change (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0 • v 0 +
      (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 1 • v 1 = v 0
    simp
  · change (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0 • v 0 +
      (Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 1 • v 1 = v 1
    simp

private theorem e1p_norm_fin2_le (lam : Fin 2 → ℂ) (i : Fin 2) : ‖lam i‖ ≤ ‖lam‖ :=
  norm_le_pi_norm lam i

private theorem e1p_alphaFree_norm_le (a : Bool) (x : Point) : ‖e1AlphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro A
  cases a
  · exact norm_le_pi_norm x (A, 1)
  · exact norm_le_pi_norm x (A, 0)

private theorem e1p_alphaFree_section_opp (z : Fin 3 → ℂ) :
    e1AlphaFree true (e1AlphaSection false z).1 = ![z 0, z 1] := by
  funext A
  fin_cases A <;> simp [e1AlphaFree, e1AlphaU, e1AlphaSection, e1AlphaMkPoint]

private theorem e1p_alphaFree_section_self (a : Bool) (z : Fin 3 → ℂ) :
    e1AlphaFree a (e1AlphaSection a z).1 = 0 := by
  funext A
  cases a <;> fin_cases A <;> simp [e1AlphaFree, e1AlphaU, e1AlphaV, e1AlphaSection, e1AlphaMkPoint]

private theorem e1p_smul_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} {v : E} (hv : v ∈ ball (0 : E) r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s : ℂ) • v ∈ ball (0 : E) r := by
  rw [mem_ball_zero_iff] at hv ⊢
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hle : s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
  linarith

private theorem e1p_hasDerivAt_ofReal (s : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by
  have h := Complex.ofRealCLM.hasDerivAt (x := s)
  have heq : (⇑Complex.ofRealCLM : ℝ → ℂ) = fun t : ℝ => (t : ℂ) := funext Complex.ofRealCLM_apply
  rw [heq] at h
  dsimp only at h
  rwa [Complex.ofReal_one] at h

private theorem e1p_hasDerivAt_ofReal_one_sub (t : ℝ) :
    HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t := by
  have heq : (fun s : ℝ => ((1 - s : ℝ) : ℂ)) = fun s : ℝ => (1 : ℂ) - (s : ℂ) := by
    funext s; push_cast; rfl
  rw [heq]
  have h := (hasDerivAt_const t (1 : ℂ)).fun_sub (e1p_hasDerivAt_ofReal t)
  rwa [zero_sub] at h

private theorem e1p_contAt_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X → Y} {x : X} (hg : ContinuousAt g x)
    {f : Y → Z} (hf : ContinuousAt f (g x)) :
    ContinuousAt (fun y => f (g y)) x := by
  have h : ContinuousAt (f ∘ g) x := hf.comp hg
  exact h

private theorem e1p_contWithinAt_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : X → Y} {s : Set X} {x : X} (hg : ContinuousWithinAt g s x)
    {f : Y → Z} (hf : ContinuousAt f (g x)) :
    ContinuousWithinAt (fun y => f (g y)) s x := by
  have h : ContinuousWithinAt (f ∘ g) s x := hf.comp_continuousWithinAt hg
  exact h

private theorem e1p_diffAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {x : E} (hg : DifferentiableAt ℂ g x)
    {f : F → G} (hf : DifferentiableAt ℂ f (g x)) :
    DifferentiableAt ℂ (fun y => f (g y)) x := by
  have h : DifferentiableAt ℂ (f ∘ g) x := hf.comp x hg
  exact h

private theorem e1p_diffWithinAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {s : Set E} {x : E} (hg : DifferentiableWithinAt ℂ g s x)
    {f : F → G} (hf : DifferentiableAt ℂ f (g x)) :
    DifferentiableWithinAt ℂ (fun y => f (g y)) s x := by
  have h : DifferentiableWithinAt ℂ (f ∘ g) s x := hf.comp_differentiableWithinAt x hg
  exact h

private theorem e1p_diffAt_left {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E₁ × E₂ → G} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℂ f (x, y)) :
    DifferentiableAt ℂ (fun u => f (u, y)) x := by
  have hg : DifferentiableAt ℂ (fun u : E₁ => (u, y)) x :=
    (differentiableAt_id (x := x)).prodMk (differentiableAt_const y)
  exact e1p_diffAt_comp hg hf

private theorem e1p_diffAt_right {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E₁ × E₂ → G} {x : E₁} {y : E₂}
    (hf : DifferentiableAt ℂ f (x, y)) :
    DifferentiableAt ℂ (fun v => f (x, v)) y := by
  have hg : DifferentiableAt ℂ (fun v : E₂ => (x, v)) y :=
    (differentiableAt_const x).prodMk (differentiableAt_id (x := y))
  exact e1p_diffAt_comp hg hf

private theorem e1p_hasFDerivAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {g' : E →L[ℂ] F} {x : E} (hg : HasFDerivAt g g' x)
    {f : F → G} {f' : F →L[ℂ] G} (hf : HasFDerivAt f f' (g x)) :
    HasFDerivAt (fun y => f (g y)) (f'.comp g') x := by
  have h : HasFDerivAt (f ∘ g) (f'.comp g') x := hf.comp x hg
  exact h

private theorem e1p_analyticAt_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : E → F} {x : E} (hg : AnalyticAt ℂ g x)
    {f : F → G} (hf : AnalyticAt ℂ f (g x)) :
    AnalyticAt ℂ (fun y => f (g y)) x := by
  have h : AnalyticAt ℂ (f ∘ g) x := hf.comp hg
  exact h

private theorem e1p_analyticAt_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E}
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a := by
  have h1 : AnalyticAt ℂ ((ContinuousLinearMap.inl ℂ F G) ∘ f) a :=
    ((ContinuousLinearMap.inl ℂ F G).analyticAt (f a)).comp hf
  have h2 : AnalyticAt ℂ ((ContinuousLinearMap.inr ℂ F G) ∘ g) a :=
    ((ContinuousLinearMap.inr ℂ F G).analyticAt (g a)).comp hg
  have heq : (fun x => (f x, g x)) =
      ((ContinuousLinearMap.inl ℂ F G ∘ f) + (ContinuousLinearMap.inr ℂ F G ∘ g)) := by
    funext x; apply Prod.ext <;> simp
  rw [heq]
  exact h1.add h2

private theorem e1p_analyticAt_left {E₁ E₂ G : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E₁ × E₂ → G} {x : E₁} {y : E₂}
    (hf : AnalyticAt ℂ f (x, y)) :
    AnalyticAt ℂ (fun u => f (u, y)) x := by
  have hg : AnalyticAt ℂ (fun u : E₁ => (u, y)) x :=
    e1p_analyticAt_prodMk (analyticAt_id (𝕜 := ℂ)) analyticAt_const
  exact e1p_analyticAt_comp hg hf

/-! ### Section 1: Radial Poincaré primitive and radial constancy lemmas -/

private theorem e1p_radial_poincare (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood)
    {W : Set (Fin 3 → ℂ)} {r' : ℝ} {ω : SpinIndex → (Fin 2 → ℂ) × (Fin 3 → ℂ) → ℂ}
    (hW : IsOpen W)
    (hω : ∀ A : SpinIndex, AnalyticOnNhd ℂ (ω A) (ball (0 : Fin 2 → ℂ) r' ×ˢ W))
    (hclosed : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r', ∀ z ∈ W,
      fderiv ℂ (fun mu => ω 1 (mu, z)) lam (Pi.single 0 1) =
        fderiv ℂ (fun mu => ω 0 (mu, z)) lam (Pi.single 1 1)) :
    let I : (Fin 2 → ℂ) × (Fin 3 → ℂ) → ℂ := fun q =>
      ∫ s in (0 : ℝ)..1, (q.1 0 * ω 0 ((s : ℂ) • q.1, q.2) + q.1 1 * ω 1 ((s : ℂ) • q.1, q.2))
    AnalyticOnNhd ℂ I (ball (0 : Fin 2 → ℂ) r' ×ˢ W) ∧
    (∀ z ∈ W, I (0, z) = 0) ∧
    (∀ lam ∈ ball (0 : Fin 2 → ℂ) r', ∀ z ∈ W, ∀ A : SpinIndex,
      fderiv ℂ (fun mu => I (mu, z)) lam (Pi.single A 1) = ω A (lam, z)) := by
  dsimp only
  set Ω : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ)) := ball (0 : Fin 2 → ℂ) r' ×ˢ W
  have hΩ : IsOpen Ω := isOpen_ball.prod hW
  set Φ : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) → ℝ → ℂ := fun q s =>
    q.1 0 * ω 0 ((s : ℂ) • q.1, q.2) + q.1 1 * ω 1 ((s : ℂ) • q.1, q.2)
  have hmap_mem : ∀ q ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, ((s : ℂ) • q.1, q.2) ∈ Ω := fun q hq s hs =>
    ⟨e1p_smul_mem_ball hq.1 hs, hq.2⟩
  have hΦ_cont : ContinuousOn (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ => Φ p.1 p.2)
      (Ω ×ˢ Icc (0 : ℝ) 1) := by
    have hmap_cont : Continuous (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ =>
        ((p.2 : ℂ) • p.1.1, p.1.2)) :=
      ((Complex.continuous_ofReal.comp continuous_snd).smul
        (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)
    have hω_cont : ∀ A : SpinIndex, ContinuousOn
        (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ => ω A ((p.2 : ℂ) • p.1.1, p.1.2))
        (Ω ×ˢ Icc (0 : ℝ) 1) := fun A =>
      (hω A).continuousOn.comp hmap_cont.continuousOn (fun p hp => hmap_mem p.1 hp.1 p.2 hp.2)
    have hcoord : ∀ A : SpinIndex,
        Continuous (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ => p.1.1 A) := fun A =>
      (continuous_apply A).comp (continuous_fst.comp continuous_fst)
    exact ((hcoord 0).continuousOn.mul (hω_cont 0)).add ((hcoord 1).continuousOn.mul (hω_cont 1))
  have hΦ_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun q => Φ q s) Ω := by
    intro s hs
    have hmap_diff : Differentiable ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => ((s : ℂ) • q.1, q.2)) :=
      (differentiable_fst.const_smul (s : ℂ)).prodMk differentiable_snd
    have hωs : ∀ A : SpinIndex, DifferentiableOn ℂ
        (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => ω A ((s : ℂ) • q.1, q.2)) Ω := fun A =>
      (hω A).differentiableOn.comp hmap_diff.differentiableOn (fun q hq => hmap_mem q hq s hs)
    have hc0 : DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => q.1 0) Ω :=
      ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))).differentiable.differentiableOn
    have hc1 : DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => q.1 1) Ω :=
      ((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 3 → ℂ))).differentiable.differentiableOn
    exact (hc0.fun_mul (hωs 0)).fun_add (hc1.fun_mul (hωs 1))
  have hI_diff := (hIntFDeriv ((Fin 2 → ℂ) × (Fin 3 → ℂ)) Ω Φ 0 1 hΩ zero_le_one hΦ_cont hΦ_diff).1
  refine ⟨hOsgood _ Ω _ hΩ hI_diff, ?_, ?_⟩
  · intro z _
    simp
  · intro lam hlam z hz A
    set Ψ : (Fin 2 → ℂ) → ℝ → ℂ := fun mu s => Φ (mu, z) s
    have hΨ_cont : ContinuousOn (fun p : (Fin 2 → ℂ) × ℝ => Ψ p.1 p.2)
        (ball (0 : Fin 2 → ℂ) r' ×ˢ Icc (0 : ℝ) 1) :=
      hΦ_cont.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
        (fun p hp => ⟨⟨hp.1, hz⟩, hp.2⟩)
    have hΨ_diff : ∀ s ∈ Icc (0 : ℝ) 1,
        DifferentiableOn ℂ (fun mu => Ψ mu s) (ball (0 : Fin 2 → ℂ) r') := fun s hs =>
      (hΦ_diff s hs).comp (differentiable_id.prodMk (differentiable_const z)).differentiableOn
        (fun mu hmu => ⟨hmu, hz⟩)
    have hfd := (hIntFDeriv (Fin 2 → ℂ) (ball (0 : Fin 2 → ℂ) r') Ψ 0 1 isOpen_ball zero_le_one
      hΨ_cont hΨ_diff).2 lam hlam (Pi.single A (1 : ℂ))
    change fderiv ℂ (fun mu => ∫ s in (0 : ℝ)..1, Ψ mu s) lam (Pi.single A 1) = ω A (lam, z)
    rw [hfd]
    have hωz_diff : ∀ (B : SpinIndex) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        DifferentiableAt ℂ (fun mu => ω B (mu, z)) ((s : ℂ) • lam) := by
      intro B s hs
      have hmem : ((s : ℂ) • lam, z) ∈ Ω := ⟨e1p_smul_mem_ball hlam hs, hz⟩
      have hd := e1p_diffAt_left ((hω B) ((s : ℂ) • lam, z) hmem).differentiableAt
      exact hd
    have hint_eq : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        fderiv ℂ (fun mu => Ψ mu s) lam (Pi.single A 1) =
          ω A ((s : ℂ) • lam, z) +
            (s : ℂ) * fderiv ℂ (fun mu => ω A (mu, z)) ((s : ℂ) • lam) lam := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
      have hscale : HasFDerivAt (fun mu : Fin 2 → ℂ => (s : ℂ) • mu)
          ((s : ℂ) • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) lam :=
        (hasFDerivAt_id lam).const_smul (s : ℂ)
      have hterm : ∀ B : SpinIndex,
          HasFDerivAt (fun mu : Fin 2 → ℂ => mu B * ω B ((s : ℂ) • mu, z))
            (lam B • ((fderiv ℂ (fun mu => ω B (mu, z)) ((s : ℂ) • lam)).comp
                ((s : ℂ) • ContinuousLinearMap.id ℂ (Fin 2 → ℂ))) +
              ω B ((s : ℂ) • lam, z) • (ContinuousLinearMap.proj B : (Fin 2 → ℂ) →L[ℂ] ℂ)) lam := by
        intro B
        have hcomp := e1p_hasFDerivAt_comp hscale (hωz_diff B s hs').hasFDerivAt
        exact ((ContinuousLinearMap.proj B : (Fin 2 → ℂ) →L[ℂ] ℂ).hasFDerivAt).fun_mul hcomp
      have hsum := (hterm 0).fun_add (hterm 1)
      have hval := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single A (1 : ℂ))) hsum.fderiv
      change fderiv ℂ (fun mu => Ψ mu s) lam (Pi.single A 1) = _ at hval
      rw [hval]
      simp only [e1p_clm_add_apply, e1p_clm_smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul]
      have hcl := hclosed ((s : ℂ) • lam) (e1p_smul_mem_ball hlam hs') z hz
      have hlin : fderiv ℂ (fun mu => ω A (mu, z)) ((s : ℂ) • lam) lam =
          lam 0 * fderiv ℂ (fun mu => ω A (mu, z)) ((s : ℂ) • lam) (Pi.single 0 1) +
            lam 1 * fderiv ℂ (fun mu => ω A (mu, z)) ((s : ℂ) • lam) (Pi.single 1 1) := by
        conv_lhs => arg 2; rw [e1p_fin2_basis lam]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hlin]
      fin_cases A
      · change lam 0 * ((s : ℂ) * fderiv ℂ (fun mu => ω 0 (mu, z)) ((s : ℂ) • lam) (Pi.single 0 1)) +
            ω 0 ((s : ℂ) • lam, z) * ((Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0) +
          (lam 1 * ((s : ℂ) * fderiv ℂ (fun mu => ω 1 (mu, z)) ((s : ℂ) • lam) (Pi.single 0 1)) +
            ω 1 ((s : ℂ) • lam, z) * ((Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 1)) =
          ω 0 ((s : ℂ) • lam, z) +
            (s : ℂ) * (lam 0 * fderiv ℂ (fun mu => ω 0 (mu, z)) ((s : ℂ) • lam) (Pi.single 0 1) +
              lam 1 * fderiv ℂ (fun mu => ω 0 (mu, z)) ((s : ℂ) • lam) (Pi.single 1 1))
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        linear_combination (s : ℂ) * lam 1 * hcl
      · change lam 0 * ((s : ℂ) * fderiv ℂ (fun mu => ω 0 (mu, z)) ((s : ℂ) • lam) (Pi.single 1 1)) +
            ω 0 ((s : ℂ) • lam, z) * ((Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0) +
          (lam 1 * ((s : ℂ) * fderiv ℂ (fun mu => ω 1 (mu, z)) ((s : ℂ) • lam) (Pi.single 1 1)) +
            ω 1 ((s : ℂ) • lam, z) * ((Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 1)) =
          ω 1 ((s : ℂ) • lam, z) +
            (s : ℂ) * (lam 0 * fderiv ℂ (fun mu => ω 1 (mu, z)) ((s : ℂ) • lam) (Pi.single 0 1) +
              lam 1 * fderiv ℂ (fun mu => ω 1 (mu, z)) ((s : ℂ) • lam) (Pi.single 1 1))
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        linear_combination -(s : ℂ) * lam 0 * hcl
    have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * ω A ((t : ℂ) • lam, z))
          (ω A ((s : ℂ) • lam, z) +
            (s : ℂ) * fderiv ℂ (fun mu => ω A (mu, z)) ((s : ℂ) • lam) lam) s := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := e1p_hasDerivAt_ofReal s
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) • lam) lam s := by
        simpa only [one_smul] using h1.smul_const lam
      have h3' := ((hωz_diff A s hs').hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h2
      have h3 : HasDerivAt (fun t : ℝ => ω A ((t : ℂ) • lam, z))
          (fderiv ℂ (fun mu => ω A (mu, z)) ((s : ℂ) • lam) lam) s := h3'
      have hmul := h1.fun_mul h3
      simpa only [one_mul, add_comm] using hmul
    have hderiv_cont : ContinuousOn (fun s : ℝ =>
        ω A ((s : ℂ) • lam, z) +
          (s : ℂ) * fderiv ℂ (fun mu => ω A (mu, z)) ((s : ℂ) • lam) lam)
        (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hpath : Continuous (fun s : ℝ => ((s : ℂ) • lam, z)) :=
        (Complex.continuous_ofReal.smul continuous_const).prodMk continuous_const
      have h1 : ContinuousOn (fun s : ℝ => ω A ((s : ℂ) • lam, z)) (Icc (0 : ℝ) 1) :=
        (hω A).continuousOn.comp hpath.continuousOn (fun s hs => ⟨e1p_smul_mem_ball hlam hs, hz⟩)
      have hωz_an : AnalyticOnNhd ℂ (fun mu => ω A (mu, z)) (ball (0 : Fin 2 → ℂ) r') :=
        fun mu hmu => by
          have ha := e1p_analyticAt_left ((hω A) (mu, z) ⟨hmu, hz⟩)
          exact ha
      have hfd_cont : ContinuousOn (fun mu => fderiv ℂ (fun nu => ω A (nu, z)) mu lam)
          (ball (0 : Fin 2 → ℂ) r') := fun mu hmu =>
        ((ContinuousLinearMap.apply ℂ ℂ lam).continuous.continuousAt.comp
          (hωz_an mu hmu).fderiv.continuousAt).continuousWithinAt
      have h2 : ContinuousOn (fun s : ℝ => fderiv ℂ (fun mu => ω A (mu, z)) ((s : ℂ) • lam) lam)
          (Icc (0 : ℝ) 1) :=
        hfd_cont.comp (Complex.continuous_ofReal.smul continuous_const).continuousOn
          (fun s hs => e1p_smul_mem_ball hlam hs)
      exact h1.add (Complex.continuous_ofReal.continuousOn.mul h2)
    rw [intervalIntegral.integral_congr hint_eq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
        (hderiv_cont.intervalIntegrable)]
    simp

private theorem e1p_radial_const_of_deriv_zero {f : (Fin 2 → ℂ) → ℂ} {lam : Fin 2 → ℂ}
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ f ((s : ℂ) • lam))
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ A : SpinIndex,
      fderiv ℂ f ((s : ℂ) • lam) (Pi.single A 1) = 0) :
    f lam = f 0 := by
  have hftc : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => f ((t : ℂ) • lam)) (0 : ℂ) s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := e1p_hasDerivAt_ofReal s
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) • lam) lam s := by
      simpa only [one_smul] using h1.smul_const lam
    have h3' := ((hdiff s hs').hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h2
    have h3 : HasDerivAt (fun t : ℝ => f ((t : ℂ) • lam)) (fderiv ℂ f ((s : ℂ) • lam) lam) s := h3'
    have hval : fderiv ℂ f ((s : ℂ) • lam) lam = 0 := by
      conv_lhs => arg 2; rw [e1p_fin2_basis lam]
      rw [map_add, map_smul, map_smul, hzero s hs' 0, hzero s hs' 1]
      simp
    rwa [hval] at h3
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_smul,
    Complex.ofReal_zero, zero_smul] at hint
  exact sub_eq_zero.mp hint.symm

/-! ### Section 2: Clause (1) — Parallel line frame `t_a^{(1)}, t_a` and `lam_Z` -/

private theorem e1p_parallel_frame (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood)
    {g : MetricField} {E : Point → Matrix Index Index ℂ} {R₀ r ε : ℝ}
    {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ) (a : Bool) :
    AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor1 g E Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
    AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor6 g E Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
    (∀ z ∈ U a, e1ParallelFactor1 g E Γ a 0 z = 1 ∧ e1ParallelFactor6 g E Γ a 0 z = 1) ∧
    (∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ z ∈ U a,
      e1ParallelFactor1 g E Γ a lam z ≠ 0 ∧ e1ParallelFactor6 g E Γ a lam z ≠ 0 ∧
      ∀ A : SpinIndex,
        fderiv ℂ (fun mu => e1ParallelFactor6 g E Γ a mu z) lam (Pi.single A 1) +
          6 * e1AlphaRelConn g E a A (Γ a lam z) * e1ParallelFactor6 g E Γ a lam z = 0) := by
  have hα := hData.1
  have hU_open : IsOpen (U a) := hData.2.2.2.2.1.1 a
  have hΓ_an := (hData.2.2.2.2.2.1 a).1
  have hΓ_prop := (hData.2.2.2.2.2.1 a).2.2.2.1
  set ω : SpinIndex → (Fin 2 → ℂ) × (Fin 3 → ℂ) → ℂ :=
    fun A q => e1AlphaRelConn g E a A (Γ a q.1 q.2)
  have hω_an : ∀ A : SpinIndex, AnalyticOnNhd ℂ (ω A) (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) := by
    intro A q hq
    have hmem := hΓ_prop q.2 hq.2 q.1 hq.1
    have hball4 : (Γ a q.1 q.2).2 ∈ ball (0 : ℂ) 4 :=
      ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.2.1
    have hc := e1p_analyticAt_comp (hΓ_an q hq) ((hα.2 a (Γ a q.1 q.2) hmem.1 hball4).2.2.2.1 A)
    exact hc
  have hω_closed : ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ z ∈ U a,
      fderiv ℂ (fun mu => ω 1 (mu, z)) lam (Pi.single 0 1) =
        fderiv ℂ (fun mu => ω 0 (mu, z)) lam (Pi.single 1 1) := by
    intro lam hlam z hz
    have hmem := hΓ_prop z hz lam hlam
    have hball4 : (Γ a lam z).2 ∈ ball (0 : ℂ) 4 :=
      ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.2.1
    have hpart : ∀ (A B : SpinIndex),
        fderiv ℂ (fun mu => ω B (mu, z)) lam (Pi.single A 1) =
          fderiv ℂ (e1AlphaRelConn g E a B) (Γ a lam z) (e1AlphaFieldNorm g E a A (Γ a lam z)) := by
      intro A B
      have hαB : DifferentiableAt ℂ (e1AlphaRelConn g E a B) (Γ a lam z) :=
        ((hα.2 a (Γ a lam z) hmem.1 hball4).2.2.2.1 B).differentiableAt
      have hcomp := e1p_hasFDerivAt_comp hmem.2.2.2 hαB.hasFDerivAt
      change fderiv ℂ (fun mu => e1AlphaRelConn g E a B (Γ a mu z)) lam (Pi.single A 1) = _
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, e1p_clm_add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
      rw [e1p_fin2_single_comb (fun C => e1AlphaFieldNorm g E a C (Γ a lam z))]
    rw [hpart 0 1, hpart 1 0]
    exact (hα.2 a (Γ a lam z) hmem.1 hball4).2.2.2.2
  have hP := e1p_radial_poincare hIntFDeriv hOsgood hU_open hω_an hω_closed
  have hLog_an : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelLog g E Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) := fun q hq => (hP.1 q hq).fun_neg
  have ht1_an : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor1 g E Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) := fun q hq => (hLog_an q hq).cexp
  have ht6_an : AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor6 g E Γ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) := fun q hq => (ht1_an q hq).pow 6
  refine ⟨ht1_an, ht6_an, ?_, ?_⟩
  · intro z _
    have h0 : e1ParallelLog g E Γ a 0 z = 0 := by
      unfold e1ParallelLog
      simp
    simp [e1ParallelFactor1, e1ParallelFactor6, h0]
  · intro lam hlam z hz
    have hne1 : e1ParallelFactor1 g E Γ a lam z ≠ 0 := Complex.exp_ne_zero _
    refine ⟨hne1, pow_ne_zero 6 hne1, ?_⟩
    intro A
    have hLog_d := e1p_diffAt_left (hLog_an (lam, z) ⟨hlam, hz⟩).differentiableAt
    have hLog_val : fderiv ℂ (fun mu => e1ParallelLog g E Γ a mu z) lam (Pi.single A 1) =
        -e1AlphaRelConn g E a A (Γ a lam z) := by
      have hI_d := e1p_diffAt_left (hP.1 (lam, z) ⟨hlam, hz⟩).differentiableAt
      have hneg := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single A 1))
        (hI_d.hasFDerivAt.neg.fderiv)
      change fderiv ℂ (fun mu => e1ParallelLog g E Γ a mu z) lam (Pi.single A 1) =
        -(fderiv ℂ (fun mu => ∫ s in (0 : ℝ)..1,
          (mu 0 * ω 0 ((s : ℂ) • mu, z) + mu 1 * ω 1 ((s : ℂ) • mu, z))) lam (Pi.single A 1)) at hneg
      rw [hneg, hP.2.2 lam hlam z hz A]
    have ht1_hd : HasFDerivAt (fun mu => e1ParallelFactor1 g E Γ a mu z)
        (e1ParallelFactor1 g E Γ a lam z • fderiv ℂ (fun mu => e1ParallelLog g E Γ a mu z) lam) lam := by
      have he := (Complex.hasDerivAt_exp (e1ParallelLog g E Γ a lam z)).comp_hasFDerivAt lam hLog_d.hasFDerivAt
      exact he
    have ht6_hd : HasFDerivAt (fun mu => e1ParallelFactor6 g E Γ a mu z)
        ((((6 : ℕ) : ℂ) * e1ParallelFactor1 g E Γ a lam z ^ 5) •
          (e1ParallelFactor1 g E Γ a lam z • fderiv ℂ (fun mu => e1ParallelLog g E Γ a mu z) lam))
        lam := by
      have hp := (hasDerivAt_pow 6 (e1ParallelFactor1 g E Γ a lam z)).comp_hasFDerivAt lam ht1_hd
      exact hp
    have hval := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single A 1)) ht6_hd.fderiv
    change fderiv ℂ (fun mu => e1ParallelFactor6 g E Γ a mu z) lam (Pi.single A 1) = _ at hval
    rw [hval]
    simp only [e1p_clm_smul_apply, smul_eq_mul, hLog_val]
    unfold e1ParallelFactor6
    push_cast
    ring

private theorem e1p_horiz_leaf_const (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood)
    {g : MetricField} {E : Point → Matrix Index Index ℂ} {R₀ r ε : ℝ}
    {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    (a : Bool) {F : Point × ℂ → ℂ} {z : Fin 3 → ℂ} {lam : Fin 2 → ℂ}
    (hz : z ∈ U a) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r))
    (hF_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ F (Γ a ((s : ℂ) • lam) z))
    (hF_horiz : ∀ s ∈ Icc (0 : ℝ) 1, ∀ A : SpinIndex,
      e1RelDerivE g E a A (-6) F (Γ a ((s : ℂ) • lam) z) = 0) :
    F (Γ a lam z) = e1ParallelFactor6 g E Γ a lam z * F (Γ a 0 z) := by
  have hPF := e1p_parallel_frame hIntFDeriv hOsgood hData a
  have hΓ_prop := (hData.2.2.2.2.2.1 a).2.2.2.1
  set ψ : (Fin 2 → ℂ) → ℂ := fun mu => (e1ParallelFactor6 g E Γ a mu z)⁻¹ * F (Γ a mu z)
  have hdiff_s : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ ψ ((s : ℂ) • lam) := by
    intro s hs
    have hsm : (s : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := e1p_smul_mem_ball hlam hs
    have ht_d := e1p_diffAt_left (hPF.2.1 ((s : ℂ) • lam, z) ⟨hsm, hz⟩).differentiableAt
    have ht_ne : e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z ≠ 0 := (hPF.2.2.2 _ hsm z hz).2.1
    have hinv_d := e1p_diffAt_comp ht_d (hasDerivAt_inv ht_ne).differentiableAt
    have hF_c := e1p_diffAt_comp (hΓ_prop z hz _ hsm).2.2.2.differentiableAt (hF_diff s hs)
    exact hinv_d.fun_mul hF_c
  have hzero_s : ∀ s ∈ Icc (0 : ℝ) 1, ∀ A : SpinIndex,
      fderiv ℂ ψ ((s : ℂ) • lam) (Pi.single A 1) = 0 := by
    intro s hs A
    have hsm : (s : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := e1p_smul_mem_ball hlam hs
    have ht_d := e1p_diffAt_left (hPF.2.1 ((s : ℂ) • lam, z) ⟨hsm, hz⟩).differentiableAt
    have ht_ne : e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z ≠ 0 := (hPF.2.2.2 _ hsm z hz).2.1
    have hinv_hd := (hasDerivAt_inv ht_ne).comp_hasFDerivAt ((s : ℂ) • lam) ht_d.hasFDerivAt
    have hF_hd := e1p_hasFDerivAt_comp (hΓ_prop z hz _ hsm).2.2.2 (hF_diff s hs).hasFDerivAt
    have hprod := hinv_hd.fun_mul hF_hd
    have hval := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single A 1)) hprod.fderiv
    change fderiv ℂ ψ ((s : ℂ) • lam) (Pi.single A 1) = _ at hval
    rw [hval]
    simp only [e1p_clm_add_apply, e1p_clm_smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    dsimp only [Function.comp_apply]
    rw [e1p_fin2_single_comb (fun B => e1AlphaFieldNorm g E a B (Γ a ((s : ℂ) • lam) z))]
    have ht_eq := (hPF.2.2.2 _ hsm z hz).2.2 A
    have hF_eq : fderiv ℂ F (Γ a ((s : ℂ) • lam) z) (e1AlphaFieldNorm g E a A (Γ a ((s : ℂ) • lam) z)) +
        6 * e1AlphaRelConn g E a A (Γ a ((s : ℂ) • lam) z) * F (Γ a ((s : ℂ) • lam) z) = 0 := by
      have h := hF_horiz s hs A
      unfold e1RelDerivE at h
      simpa only [Int.cast_neg, Int.cast_ofNat, neg_mul, sub_neg_eq_add] using h
    have hinv_sq : (e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z ^ 2)⁻¹ *
        e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z =
        (e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z)⁻¹ := by
      rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ ht_ne, mul_one]
    linear_combination (e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z)⁻¹ * hF_eq -
      F (Γ a ((s : ℂ) • lam) z) * (e1ParallelFactor6 g E Γ a ((s : ℂ) • lam) z ^ 2)⁻¹ * ht_eq +
      6 * e1AlphaRelConn g E a A (Γ a ((s : ℂ) • lam) z) * F (Γ a ((s : ℂ) • lam) z) * hinv_sq
  have hconst := e1p_radial_const_of_deriv_zero hdiff_s hzero_s
  have ht0 : e1ParallelFactor6 g E Γ a 0 z = 1 := (hPF.2.2.1 z hz).2
  have ht_ne : e1ParallelFactor6 g E Γ a lam z ≠ 0 := (hPF.2.2.2 lam hlam z hz).2.1
  change (e1ParallelFactor6 g E Γ a lam z)⁻¹ * F (Γ a lam z) =
    (e1ParallelFactor6 g E Γ a 0 z)⁻¹ * F (Γ a 0 z) at hconst
  rw [ht0, inv_one, one_mul] at hconst
  have hmul := congrArg (fun c => e1ParallelFactor6 g E Γ a lam z * c) hconst
  rwa [← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul] at hmul

private theorem e1p_pullback_factor_deriv (g : MetricField) (E : Point → Matrix Index Index ℂ)
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    (a : Bool) {f : (Fin 2 → ℂ) × (Fin 3 → ℂ) → ℂ} {p : Point × ℂ}
    (hp : p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) 2) (_hHp : H a p ∈ U a)
    (hf : DifferentiableAt ℂ f (e1AlphaFree a p.1, H a p)) (A : SpinIndex) :
    fderiv ℂ (fun q : Point × ℂ => f (e1AlphaFree a q.1, H a q)) p (e1AlphaFieldNorm g E a A p) =
      fderiv ℂ (fun mu => f (mu, H a p)) (e1AlphaFree a p.1) (Pi.single A 1) := by
  have hfree_clm : ∃ L : (Point × ℂ) →L[ℂ] (Fin 2 → ℂ),
      ∀ q, L q = e1AlphaFree a q.1 := by
    refine ⟨ContinuousLinearMap.pi (fun B =>
      (ContinuousLinearMap.proj (B, if a then (0 : SpinIndex) else 1)).comp
        (ContinuousLinearMap.fst ℂ Point ℂ)), fun q => ?_⟩
    funext B; cases a <;> rfl
  obtain ⟨Lfree, hLfree⟩ := hfree_clm
  have hH_d : DifferentiableAt ℂ (H a) p := ((hData.2.2.2.2.2.1 a).2.1 p hp).differentiableAt
  have hpair_hd : HasFDerivAt (fun q : Point × ℂ => (e1AlphaFree a q.1, H a q))
      (Lfree.prod (fderiv ℂ (H a) p)) p := by
    have h1 : HasFDerivAt (fun q : Point × ℂ => e1AlphaFree a q.1) Lfree p := by
      have heq : (fun q : Point × ℂ => e1AlphaFree a q.1) = ⇑Lfree := funext (fun q => (hLfree q).symm)
      rw [heq]
      exact Lfree.hasFDerivAt
    exact h1.prodMk hH_d.hasFDerivAt
  have hcomp := e1p_hasFDerivAt_comp hpair_hd hf.hasFDerivAt
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have hp_R0 : p.1 ∈ ball (0 : Point) R₀ :=
    ball_subset_ball (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1]) hp.1
  have hp_4 : p.2 ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hp.2
  have hfree_E : Lfree (e1AlphaFieldNorm g E a A p) = Pi.single A 1 := by
    rw [hLfree]; exact (hData.1.2 a p hp_R0 hp_4).2.1 A |>.2
  have hH_E : fderiv ℂ (H a) p (e1AlphaFieldNorm g E a A p) = 0 :=
    (hData.2.2.2.2.2.1 a).2.2.2.2.1 p hp A
  rw [hfree_E, hH_E]
  have hinl : HasFDerivAt (fun mu : Fin 2 → ℂ => (mu, H a p))
      (ContinuousLinearMap.inl ℂ (Fin 2 → ℂ) (Fin 3 → ℂ)) (e1AlphaFree a p.1) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hcomp2 := e1p_hasFDerivAt_comp hinl hf.hasFDerivAt
  rw [hcomp2.fderiv]
  rfl

private theorem e1p_relDerivE_eq_sum_relDerivL (g : MetricField)
    (E : Point → Matrix Index Index ℂ) (a : Bool) (A : SpinIndex) (w : ℤ)
    (f : Point × ℂ → ℂ) (p : Point × ℂ) :
    e1RelDerivE g E a A w f p =
      ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) * e1RelDerivL g E a C w f p := by
  have h1 : fderiv ℂ f p (e1AlphaFieldNorm g E a A p) =
      ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) *
        fderiv ℂ f p (e1AlphaField g E a C p) := by
    unfold e1AlphaFieldNorm
    rw [map_sum]
    apply Finset.sum_congr rfl; intro C _
    rw [map_smul, smul_eq_mul]
  have h2 : e1AlphaRelConn g E a A p =
      ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) *
        e1AlphaLineAlpha (e1PrimedSpinConnDir g E p.1 (e1AlphaSpaceVec E a C p)) a p.2 := by
    unfold e1AlphaRelConn e1AlphaFieldNorm
    have hfst : (∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) • e1AlphaField g E a C p).1 =
        ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) • e1AlphaSpaceVec E a C p := by
      simp only [Prod.fst_sum, Prod.smul_fst]; rfl
    rw [hfst]
    have hB_sum : e1PrimedSpinConnDir g E p.1
        (∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) • e1AlphaSpaceVec E a C p) =
        ∑ C : SpinIndex, ((e1AlphaFreeMinor E a p)⁻¹ C A) •
          e1PrimedSpinConnDir g E p.1 (e1AlphaSpaceVec E a C p) := by
      ext i j
      simp only [e1PrimedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro C _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _; ring
    rw [hB_sum]
    cases a <;> simp only [e1AlphaLineAlpha, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_two] <;> ring
  unfold e1RelDerivE e1RelDerivL
  rw [h1, h2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro C _
  ring

private theorem e1p_relDerivL_zero_of_relDerivE_zero (g : MetricField)
    (E : Point → Matrix Index Index ℂ) {R₀ : ℝ}
    (hα : HasFlatCommutingAlpha g E R₀) (a : Bool) (w : ℤ)
    {f : Point × ℂ → ℂ} {p : Point × ℂ}
    (hp : p ∈ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4)
    (hE0 : ∀ A : SpinIndex, e1RelDerivE g E a A w f p = 0) (C : SpinIndex) :
    e1RelDerivL g E a C w f p = 0 := by
  have hdet : (e1AlphaFreeMinor E a p).det ≠ 0 := (hα.2 a p hp.1 hp.2).1
  have hinv : (e1AlphaFreeMinor E a p)⁻¹ * e1AlphaFreeMinor E a p = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hsum : ∑ A : SpinIndex, e1AlphaFreeMinor E a p A C * e1RelDerivE g E a A w f p = 0 :=
    Finset.sum_eq_zero (fun A _ => by rw [hE0 A, mul_zero])
  simp_rw [e1p_relDerivE_eq_sum_relDerivL, Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  have hcoll : ∀ D : SpinIndex,
      (∑ A : SpinIndex, e1AlphaFreeMinor E a p A C *
        ((e1AlphaFreeMinor E a p)⁻¹ D A * e1RelDerivL g E a D w f p)) =
      (if D = C then (1 : ℂ) else 0) * e1RelDerivL g E a D w f p := by
    intro D
    have h1 : (∑ A : SpinIndex, e1AlphaFreeMinor E a p A C *
        ((e1AlphaFreeMinor E a p)⁻¹ D A * e1RelDerivL g E a D w f p)) =
        (((e1AlphaFreeMinor E a p)⁻¹ * e1AlphaFreeMinor E a p) D C) *
          e1RelDerivL g E a D w f p := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro A _; ring
    rw [h1, hinv, Matrix.one_apply]
  simp_rw [hcoll] at hsum
  simpa using hsum

private theorem e1p_quotient_pullback_horiz (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hOsgood : T_holo_osgood)
    {g : MetricField} {E : Point → Matrix Index Index ℂ} {R₀ r ε : ℝ}
    {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    (a : Bool) {b : (Fin 3 → ℂ) → ℂ} {p : Point × ℂ}
    (hp : p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) 2) (hHp : H a p ∈ U a)
    (hb : DifferentiableAt ℂ b (H a p)) (A : SpinIndex) :
    e1RelDerivE g E a A (-6)
      (fun q => e1ParallelFactor6 g E Γ a (e1AlphaFree a q.1) (H a q) * b (H a q)) p = 0 := by
  have hPF := e1p_parallel_frame hIntFDeriv hOsgood hData a
  have hfree_lt : e1AlphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
    ((hData.2.2.2.2.2.1 a).2.2.2.2.2 p hp hHp).1
  have hb_snd := e1p_diffAt_comp (differentiableAt_snd (p := (e1AlphaFree a p.1, H a p))) hb
  have hf_diff : DifferentiableAt ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
      e1ParallelFactor6 g E Γ a q.1 q.2 * b q.2) (e1AlphaFree a p.1, H a p) :=
    (hPF.2.1 (e1AlphaFree a p.1, H a p) ⟨hfree_lt, hHp⟩).differentiableAt.fun_mul hb_snd
  have hfd := e1p_pullback_factor_deriv g E hData a hp hHp hf_diff A
  have ht_d := e1p_diffAt_left (hPF.2.1 (e1AlphaFree a p.1, H a p) ⟨hfree_lt, hHp⟩).differentiableAt
  have hmul_d : HasFDerivAt (fun mu => e1ParallelFactor6 g E Γ a mu (H a p) * b (H a p))
      (b (H a p) • fderiv ℂ (fun mu => e1ParallelFactor6 g E Γ a mu (H a p)) (e1AlphaFree a p.1))
      (e1AlphaFree a p.1) := by
    have h := ht_d.hasFDerivAt.const_mul (b (H a p))
    have heq : (fun mu => b (H a p) * e1ParallelFactor6 g E Γ a mu (H a p)) =
        fun mu => e1ParallelFactor6 g E Γ a mu (H a p) * b (H a p) := by funext mu; ring
    rwa [heq] at h
  rw [hmul_d.fderiv] at hfd
  change fderiv ℂ (fun q => e1ParallelFactor6 g E Γ a (e1AlphaFree a q.1) (H a q) * b (H a q)) p
      (e1AlphaFieldNorm g E a A p) =
    b (H a p) * fderiv ℂ (fun mu => e1ParallelFactor6 g E Γ a mu (H a p)) (e1AlphaFree a p.1)
      (Pi.single A 1) at hfd
  have hΓ_eq : Γ a (e1AlphaFree a p.1) (H a p) = p :=
    ((hData.2.2.2.2.2.1 a).2.2.2.2.2 p hp hHp).2
  have ht_eq := (hPF.2.2.2 (e1AlphaFree a p.1) hfree_lt (H a p) hHp).2.2 A
  rw [hΓ_eq] at ht_eq
  unfold e1RelDerivE
  rw [hfd]
  simp only [Int.cast_neg, Int.cast_ofNat]
  linear_combination b (H a p) * ht_eq

private def e1pChartInv (p : Point × ℂ) : Point × ℂ := (p.1, p.2⁻¹)

private theorem e1p_alphaPiUp_eq (a : Bool) (ζ : ℂ) :
    e1AlphaPiUp a ζ 0 = (if a then -1 else -ζ) ∧
    e1AlphaPiUp a ζ 1 = (if a then ζ else 1) := by
  cases a <;>
    simp [e1AlphaPiUp, e1AlphaPiLow, Fin.sum_univ_two, epsilonUpper, epsilonLower]

private theorem e1p_alphaSpinQuad_eq (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    e1AlphaSpinQuad B a ζ =
      if a then -B 1 0 + (B 1 1 - B 0 0) * ζ + B 0 1 * ζ ^ 2
      else B 0 1 + (B 1 1 - B 0 0) * ζ - B 1 0 * ζ ^ 2 := by
  cases a <;>
    simp [e1AlphaSpinQuad, e1AlphaPiLow, e1p_alphaPiUp_eq, Fin.sum_univ_two] <;> ring

private theorem e1p_alphaSpinQuad_smul (c : ℂ) (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    e1AlphaSpinQuad (c • B) a ζ = c * e1AlphaSpinQuad B a ζ := by
  simp only [e1AlphaSpinQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A' _
  apply Finset.sum_congr rfl; intro B' _
  ring

private theorem e1p_alphaLineAlpha_smul (c : ℂ) (B : Matrix SpinIndex SpinIndex ℂ) (a : Bool) (ζ : ℂ) :
    e1AlphaLineAlpha (c • B) a ζ = c * e1AlphaLineAlpha B a ζ := by
  cases a <;> simp only [e1AlphaLineAlpha, Matrix.smul_apply, smul_eq_mul,
    Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem e1p_primedSpinConnDir_smul (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (c : ℂ) (v : Point) :
    e1PrimedSpinConnDir g E x (c • v) = c • e1PrimedSpinConnDir g E x v := by
  simp only [e1PrimedSpinConnDir, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem e1p_alphaSpaceVec_apply (E : Point → Matrix Index Index ℂ)
    (a : Bool) (A : SpinIndex) (x : Point) (w : ℂ) (r : Index) :
    e1AlphaSpaceVec E a A (x, w) r =
      E x r (A, 0) * e1AlphaPiUp a w 0 + E x r (A, 1) * e1AlphaPiUp a w 1 := by
  unfold e1AlphaSpaceVec
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single A]
  · simp [Fin.sum_univ_two]
  · intro B _ hBA; simp [hBA]
  · intro h; exact (h (Finset.mem_univ A)).elim

private theorem e1p_alphaSpaceVec_chart (E : Point → Matrix Index Index ℂ) (A : SpinIndex)
    (x : Point) (ζ : ℂ) (hζ : ζ ≠ 0) :
    e1AlphaSpaceVec E false A (x, ζ) = ζ • e1AlphaSpaceVec E true A (x, ζ⁻¹) := by
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [e1p_alphaSpaceVec_apply, e1p_alphaSpaceVec_apply,
    (e1p_alphaPiUp_eq false ζ).1, (e1p_alphaPiUp_eq false ζ).2,
    (e1p_alphaPiUp_eq true ζ⁻¹).1, (e1p_alphaPiUp_eq true ζ⁻¹).2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
  linear_combination -E x r (A, 1) * h1

private theorem e1p_toSpan_comp_snd (c : ℂ) :
    (ContinuousLinearMap.toSpanSingleton ℂ c).comp (ContinuousLinearMap.snd ℂ Point ℂ) =
      c • ContinuousLinearMap.snd ℂ Point ℂ := by
  apply ContinuousLinearMap.ext; intro w
  change w.2 • c = c • w.2
  simp only [smul_eq_mul, mul_comm]

private theorem e1p_relDerivL_chart_change_at (g : MetricField) (E : Point → Matrix Index Index ℂ)
    {w : ℤ} {fN fS : Point × ℂ → ℂ} {p : Point × ℂ} (hp : p.2 ≠ 0)
    (hfS : DifferentiableAt ℂ fS (p.1, p.2⁻¹))
    (hrel : fN =ᶠ[𝓝 p] (fun q : Point × ℂ => q.2 ^ w * fS (q.1, q.2⁻¹))) (A : SpinIndex) :
    e1RelDerivL g E false A w fN p =
      p.2 ^ (w + 1) * e1RelDerivL g E true A w fS (p.1, p.2⁻¹) := by
  rcases p with ⟨x, ζ⟩
  dsimp only at hp hfS hrel ⊢
  have hinv_hd : HasFDerivAt e1pChartInv
      ((ContinuousLinearMap.fst ℂ Point ℂ).prod
        ((-(ζ⁻¹ ^ 2)) • ContinuousLinearMap.snd ℂ Point ℂ)) (x, ζ) := by
    have h1 : HasFDerivAt (fun q : Point × ℂ => q.1) (ContinuousLinearMap.fst ℂ Point ℂ) (x, ζ) :=
      (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z⁻¹) (-(ζ⁻¹ ^ 2)) ζ := by
      simpa only [inv_pow] using hasDerivAt_inv hp
    have h2f : HasFDerivAt (fun q : Point × ℂ => q.2⁻¹)
        ((-(ζ⁻¹ ^ 2)) • ContinuousLinearMap.snd ℂ Point ℂ) (x, ζ) := by
      have hsnd : HasFDerivAt (fun q : Point × ℂ => q.2) (ContinuousLinearMap.snd ℂ Point ℂ) (x, ζ) :=
        (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
      have hc := e1p_hasFDerivAt_comp hsnd h2.hasFDerivAt
      rwa [e1p_toSpan_comp_snd] at hc
    exact h1.prodMk h2f
  have hinv_alpha : fderiv ℂ e1pChartInv (x, ζ) (e1AlphaField g E false A (x, ζ)) =
      ζ • e1AlphaField g E true A (x, ζ⁻¹) := by
    rw [hinv_hd.fderiv]
    apply Prod.ext
    · exact e1p_alphaSpaceVec_chart E A x ζ hp
    · change (-(ζ⁻¹ ^ 2)) * (1 * e1AlphaSpinQuad (e1PrimedSpinConnDir g E x
          (e1AlphaSpaceVec E false A (x, ζ))) false ζ) =
        ζ * ((-1 : ℂ) * e1AlphaSpinQuad (e1PrimedSpinConnDir g E x
          (e1AlphaSpaceVec E true A (x, ζ⁻¹))) true ζ⁻¹)
      rw [e1p_alphaSpaceVec_chart E A x ζ hp, e1p_primedSpinConnDir_smul, e1p_alphaSpinQuad_smul]
      set B := e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E true A (x, ζ⁻¹))
      rw [e1p_alphaSpinQuad_eq, e1p_alphaSpinQuad_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hp
      linear_combination (-(B 1 1 - B 0 0) * ζ⁻¹ + B 1 0 * (ζ * ζ⁻¹ + 1)) * ζ * h1
  have hcomp : HasFDerivAt (fun q : Point × ℂ => fS (q.1, q.2⁻¹))
      ((fderiv ℂ fS (x, ζ⁻¹)).comp (fderiv ℂ e1pChartInv (x, ζ))) (x, ζ) := by
    have hc := e1p_hasFDerivAt_comp hinv_hd.differentiableAt.hasFDerivAt hfS.hasFDerivAt
    exact hc
  have hpow : HasFDerivAt (fun q : Point × ℂ => q.2 ^ w)
      (((w : ℂ) * ζ ^ (w - 1)) • ContinuousLinearMap.snd ℂ Point ℂ) (x, ζ) := by
    have hd : HasDerivAt (fun z : ℂ => z ^ w) ((w : ℂ) * ζ ^ (w - 1)) ζ :=
      hasDerivAt_zpow w ζ (Or.inl hp)
    have hsnd : HasFDerivAt (fun q : Point × ℂ => q.2) (ContinuousLinearMap.snd ℂ Point ℂ) (x, ζ) :=
      (ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt
    have hc := e1p_hasFDerivAt_comp hsnd hd.hasFDerivAt
    rwa [e1p_toSpan_comp_snd] at hc
  have hprod := hpow.fun_mul hcomp
  have hfderiv_eq : fderiv ℂ fN (x, ζ) =
      ζ ^ w • ((fderiv ℂ fS (x, ζ⁻¹)).comp (fderiv ℂ e1pChartInv (x, ζ))) +
        fS (x, ζ⁻¹) • (((w : ℂ) * ζ ^ (w - 1)) • ContinuousLinearMap.snd ℂ Point ℂ) := by
    rw [hrel.fderiv_eq, hprod.fderiv]
  set LN := e1AlphaField g E false A (x, ζ)
  set LS := e1AlphaField g E true A (x, ζ⁻¹)
  set BN := e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ))
  set BS := e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E true A (x, ζ⁻¹))
  have hBN : BN = ζ • BS := by
    show e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E false A (x, ζ)) =
      ζ • e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E true A (x, ζ⁻¹))
    rw [e1p_alphaSpaceVec_chart E A x ζ hp, e1p_primedSpinConnDir_smul]
  have hdζ : LN.2 = ζ * e1AlphaSpinQuad BS false ζ := by
    change 1 * e1AlphaSpinQuad BN false ζ = ζ * e1AlphaSpinQuad BS false ζ
    rw [one_mul, hBN, e1p_alphaSpinQuad_smul]
  have hαN : e1AlphaLineAlpha BN false ζ = ζ * e1AlphaLineAlpha BS false ζ := by
    rw [hBN, e1p_alphaLineAlpha_smul]
  have hsub : e1AlphaSpinQuad BS false ζ - ζ * e1AlphaLineAlpha BS false ζ =
      -(ζ * e1AlphaLineAlpha BS true ζ⁻¹) := by
    rw [e1p_alphaSpinQuad_eq]
    simp only [e1AlphaLineAlpha, Bool.false_eq_true, ↓reduceIte]
    have h1 : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hp
    linear_combination -BS 0 1 * h1
  have hzp1 : ζ ^ (w - 1) * ζ = ζ ^ w := by
    rw [zpow_sub_one₀ hp, mul_assoc, inv_mul_cancel₀ hp, mul_one]
  have hzp2 : ζ ^ w * ζ = ζ ^ (w + 1) := (zpow_add_one₀ hp w).symm
  have hfN_val : fN (x, ζ) = ζ ^ w * fS (x, ζ⁻¹) := hrel.self_of_nhds
  unfold e1RelDerivL
  change fderiv ℂ fN (x, ζ) LN - (w : ℂ) * e1AlphaLineAlpha BN false ζ * fN (x, ζ) =
    ζ ^ (w + 1) * (fderiv ℂ fS (x, ζ⁻¹) LS - (w : ℂ) * e1AlphaLineAlpha BS true ζ⁻¹ * fS (x, ζ⁻¹))
  rw [hfderiv_eq]
  have happ : (ζ ^ w • ((fderiv ℂ fS (x, ζ⁻¹)).comp (fderiv ℂ e1pChartInv (x, ζ))) +
        fS (x, ζ⁻¹) • (((w : ℂ) * ζ ^ (w - 1)) • ContinuousLinearMap.snd ℂ Point ℂ)) LN =
      ζ ^ w * (fderiv ℂ fS (x, ζ⁻¹) (fderiv ℂ e1pChartInv (x, ζ) LN)) +
        fS (x, ζ⁻¹) * ((w : ℂ) * ζ ^ (w - 1) * LN.2) := by
    change ζ ^ w * fderiv ℂ fS (x, ζ⁻¹) (fderiv ℂ e1pChartInv (x, ζ) LN) +
      fS (x, ζ⁻¹) * (((w : ℂ) * ζ ^ (w - 1)) * LN.2) = _
    ring
  rw [happ, hinv_alpha, map_smul, smul_eq_mul, hfN_val, hdζ, hαN]
  linear_combination (w : ℂ) * fS (x, ζ⁻¹) * ζ ^ w * hsub +
    (w : ℂ) * fS (x, ζ⁻¹) * e1AlphaSpinQuad BS false ζ * hzp1 +
    (fderiv ℂ fS (x, ζ⁻¹) LS - (w : ℂ) * e1AlphaLineAlpha BS true ζ⁻¹ * fS (x, ζ⁻¹)) * hzp2

private theorem e1p_quotientLineTrans_props
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {g : MetricField} {E : Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ) :
    AnalyticOnNhd ℂ (e1QuotientLineTrans g E φ Γ) (O false true) ∧
    (∀ z ∈ O false true, e1QuotientLineTrans g E φ Γ z ≠ 0) ∧
    (∀ x ∈ ball (0 : Point) ε, ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
      (e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, ζ)))⁻¹ *
        ζ ^ (-6 : ℤ) *
        e1ParallelFactor6 g E Γ true (e1AlphaFree true x) (H true (x, ζ⁻¹)) =
      e1QuotientLineTrans g E φ Γ (H false (x, ζ)) ^ 6) := by
  have hPFS := e1p_parallel_frame hIntFDeriv hOsgood hData true
  have hPFN := e1p_parallel_frame hIntFDeriv hOsgood hData false
  have hAtlas := hData.2.2.2.2.1
  have hlam_mem : ∀ z ∈ O false true, ![z 0, z 1] ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    intro z hz
    have hzU : z ∈ U false := (hAtlas.2.1 false true).2 hz
    have hsec := (hData.2.2.2.2.2.1 false).2.2.1 z hzU
    rw [mem_ball_zero_iff]
    calc ‖(![z 0, z 1] : Fin 2 → ℂ)‖
        = ‖e1AlphaFree true (e1AlphaSection false z).1‖ := by rw [e1p_alphaFree_section_opp]
      _ ≤ ‖(e1AlphaSection false z).1‖ := e1p_alphaFree_norm_le true _
      _ < r := mem_ball_zero_iff.mp hsec.2.1
      _ < 2 * r := by linarith [hData.2.1, hData.2.2.1]
  have hφ_mem : ∀ z ∈ O false true, φ false true z ∈ U true := fun z hz =>
    (hAtlas.2.1 true false).2 (hAtlas.2.2.2.2.1 false true hz)
  have hz2_ne : ∀ z ∈ O false true, z 2 ≠ 0 := fun z hz =>
    (hData.2.2.2.2.2.2.1 false z hz).1
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have h1 : AnalyticAt ℂ (fun w : Fin 3 → ℂ => (w 2)⁻¹) z :=
      (((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z).fun_inv
        (hz2_ne z hz))
    have hpair_an : AnalyticAt ℂ (fun w : Fin 3 → ℂ => ((![w 0, w 1] : Fin 2 → ℂ), φ false true w)) z := by
      have hlam_an : AnalyticAt ℂ (fun w : Fin 3 → ℂ => (![w 0, w 1] : Fin 2 → ℂ)) z :=
        AnalyticAt.pi (fun i => by
          fin_cases i
          · exact (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
          · exact (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z)
      have hφ_an : AnalyticAt ℂ (φ false true) z := by
        refine AnalyticAt.pi (fun i => ?_)
        have hd : DifferentiableOn ℂ (fun w => φ false true w i) (O false true) := fun w hw => by
          have hc := e1p_diffWithinAt_comp (hAtlas.2.2.2.1 false true w hw)
            (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt
          exact hc
        exact hOsgood (Fin 3 → ℂ) (O false true) _ (hAtlas.2.1 false true).1 hd z hz
      exact e1p_analyticAt_prodMk hlam_an hφ_an
    have h2 := e1p_analyticAt_comp hpair_an
      (hPFS.1 (![z 0, z 1], φ false true z) ⟨hlam_mem z hz, hφ_mem z hz⟩)
    exact h1.fun_mul h2
  · intro z hz
    exact mul_ne_zero (inv_ne_zero (hz2_ne z hz))
      (hPFS.2.2.2 ![z 0, z 1] (hlam_mem z hz) (φ false true z) (hφ_mem z hz)).1
  · intro x hx ζ hζ1 hζ2
    set fS : Point × ℂ → ℂ := fun q =>
      e1ParallelFactor6 g E Γ true (e1AlphaFree true q.1) (H true q)
    set FS : Point × ℂ → ℂ := fun p => p.2 ^ (-6 : ℤ) * fS (p.1, p.2⁻¹)
    have hov := hData.2.2.2.2.2.2.2.1 x hx ζ hζ1 hζ2
    set z := H false (x, ζ)
    have hzO : z ∈ O false true := hov.1
    have hzU : z ∈ U false := (hAtlas.2.1 false true).2 hzO
    have hlamN : e1AlphaFree false x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      calc ‖e1AlphaFree false x‖ ≤ ‖x‖ := e1p_alphaFree_norm_le false x
        _ < ε := mem_ball_zero_iff.mp hx
        _ < 2 * r := by linarith [hData.2.1, hData.2.2.1]
    have hFS_diff_horiz : ∀ s ∈ Icc (0 : ℝ) 1,
        let p := Γ false ((s : ℂ) • e1AlphaFree false x) z
        DifferentiableAt ℂ FS p ∧ ∀ A : SpinIndex, e1RelDerivE g E false A (-6) FS p = 0 := by
      intro s hs
      set p := Γ false ((s : ℂ) • e1AlphaFree false x) z
      have hp_ov := hov.2.2 s hs
      have hp_r : p.1 ∈ ball (0 : Point) r := hp_ov.1
      have hp_2 : p.2 ∈ ball (0 : ℂ) 2 := hp_ov.2.1
      have hp_ne : p.2 ≠ 0 := hp_ov.2.2.1
      have hp_inv2 : p.2⁻¹ ∈ ball (0 : ℂ) 2 := hp_ov.2.2.2.1
      have hHS_p : H true (p.1, p.2⁻¹) = φ false true z := hp_ov.2.2.2.2.2
      have hHS_U : H true (p.1, p.2⁻¹) ∈ U true := by rw [hHS_p]; exact hφ_mem z hzO
      have hp_freeS : e1AlphaFree true p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
        ((hData.2.2.2.2.2.1 true).2.2.2.2.2 (p.1, p.2⁻¹) ⟨hp_r, hp_inv2⟩ hHS_U).1
      have hfS_diff : DifferentiableAt ℂ fS (p.1, p.2⁻¹) := by
        have hfree_d : DifferentiableAt ℂ (fun q : Point × ℂ => e1AlphaFree true q.1) (p.1, p.2⁻¹) :=
          differentiableAt_pi.mpr (fun B =>
            ((ContinuousLinearMap.proj (B, (0 : SpinIndex)) : Point →L[ℂ] ℂ).comp
              (ContinuousLinearMap.fst ℂ Point ℂ)).differentiableAt)
        have hH_d : DifferentiableAt ℂ (H true) (p.1, p.2⁻¹) :=
          ((hData.2.2.2.2.2.1 true).2.1 (p.1, p.2⁻¹) ⟨hp_r, hp_inv2⟩).differentiableAt
        have hc := e1p_diffAt_comp (hfree_d.prodMk hH_d)
          (hPFS.2.1 (e1AlphaFree true p.1, H true (p.1, p.2⁻¹)) ⟨hp_freeS, hHS_U⟩).differentiableAt
        exact hc
      have hFS_diff : DifferentiableAt ℂ FS p := by
        have hpow := e1p_diffAt_comp (differentiableAt_snd (p := p))
          (hasDerivAt_zpow (-6) p.2 (Or.inl hp_ne)).differentiableAt
        have hinv_snd := e1p_diffAt_comp (differentiableAt_snd (p := p))
          (hasDerivAt_inv hp_ne).differentiableAt
        have hinv_d : DifferentiableAt ℂ (fun q : Point × ℂ => (q.1, q.2⁻¹)) p :=
          differentiableAt_fst.prodMk hinv_snd
        have hfS_c := e1p_diffAt_comp hinv_d hfS_diff
        exact hpow.fun_mul hfS_c
      refine ⟨hFS_diff, fun A => ?_⟩
      have hfS_horizE : ∀ B : SpinIndex, e1RelDerivE g E true B (-6) fS (p.1, p.2⁻¹) = 0 := by
        intro B
        have h1 := e1p_quotient_pullback_horiz hIntFDeriv hOsgood hData true (b := fun _ => 1)
          (p := (p.1, p.2⁻¹)) ⟨hp_r, hp_inv2⟩ hHS_U (differentiableAt_const 1) B
        simpa only [fS, mul_one] using h1
      have hp_R0 : p.1 ∈ ball (0 : Point) R₀ :=
        ball_subset_ball (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1]) hp_r
      have hp_inv4 : p.2⁻¹ ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hp_inv2
      have hfS_horizL : ∀ C : SpinIndex, e1RelDerivL g E true C (-6) fS (p.1, p.2⁻¹) = 0 :=
        fun C => e1p_relDerivL_zero_of_relDerivE_zero g E hData.1 true (-6)
          (p := (p.1, p.2⁻¹)) ⟨hp_R0, hp_inv4⟩ hfS_horizE C
      rw [e1p_relDerivE_eq_sum_relDerivL]
      apply Finset.sum_eq_zero; intro C _
      rw [e1p_relDerivL_chart_change_at g E hp_ne hfS_diff Filter.EventuallyEq.rfl C,
        hfS_horizL C, mul_zero, mul_zero]
    have hconst := e1p_horiz_leaf_const hIntFDeriv hOsgood hData false hzU hlamN
      (fun s hs => (hFS_diff_horiz s hs).1) (fun s hs A => (hFS_diff_horiz s hs).2 A)
    have hxr : x ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hx
    have hζ2' : ζ ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith)
    have hΓ1 : Γ false (e1AlphaFree false x) z = (x, ζ) :=
      ((hData.2.2.2.2.2.1 false).2.2.2.2.2 (x, ζ) ⟨hxr, hζ2'⟩ hzU).2
    have hΓ0 : Γ false 0 z = e1AlphaSection false z :=
      ((hData.2.2.2.2.2.1 false).2.2.1 z hzU).1
    rw [hΓ1, hΓ0] at hconst
    have hHS_sec : H true ((e1AlphaSection false z).1, (e1AlphaSection false z).2⁻¹) = φ false true z :=
      (hData.2.2.2.2.2.2.1 false z hzO).2.2
    have hFS_sec : FS (e1AlphaSection false z) = e1QuotientLineTrans g E φ Γ z ^ 6 := by
      unfold FS fS e1QuotientLineTrans e1ParallelFactor6
      rw [e1p_alphaFree_section_opp, hHS_sec]
      change (z 2) ^ (-6 : ℤ) * (e1ParallelFactor1 g E Γ true ![z 0, z 1] (φ false true z)) ^ (6 : ℕ) =
        ((z 2)⁻¹ * e1ParallelFactor1 g E Γ true ![z 0, z 1] (φ false true z)) ^ (6 : ℕ)
      rw [mul_pow, inv_pow, show (z 2) ^ (-6 : ℤ) = ((z 2) ^ (6 : ℕ))⁻¹ by
        rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
    rw [hFS_sec] at hconst
    have htN_ne : e1ParallelFactor6 g E Γ false (e1AlphaFree false x) z ≠ 0 :=
      (hPFN.2.2.2 (e1AlphaFree false x) hlamN z hzU).2.1
    have hmul := congrArg (fun c => (e1ParallelFactor6 g E Γ false (e1AlphaFree false x) z)⁻¹ * c) hconst
    conv_rhs at hmul => rw [← mul_assoc, inv_mul_cancel₀ htN_ne, one_mul]
    change (e1ParallelFactor6 g E Γ false (e1AlphaFree false x) z)⁻¹ *
        (ζ ^ (-6 : ℤ) * e1ParallelFactor6 g E Γ true (e1AlphaFree true x) (H true (x, ζ⁻¹))) =
      e1QuotientLineTrans g E φ Γ z ^ 6 at hmul
    rwa [← mul_assoc] at hmul

/-! ### Section 3: Clause (2) — Line-valued radial primitive `u_a` and compact radial bound -/

private theorem e1p_radialPrimitive_props (hStage2 : T_e_1_complete_fiber_splitting)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    {ρ' : ℝ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hR₀ρ' : R₀ ≤ ρ') (hρ' : ρ' ≤ ρ) (hψ : IsNegMasslessOn g E ρ' ψ) (a : Bool) :
    AnalyticOnNhd ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1RadialPrimitive g E Γ ψ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) ∧
    (∀ z ∈ U a, e1RadialPrimitive g E Γ ψ a 0 z = 0) ∧
    (∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) 2, H a p ∈ U a → ∀ A : SpinIndex,
      e1RelDerivE g E a A (-6)
        (fun q => e1RadialPrimitive g E Γ ψ a (e1AlphaFree a q.1) (H a q)) p =
        e1SplitNorm g E ψ a A p) := by
  have hPF := e1p_parallel_frame hIntFDeriv hOsgood hData a
  have hS2_split := ((hStage2 Λ g ρ E hg hE).2.2.2.2.2 R₀ hR₀ hData.1).1 ρ' ψ hR₀ρ' hρ' hψ
  have hk_an : ∀ A, AnalyticOnNhd ℂ (e1SplitNorm g E ψ a A)
      (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4) := fun A => hS2_split.1 a A
  have hk_d : ∀ p ∈ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4,
      e1RelDiff1E g E a (-6) (e1SplitNorm g E ψ a) p = 0 := fun p hp => hS2_split.2 a p hp
  have hU_open : IsOpen (U a) := hData.2.2.2.2.1.1 a
  have hΓ_an := (hData.2.2.2.2.2.1 a).1
  have hΓ_prop := (hData.2.2.2.2.2.1 a).2.2.2.1
  set ω : SpinIndex → (Fin 2 → ℂ) × (Fin 3 → ℂ) → ℂ := fun A q =>
    (e1ParallelFactor6 g E Γ a q.1 q.2)⁻¹ * e1SplitNorm g E ψ a A (Γ a q.1 q.2)
  have hω_an : ∀ A : SpinIndex, AnalyticOnNhd ℂ (ω A) (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) := by
    intro A q hq
    have hmem := hΓ_prop q.2 hq.2 q.1 hq.1
    have hball4 : (Γ a q.1 q.2).2 ∈ ball (0 : ℂ) 4 :=
      ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.2.1
    have hinv_an : AnalyticAt ℂ (fun p : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
        (e1ParallelFactor6 g E Γ a p.1 p.2)⁻¹) q :=
      (hPF.2.1 q hq).fun_inv (hPF.2.2.2 q.1 hq.1 q.2 hq.2).2.1
    have hk_c := e1p_analyticAt_comp (hΓ_an q hq) (hk_an A (Γ a q.1 q.2) ⟨hmem.1, hball4⟩)
    exact hinv_an.fun_mul hk_c
  have hω_closed : ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ z ∈ U a,
      fderiv ℂ (fun mu => ω 1 (mu, z)) lam (Pi.single 0 1) =
        fderiv ℂ (fun mu => ω 0 (mu, z)) lam (Pi.single 1 1) := by
    intro lam hlam z hz
    have hmem := hΓ_prop z hz lam hlam
    have hball4 : (Γ a lam z).2 ∈ ball (0 : ℂ) 4 :=
      ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.2.1
    have ht_ne : e1ParallelFactor6 g E Γ a lam z ≠ 0 := (hPF.2.2.2 lam hlam z hz).2.1
    have ht_d := e1p_diffAt_left (hPF.2.1 (lam, z) ⟨hlam, hz⟩).differentiableAt
    have hinv_hd := (hasDerivAt_inv ht_ne).comp_hasFDerivAt lam ht_d.hasFDerivAt
    have hpart : ∀ A B : SpinIndex,
        fderiv ℂ (fun mu => ω B (mu, z)) lam (Pi.single A 1) =
          (e1ParallelFactor6 g E Γ a lam z)⁻¹ *
            e1RelDerivE g E a A (-6) (e1SplitNorm g E ψ a B) (Γ a lam z) := by
      intro A B
      have hkB_d : DifferentiableAt ℂ (e1SplitNorm g E ψ a B) (Γ a lam z) :=
        (hk_an B (Γ a lam z) ⟨hmem.1, hball4⟩).differentiableAt
      have hcomp := e1p_hasFDerivAt_comp hmem.2.2.2 hkB_d.hasFDerivAt
      have hprod := hinv_hd.fun_mul hcomp
      have hval := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single A 1)) hprod.fderiv
      change fderiv ℂ (fun mu => ω B (mu, z)) lam (Pi.single A 1) = _ at hval
      rw [hval]
      simp only [e1p_clm_add_apply, e1p_clm_smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      dsimp only [Function.comp_apply]
      rw [e1p_fin2_single_comb (fun C => e1AlphaFieldNorm g E a C (Γ a lam z))]
      have ht_eq := (hPF.2.2.2 lam hlam z hz).2.2 A
      have hinv_sq : (e1ParallelFactor6 g E Γ a lam z ^ 2)⁻¹ *
          e1ParallelFactor6 g E Γ a lam z = (e1ParallelFactor6 g E Γ a lam z)⁻¹ := by
        rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ ht_ne, mul_one]
      unfold e1RelDerivE
      simp only [Int.cast_neg, Int.cast_ofNat]
      linear_combination
        -(e1SplitNorm g E ψ a B (Γ a lam z) * (e1ParallelFactor6 g E Γ a lam z ^ 2)⁻¹) * ht_eq +
        6 * e1AlphaRelConn g E a A (Γ a lam z) * e1SplitNorm g E ψ a B (Γ a lam z) * hinv_sq
    rw [hpart 0 1, hpart 1 0]
    have hd0 := hk_d (Γ a lam z) ⟨hmem.1, hball4⟩
    unfold e1RelDiff1E at hd0
    linear_combination (e1ParallelFactor6 g E Γ a lam z)⁻¹ * hd0
  have hP := e1p_radial_poincare hIntFDeriv hOsgood hU_open hω_an hω_closed
  set I : (Fin 2 → ℂ) × (Fin 3 → ℂ) → ℂ := fun q =>
    ∫ s in (0 : ℝ)..1, (q.1 0 * ω 0 ((s : ℂ) • q.1, q.2) + q.1 1 * ω 1 ((s : ℂ) • q.1, q.2))
  have hu_eq : ∀ lam z, e1RadialPrimitive g E Γ ψ a lam z =
      e1ParallelFactor6 g E Γ a lam z * I (lam, z) := fun lam z => by
    unfold e1RadialPrimitive I ω
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => by ring)
  refine ⟨?_, ?_, ?_⟩
  · have hfn : (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1RadialPrimitive g E Γ ψ a q.1 q.2) =
        fun q => e1ParallelFactor6 g E Γ a q.1 q.2 * I q := funext (fun q => hu_eq q.1 q.2)
    rw [hfn]
    exact fun q hq => (hPF.2.1 q hq).fun_mul (hP.1 q hq)
  · intro z hz
    rw [hu_eq, hP.2.1 z hz, mul_zero]
  · intro p hp hHp A
    have hfree_lt : e1AlphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      ((hData.2.2.2.2.2.1 a).2.2.2.2.2 p hp hHp).1
    have hΓ_eq : Γ a (e1AlphaFree a p.1) (H a p) = p :=
      ((hData.2.2.2.2.2.1 a).2.2.2.2.2 p hp hHp).2
    have hu_an : AnalyticAt ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
        e1RadialPrimitive g E Γ ψ a q.1 q.2) (e1AlphaFree a p.1, H a p) := by
      have hfn : (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1RadialPrimitive g E Γ ψ a q.1 q.2) =
          fun q => e1ParallelFactor6 g E Γ a q.1 q.2 * I q := funext (fun q => hu_eq q.1 q.2)
      rw [hfn]
      exact (hPF.2.1 (e1AlphaFree a p.1, H a p) ⟨hfree_lt, hHp⟩).fun_mul
        (hP.1 (e1AlphaFree a p.1, H a p) ⟨hfree_lt, hHp⟩)
    have hfd := e1p_pullback_factor_deriv g E hData a hp hHp hu_an.differentiableAt A
    have ht_d := e1p_diffAt_left (hPF.2.1 (e1AlphaFree a p.1, H a p) ⟨hfree_lt, hHp⟩).differentiableAt
    have hI_d := e1p_diffAt_left (hP.1 (e1AlphaFree a p.1, H a p) ⟨hfree_lt, hHp⟩).differentiableAt
    have hmul_eq : (fun mu => e1RadialPrimitive g E Γ ψ a mu (H a p)) =
        fun mu => e1ParallelFactor6 g E Γ a mu (H a p) * I (mu, H a p) :=
      funext (fun mu => hu_eq mu (H a p))
    have hmul_hd := ht_d.hasFDerivAt.fun_mul hI_d.hasFDerivAt
    have hval := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single A 1)) hmul_hd.fderiv
    rw [← hmul_eq] at hval
    rw [hval] at hfd
    simp only [e1p_clm_add_apply, e1p_clm_smul_apply, smul_eq_mul] at hfd
    have ht_eq := (hPF.2.2.2 (e1AlphaFree a p.1) hfree_lt (H a p) hHp).2.2 A
    have hI_eq := hP.2.2 (e1AlphaFree a p.1) hfree_lt (H a p) hHp A
    have ht_ne := (hPF.2.2.2 (e1AlphaFree a p.1) hfree_lt (H a p) hHp).2.1
    rw [hΓ_eq] at ht_eq
    unfold e1RelDerivE
    dsimp only
    rw [hfd, hI_eq, hu_eq]
    simp only [ω, hΓ_eq, Int.cast_neg, Int.cast_ofNat]
    have hcancel : e1ParallelFactor6 g E Γ a (e1AlphaFree a p.1) (H a p) *
        (e1ParallelFactor6 g E Γ a (e1AlphaFree a p.1) (H a p))⁻¹ = 1 :=
      mul_inv_cancel₀ ht_ne
    linear_combination I (e1AlphaFree a p.1, H a p) * ht_eq + e1SplitNorm g E ψ a A p * hcancel

private theorem e1p_radialPrimitive_bound (hStage2 : T_e_1_complete_fiber_splitting)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    (a : Bool) {K : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ))}
    (hK : IsCompact K) (hKsub : K ⊆ ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) :
    ∃ (r₁ C : ℝ), 0 < r₁ ∧ r₁ < R₀ ∧ 0 < C ∧
      ∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (M₀ M₁ : ℝ),
        R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
        0 ≤ M₀ → 0 ≤ M₁ →
        (∀ x ∈ closedBall (0 : Point) r₁, ∀ B,
          ‖ψ x B‖ ≤ M₀ ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁) →
        ∀ q ∈ K, ‖e1RadialPrimitive g E Γ ψ a q.1 q.2‖ ≤ C * ‖q.1‖ * (M₀ + M₁) := by
  have hR₀_pos : 0 < R₀ := by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1]
  by_cases hKne : K.Nonempty
  · have hPF := e1p_parallel_frame hIntFDeriv hOsgood hData a
    have hΓ_an := (hData.2.2.2.2.2.1 a).1
    have hΓ_prop := (hData.2.2.2.2.2.1 a).2.2.2.1
    set Kseg : Set (((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ) := K ×ˢ Icc (0 : ℝ) 1
    have hKseg_comp : IsCompact Kseg := hK.prod isCompact_Icc
    have hKseg_ne : Kseg.Nonempty := hKne.prod ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have hmap_cont : Continuous (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ =>
        ((p.2 : ℂ) • p.1.1, p.1.2)) :=
      ((Complex.continuous_ofReal.comp continuous_snd).smul
        (continuous_fst.comp continuous_fst)).prodMk (continuous_snd.comp continuous_fst)
    have hmap_sub : ∀ p ∈ Kseg, ((p.2 : ℂ) • p.1.1, p.1.2) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a :=
      fun p hp => ⟨e1p_smul_mem_ball (hKsub hp.1).1 hp.2, (hKsub hp.1).2⟩
    have hnorm_cont : ContinuousOn (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ =>
        ‖(Γ a ((p.2 : ℂ) • p.1.1) p.1.2).1‖) Kseg :=
      ((continuous_fst.comp_continuousOn (hΓ_an.continuousOn.comp hmap_cont.continuousOn hmap_sub)).norm)
    obtain ⟨pmax, hpmax_mem, hpmax⟩ := hKseg_comp.exists_isMaxOn hKseg_ne hnorm_cont
    have hmax_lt : ‖(Γ a ((pmax.2 : ℂ) • pmax.1.1) pmax.1.2).1‖ < R₀ :=
      mem_ball_zero_iff.mp (hΓ_prop pmax.1.2 (hKsub hpmax_mem.1).2 _ (hmap_sub pmax hpmax_mem).1).1
    set r₁ := max (R₀ / 2) ‖(Γ a ((pmax.2 : ℂ) • pmax.1.1) pmax.1.2).1‖
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr₁_lt : r₁ < R₀ := max_lt (by linarith) hmax_lt
    obtain ⟨C_k, hCk_pos, hCk⟩ :=
      ((hStage2 Λ g ρ E hg hE).2.2.2.2.2 R₀ hR₀ hData.1).2 r₁ hr₁_pos hr₁_lt
    obtain ⟨Ct0, hCt0⟩ := hK.exists_bound_of_continuousOn (hPF.2.1.continuousOn.mono hKsub)
    set Ct := max 1 Ct0
    have hCt_pos : 0 < Ct := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hti_cont : ContinuousOn (fun p : ((Fin 2 → ℂ) × (Fin 3 → ℂ)) × ℝ =>
        (e1ParallelFactor6 g E Γ a ((p.2 : ℂ) • p.1.1) p.1.2)⁻¹) Kseg := by
      intro p hp
      have hm := hmap_sub p hp
      have hne := (hPF.2.2.2 ((p.2 : ℂ) • p.1.1) hm.1 p.1.2 hm.2).2.1
      have hc := (hPF.2.1 ((p.2 : ℂ) • p.1.1, p.1.2) hm).continuousAt.inv₀ hne
      have hc' := e1p_contAt_comp (hmap_cont.continuousAt (x := p)) hc
      exact hc'.continuousWithinAt
    obtain ⟨Cti0, hCti0⟩ := hKseg_comp.exists_bound_of_continuousOn hti_cont
    set Cti := max 1 Cti0
    have hCti_pos : 0 < Cti := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨r₁, 2 * Ct * Cti * C_k, hr₁_pos, hr₁_lt, by positivity, ?_⟩
    intro ρ' ψ M₀ M₁ hR₀ρ' hρ' hψ hM₀ hM₁ hbd q hq
    have hq_t : ‖e1ParallelFactor6 g E Γ a q.1 q.2‖ ≤ Ct :=
      (hCt0 q hq).trans (le_max_right 1 Ct0)
    have hint_le : ‖∫ s in (0 : ℝ)..1,
        (e1ParallelFactor6 g E Γ a ((s : ℂ) • q.1) q.2)⁻¹ *
          (q.1 0 * e1SplitNorm g E ψ a 0 (Γ a ((s : ℂ) • q.1) q.2) +
            q.1 1 * e1SplitNorm g E ψ a 1 (Γ a ((s : ℂ) • q.1) q.2))‖ ≤
        Cti * (2 * ‖q.1‖ * (C_k * (M₀ + M₁))) := by
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
          ‖(e1ParallelFactor6 g E Γ a ((s : ℂ) • q.1) q.2)⁻¹ *
            (q.1 0 * e1SplitNorm g E ψ a 0 (Γ a ((s : ℂ) • q.1) q.2) +
              q.1 1 * e1SplitNorm g E ψ a 1 (Γ a ((s : ℂ) • q.1) q.2))‖ ≤
          Cti * (2 * ‖q.1‖ * (C_k * (M₀ + M₁))) := by
        intro s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
        have hp_mem : (q, s) ∈ Kseg := ⟨hq, hs'⟩
        have hm := hmap_sub (q, s) hp_mem
        have hti : ‖(e1ParallelFactor6 g E Γ a ((s : ℂ) • q.1) q.2)⁻¹‖ ≤ Cti :=
          (hCti0 (q, s) hp_mem).trans (le_max_right 1 Cti0)
        have hΓ_in : Γ a ((s : ℂ) • q.1) q.2 ∈ closedBall (0 : Point) r₁ ×ˢ closedBall (0 : ℂ) 3 := by
          refine ⟨mem_closedBall_zero_iff.mpr ((hpmax hp_mem).trans (le_max_right _ _)), ?_⟩
          have h2 := mem_ball_zero_iff.mp (hΓ_prop q.2 hm.2 _ hm.1).2.1
          exact mem_closedBall_zero_iff.mpr (by linarith)
        have hk0 := hCk ρ' ψ M₀ M₁ hR₀ρ' hρ' hψ hM₀ hM₁ hbd a 0 _ hΓ_in
        have hk1 := hCk ρ' ψ M₀ M₁ hR₀ρ' hρ' hψ hM₀ hM₁ hbd a 1 _ hΓ_in
        have hsum_le : ‖q.1 0 * e1SplitNorm g E ψ a 0 (Γ a ((s : ℂ) • q.1) q.2) +
            q.1 1 * e1SplitNorm g E ψ a 1 (Γ a ((s : ℂ) • q.1) q.2)‖ ≤
            2 * ‖q.1‖ * (C_k * (M₀ + M₁)) := by
          have h0 : ‖q.1 0 * e1SplitNorm g E ψ a 0 (Γ a ((s : ℂ) • q.1) q.2)‖ ≤
              ‖q.1‖ * (C_k * (M₀ + M₁)) := by
            rw [norm_mul]
            exact mul_le_mul (e1p_norm_fin2_le q.1 0) hk0 (norm_nonneg _) (norm_nonneg _)
          have h1 : ‖q.1 1 * e1SplitNorm g E ψ a 1 (Γ a ((s : ℂ) • q.1) q.2)‖ ≤
              ‖q.1‖ * (C_k * (M₀ + M₁)) := by
            rw [norm_mul]
            exact mul_le_mul (e1p_norm_fin2_le q.1 1) hk1 (norm_nonneg _) (norm_nonneg _)
          exact (norm_add_le _ _).trans (by linarith)
        rw [norm_mul]
        exact mul_le_mul hti hsum_le (norm_nonneg _) (le_of_lt hCti_pos)
      have hres := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      simpa only [sub_zero, abs_one, mul_one] using hres
    unfold e1RadialPrimitive
    rw [norm_mul]
    have hmul := mul_le_mul hq_t hint_le (norm_nonneg _) (le_of_lt hCt_pos)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨R₀ / 2, 1, by linarith, by linarith, one_pos, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ q hq
    rw [hKne] at hq
    exact hq.elim


/-! ### Section 4: Clause (3) — Fixed `ℂ`-linear inverse `K_Z`, pullback, right-inverse, bound -/

private def e1pSpinCount4 (B : Fin 4 → SpinIndex) : ℕ := ∑ i : Fin 4, (B i : ℕ)

private theorem e1pSpinCount4_lt_five (B : Fin 4 → SpinIndex) : e1pSpinCount4 B < 5 := by
  have hle : ∀ i : Fin 4, (B i : ℕ) ≤ 1 := fun i => Nat.le_of_lt_succ (B i).isLt
  calc e1pSpinCount4 B = ∑ i : Fin 4, (B i : ℕ) := rfl
    _ ≤ ∑ _i : Fin 4, (1 : ℕ) := Finset.sum_le_sum (fun i _ => hle i)
    _ = 4 := by simp
    _ < 5 := by omega

private theorem e1p_prod_piLow4_eq_pow (B : Fin 4 → SpinIndex) (ζ : ℂ) :
    (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) = ζ ^ e1pSpinCount4 B := by
  have h1 : ∀ i : Fin 4, e1AlphaPiLow false ζ (B i) = ζ ^ (B i : ℕ) := by
    intro i; generalize B i = bi; fin_cases bi <;> simp [e1AlphaPiLow]
  unfold e1pSpinCount4
  simp_rw [h1, Finset.prod_pow_eq_pow_sum]

private theorem e1p_relDerivL_eq_splitL (g : MetricField) (E : Point → Matrix Index Index ℂ)
    {R₀ : ℝ} (hα : HasFlatCommutingAlpha g E R₀) (a : Bool) (w : ℤ)
    {f : Point × ℂ → ℂ} {p : Point × ℂ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hp : p ∈ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4)
    (hE : ∀ A : SpinIndex, e1RelDerivE g E a A w f p = e1SplitNorm g E ψ a A p) (C : SpinIndex) :
    e1RelDerivL g E a C w f p =
      if a then e1SplitSouthL g E ψ C p else e1SplitNorthL g E ψ C p := by
  have hdet : (e1AlphaFreeMinor E a p).det ≠ 0 := (hα.2 a p hp.1 hp.2).1
  have hinv : (e1AlphaFreeMinor E a p)⁻¹ * e1AlphaFreeMinor E a p = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hsum : ∑ A : SpinIndex, e1AlphaFreeMinor E a p A C * e1RelDerivE g E a A w f p =
      ∑ A : SpinIndex, e1AlphaFreeMinor E a p A C * e1SplitNorm g E ψ a A p :=
    Finset.sum_congr rfl (fun A _ => by rw [hE A])
  have hlhs : (∑ A : SpinIndex, e1AlphaFreeMinor E a p A C * e1RelDerivE g E a A w f p) =
      e1RelDerivL g E a C w f p := by
    simp_rw [e1p_relDerivE_eq_sum_relDerivL, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoll : ∀ D : SpinIndex,
        (∑ A : SpinIndex, e1AlphaFreeMinor E a p A C *
          ((e1AlphaFreeMinor E a p)⁻¹ D A * e1RelDerivL g E a D w f p)) =
        (if D = C then (1 : ℂ) else 0) * e1RelDerivL g E a D w f p := by
      intro D
      have h1 : (∑ A : SpinIndex, e1AlphaFreeMinor E a p A C *
          ((e1AlphaFreeMinor E a p)⁻¹ D A * e1RelDerivL g E a D w f p)) =
          (((e1AlphaFreeMinor E a p)⁻¹ * e1AlphaFreeMinor E a p) D C) *
            e1RelDerivL g E a D w f p := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro A _; ring
      rw [h1, hinv, Matrix.one_apply]
    simp_rw [hcoll]; simp
  have hrhs : (∑ A : SpinIndex, e1AlphaFreeMinor E a p A C * e1SplitNorm g E ψ a A p) =
      if a then e1SplitSouthL g E ψ C p else e1SplitNorthL g E ψ C p := by
    unfold e1SplitNorm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoll : ∀ D : SpinIndex,
        (∑ A : SpinIndex, e1AlphaFreeMinor E a p A C *
          ((e1AlphaFreeMinor E a p)⁻¹ D A *
            (if a then e1SplitSouthL g E ψ D p else e1SplitNorthL g E ψ D p))) =
        (if D = C then (1 : ℂ) else 0) *
          (if a then e1SplitSouthL g E ψ D p else e1SplitNorthL g E ψ D p) := by
      intro D
      have h1 : (∑ A : SpinIndex, e1AlphaFreeMinor E a p A C *
          ((e1AlphaFreeMinor E a p)⁻¹ D A *
            (if a then e1SplitSouthL g E ψ D p else e1SplitNorthL g E ψ D p))) =
          (((e1AlphaFreeMinor E a p)⁻¹ * e1AlphaFreeMinor E a p) D C) *
            (if a then e1SplitSouthL g E ψ D p else e1SplitNorthL g E ψ D p) := by
        rw [Matrix.mul_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro A _; ring
      rw [h1, hinv, Matrix.one_apply]
    simp_rw [hcoll]; simp
  rw [← hlhs, hsum, hrhs]

private theorem e1p_penroseInverse_linear (hStage2 : T_e_1_complete_fiber_splitting)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    {ρ' : ℝ} (c₁ c₂ : ℂ) {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hR₀ρ' : R₀ ≤ ρ') (hρ' : ρ' ≤ ρ)
    (hψ₁ : IsNegMasslessOn g E ρ' ψ₁) (hψ₂ : IsNegMasslessOn g E ρ' ψ₂)
    {z : Fin 3 → ℂ} (hz : z ∈ O false true) :
    e1PenroseInverse g E φ Γ (fun x B => c₁ * ψ₁ x B + c₂ * ψ₂ x B) z =
      c₁ * e1PenroseInverse g E φ Γ ψ₁ z + c₂ * e1PenroseInverse g E φ Γ ψ₂ z := by
  set ψ : Point → (Fin 4 → SpinIndex) → ℂ := fun x B => c₁ * ψ₁ x B + c₂ * ψ₂ x B
  have hfive : ∀ p : Point × ℂ,
      e1FiveTermLift ψ p = c₁ * e1FiveTermLift ψ₁ p + c₂ * e1FiveTermLift ψ₂ p := by
    intro p; unfold e1FiveTermLift e1FieldComp
    simp only [ψ, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  have hcov : ∀ (x : Point) (hx : x ∈ ball (0 : Point) ρ') (A A' : SpinIndex) (B : Fin 4 → SpinIndex),
      e1FrameCovDeriv g E ψ x A A' B =
        c₁ * e1FrameCovDeriv g E ψ₁ x A A' B + c₂ * e1FrameCovDeriv g E ψ₂ x A A' B := by
    intro x hx A A' B
    have hd1 : DifferentiableAt ℂ (fun y => ψ₁ y B) x := (hψ₁.2.1 B x hx).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun y => ψ₂ y B) x := (hψ₂.2.1 B x hx).differentiableAt
    have hfd : fderiv ℂ (fun y => ψ y B) x (e1FrameVec E x A A') =
        c₁ * fderiv ℂ (fun y => ψ₁ y B) x (e1FrameVec E x A A') +
        c₂ * fderiv ℂ (fun y => ψ₂ y B) x (e1FrameVec E x A A') := by
      have h := ((hd1.hasFDerivAt.const_mul c₁).fun_add (hd2.hasFDerivAt.const_mul c₂)).fderiv
      have heq := congrArg (fun L : Point →L[ℂ] ℂ => L (e1FrameVec E x A A')) h
      simpa only [ψ, e1p_clm_add_apply, e1p_clm_smul_apply, smul_eq_mul] using heq
    unfold e1FrameCovDeriv
    dsimp only
    rw [hfd]
    simp only [ψ, mul_add, Finset.sum_add_distrib]
    have hs1 : (∑ k : Fin 4, ∑ C' : SpinIndex,
        e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B k) * (c₁ * ψ₁ x (Function.update B k C'))) =
        c₁ * ∑ k : Fin 4, ∑ C' : SpinIndex,
          e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B k) * ψ₁ x (Function.update B k C') := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro C' _; ring
    have hs2 : (∑ k : Fin 4, ∑ C' : SpinIndex,
        e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B k) * (c₂ * ψ₂ x (Function.update B k C'))) =
        c₂ * ∑ k : Fin 4, ∑ C' : SpinIndex,
          e1PrimedSpinConnDir g E x (e1FrameVec E x A A') C' (B k) * ψ₂ x (Function.update B k C') := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro C' _; ring
    rw [hs1, hs2]; ring
  have hsplitS : ∀ (p : Point × ℂ) (hp : p.1 ∈ ball (0 : Point) ρ') (A : SpinIndex),
      e1SplitNorm g E ψ true A p =
        c₁ * e1SplitNorm g E ψ₁ true A p + c₂ * e1SplitNorm g E ψ₂ true A p := by
    intro p hp A
    unfold e1SplitNorm
    simp only [↓reduceIte, e1SplitSouthL]
    have hc : ∀ C : SpinIndex,
        (e1FrameCovDeriv g E ψ p.1 C 1 (fun _ => 1) +
          5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 * e1FieldComp ψ 4 p.1 -
          5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 * e1FieldComp ψ 4 p.1 * p.2) =
        c₁ * (e1FrameCovDeriv g E ψ₁ p.1 C 1 (fun _ => 1) +
          5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 * e1FieldComp ψ₁ 4 p.1 -
          5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 * e1FieldComp ψ₁ 4 p.1 * p.2) +
        c₂ * (e1FrameCovDeriv g E ψ₂ p.1 C 1 (fun _ => 1) +
          5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 0) 0 1 * e1FieldComp ψ₂ 4 p.1 -
          5 * e1PrimedSpinConnDir g E p.1 (e1FrameVec E p.1 C 1) 0 1 * e1FieldComp ψ₂ 4 p.1 * p.2) := by
      intro C
      have hfc : e1FieldComp ψ 4 p.1 = c₁ * e1FieldComp ψ₁ 4 p.1 + c₂ * e1FieldComp ψ₂ 4 p.1 := rfl
      rw [hcov p.1 hp C 1 (fun _ => 1), hfc]
      ring
    simp_rw [hc, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro C _ <;> ring
  have hAtlas := hData.2.2.2.2.1
  have hzU : z ∈ U false := (hAtlas.2.1 false true).2 hz
  have hφU : φ false true z ∈ U true := (hAtlas.2.1 true false).2 (hAtlas.2.2.2.2.1 false true hz)
  have hlam : (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    have hsec := (hData.2.2.2.2.2.1 false).2.2.1 z hzU
    rw [mem_ball_zero_iff]
    calc ‖(![z 0, z 1] : Fin 2 → ℂ)‖ = ‖e1AlphaFree true (e1AlphaSection false z).1‖ := by
          rw [e1p_alphaFree_section_opp]
      _ ≤ ‖(e1AlphaSection false z).1‖ := e1p_alphaFree_norm_le true _
      _ < r := mem_ball_zero_iff.mp hsec.2.1
      _ < 2 * r := by linarith [hData.2.1, hData.2.2.1]
  have hPFS := e1p_parallel_frame hIntFDeriv hOsgood hData true
  have hΓ_an := (hData.2.2.2.2.2.1 true).1
  have hΓ_prop := (hData.2.2.2.2.2.1 true).2.2.2.1
  have hS2_1 := ((hStage2 Λ g ρ E hg hE).2.2.2.2.2 R₀ hR₀ hData.1).1 ρ' ψ₁ hR₀ρ' hρ' hψ₁
  have hS2_2 := ((hStage2 Λ g ρ E hg hE).2.2.2.2.2 R₀ hR₀ hData.1).1 ρ' ψ₂ hR₀ρ' hρ' hψ₂
  have hint_ci : ∀ (χ : Point → (Fin 4 → SpinIndex) → ℂ),
      (∀ A, AnalyticOnNhd ℂ (e1SplitNorm g E χ true A) (ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4)) →
      IntervalIntegrable (fun s : ℝ =>
        (e1ParallelFactor6 g E Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))⁻¹ *
          ((![z 0, z 1] : Fin 2 → ℂ) 0 * e1SplitNorm g E χ true 0 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)) +
            (![z 0, z 1] : Fin 2 → ℂ) 1 * e1SplitNorm g E χ true 1 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))))
        MeasureTheory.volume 0 1 := by
    intro χ hχ
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hpath : Continuous (fun s : ℝ => ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ), φ false true z)) :=
      (Complex.continuous_ofReal.smul continuous_const).prodMk continuous_const
    have hpmem : ∀ s ∈ Icc (0 : ℝ) 1,
        ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ), φ false true z) ∈ ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U true :=
      fun s hs => ⟨e1p_smul_mem_ball hlam hs, hφU⟩
    have hti : ContinuousOn (fun s : ℝ =>
        (e1ParallelFactor6 g E Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))⁻¹) (Icc (0 : ℝ) 1) := by
      intro s hs
      have hm := hpmem s hs
      have hne := (hPFS.2.2.2 ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)) hm.1 (φ false true z) hm.2).2.1
      have hc := e1p_contAt_comp (hpath.continuousAt (x := s))
        ((hPFS.2.1 ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ), φ false true z) hm).continuousAt.inv₀ hne)
      exact hc.continuousWithinAt
    have hk_c : ∀ A, ContinuousOn (fun s : ℝ =>
        e1SplitNorm g E χ true A (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))) (Icc (0 : ℝ) 1) := by
      intro A
      refine (hχ A).continuousOn.comp (hΓ_an.continuousOn.comp hpath.continuousOn hpmem) (fun s hs => ?_)
      have hm := hΓ_prop _ hφU _ (hpmem s hs).1
      exact ⟨hm.1, ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hm.2.1⟩
    exact hti.mul ((continuousOn_const.mul (hk_c 0)).add (continuousOn_const.mul (hk_c 1)))
  have hu_lin : e1RadialPrimitive g E Γ ψ true ![z 0, z 1] (φ false true z) =
      c₁ * e1RadialPrimitive g E Γ ψ₁ true ![z 0, z 1] (φ false true z) +
      c₂ * e1RadialPrimitive g E Γ ψ₂ true ![z 0, z 1] (φ false true z) := by
    unfold e1RadialPrimitive
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        (e1ParallelFactor6 g E Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))⁻¹ *
          ((![z 0, z 1] : Fin 2 → ℂ) 0 * e1SplitNorm g E ψ true 0 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)) +
            (![z 0, z 1] : Fin 2 → ℂ) 1 * e1SplitNorm g E ψ true 1 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))) =
        c₁ * ((e1ParallelFactor6 g E Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))⁻¹ *
          ((![z 0, z 1] : Fin 2 → ℂ) 0 * e1SplitNorm g E ψ₁ true 0 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)) +
            (![z 0, z 1] : Fin 2 → ℂ) 1 * e1SplitNorm g E ψ₁ true 1 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)))) +
        c₂ * ((e1ParallelFactor6 g E Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z))⁻¹ *
          ((![z 0, z 1] : Fin 2 → ℂ) 0 * e1SplitNorm g E ψ₂ true 0 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)) +
            (![z 0, z 1] : Fin 2 → ℂ) 1 * e1SplitNorm g E ψ₂ true 1 (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)))) := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hp1 : (Γ true ((s : ℂ) • ![z 0, z 1]) (φ false true z)).1 ∈ ball (0 : Point) ρ' :=
        ball_subset_ball hR₀ρ' (hΓ_prop _ hφU _ (e1p_smul_mem_ball hlam hs)).1
      rw [hsplitS _ hp1 0, hsplitS _ hp1 1]
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add ((hint_ci ψ₁ (hS2_1.1 true)).const_mul c₁)
        ((hint_ci ψ₂ (hS2_2.1 true)).const_mul c₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  unfold e1PenroseInverse
  rw [hfive, hu_lin]
  ring

private theorem e1p_penroseInverse_props (hStage2 : T_e_1_complete_fiber_splitting)
    (hCobZero : T_cousin_p1_coboundary_contour_zero)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    {ρ' : ℝ} {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (hR₀ρ' : R₀ ≤ ρ') (hρ' : ρ' ≤ ρ) (hψ : IsNegMasslessOn g E ρ' ψ) :
    AnalyticOnNhd ℂ (e1PenroseInverse g E φ Γ ψ) (O false true) ∧
    (∀ x ∈ ball (0 : Point) ε, ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
      e1QuotientPullback g E H Γ (e1PenroseInverse g E φ Γ ψ) (x, ζ) =
        e1FiveTermLift ψ (x, ζ) -
          (ζ ^ (-6 : ℤ) * e1RadialPrimitive g E Γ ψ true (e1AlphaFree true x) (H true (x, ζ⁻¹)) -
            e1RadialPrimitive g E Γ ψ false (e1AlphaFree false x) (H false (x, ζ)))) ∧
    (∀ x ∈ ball (0 : Point) ε, ∀ B,
      e1CurvedContour2Chart g E H Γ (e1PenroseInverse g E φ Γ ψ) x B = ψ x B) := by
  have hAtlas := hData.2.2.2.2.1
  have huN := e1p_radialPrimitive_props hStage2 hIntFDeriv hOsgood hg hE hR₀ hData hR₀ρ' hρ' hψ false
  have huS := e1p_radialPrimitive_props hStage2 hIntFDeriv hOsgood hg hE hR₀ hData hR₀ρ' hρ' hψ true
  have hS2_4 := (hStage2 Λ g ρ E hg hE).2.2.2.2.1 ρ' ψ hρ' hψ
  have hlam_mem : ∀ z ∈ O false true, ![z 0, z 1] ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    intro z hz
    have hzU : z ∈ U false := (hAtlas.2.1 false true).2 hz
    have hsec := (hData.2.2.2.2.2.1 false).2.2.1 z hzU
    rw [mem_ball_zero_iff]
    calc ‖(![z 0, z 1] : Fin 2 → ℂ)‖ = ‖e1AlphaFree true (e1AlphaSection false z).1‖ := by
          rw [e1p_alphaFree_section_opp]
      _ ≤ ‖(e1AlphaSection false z).1‖ := e1p_alphaFree_norm_le true _
      _ < r := mem_ball_zero_iff.mp hsec.2.1
      _ < 2 * r := by linarith [hData.2.1, hData.2.2.1]
  have hφ_mem : ∀ z ∈ O false true, φ false true z ∈ U true := fun z hz =>
    (hAtlas.2.1 true false).2 (hAtlas.2.2.2.2.1 false true hz)
  have hz2_ne : ∀ z ∈ O false true, z 2 ≠ 0 := fun z hz => (hData.2.2.2.2.2.2.1 false z hz).1
  have hfive_an : ∀ p : Point × ℂ, p.1 ∈ ball (0 : Point) ρ' → p.2 ≠ 0 →
      AnalyticAt ℂ (e1FiveTermLift ψ) p := by
    intro p hp1 hp2
    unfold e1FiveTermLift
    refine Finset.analyticAt_fun_sum Finset.univ (fun j _ => ?_)
    have hcomp : AnalyticAt ℂ (e1FieldComp ψ j) p.1 := hψ.2.1 _ p.1 hp1
    have h1 := e1p_analyticAt_comp (analyticAt_fst (𝕜 := ℂ) (p := p)) hcomp
    have hpow_eq : (fun q : Point × ℂ => q.2 ^ (-((j : ℕ) : ℤ) - 1)) =
        fun q : Point × ℂ => (q.2 ^ ((j : ℕ) + 1))⁻¹ := by
      funext q
      rw [show (-((j : ℕ) : ℤ) - 1 : ℤ) = -(((j : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast]
    have h2 : AnalyticAt ℂ (fun q : Point × ℂ => q.2 ^ (-((j : ℕ) : ℤ) - 1)) p := by
      rw [hpow_eq]
      exact ((analyticAt_snd (𝕜 := ℂ)).pow ((j : ℕ) + 1)).fun_inv (pow_ne_zero _ hp2)
    exact h1.fun_mul h2
  have hKz_an : AnalyticOnNhd ℂ (e1PenroseInverse g E φ Γ ψ) (O false true) := by
    intro z hz
    have hzU : z ∈ U false := (hAtlas.2.1 false true).2 hz
    have hsec := (hData.2.2.2.2.2.1 false).2.2.1 z hzU
    have hsec_an : AnalyticAt ℂ (e1AlphaSection false) z := by
      have h1 : AnalyticAt ℂ (fun w : Fin 3 → ℂ => (e1AlphaSection false w).1) z :=
        AnalyticAt.pi (fun idx => by
          rcases idx with ⟨A, A'⟩
          fin_cases A <;> fin_cases A'
          · exact (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
          · exact analyticAt_const
          · exact (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
          · exact analyticAt_const)
      have h2 : AnalyticAt ℂ (fun w : Fin 3 → ℂ => (e1AlphaSection false w).2) z :=
        (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
      exact e1p_analyticAt_prodMk h1 h2
    have hterm1 := e1p_analyticAt_comp hsec_an
      (hfive_an (e1AlphaSection false z)
        (ball_subset_ball (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1, hR₀ρ']) hsec.2.1)
        (hz2_ne z hz))
    have hpow_an : AnalyticAt ℂ (fun w : Fin 3 → ℂ => (w 2) ^ (-6 : ℤ)) z := by
      have heq : (fun w : Fin 3 → ℂ => (w 2) ^ (-6 : ℤ)) = fun w => ((w 2) ^ 6)⁻¹ := by
        funext w; rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
      rw [heq]
      exact (((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z).pow 6).fun_inv
        (pow_ne_zero 6 (hz2_ne z hz))
    have hpair_an : AnalyticAt ℂ (fun w : Fin 3 → ℂ => ((![w 0, w 1] : Fin 2 → ℂ), φ false true w)) z := by
      have hlam_an : AnalyticAt ℂ (fun w : Fin 3 → ℂ => (![w 0, w 1] : Fin 2 → ℂ)) z :=
        AnalyticAt.pi (fun i => by
          fin_cases i
          · exact (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
          · exact (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z)
      have hφ_an : AnalyticAt ℂ (φ false true) z :=
        AnalyticAt.pi (fun i =>
          hOsgood (Fin 3 → ℂ) (O false true) _ (hAtlas.2.1 false true).1
            (fun w hw => by
              have hc := e1p_diffWithinAt_comp (hAtlas.2.2.2.1 false true w hw)
                (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).differentiableAt
              exact hc) z hz)
      exact e1p_analyticAt_prodMk hlam_an hφ_an
    have huS_c := e1p_analyticAt_comp hpair_an
      (huS.1 (![z 0, z 1], φ false true z) ⟨hlam_mem z hz, hφ_mem z hz⟩)
    exact hterm1.fun_sub (hpow_an.fun_mul huS_c)
  have hpb : ∀ x ∈ ball (0 : Point) ε, ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
      e1QuotientPullback g E H Γ (e1PenroseInverse g E φ Γ ψ) (x, ζ) =
        e1FiveTermLift ψ (x, ζ) -
          (ζ ^ (-6 : ℤ) * e1RadialPrimitive g E Γ ψ true (e1AlphaFree true x) (H true (x, ζ⁻¹)) -
            e1RadialPrimitive g E Γ ψ false (e1AlphaFree false x) (H false (x, ζ))) := by
    intro x hx ζ hζ1 hζ2
    set uN_pb : Point × ℂ → ℂ := fun q =>
      e1RadialPrimitive g E Γ ψ false (e1AlphaFree false q.1) (H false q)
    set uS_pb : Point × ℂ → ℂ := fun q =>
      e1RadialPrimitive g E Γ ψ true (e1AlphaFree true q.1) (H true q)
    set F : Point × ℂ → ℂ := fun q =>
      e1FiveTermLift ψ q - (q.2 ^ (-6 : ℤ) * uS_pb (q.1, q.2⁻¹) - uN_pb q)
    have hov := hData.2.2.2.2.2.2.2.1 x hx ζ hζ1 hζ2
    set z := H false (x, ζ)
    have hzO : z ∈ O false true := hov.1
    have hzU : z ∈ U false := (hAtlas.2.1 false true).2 hzO
    have hlamN : e1AlphaFree false x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      calc ‖e1AlphaFree false x‖ ≤ ‖x‖ := e1p_alphaFree_norm_le false x
        _ < ε := mem_ball_zero_iff.mp hx
        _ < 2 * r := by linarith [hData.2.1, hData.2.2.1]
    have hF_dh : ∀ s ∈ Icc (0 : ℝ) 1,
        let p := Γ false ((s : ℂ) • e1AlphaFree false x) z
        DifferentiableAt ℂ F p ∧ ∀ A : SpinIndex, e1RelDerivE g E false A (-6) F p = 0 := by
      intro s hs
      set p := Γ false ((s : ℂ) • e1AlphaFree false x) z
      have hp_ov := hov.2.2 s hs
      have hp_r : p.1 ∈ ball (0 : Point) r := hp_ov.1
      have hp_2 : p.2 ∈ ball (0 : ℂ) 2 := hp_ov.2.1
      have hp_ne : p.2 ≠ 0 := hp_ov.2.2.1
      have hp_inv2 : p.2⁻¹ ∈ ball (0 : ℂ) 2 := hp_ov.2.2.2.1
      have hHN_U : H false p ∈ U false := by rw [hp_ov.2.2.2.2.1]; exact hzU
      have hHS_U : H true (p.1, p.2⁻¹) ∈ U true := by rw [hp_ov.2.2.2.2.2]; exact hφ_mem z hzO
      have hp_R0 : p.1 ∈ ball (0 : Point) R₀ :=
        ball_subset_ball (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1]) hp_r
      have hp_ρ' : p.1 ∈ ball (0 : Point) ρ' := ball_subset_ball hR₀ρ' hp_R0
      have hp_4 : p.2 ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hp_2
      have hp_inv4 : p.2⁻¹ ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hp_inv2
      have hp_freeN : e1AlphaFree false p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
        ((hData.2.2.2.2.2.1 false).2.2.2.2.2 p ⟨hp_r, hp_2⟩ hHN_U).1
      have hp_freeS : e1AlphaFree true p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
        ((hData.2.2.2.2.2.1 true).2.2.2.2.2 (p.1, p.2⁻¹) ⟨hp_r, hp_inv2⟩ hHS_U).1
      have hfive_d : DifferentiableAt ℂ (e1FiveTermLift ψ) p :=
        (hfive_an p hp_ρ' hp_ne).differentiableAt
      have huN_d : DifferentiableAt ℂ uN_pb p := by
        have hfree_d : DifferentiableAt ℂ (fun q : Point × ℂ => e1AlphaFree false q.1) p :=
          differentiableAt_pi.mpr (fun B =>
            ((ContinuousLinearMap.proj (B, (1 : SpinIndex)) : Point →L[ℂ] ℂ).comp
              (ContinuousLinearMap.fst ℂ Point ℂ)).differentiableAt)
        have hH_d : DifferentiableAt ℂ (H false) p :=
          ((hData.2.2.2.2.2.1 false).2.1 p ⟨hp_r, hp_2⟩).differentiableAt
        have hc := e1p_diffAt_comp (hfree_d.prodMk hH_d)
          (huN.1 (e1AlphaFree false p.1, H false p) ⟨hp_freeN, hHN_U⟩).differentiableAt
        exact hc
      have huS_d : DifferentiableAt ℂ uS_pb (p.1, p.2⁻¹) := by
        have hfree_d : DifferentiableAt ℂ (fun q : Point × ℂ => e1AlphaFree true q.1) (p.1, p.2⁻¹) :=
          differentiableAt_pi.mpr (fun B =>
            ((ContinuousLinearMap.proj (B, (0 : SpinIndex)) : Point →L[ℂ] ℂ).comp
              (ContinuousLinearMap.fst ℂ Point ℂ)).differentiableAt)
        have hH_d : DifferentiableAt ℂ (H true) (p.1, p.2⁻¹) :=
          ((hData.2.2.2.2.2.1 true).2.1 (p.1, p.2⁻¹) ⟨hp_r, hp_inv2⟩).differentiableAt
        have hc := e1p_diffAt_comp (hfree_d.prodMk hH_d)
          (huS.1 (e1AlphaFree true p.1, H true (p.1, p.2⁻¹)) ⟨hp_freeS, hHS_U⟩).differentiableAt
        exact hc
      have huS_rot_d : DifferentiableAt ℂ (fun q : Point × ℂ => q.2 ^ (-6 : ℤ) * uS_pb (q.1, q.2⁻¹)) p := by
        have hpow := e1p_diffAt_comp (differentiableAt_snd (p := p))
          (hasDerivAt_zpow (-6) p.2 (Or.inl hp_ne)).differentiableAt
        have hinv_snd := e1p_diffAt_comp (differentiableAt_snd (p := p))
          (hasDerivAt_inv hp_ne).differentiableAt
        have hinv_d : DifferentiableAt ℂ (fun q : Point × ℂ => (q.1, q.2⁻¹)) p :=
          differentiableAt_fst.prodMk hinv_snd
        have huS_c := e1p_diffAt_comp hinv_d huS_d
        exact hpow.fun_mul huS_c
      refine ⟨hfive_d.fun_sub (huS_rot_d.fun_sub huN_d), fun A => ?_⟩
      rw [e1p_relDerivE_eq_sum_relDerivL]
      apply Finset.sum_eq_zero; intro C _
      have hL_five : e1RelDerivL g E false C (-6) (e1FiveTermLift ψ) p =
          p.2 ^ (-5 : ℤ) * e1SplitSouthL g E ψ C (p.1, p.2⁻¹) - e1SplitNorthL g E ψ C p :=
        (hS2_4.2.2 p.1 hp_ρ' p.2 hp_ne C).symm
      have hL_uN : e1RelDerivL g E false C (-6) uN_pb p = e1SplitNorthL g E ψ C p := by
        have h1 := e1p_relDerivL_eq_splitL g E hData.1 false (-6) (p := p) ⟨hp_R0, hp_4⟩
          (fun B => huN.2.2 p ⟨hp_r, hp_2⟩ hHN_U B) C
        simpa only [Bool.false_eq_true, ↓reduceIte] using h1
      have hL_uS : e1RelDerivL g E true C (-6) uS_pb (p.1, p.2⁻¹) =
          e1SplitSouthL g E ψ C (p.1, p.2⁻¹) := by
        have h1 := e1p_relDerivL_eq_splitL g E hData.1 true (-6) (p := (p.1, p.2⁻¹)) ⟨hp_R0, hp_inv4⟩
          (fun B => huS.2.2 (p.1, p.2⁻¹) ⟨hp_r, hp_inv2⟩ hHS_U B) C
        simpa only [↓reduceIte] using h1
      have hL_uS_rot : e1RelDerivL g E false C (-6)
          (fun q : Point × ℂ => q.2 ^ (-6 : ℤ) * uS_pb (q.1, q.2⁻¹)) p =
          p.2 ^ (-5 : ℤ) * e1SplitSouthL g E ψ C (p.1, p.2⁻¹) := by
        rw [e1p_relDerivL_chart_change_at g E hp_ne huS_d Filter.EventuallyEq.rfl C, hL_uS]
        rfl
      have hL_F : e1RelDerivL g E false C (-6) F p = 0 := by
        unfold e1RelDerivL
        have hfd1 := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L (e1AlphaField g E false C p))
          (fderiv_fun_sub hfive_d (huS_rot_d.fun_sub huN_d))
        have hfd2 := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L (e1AlphaField g E false C p))
          (fderiv_fun_sub huS_rot_d huN_d)
        change fderiv ℂ F p (e1AlphaField g E false C p) =
          fderiv ℂ (e1FiveTermLift ψ) p (e1AlphaField g E false C p) -
            fderiv ℂ (fun q => q.2 ^ (-6 : ℤ) * uS_pb (q.1, q.2⁻¹) - uN_pb q) p
              (e1AlphaField g E false C p) at hfd1
        change fderiv ℂ (fun q => q.2 ^ (-6 : ℤ) * uS_pb (q.1, q.2⁻¹) - uN_pb q) p
            (e1AlphaField g E false C p) =
          fderiv ℂ (fun q => q.2 ^ (-6 : ℤ) * uS_pb (q.1, q.2⁻¹)) p (e1AlphaField g E false C p) -
            fderiv ℂ uN_pb p (e1AlphaField g E false C p) at hfd2
        rw [hfd1, hfd2]
        unfold e1RelDerivL at hL_five hL_uN hL_uS_rot
        dsimp only [F]
        linear_combination hL_five - hL_uS_rot + hL_uN
      rw [hL_F, mul_zero]
    have hconst := e1p_horiz_leaf_const hIntFDeriv hOsgood hData false hzU hlamN
      (fun s hs => (hF_dh s hs).1) (fun s hs A => (hF_dh s hs).2 A)
    have hxr : x ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hx
    have hζ2' : ζ ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith)
    have hΓ1 : Γ false (e1AlphaFree false x) z = (x, ζ) :=
      ((hData.2.2.2.2.2.1 false).2.2.2.2.2 (x, ζ) ⟨hxr, hζ2'⟩ hzU).2
    have hΓ0 : Γ false 0 z = e1AlphaSection false z :=
      ((hData.2.2.2.2.2.1 false).2.2.1 z hzU).1
    rw [hΓ1, hΓ0] at hconst
    have hF0 : F (e1AlphaSection false z) = e1PenroseInverse g E φ Γ ψ z := by
      unfold F uN_pb uS_pb e1PenroseInverse
      change e1FiveTermLift ψ (e1AlphaSection false z) -
          ((z 2) ^ (-6 : ℤ) * e1RadialPrimitive g E Γ ψ true
              (e1AlphaFree true (e1AlphaSection false z).1)
              (H true ((e1AlphaSection false z).1, (z 2)⁻¹)) -
            e1RadialPrimitive g E Γ ψ false
              (e1AlphaFree false (e1AlphaSection false z).1)
              (H false (e1AlphaSection false z))) = _
      have hHφ : H true ((e1AlphaSection false z).1, (z 2)⁻¹) = φ false true z :=
        (hData.2.2.2.2.2.2.1 false z hzO).2.2
      rw [e1p_alphaFree_section_self, (hData.2.2.2.2.2.1 false).2.2.1 z hzU |>.2.2.2,
        huN.2.1 z hzU, sub_zero, e1p_alphaFree_section_opp, hHφ]
    rw [hF0] at hconst
    exact hconst.symm
  refine ⟨hKz_an, hpb, ?_⟩
  intro x hx B
  unfold e1CurvedContour2Chart e1Spin4Contour
  have hcongr : Set.EqOn
      (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
        e1QuotientPullback g E H Γ (e1PenroseInverse g E φ Γ ψ) (x, ζ))
      (fun ζ : ℂ =>
        (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * e1FiveTermLift ψ (x, ζ) -
        ζ ^ e1pSpinCount4 B *
          (ζ ^ (-(((5 : ℕ) : ℤ) + 1)) * e1RadialPrimitive g E Γ ψ true (e1AlphaFree true x) (H true (x, ζ⁻¹)) -
            e1RadialPrimitive g E Γ ψ false (e1AlphaFree false x) (H false (x, ζ))))
      (sphere (0 : ℂ) 1) := by
    intro ζ hζ
    have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hpb' := hpb x hx ζ (by rw [h1]; norm_num) (by rw [h1]; norm_num)
    change (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
        e1QuotientPullback g E H Γ (e1PenroseInverse g E φ Γ ψ) (x, ζ) = _
    rw [hpb', mul_sub]
    conv_lhs => arg 2; rw [e1p_prod_piLow4_eq_pow B ζ]
    rw [show (-(((5 : ℕ) : ℤ) + 1) : ℤ) = (-6 : ℤ) by norm_num]
  have hxr : x ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hx
  have hfreeN : e1AlphaFree false x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff]
    exact (e1p_alphaFree_norm_le false x).trans_lt ((mem_ball_zero_iff.mp hx).trans (by linarith [hData.2.1, hData.2.2.1]))
  have hfreeS : e1AlphaFree true x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
    rw [mem_ball_zero_iff]
    exact (e1p_alphaFree_norm_le true x).trans_lt ((mem_ball_zero_iff.mp hx).trans (by linarith [hData.2.1, hData.2.2.1]))
  have hduN : DifferentiableOn ℂ (fun ζ : ℂ =>
      e1RadialPrimitive g E Γ ψ false (e1AlphaFree false x) (H false (x, ζ))) (ball (0 : ℂ) (4 / 3 : ℝ)) := by
    intro ζ hζ
    have hHU : H false (x, ζ) ∈ U false := (hData.2.2.2.2.2.2.2.2.1 false x hx ζ hζ).1
    have hζ2 : ζ ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num : (4 / 3 : ℝ) ≤ 2) hζ
    have hH_d := e1p_diffAt_right ((hData.2.2.2.2.2.1 false).2.1 (x, ζ) ⟨hxr, hζ2⟩).differentiableAt
    have hc := e1p_diffAt_comp ((differentiableAt_const (e1AlphaFree false x)).prodMk hH_d)
      (huN.1 (e1AlphaFree false x, H false (x, ζ)) ⟨hfreeN, hHU⟩).differentiableAt
    exact hc.differentiableWithinAt
  have hduS : DifferentiableOn ℂ (fun ξ : ℂ =>
      e1RadialPrimitive g E Γ ψ true (e1AlphaFree true x) (H true (x, ξ))) (ball (0 : ℂ) (4 / 3 : ℝ)) := by
    intro ξ hξ
    have hHU : H true (x, ξ) ∈ U true := (hData.2.2.2.2.2.2.2.2.1 true x hx ξ hξ).1
    have hξ2 : ξ ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num : (4 / 3 : ℝ) ≤ 2) hξ
    have hH_d := e1p_diffAt_right ((hData.2.2.2.2.2.1 true).2.1 (x, ξ) ⟨hxr, hξ2⟩).differentiableAt
    have hc := e1p_diffAt_comp ((differentiableAt_const (e1AlphaFree true x)).prodMk hH_d)
      (huS.1 (e1AlphaFree true x, H true (x, ξ)) ⟨hfreeS, hHU⟩).differentiableAt
    exact hc.differentiableWithinAt
  have hcob_zero := hCobZero
    (fun ζ => e1RadialPrimitive g E Γ ψ false (e1AlphaFree false x) (H false (x, ζ)))
    (fun ξ => e1RadialPrimitive g E Γ ψ true (e1AlphaFree true x) (H true (x, ξ)))
    5 (4 / 3 : ℝ) (by norm_num) hduN hduS (e1pSpinCount4 B) (e1pSpinCount4_lt_five B)
  have hci1 : CircleIntegrable (fun ζ : ℂ =>
      (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * e1FiveTermLift ψ (x, ζ)) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one (fun ζ hζ => ?_)
    have hζ0 : ζ ≠ 0 := by
      intro h0; have h1 := mem_sphere_zero_iff_norm.mp hζ; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hw : ContinuousAt (fun w : ℂ => ∏ i : Fin 4, e1AlphaPiLow false w (B i)) ζ := by
      have heq : (fun w : ℂ => ∏ i : Fin 4, e1AlphaPiLow false w (B i)) =
          fun w => w ^ e1pSpinCount4 B := funext (e1p_prod_piLow4_eq_pow B)
      rw [heq]; exact (continuous_pow _).continuousAt
    have hf := e1p_contAt_comp ((continuousAt_const (y := x)).prodMk (continuousAt_id (x := ζ)))
      (hfive_an (x, ζ) (ball_subset_ball (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1, hR₀ρ']) hx) hζ0).continuousAt
    exact (hw.mul hf).continuousWithinAt
  have hci2 : CircleIntegrable (fun ζ : ℂ =>
      ζ ^ e1pSpinCount4 B *
        (ζ ^ (-(((5 : ℕ) : ℤ) + 1)) * e1RadialPrimitive g E Γ ψ true (e1AlphaFree true x) (H true (x, ζ⁻¹)) -
          e1RadialPrimitive g E Γ ψ false (e1AlphaFree false x) (H false (x, ζ)))) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one (fun ζ hζ => ?_)
    have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hζ_b : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr (by rw [h1]; norm_num)
    have hζi_b : ζ⁻¹ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by rw [mem_ball_zero_iff, norm_inv, h1]; norm_num
    have hcN : ContinuousAt (fun w => e1RadialPrimitive g E Γ ψ false (e1AlphaFree false x) (H false (x, w))) ζ :=
      (hduN.differentiableAt (isOpen_ball.mem_nhds hζ_b)).continuousAt
    have hcS := e1p_contAt_comp (continuousAt_inv₀ hζ0)
      (hduS.differentiableAt (isOpen_ball.mem_nhds hζi_b)).continuousAt
    exact ((continuous_pow _).continuousAt.mul
      (((continuousAt_zpow₀ ζ _ (Or.inl hζ0)).mul hcS).sub hcN)).continuousWithinAt
  rw [circleIntegral.integral_congr zero_le_one hcongr,
    circleIntegral.integral_sub hci1 hci2, hcob_zero, sub_zero]
  exact hS2_4.1 x (ball_subset_ball (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1, hR₀ρ']) hx) B

private theorem e1p_penroseInverse_bound (hStage2 : T_e_1_complete_fiber_splitting)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    {K : Set (Fin 3 → ℂ)} (hK : IsCompact K) (hKsub : K ⊆ O false true) :
    ∃ (r₁ C : ℝ), 0 < r₁ ∧ r₁ < R₀ ∧ 0 < C ∧
      ∀ (ρ' : ℝ) (ψ : Point → (Fin 4 → SpinIndex) → ℂ) (M₀ M₁ : ℝ),
        R₀ ≤ ρ' → ρ' ≤ ρ → IsNegMasslessOn g E ρ' ψ →
        0 ≤ M₀ → 0 ≤ M₁ →
        (∀ x ∈ closedBall (0 : Point) r₁, ∀ B,
          ‖ψ x B‖ ≤ M₀ ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁) →
        ∀ z ∈ K, ‖e1PenroseInverse g E φ Γ ψ z‖ ≤ C * (M₀ + M₁) := by
  have hAtlas := hData.2.2.2.2.1
  have hpair_cont : ContinuousOn (fun z : Fin 3 → ℂ => ((![z 0, z 1] : Fin 2 → ℂ), φ false true z)) K := by
    have h1 : Continuous (fun z : Fin 3 → ℂ => (![z 0, z 1] : Fin 2 → ℂ)) :=
      continuous_pi (fun i => by fin_cases i <;> exact continuous_apply _)
    exact h1.continuousOn.prodMk ((hAtlas.2.2.2.1 false true).continuousOn.mono hKsub)
  set K' : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ)) :=
    (fun z : Fin 3 → ℂ => ((![z 0, z 1] : Fin 2 → ℂ), φ false true z)) '' K
  have hK'_comp : IsCompact K' := hK.image_of_continuousOn hpair_cont
  have hK'_sub : K' ⊆ ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U true := by
    rintro _ ⟨z, hzK, rfl⟩
    have hzO : z ∈ O false true := hKsub hzK
    have hzU : z ∈ U false := (hAtlas.2.1 false true).2 hzO
    have hsec := (hData.2.2.2.2.2.1 false).2.2.1 z hzU
    refine ⟨?_, (hAtlas.2.1 true false).2 (hAtlas.2.2.2.2.1 false true hzO)⟩
    rw [mem_ball_zero_iff]
    calc ‖(![z 0, z 1] : Fin 2 → ℂ)‖ = ‖e1AlphaFree true (e1AlphaSection false z).1‖ := by
          rw [e1p_alphaFree_section_opp]
      _ ≤ ‖(e1AlphaSection false z).1‖ := e1p_alphaFree_norm_le true _
      _ < r := mem_ball_zero_iff.mp hsec.2.1
      _ < 2 * r := by linarith [hData.2.1, hData.2.2.1]
  obtain ⟨r_u, C_u, hru_pos, hru_lt, hCu_pos, hCu⟩ :=
    e1p_radialPrimitive_bound hStage2 hIntFDeriv hOsgood hg hE hR₀ hData true hK'_comp hK'_sub
  set r₁ := max r_u r
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hru_pos (le_max_left _ _)
  have hr₁_lt : r₁ < R₀ := max_lt hru_lt (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1])
  have hinv_cont : ContinuousOn (fun z : Fin 3 → ℂ => (z 2)⁻¹) K := fun z hz =>
    ((continuous_apply (2 : Fin 3)).continuousAt.inv₀ (hData.2.2.2.2.2.2.1 false z (hKsub hz)).1).continuousWithinAt
  obtain ⟨Cz0, hCz0⟩ := hK.exists_bound_of_continuousOn hinv_cont
  set Cz := max 1 Cz0
  have hCz_ge1 : 1 ≤ Cz := le_max_left 1 Cz0
  have hCz_le : ∀ z ∈ K, ‖(z 2)⁻¹‖ ≤ Cz := fun z hz => (hCz0 z hz).trans (le_max_right 1 Cz0)
  have hr_pos : 0 < r := by linarith [hData.2.1, hData.2.2.1]
  refine ⟨r₁, 5 * Cz ^ 5 + C_u * (2 * r) * Cz ^ 6, hr₁_pos, hr₁_lt, by positivity, ?_⟩
  intro ρ' ψ M₀ M₁ hR₀ρ' hρ' hψ hM₀ hM₁ hbd z hzK
  have hzO : z ∈ O false true := hKsub hzK
  have hzU : z ∈ U false := (hAtlas.2.1 false true).2 hzO
  have hsec := (hData.2.2.2.2.2.1 false).2.2.1 z hzU
  have hsec_in : (e1AlphaSection false z).1 ∈ closedBall (0 : Point) r₁ :=
    mem_closedBall_zero_iff.mpr ((le_of_lt (mem_ball_zero_iff.mp hsec.2.1)).trans (le_max_right _ _))
  have hCz_z := hCz_le z hzK
  have hfive_le : ‖e1FiveTermLift ψ (e1AlphaSection false z)‖ ≤ 5 * Cz ^ 5 * M₀ := by
    unfold e1FiveTermLift
    calc ‖∑ j : Fin 5, e1FieldComp ψ j (e1AlphaSection false z).1 * (z 2) ^ (-((j : ℕ) : ℤ) - 1)‖
        ≤ ∑ j : Fin 5, ‖e1FieldComp ψ j (e1AlphaSection false z).1 * (z 2) ^ (-((j : ℕ) : ℤ) - 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin 5, M₀ * Cz ^ 5 := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [norm_mul]
          have hpow : ‖(z 2) ^ (-((j : ℕ) : ℤ) - 1)‖ ≤ Cz ^ 5 := by
            have heq : (-((j : ℕ) : ℤ) - 1 : ℤ) = -(((j : ℕ) + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [heq, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow, ← norm_inv]
            calc ‖(z 2)⁻¹‖ ^ ((j : ℕ) + 1) ≤ Cz ^ ((j : ℕ) + 1) :=
                  pow_le_pow_left₀ (norm_nonneg _) hCz_z _
              _ ≤ Cz ^ 5 := pow_le_pow_right₀ hCz_ge1 (Nat.succ_le_of_lt j.isLt)
          exact mul_le_mul (hbd _ hsec_in _).1 hpow (norm_nonneg _) hM₀
      _ = 5 * Cz ^ 5 * M₀ := by simp; ring
  have hu_le : ‖(z 2) ^ (-6 : ℤ) * e1RadialPrimitive g E Γ ψ true ![z 0, z 1] (φ false true z)‖ ≤
      C_u * (2 * r) * Cz ^ 6 * (M₀ + M₁) := by
    have hbd_u : ∀ x ∈ closedBall (0 : Point) r_u, ∀ B,
        ‖ψ x B‖ ≤ M₀ ∧ ‖fderiv ℂ (fun y => ψ y B) x‖ ≤ M₁ := fun x hx B =>
      hbd x (closedBall_subset_closedBall (le_max_left r_u r) hx) B
    have hu1 := hCu ρ' ψ M₀ M₁ hR₀ρ' hρ' hψ hM₀ hM₁ hbd_u
      (![z 0, z 1], φ false true z) ⟨z, hzK, rfl⟩
    have hlam_lt : ‖(![z 0, z 1] : Fin 2 → ℂ)‖ ≤ 2 * r :=
      le_of_lt (mem_ball_zero_iff.mp (hK'_sub ⟨z, hzK, rfl⟩).1)
    have hpow6 : ‖(z 2) ^ (-6 : ℤ)‖ ≤ Cz ^ 6 := by
      rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, norm_inv, norm_pow,
        ← inv_pow, ← norm_inv]
      exact pow_le_pow_left₀ (norm_nonneg _) hCz_z 6
    rw [norm_mul]
    have h1 : ‖e1RadialPrimitive g E Γ ψ true ![z 0, z 1] (φ false true z)‖ ≤
        C_u * (2 * r) * (M₀ + M₁) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_lt (le_of_lt hCu_pos))
        (add_nonneg hM₀ hM₁)
      exact hu1.trans hm
    have h2 := mul_le_mul hpow6 h1 (norm_nonneg _) (by positivity)
    linarith
  unfold e1PenroseInverse
  have hnn : 0 ≤ 5 * Cz ^ 5 * M₁ := by positivity
  exact (norm_sub_le _ _).trans (by linarith)

/-! ### Section 5: Clause (4) — Curved Penrose contour `P_Z`: linearity, massless, coboundary vanishing -/

private theorem e1p_curvedContour2Chart_props (hStage2 : T_e_1_complete_fiber_splitting)
    (hCobZero : T_cousin_p1_coboundary_contour_zero)
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ) :
    (∀ (c₁ c₂ : ℂ) (b₁ b₂ : (Fin 3 → ℂ) → ℂ),
      DifferentiableOn ℂ b₁ (O false true) → DifferentiableOn ℂ b₂ (O false true) →
      ∀ x ∈ ball (0 : Point) ε, ∀ B,
        e1CurvedContour2Chart g E H Γ (fun z => c₁ * b₁ z + c₂ * b₂ z) x B =
          c₁ * e1CurvedContour2Chart g E H Γ b₁ x B +
            c₂ * e1CurvedContour2Chart g E H Γ b₂ x B) ∧
    (∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O false true) →
      IsNegMasslessOn g E ε (e1CurvedContour2Chart g E H Γ b)) ∧
    (∀ (vN vS : (Fin 3 → ℂ) → ℂ),
      DifferentiableOn ℂ vN (U false) → DifferentiableOn ℂ vS (U true) →
      ∀ x ∈ ball (0 : Point) ε, ∀ B,
        e1CurvedContour2Chart g E H Γ
          (fun z => e1QuotientLineTrans g E φ Γ z ^ 6 * vS (φ false true z) - vN z) x B = 0) := by
  have hAtlas := hData.2.2.2.2.1
  have hPFN := e1p_parallel_frame hIntFDeriv hOsgood hData false
  have hPFS := e1p_parallel_frame hIntFDeriv hOsgood hData true
  have hLam := e1p_quotientLineTrans_props hIntFDeriv hOsgood hData
  have hpb_diff : ∀ (b : (Fin 3 → ℂ) → ℂ), DifferentiableOn ℂ b (O false true) →
      DifferentiableOn ℂ (e1QuotientPullback g E H Γ b)
        (ball (0 : Point) ε ×ˢ {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3}) := by
    intro b hb p hp
    have hov := hData.2.2.2.2.2.2.2.1 p.1 hp.1 p.2 hp.2.1 hp.2.2
    have hpr : p.1 ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hp.1
    have hp2 : p.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith [hp.2.2])
    have hpU : H false p ∈ U false := (hAtlas.2.1 false true).2 hov.1
    have hfree : e1AlphaFree false p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      ((hData.2.2.2.2.2.1 false).2.2.2.2.2 p ⟨hpr, hp2⟩ hpU).1
    have hH_d : DifferentiableAt ℂ (H false) p :=
      ((hData.2.2.2.2.2.1 false).2.1 p ⟨hpr, hp2⟩).differentiableAt
    have hfree_d : DifferentiableAt ℂ (fun q : Point × ℂ => e1AlphaFree false q.1) p :=
      differentiableAt_pi.mpr (fun B =>
        ((ContinuousLinearMap.proj (B, (1 : SpinIndex)) : Point →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ Point ℂ)).differentiableAt)
    have ht_d := e1p_diffAt_comp (hfree_d.prodMk hH_d)
      (hPFN.2.1 (e1AlphaFree false p.1, H false p) ⟨hfree, hpU⟩).differentiableAt
    have hb_d := e1p_diffAt_comp hH_d (hb.differentiableAt ((hAtlas.2.1 false true).1.mem_nhds hov.1))
    exact (ht_d.fun_mul hb_d).differentiableWithinAt
  refine ⟨?_, ?_, ?_⟩
  · intro c₁ c₂ b₁ b₂ hb₁ hb₂ x hx B
    unfold e1CurvedContour2Chart e1Spin4Contour
    have hsph : sphere (0 : ℂ) 1 ⊆ {ζ : ℂ | (4 / 3 : ℝ)⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < 4 / 3} := fun ζ hζ => by
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
    have hci : ∀ (c : ℂ) (b : (Fin 3 → ℂ) → ℂ), DifferentiableOn ℂ b (O false true) →
        CircleIntegrable (fun ζ : ℂ =>
          c * ((∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * e1QuotientPullback g E H Γ b (x, ζ))) 0 1 := by
      intro c b hb
      refine ContinuousOn.circleIntegrable zero_le_one (fun ζ hζ => ?_)
      have hw : ContinuousAt (fun w : ℂ => ∏ i : Fin 4, e1AlphaPiLow false w (B i)) ζ := by
        have heq : (fun w : ℂ => ∏ i : Fin 4, e1AlphaPiLow false w (B i)) =
            fun w => w ^ e1pSpinCount4 B := funext (e1p_prod_piLow4_eq_pow B)
        rw [heq]; exact (continuous_pow _).continuousAt
      have hU_ann : IsOpen {w : ℂ | (4 / 3 : ℝ)⁻¹ < ‖w‖ ∧ ‖w‖ < 4 / 3} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hf := e1p_contAt_comp ((continuousAt_const (y := x)).prodMk (continuousAt_id (x := ζ)))
        ((hpb_diff b hb).differentiableAt ((isOpen_ball.prod hU_ann).mem_nhds ⟨hx, hsph hζ⟩)).continuousAt
      exact (continuousAt_const.mul (hw.mul hf)).continuousWithinAt
    have hcongr : Set.EqOn
        (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
          e1QuotientPullback g E H Γ (fun z => c₁ * b₁ z + c₂ * b₂ z) (x, ζ))
        (fun ζ : ℂ =>
          c₁ * ((∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * e1QuotientPullback g E H Γ b₁ (x, ζ)) +
          c₂ * ((∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * e1QuotientPullback g E H Γ b₂ (x, ζ)))
        (sphere (0 : ℂ) 1) := by
      intro ζ _
      unfold e1QuotientPullback
      ring
    rw [circleIntegral.integral_congr zero_le_one hcongr,
      circleIntegral.integral_add (hci c₁ b₁ hb₁) (hci c₂ b₂ hb₂),
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]
    ring
  · intro b hb
    refine (hStage2 Λ g ρ E hg hE).2.2.2.1 ε (4 / 3 : ℝ) (e1QuotientPullback g E H Γ b)
      (fun _ _ => 0) (fun _ _ => 0)
      hData.2.1 (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1, hR₀]) (by norm_num)
      (hpb_diff b hb) (fun _ => differentiableOn_const 0) (fun _ => differentiableOn_const 0) ?_
    intro A x hx ζ hζ1 hζ2
    simp only [mul_zero, sub_zero]
    have hov := hData.2.2.2.2.2.2.2.1 x hx ζ hζ1 hζ2
    have hxr : x ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hx
    have hζ2' : ζ ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith)
    have hHU : H false (x, ζ) ∈ U false := (hAtlas.2.1 false true).2 hov.1
    have hb_at : DifferentiableAt ℂ b (H false (x, ζ)) :=
      hb.differentiableAt ((hAtlas.2.1 false true).1.mem_nhds hov.1)
    have hxR0 : x ∈ ball (0 : Point) R₀ :=
      ball_subset_ball (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1]) hx
    have hζ4 : ζ ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr (by linarith)
    exact e1p_relDerivL_zero_of_relDerivE_zero g E hData.1 false (-6) (p := (x, ζ)) ⟨hxR0, hζ4⟩
      (fun B => e1p_quotient_pullback_horiz hIntFDeriv hOsgood hData false (p := (x, ζ))
        ⟨hxr, hζ2'⟩ hHU hb_at B) A
  · intro vN vS hvN hvS x hx B
    unfold e1CurvedContour2Chart e1Spin4Contour
    set fN : ℂ → ℂ := fun ζ =>
      e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, ζ)) * vN (H false (x, ζ))
    set fS : ℂ → ℂ := fun ξ =>
      e1ParallelFactor6 g E Γ true (e1AlphaFree true x) (H true (x, ξ)) * vS (H true (x, ξ))
    have hxr : x ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hx
    have hfreeN : e1AlphaFree false x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      exact (e1p_alphaFree_norm_le false x).trans_lt ((mem_ball_zero_iff.mp hx).trans (by linarith [hData.2.1, hData.2.2.1]))
    have hfreeS : e1AlphaFree true x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff]
      exact (e1p_alphaFree_norm_le true x).trans_lt ((mem_ball_zero_iff.mp hx).trans (by linarith [hData.2.1, hData.2.2.1]))
    have hdfN : DifferentiableOn ℂ fN (ball (0 : ℂ) (4 / 3 : ℝ)) := by
      intro ζ hζ
      have hHU : H false (x, ζ) ∈ U false := (hData.2.2.2.2.2.2.2.2.1 false x hx ζ hζ).1
      have hζ2 : ζ ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num : (4 / 3 : ℝ) ≤ 2) hζ
      have hH_d := e1p_diffAt_right ((hData.2.2.2.2.2.1 false).2.1 (x, ζ) ⟨hxr, hζ2⟩).differentiableAt
      have ht_d := e1p_diffAt_comp ((differentiableAt_const (e1AlphaFree false x)).prodMk hH_d)
        (hPFN.2.1 (e1AlphaFree false x, H false (x, ζ)) ⟨hfreeN, hHU⟩).differentiableAt
      have hv_d := e1p_diffAt_comp hH_d (hvN.differentiableAt ((hAtlas.1 false).mem_nhds hHU))
      exact (ht_d.fun_mul hv_d).differentiableWithinAt
    have hdfS : DifferentiableOn ℂ fS (ball (0 : ℂ) (4 / 3 : ℝ)) := by
      intro ξ hξ
      have hHU : H true (x, ξ) ∈ U true := (hData.2.2.2.2.2.2.2.2.1 true x hx ξ hξ).1
      have hξ2 : ξ ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num : (4 / 3 : ℝ) ≤ 2) hξ
      have hH_d := e1p_diffAt_right ((hData.2.2.2.2.2.1 true).2.1 (x, ξ) ⟨hxr, hξ2⟩).differentiableAt
      have ht_d := e1p_diffAt_comp ((differentiableAt_const (e1AlphaFree true x)).prodMk hH_d)
        (hPFS.2.1 (e1AlphaFree true x, H true (x, ξ)) ⟨hfreeS, hHU⟩).differentiableAt
      have hv_d := e1p_diffAt_comp hH_d (hvS.differentiableAt ((hAtlas.1 true).mem_nhds hHU))
      exact (ht_d.fun_mul hv_d).differentiableWithinAt
    have hcongr : Set.EqOn
        (fun ζ : ℂ => (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
          e1QuotientPullback g E H Γ
            (fun z => e1QuotientLineTrans g E φ Γ z ^ 6 * vS (φ false true z) - vN z) (x, ζ))
        (fun ζ : ℂ => ζ ^ e1pSpinCount4 B * (ζ ^ (-(((5 : ℕ) : ℤ) + 1)) * fS ζ⁻¹ - fN ζ))
        (sphere (0 : ℂ) 1) := by
      intro ζ hζ
      have h1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
      have hζ1 : (4 / 3 : ℝ)⁻¹ < ‖ζ‖ := by rw [h1]; norm_num
      have hζ2 : ‖ζ‖ < 4 / 3 := by rw [h1]; norm_num
      have hov := hData.2.2.2.2.2.2.2.1 x hx ζ hζ1 hζ2
      have htr := hLam.2.2 x hx ζ hζ1 hζ2
      have htN_ne : e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, ζ)) ≠ 0 :=
        (hPFN.2.2.2 _ hfreeN _ ((hAtlas.2.1 false true).2 hov.1)).2.1
      have htr' : e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, ζ)) *
          e1QuotientLineTrans g E φ Γ (H false (x, ζ)) ^ 6 =
          ζ ^ (-6 : ℤ) * e1ParallelFactor6 g E Γ true (e1AlphaFree true x) (H true (x, ζ⁻¹)) := by
        rw [← htr]
        have hcancel : e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, ζ)) *
            (e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, ζ)))⁻¹ = 1 :=
          mul_inv_cancel₀ htN_ne
        linear_combination ζ ^ (-6 : ℤ) *
          e1ParallelFactor6 g E Γ true (e1AlphaFree true x) (H true (x, ζ⁻¹)) * hcancel
      change (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
          (e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, ζ)) *
            (e1QuotientLineTrans g E φ Γ (H false (x, ζ)) ^ 6 * vS (φ false true (H false (x, ζ))) -
              vN (H false (x, ζ)))) =
        ζ ^ e1pSpinCount4 B * (ζ ^ (-6 : ℤ) * fS ζ⁻¹ - fN ζ)
      rw [e1p_prod_piLow4_eq_pow B ζ, ← hov.2.1]
      dsimp only [fN, fS]
      linear_combination ζ ^ e1pSpinCount4 B * vS (H true (x, ζ⁻¹)) * htr'
    have hzero := hCobZero fN fS 5 (4 / 3 : ℝ) (by norm_num) hdfN hdfS
      (e1pSpinCount4 B) (e1pSpinCount4_lt_five B)
    rw [circleIntegral.integral_congr zero_le_one hcongr, hzero, mul_zero]

/-! ### Section 6: Clause (5a) — §E.4 explicit fixed-circle Laurent splitting and bounded coboundary -/

private theorem e1p_laurent_split_at (hAnnCauchy : T_holo_annulus_cauchy_integral)
    {F : Point × ℂ → ℂ} {x : Point}
    (hFx : DifferentiableOn ℂ (fun z : ℂ => F (x, z))
      {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3})
    (hzero : ∀ j : Fin 5, circleIntegral (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) 0 1 = 0)
    {ζ : ℂ} (hζ1 : (5 / 6 : ℝ) < ‖ζ‖) (hζ2 : ‖ζ‖ < 6 / 5) :
    F (x, ζ) = ζ ^ (-6 : ℤ) * e1LaurentSouth F (x, ζ⁻¹) - e1LaurentNorth F (x, ζ) := by
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; linarith
  have hsub_ann : {z : ℂ | (5 / 6 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 6 / 5} ⊆
      {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3} := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsub_inner : {z : ℂ | (5 / 6 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ⊆
      {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3} := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hzero56 : ∀ j : Fin 5,
      circleIntegral (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) 0 (5 / 6 : ℝ) = 0 := by
    intro j
    set c : ℂ := (11 / 12 : ℂ)
    have hc_norm : ‖c‖ = (11 / 12 : ℝ) := by
      rw [show c = ((11 / 12 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]
      norm_num
    set g : ℂ → ℂ := fun z => (z - c) * z ^ (j : ℕ) * F (x, z)
    have hg_diff : DifferentiableOn ℂ g {z : ℂ | (5 / 6 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
      (((differentiable_id.fun_sub (differentiable_const c)).fun_mul
        (differentiable_pow (j : ℕ))).differentiableOn).fun_mul (hFx.mono hsub_inner)
    have hca := hAnnCauchy g (5 / 6 : ℝ) 1 c (by norm_num) (by rw [hc_norm]; norm_num)
      (by rw [hc_norm]; norm_num) hg_diff
    have hgc : g c = 0 := by simp [g]
    rw [hgc, mul_zero] at hca
    have hcongr1 : Set.EqOn (fun z : ℂ => (z - c)⁻¹ * g z)
        (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) (sphere (0 : ℂ) 1) := by
      intro z hz
      have hne : z - c ≠ 0 := by
        intro h0
        have hzc : z = c := sub_eq_zero.mp h0
        have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
        rw [hzc, hc_norm] at h1; norm_num at h1
      dsimp only [g]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have hcongr56 : Set.EqOn (fun z : ℂ => (z - c)⁻¹ * g z)
        (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) (sphere (0 : ℂ) (5 / 6 : ℝ)) := by
      intro z hz
      have hne : z - c ≠ 0 := by
        intro h0
        have hzc : z = c := sub_eq_zero.mp h0
        have h1 : ‖z‖ = (5 / 6 : ℝ) := mem_sphere_zero_iff_norm.mp hz
        rw [hzc, hc_norm] at h1; norm_num at h1
      dsimp only [g]
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [circleIntegral.integral_congr zero_le_one hcongr1,
      circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 5 / 6) hcongr56, hzero j] at hca
    linear_combination -hca
  have hmain := hAnnCauchy (fun z => F (x, z)) (5 / 6 : ℝ) (6 / 5 : ℝ) ζ
    (by norm_num) hζ1 hζ2 (hFx.mono hsub_ann)
  have hci_j : ∀ j : Fin 5,
      CircleIntegrable (fun z : ℂ => ζ ^ (-((j : ℕ) : ℤ) - 1) * (z ^ (j : ℕ) * F (x, z)))
        0 (5 / 6 : ℝ) := by
    intro j
    refine ContinuousOn.circleIntegrable (by norm_num : (0 : ℝ) ≤ 5 / 6) ?_
    have hsph : sphere (0 : ℂ) (5 / 6 : ℝ) ⊆ {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3} := fun z hz => by
      have h1 : ‖z‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hz
      exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
    exact continuousOn_const.mul ((continuous_pow (j : ℕ)).continuousOn.mul (hFx.continuousOn.mono hsph))
  have hci_tail : CircleIntegrable (fun z : ℂ =>
      ζ ^ (-6 : ℤ) * (z ^ (5 : ℕ) * (1 - ζ⁻¹ * z)⁻¹ * F (x, z))) 0 (5 / 6 : ℝ) := by
    refine ContinuousOn.circleIntegrable (by norm_num : (0 : ℝ) ≤ 5 / 6) (fun z hz => ?_)
    have h1 : ‖z‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hz
    have hmem : z ∈ {w : ℂ | (4 / 3 : ℝ)⁻¹ < ‖w‖ ∧ ‖w‖ < 4 / 3} :=
      ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
    have hU : IsOpen {w : ℂ | (4 / 3 : ℝ)⁻¹ < ‖w‖ ∧ ‖w‖ < 4 / 3} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hden_ne : 1 - ζ⁻¹ * z ≠ 0 := by
      intro h0
      have h1' : ζ⁻¹ * z = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h1'
      rw [norm_mul, norm_inv, h1, norm_one] at hn
      have hlt : ‖ζ‖⁻¹ * (5 / 6 : ℝ) < 1 := by
        have hpos : 0 < ‖ζ‖ := by linarith
        rw [inv_mul_lt_iff₀ hpos, mul_one]; exact hζ1
      linarith
    have hc1 : ContinuousAt (fun w : ℂ => (1 - ζ⁻¹ * w)⁻¹) z :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀ hden_ne
    have hcF : ContinuousAt (fun w : ℂ => F (x, w)) z :=
      (hFx.differentiableAt (hU.mem_nhds hmem)).continuousAt
    exact (continuousAt_const.mul (((continuous_pow 5).continuousAt.mul hc1).mul hcF)).continuousWithinAt
  have hinner_congr : Set.EqOn (fun z : ℂ => -((z - ζ)⁻¹ * F (x, z)))
      (fun z : ℂ =>
        ζ ^ (-6 : ℤ) * (z ^ (5 : ℕ) * (1 - ζ⁻¹ * z)⁻¹ * F (x, z)) +
        (ζ ^ (-(((0 : Fin 5) : ℕ) : ℤ) - 1) * (z ^ ((0 : Fin 5) : ℕ) * F (x, z)) +
         ζ ^ (-(((1 : Fin 5) : ℕ) : ℤ) - 1) * (z ^ ((1 : Fin 5) : ℕ) * F (x, z)) +
         ζ ^ (-(((2 : Fin 5) : ℕ) : ℤ) - 1) * (z ^ ((2 : Fin 5) : ℕ) * F (x, z)) +
         ζ ^ (-(((3 : Fin 5) : ℕ) : ℤ) - 1) * (z ^ ((3 : Fin 5) : ℕ) * F (x, z)) +
         ζ ^ (-(((4 : Fin 5) : ℕ) : ℤ) - 1) * (z ^ ((4 : Fin 5) : ℕ) * F (x, z))))
      (sphere (0 : ℂ) (5 / 6 : ℝ)) := by
    intro z hz
    have h1 : ‖z‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hz
    have hden_ne : 1 - ζ⁻¹ * z ≠ 0 := by
      intro h0
      have h1' : ζ⁻¹ * z = 1 := (sub_eq_zero.mp h0).symm
      have hn := congrArg norm h1'
      rw [norm_mul, norm_inv, h1, norm_one] at hn
      have hlt : ‖ζ‖⁻¹ * (5 / 6 : ℝ) < 1 := by
        have hpos : 0 < ‖ζ‖ := by linarith
        rw [inv_mul_lt_iff₀ hpos, mul_one]; exact hζ1
      linarith
    set u := ζ⁻¹
    have hzu : ζ * u = 1 := mul_inv_cancel₀ hζ0
    have hfrac : -(z - ζ)⁻¹ = u * (1 - u * z)⁻¹ := by
      have hprod : (z - ζ) * (-(u * (1 - u * z)⁻¹)) = 1 := by
        have hmul : (z - ζ) = -ζ * (1 - u * z) := by linear_combination -z * hzu
        rw [hmul]
        have hcancel1 : (1 - u * z) * (1 - u * z)⁻¹ = 1 := mul_inv_cancel₀ hden_ne
        linear_combination (1 - u * z) * (1 - u * z)⁻¹ * hzu + hcancel1
      have hinv := eq_inv_of_mul_eq_one_right hprod
      linear_combination hinv
    have hgeom : u * (1 - u * z)⁻¹ =
        u ^ 6 * (z ^ 5 * (1 - u * z)⁻¹) +
        (u + u ^ 2 * z + u ^ 3 * z ^ 2 + u ^ 4 * z ^ 3 + u ^ 5 * z ^ 4) := by
      have hmul : (1 - u * z) * (u ^ 6 * (z ^ 5 * (1 - u * z)⁻¹) +
          (u + u ^ 2 * z + u ^ 3 * z ^ 2 + u ^ 4 * z ^ 3 + u ^ 5 * z ^ 4)) = u := by
        have hcancel : (1 - u * z) * (1 - u * z)⁻¹ = 1 := mul_inv_cancel₀ hden_ne
        linear_combination u ^ 6 * z ^ 5 * hcancel
      have := congrArg (fun c => (1 - u * z)⁻¹ * c) hmul
      rw [← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul] at this
      linear_combination -this
    have hz1 : ζ ^ (-(((0 : Fin 5) : ℕ) : ℤ) - 1) = u := by
      change ζ ^ (-1 : ℤ) = u; exact zpow_neg_one ζ
    have hz2 : ζ ^ (-(((1 : Fin 5) : ℕ) : ℤ) - 1) = u ^ 2 := by
      change ζ ^ (-((2 : ℕ) : ℤ)) = u ^ 2; rw [zpow_neg, zpow_natCast, inv_pow]
    have hz3 : ζ ^ (-(((2 : Fin 5) : ℕ) : ℤ) - 1) = u ^ 3 := by
      change ζ ^ (-((3 : ℕ) : ℤ)) = u ^ 3; rw [zpow_neg, zpow_natCast, inv_pow]
    have hz4 : ζ ^ (-(((3 : Fin 5) : ℕ) : ℤ) - 1) = u ^ 4 := by
      change ζ ^ (-((4 : ℕ) : ℤ)) = u ^ 4; rw [zpow_neg, zpow_natCast, inv_pow]
    have hz5 : ζ ^ (-(((4 : Fin 5) : ℕ) : ℤ) - 1) = u ^ 5 := by
      change ζ ^ (-((5 : ℕ) : ℤ)) = u ^ 5; rw [zpow_neg, zpow_natCast, inv_pow]
    have hz6 : ζ ^ (-6 : ℤ) = u ^ 6 := by
      change ζ ^ (-((6 : ℕ) : ℤ)) = u ^ 6; rw [zpow_neg, zpow_natCast, inv_pow]
    dsimp only
    rw [hz1, hz2, hz3, hz4, hz5, hz6]
    have hf0 : ((0 : Fin 5) : ℕ) = 0 := rfl
    have hf1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have hf2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    have hf3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have hf4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    rw [hf0, hf1, hf2, hf3, hf4]
    linear_combination F (x, z) * (hfrac.trans hgeom)
  have hneg_ci : -(∮ z in C(0, (5 / 6 : ℝ)), (z - ζ)⁻¹ * F (x, z)) =
      ∮ z in C(0, (5 / 6 : ℝ)), -((z - ζ)⁻¹ * F (x, z)) := by
    unfold circleIntegral
    simp only [smul_neg, intervalIntegral.integral_neg]
  have hinner_eq : -(∮ z in C(0, (5 / 6 : ℝ)), (z - ζ)⁻¹ * F (x, z)) =
      ζ ^ (-6 : ℤ) * ∮ z in C(0, (5 / 6 : ℝ)), z ^ (5 : ℕ) * (1 - ζ⁻¹ * z)⁻¹ * F (x, z) := by
    rw [hneg_ci, circleIntegral.integral_congr (by norm_num : (0 : ℝ) ≤ 5 / 6) hinner_congr]
    have hci_s01 := e1p_ci_add (hci_j 0) (hci_j 1)
    have hci_s02 := e1p_ci_add hci_s01 (hci_j 2)
    have hci_s03 := e1p_ci_add hci_s02 (hci_j 3)
    have hci_s04 := e1p_ci_add hci_s03 (hci_j 4)
    rw [circleIntegral.integral_add hci_tail hci_s04,
      circleIntegral.integral_add hci_s03 (hci_j 4),
      circleIntegral.integral_add hci_s02 (hci_j 3),
      circleIntegral.integral_add hci_s01 (hci_j 2),
      circleIntegral.integral_add (hci_j 0) (hci_j 1),
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      hzero56 0, hzero56 1, hzero56 2, hzero56 3, hzero56 4]
    ring
  unfold e1LaurentNorth e1LaurentSouth
  have hdiv := congrArg (fun c => (2 * (Real.pi : ℂ) * I)⁻¹ * c) hmain
  rw [← mul_assoc, inv_mul_cancel₀ e1p_two_pi_I_ne_zero, one_mul] at hdiv
  linear_combination -hdiv + (2 * (Real.pi : ℂ) * I)⁻¹ * hinner_eq

private theorem e1p_laurent_holo (hCircDiff : T_holo_circle_integral_differentiable)
    (hOsgood : T_holo_osgood) {ε : ℝ} {F : Point × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F
      (ball (0 : Point) ε ×ˢ {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3})) :
    AnalyticOnNhd ℂ (e1LaurentNorth F) (ball (0 : Point) ε ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)) ∧
    AnalyticOnNhd ℂ (e1LaurentSouth F) (ball (0 : Point) ε ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)) := by
  set Ω : Set (Point × ℂ) := ball (0 : Point) ε ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)
  have hΩ : IsOpen Ω := isOpen_ball.prod isOpen_ball
  have hU_ann : IsOpen {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsph65 : sphere (0 : ℂ) |(6 / 5 : ℝ)| ⊆ {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3} := by
    intro z hz
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)] at hz
    have h1 : ‖z‖ = 6 / 5 := mem_sphere_zero_iff_norm.mp hz
    exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
  have hsph56 : sphere (0 : ℂ) |(5 / 6 : ℝ)| ⊆ {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3} := by
    intro z hz
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)] at hz
    have h1 : ‖z‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hz
    exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num⟩
  refine ⟨?_, ?_⟩
  · have hdiff : DifferentiableOn ℂ (e1LaurentNorth F) Ω := by
      unfold e1LaurentNorth
      refine (differentiableOn_const (-(2 * Real.pi * Complex.I : ℂ)⁻¹)).fun_mul
        (hCircDiff (Point × ℂ) Ω (fun p z => (z - p.2)⁻¹ * F (p.1, z)) 0 (6 / 5 : ℝ) hΩ ?_ ?_)
      · intro q hq
        have hz1 : ‖q.2‖ = 6 / 5 := by
          have h := hq.2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)] at h
          exact mem_sphere_zero_iff_norm.mp h
        have hp2 : ‖q.1.2‖ < 6 / 5 := mem_ball_zero_iff.mp hq.1.2
        have hne : q.2 - q.1.2 ≠ 0 := by
          intro h0; have h := sub_eq_zero.mp h0; rw [h] at hz1; linarith
        have h1 : ContinuousAt (fun r : (Point × ℂ) × ℂ => (r.2 - r.1.2)⁻¹) q :=
          (continuousAt_snd.sub (continuousAt_snd.comp continuousAt_fst)).inv₀ hne
        have hmap_c : ContinuousAt (fun r : (Point × ℂ) × ℂ => (r.1.1, r.2)) q :=
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
        have hmem : (q.1.1, q.2) ∈ ball (0 : Point) ε ×ˢ {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3} :=
          ⟨hq.1.1, hsph65 hq.2⟩
        have h2 := e1p_contAt_comp hmap_c
          (hF.differentiableAt ((isOpen_ball.prod hU_ann).mem_nhds hmem)).continuousAt
        exact (h1.mul h2).continuousWithinAt
      · intro z hz p hp
        have hz1 : ‖z‖ = 6 / 5 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 6 / 5)] at hz
          exact mem_sphere_zero_iff_norm.mp hz
        have hp2 : ‖p.2‖ < 6 / 5 := mem_ball_zero_iff.mp hp.2
        have hne : z - p.2 ≠ 0 := by
          intro h0; have h := sub_eq_zero.mp h0; rw [h] at hz1; linarith
        have h1 := e1p_diffAt_comp ((differentiableAt_const z).fun_sub (differentiableAt_snd (p := p)))
          (hasDerivAt_inv hne).differentiableAt
        have hmem : (p.1, z) ∈ ball (0 : Point) ε ×ˢ {w : ℂ | (4 / 3 : ℝ)⁻¹ < ‖w‖ ∧ ‖w‖ < 4 / 3} :=
          ⟨hp.1, hsph65 hz⟩
        have hmap_d : DifferentiableAt ℂ (fun r : Point × ℂ => (r.1, z)) p :=
          (differentiableAt_fst (p := p)).prodMk (differentiableAt_const (x := p) z)
        have h2 := e1p_diffAt_comp hmap_d
          (hF.differentiableAt ((isOpen_ball.prod hU_ann).mem_nhds hmem))
        exact (h1.fun_mul h2).differentiableWithinAt
    exact hOsgood (Point × ℂ) Ω _ hΩ hdiff
  · have hdiff : DifferentiableOn ℂ (e1LaurentSouth F) Ω := by
      unfold e1LaurentSouth
      refine (differentiableOn_const ((2 * Real.pi * Complex.I : ℂ)⁻¹)).fun_mul
        (hCircDiff (Point × ℂ) Ω (fun p z => z ^ (5 : ℕ) * (1 - p.2 * z)⁻¹ * F (p.1, z)) 0 (5 / 6 : ℝ) hΩ ?_ ?_)
      · intro q hq
        have hz1 : ‖q.2‖ = 5 / 6 := by
          have h := hq.2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)] at h
          exact mem_sphere_zero_iff_norm.mp h
        have hp2 : ‖q.1.2‖ < 6 / 5 := mem_ball_zero_iff.mp hq.1.2
        have hne : 1 - q.1.2 * q.2 ≠ 0 := by
          intro h0
          have he := (sub_eq_zero.mp h0).symm
          have hn := congrArg norm he
          rw [norm_mul, hz1, norm_one] at hn
          linarith
        have hsnd_c : ContinuousAt (fun r : (Point × ℂ) × ℂ => r.2) q := continuousAt_snd
        have hpow_c := e1p_contAt_comp hsnd_c (continuous_pow 5).continuousAt
        have hinv_c : ContinuousAt (fun r : (Point × ℂ) × ℂ => (1 - r.1.2 * r.2)⁻¹) q :=
          (continuousAt_const.sub ((continuousAt_snd.comp continuousAt_fst).mul continuousAt_snd)).inv₀ hne
        have h1 := hpow_c.mul hinv_c
        have hmap_c : ContinuousAt (fun r : (Point × ℂ) × ℂ => (r.1.1, r.2)) q :=
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
        have hmem : (q.1.1, q.2) ∈ ball (0 : Point) ε ×ˢ {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3} :=
          ⟨hq.1.1, hsph56 hq.2⟩
        have h2 := e1p_contAt_comp hmap_c
          (hF.differentiableAt ((isOpen_ball.prod hU_ann).mem_nhds hmem)).continuousAt
        exact (h1.mul h2).continuousWithinAt
      · intro z hz p hp
        have hz1 : ‖z‖ = 5 / 6 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)] at hz
          exact mem_sphere_zero_iff_norm.mp hz
        have hp2 : ‖p.2‖ < 6 / 5 := mem_ball_zero_iff.mp hp.2
        have hne : 1 - p.2 * z ≠ 0 := by
          intro h0
          have he := (sub_eq_zero.mp h0).symm
          have hn := congrArg norm he
          rw [norm_mul, hz1, norm_one] at hn
          linarith
        have hinv_d := e1p_diffAt_comp
          ((differentiableAt_const (1 : ℂ)).fun_sub
            ((differentiableAt_snd (p := p)).fun_mul (differentiableAt_const z)))
          (hasDerivAt_inv hne).differentiableAt
        have h1 := (differentiableAt_const (z ^ (5 : ℕ))).fun_mul hinv_d
        have hmem : (p.1, z) ∈ ball (0 : Point) ε ×ˢ {w : ℂ | (4 / 3 : ℝ)⁻¹ < ‖w‖ ∧ ‖w‖ < 4 / 3} :=
          ⟨hp.1, hsph56 hz⟩
        have hmap_d : DifferentiableAt ℂ (fun r : Point × ℂ => (r.1, z)) p :=
          (differentiableAt_fst (p := p)).prodMk (differentiableAt_const (x := p) z)
        have h2 := e1p_diffAt_comp hmap_d
          (hF.differentiableAt ((isOpen_ball.prod hU_ann).mem_nhds hmem))
        exact (h1.fun_mul h2).differentiableWithinAt
    exact hOsgood (Point × ℂ) Ω _ hΩ hdiff

private theorem e1p_laurent_horiz (hAnnCauchy : T_holo_annulus_cauchy_integral)
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hNegZero : T_holo_entire_negative_growth_zero)
    (hOsgood : T_holo_osgood)
    {g : MetricField} {E : Point → Matrix Index Index ℂ} {ε : ℝ}
    {F : Point × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F
      (ball (0 : Point) ε ×ˢ {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3}))
    (hF_horiz : ∀ p ∈ ball (0 : Point) ε ×ˢ {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3},
      ∀ C : SpinIndex, e1RelDerivL g E false C (-6) F p = 0)
    (hzero : ∀ x ∈ ball (0 : Point) ε, ∀ j : Fin 5,
      circleIntegral (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) 0 1 = 0) :
    (∀ p ∈ ball (0 : Point) ε ×ˢ ball (0 : ℂ) (6 / 5 : ℝ), ∀ A : SpinIndex,
      e1RelDerivE g E false A (-6) (e1LaurentNorth F) p = 0) ∧
    (∀ p ∈ ball (0 : Point) ε ×ˢ ball (0 : ℂ) (6 / 5 : ℝ), ∀ A : SpinIndex,
      e1RelDerivE g E true A (-6) (e1LaurentSouth F) p = 0) := by
  have hL := e1p_laurent_holo hCircDiff hOsgood hF
  set VN := e1LaurentNorth F
  set VS := e1LaurentSouth F
  have hrelL_zero : ∀ x ∈ ball (0 : Point) ε, ∀ C : SpinIndex,
      (∀ ζ ∈ ball (0 : ℂ) (6 / 5 : ℝ), e1RelDerivL g E false C (-6) VN (x, ζ) = 0) ∧
      (∀ ξ ∈ ball (0 : ℂ) (6 / 5 : ℝ), e1RelDerivL g E true C (-6) VS (x, ξ) = 0) := by
    intro x hx C
    set gN : ℂ → ℂ := fun ζ => e1RelDerivL g E false C (-6) VN (x, ζ)
    set gS : ℂ → ℂ := fun ξ => e1RelDerivL g E true C (-6) VS (x, ξ)
    have hvec_diff : ∀ a : Bool, Differentiable ℂ (fun w : ℂ => e1AlphaField g E a C (x, w)) := by
      intro a
      have h1 : Differentiable ℂ (fun w : ℂ => e1AlphaSpaceVec E a C (x, w)) := by
        refine differentiable_pi.mpr (fun r => ?_)
        have heq : (fun w : ℂ => e1AlphaSpaceVec E a C (x, w) r) =
            if a then fun w => (-1 : ℂ) * E x r (C, 0) + w * E x r (C, 1)
            else fun w => (-w) * E x r (C, 0) + E x r (C, 1) := by
          cases a <;> funext w <;>
            (rw [e1p_alphaSpaceVec_apply, (e1p_alphaPiUp_eq _ w).1, (e1p_alphaPiUp_eq _ w).2]
             simp only [Bool.false_eq_true, ↓reduceIte]
             ring)
        rw [heq]
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ((differentiable_id.neg).fun_mul (differentiable_const _)).fun_add (differentiable_const _)
        · simp only [↓reduceIte]
          exact (differentiable_const _).fun_add (differentiable_id.fun_mul (differentiable_const _))
      have h2 : Differentiable ℂ (fun w : ℂ => (e1AlphaField g E a C (x, w)).2) := by
        have hB : ∀ i j : SpinIndex, Differentiable ℂ
            (fun w : ℂ => e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) i j) := fun i j => by
          unfold e1PrimedSpinConnDir
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact Differentiable.fun_sum (fun m _ =>
            (differentiable_pi.mp h1 m).fun_mul (differentiable_const _))
        change Differentiable ℂ (fun w : ℂ => (if a then (-1 : ℂ) else 1) *
          e1AlphaSpinQuad (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w))) a w)
        refine (differentiable_const _).fun_mul ?_
        have heq : (fun w : ℂ => e1AlphaSpinQuad (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w))) a w) =
            fun w => if a then
              -(e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 1 0) +
                (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 1 1 -
                  e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 0 0) * w +
                e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 0 1 * w ^ 2
            else
              e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 0 1 +
                (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 1 1 -
                  e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 0 0) * w -
                e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) 1 0 * w ^ 2 := by
          funext w; exact e1p_alphaSpinQuad_eq _ a w
        rw [heq]
        cases a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ((hB 0 1).fun_add (((hB 1 1).fun_sub (hB 0 0)).fun_mul differentiable_id)).fun_sub
            ((hB 1 0).fun_mul (differentiable_pow 2))
        · simp only [↓reduceIte]
          exact (((hB 1 0).neg).fun_add (((hB 1 1).fun_sub (hB 0 0)).fun_mul differentiable_id)).fun_add
            ((hB 0 1).fun_mul (differentiable_pow 2))
      exact h1.prodMk h2
    have hα_diff : ∀ a : Bool, Differentiable ℂ (fun w : ℂ =>
        e1AlphaLineAlpha (e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w))) a w) := by
      intro a
      have h1 : Differentiable ℂ (fun w : ℂ => e1AlphaSpaceVec E a C (x, w)) :=
        fun w => (hvec_diff a w).fst
      have hB : ∀ i j : SpinIndex, Differentiable ℂ
          (fun w : ℂ => e1PrimedSpinConnDir g E x (e1AlphaSpaceVec E a C (x, w)) i j) := fun i j => by
        unfold e1PrimedSpinConnDir
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Differentiable.fun_sum (fun m _ =>
          (differentiable_pi.mp h1 m).fun_mul (differentiable_const _))
      unfold e1AlphaLineAlpha
      cases a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hB 1 1).fun_sub ((hB 1 0).fun_mul differentiable_id)
      · simp only [↓reduceIte]
        exact (hB 0 0).fun_sub ((hB 0 1).fun_mul differentiable_id)
    have hgN_diff : DifferentiableOn ℂ gN (ball (0 : ℂ) (6 / 5 : ℝ)) := fun ζ hζ => by
      have hfd := e1p_diffAt_right (hL.1 (x, ζ) ⟨hx, hζ⟩).fderiv.differentiableAt
      have hV := e1p_diffAt_right (hL.1 (x, ζ) ⟨hx, hζ⟩).differentiableAt
      exact ((hfd.clm_apply (hvec_diff false ζ)).fun_sub
        (((differentiableAt_const ((-6 : ℤ) : ℂ)).fun_mul (hα_diff false ζ)).fun_mul hV)).differentiableWithinAt
    have hgS_diff : DifferentiableOn ℂ gS (ball (0 : ℂ) (6 / 5 : ℝ)) := fun ξ hξ => by
      have hfd := e1p_diffAt_right (hL.2 (x, ξ) ⟨hx, hξ⟩).fderiv.differentiableAt
      have hV := e1p_diffAt_right (hL.2 (x, ξ) ⟨hx, hξ⟩).differentiableAt
      exact ((hfd.clm_apply (hvec_diff true ξ)).fun_sub
        (((differentiableAt_const ((-6 : ℤ) : ℂ)).fun_mul (hα_diff true ξ)).fun_mul hV)).differentiableWithinAt
    have hrelNS : ∀ ζ : ℂ, (5 / 6 : ℝ) < ‖ζ‖ → ‖ζ‖ < 6 / 5 → gN ζ = ζ ^ (-5 : ℤ) * gS ζ⁻¹ := by
      intro ζ hζ1 hζ2
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ1; linarith
      have hζinv65 : ζ⁻¹ ∈ ball (0 : ℂ) (6 / 5 : ℝ) := by
        rw [mem_ball_zero_iff, norm_inv]
        have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5 / 6) hζ1
        have hinv : ((5 / 6 : ℝ))⁻¹ = (6 / 5 : ℝ) := by norm_num
        rwa [hinv] at hlt
      set Ω_mid : Set (Point × ℂ) := ball (0 : Point) ε ×ˢ {w : ℂ | (5 / 6 : ℝ) < ‖w‖ ∧ ‖w‖ < 6 / 5}
      have hΩ_mid : IsOpen Ω_mid := isOpen_ball.prod
        ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
      have hev : F =ᶠ[𝓝 (x, ζ)] (fun q : Point × ℂ => q.2 ^ (-6 : ℤ) * VS (q.1, q.2⁻¹) - VN q) := by
        refine Filter.Eventually.mono (hΩ_mid.mem_nhds ⟨hx, hζ1, hζ2⟩) (fun q hq => ?_)
        have hFq : DifferentiableOn ℂ (fun z => F (q.1, z))
            {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3} :=
          hF.comp ((differentiable_const q.1).prodMk differentiable_id).differentiableOn
            (fun z hz => ⟨hq.1, hz⟩)
        exact e1p_laurent_split_at hAnnCauchy hFq (hzero q.1 hq.1) hq.2.1 hq.2.2
      have hVS_at : DifferentiableAt ℂ VS (x, ζ⁻¹) := (hL.2 (x, ζ⁻¹) ⟨hx, hζinv65⟩).differentiableAt
      have hVN_at : DifferentiableAt ℂ VN (x, ζ) :=
        (hL.1 (x, ζ) ⟨hx, mem_ball_zero_iff.mpr hζ2⟩).differentiableAt
      have hVS_rot_at : DifferentiableAt ℂ (fun q : Point × ℂ => q.2 ^ (-6 : ℤ) * VS (q.1, q.2⁻¹)) (x, ζ) := by
        have hpow := e1p_diffAt_comp (differentiableAt_snd (p := (x, ζ)))
          (hasDerivAt_zpow (-6) ζ (Or.inl hζ0)).differentiableAt
        have hinv_s := e1p_diffAt_comp (differentiableAt_snd (p := (x, ζ)))
          (hasDerivAt_inv hζ0).differentiableAt
        have hinv_d := (differentiableAt_fst (p := (x, ζ))).prodMk hinv_s
        have hVS_c := e1p_diffAt_comp hinv_d hVS_at
        exact hpow.fun_mul hVS_c
      have hF0 : e1RelDerivL g E false C (-6) F (x, ζ) = 0 :=
        hF_horiz (x, ζ) ⟨hx, by linarith, by linarith⟩ C
      have hsub : e1RelDerivL g E false C (-6) F (x, ζ) =
          e1RelDerivL g E false C (-6) (fun q => q.2 ^ (-6 : ℤ) * VS (q.1, q.2⁻¹)) (x, ζ) - gN ζ := by
        unfold gN
        unfold e1RelDerivL
        rw [hev.fderiv_eq, hev.self_of_nhds]
        have hfd := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L (e1AlphaField g E false C (x, ζ)))
          (fderiv_fun_sub hVS_rot_at hVN_at)
        change fderiv ℂ (fun q => q.2 ^ (-6 : ℤ) * VS (q.1, q.2⁻¹) - VN q) (x, ζ)
            (e1AlphaField g E false C (x, ζ)) =
          fderiv ℂ (fun q => q.2 ^ (-6 : ℤ) * VS (q.1, q.2⁻¹)) (x, ζ) (e1AlphaField g E false C (x, ζ)) -
            fderiv ℂ VN (x, ζ) (e1AlphaField g E false C (x, ζ)) at hfd
        rw [hfd]; ring
      have hcc := e1p_relDerivL_chart_change_at g E (p := (x, ζ)) (w := -6) hζ0 hVS_at
        Filter.EventuallyEq.rfl C
      rw [hsub, hcc] at hF0
      change ζ ^ (-5 : ℤ) * gS ζ⁻¹ - gN ζ = 0 at hF0
      linear_combination -hF0
    have hrelSN : ∀ ξ : ℂ, (5 / 6 : ℝ) < ‖ξ‖ → ‖ξ‖ < 6 / 5 → gS ξ = ξ ^ (-5 : ℤ) * gN ξ⁻¹ := by
      intro ξ h1 h2
      have hξ0 : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; linarith
      have hi1 : (5 / 6 : ℝ) < ‖ξ⁻¹‖ := by
        rw [norm_inv]
        have hlt := inv_strictAnti₀ (by linarith) h2
        have hinv : ((6 / 5 : ℝ))⁻¹ = (5 / 6 : ℝ) := by norm_num
        rwa [hinv] at hlt
      have hi2 : ‖ξ⁻¹‖ < 6 / 5 := by
        rw [norm_inv]
        have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 5 / 6) h1
        have hinv : ((5 / 6 : ℝ))⁻¹ = (6 / 5 : ℝ) := by norm_num
        rwa [hinv] at hlt
      have hcc := hrelNS ξ⁻¹ hi1 hi2
      rw [inv_inv] at hcc
      rw [hcc, inv_zpow', neg_neg, ← mul_assoc, ← zpow_add₀ hξ0]
      simp
    set hN : ℂ → ℂ := fun w => if ‖w‖ < 11 / 10 then gN w else w ^ (-5 : ℤ) * gS w⁻¹
    set hS : ℂ → ℂ := fun w => if ‖w‖ < 11 / 10 then gS w else w ^ (-5 : ℤ) * gN w⁻¹
    have hhN_diff : Differentiable ℂ hN := by
      intro w
      by_cases hw : ‖w‖ < 11 / 10
      · have hev : hN =ᶠ[𝓝 w] gN := Filter.Eventually.mono
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))
          (fun t ht => ite_eq_left_iff.mpr (fun h => (h (mem_ball_zero_iff.mp ht)).elim))
        exact (hgN_diff.differentiableAt (isOpen_ball.mem_nhds
          (mem_ball_zero_iff.mpr (by linarith)))).congr_of_eventuallyEq hev
      · have hw1 : 1 < ‖w‖ := by linarith [not_lt.mp hw]
        have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; linarith
        have hev : hN =ᶠ[𝓝 w] (fun t => t ^ (-5 : ℤ) * gS t⁻¹) :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hw1)
            (fun t ht => by
              by_cases ht2 : ‖t‖ < 11 / 10
              · rw [show hN t = gN t from ite_eq_left_iff.mpr (fun h => (h ht2).elim)]
                exact hrelNS t (by linarith) (by linarith)
              · exact ite_eq_right_iff.mpr (fun h => (ht2 h).elim))
        have hwi : w⁻¹ ∈ ball (0 : ℂ) (6 / 5 : ℝ) := by
          rw [mem_ball_zero_iff, norm_inv]
          have : ‖w‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw1
          linarith
        have hcomp := e1p_diffAt_comp (hasDerivAt_inv hw0).differentiableAt
          (hgS_diff.differentiableAt (isOpen_ball.mem_nhds hwi))
        exact ((hasDerivAt_zpow (-5) w (Or.inl hw0)).differentiableAt.fun_mul hcomp).congr_of_eventuallyEq hev
    have hhS_diff : Differentiable ℂ hS := by
      intro w
      by_cases hw : ‖w‖ < 11 / 10
      · have hev : hS =ᶠ[𝓝 w] gS := Filter.Eventually.mono
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))
          (fun t ht => ite_eq_left_iff.mpr (fun h => (h (mem_ball_zero_iff.mp ht)).elim))
        exact (hgS_diff.differentiableAt (isOpen_ball.mem_nhds
          (mem_ball_zero_iff.mpr (by linarith)))).congr_of_eventuallyEq hev
      · have hw1 : 1 < ‖w‖ := by linarith [not_lt.mp hw]
        have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; linarith
        have hev : hS =ᶠ[𝓝 w] (fun t => t ^ (-5 : ℤ) * gN t⁻¹) :=
          Filter.Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds hw1)
            (fun t ht => by
              by_cases ht2 : ‖t‖ < 11 / 10
              · rw [show hS t = gS t from ite_eq_left_iff.mpr (fun h => (h ht2).elim)]
                exact hrelSN t (by linarith) (by linarith)
              · exact ite_eq_right_iff.mpr (fun h => (ht2 h).elim))
        have hwi : w⁻¹ ∈ ball (0 : ℂ) (6 / 5 : ℝ) := by
          rw [mem_ball_zero_iff, norm_inv]
          have : ‖w‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw1
          linarith
        have hcomp := e1p_diffAt_comp (hasDerivAt_inv hw0).differentiableAt
          (hgN_diff.differentiableAt (isOpen_ball.mem_nhds hwi))
        exact ((hasDerivAt_zpow (-5) w (Or.inl hw0)).differentiableAt.fun_mul hcomp).congr_of_eventuallyEq hev
    have hhNS : ∀ w : ℂ, w ≠ 0 → hN w = w ^ (-5 : ℤ) * hS w⁻¹ := by
      intro w hw0
      have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      by_cases hw2 : ‖w‖ < 11 / 10
      · rw [show hN w = gN w from ite_eq_left_iff.mpr (fun h => (h hw2).elim)]
        by_cases hwi2 : ‖w⁻¹‖ < 11 / 10
        · rw [show hS w⁻¹ = gS w⁻¹ from ite_eq_left_iff.mpr (fun h => (h hwi2).elim)]
          have hgt : (10 / 11 : ℝ) < ‖w‖ := by
            rw [norm_inv] at hwi2
            have hlt := inv_strictAnti₀ (by positivity : (0 : ℝ) < ‖w‖⁻¹) hwi2
            have hinv : ((11 / 10 : ℝ))⁻¹ = (10 / 11 : ℝ) := by norm_num
            simpa only [inv_inv, hinv] using hlt
          exact hrelNS w (by linarith) (by linarith)
        · rw [show hS w⁻¹ = (w⁻¹) ^ (-5 : ℤ) * gN (w⁻¹)⁻¹ from
            ite_eq_right_iff.mpr (fun h => (hwi2 h).elim)]
          rw [inv_inv, inv_zpow', neg_neg, ← mul_assoc, ← zpow_add₀ hw0]
          simp
      · rw [show hN w = w ^ (-5 : ℤ) * gS w⁻¹ from ite_eq_right_iff.mpr (fun h => (hw2 h).elim)]
        have hwi2 : ‖w⁻¹‖ < 11 / 10 := by
          rw [norm_inv]
          have hge : (11 / 10 : ℝ) ≤ ‖w‖ := not_lt.mp hw2
          have hle : ‖w‖⁻¹ ≤ (11 / 10 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
          have hinv : ((11 / 10 : ℝ))⁻¹ = (10 / 11 : ℝ) := by norm_num
          linarith
        rw [show hS w⁻¹ = gS w⁻¹ from ite_eq_left_iff.mpr (fun h => (h hwi2).elim)]
    have hhSN : ∀ w : ℂ, w ≠ 0 → hS w = w ^ (-5 : ℤ) * hN w⁻¹ := by
      intro w hw0
      have h1 := hhNS w⁻¹ (inv_ne_zero hw0)
      rw [inv_inv] at h1
      rw [h1, inv_zpow', neg_neg, ← mul_assoc, ← zpow_add₀ hw0]
      simp
    have hN0 := hNegZero (-5) hN hS (by norm_num) hhN_diff hhS_diff.continuous hhNS
    have hS0 := hNegZero (-5) hS hN (by norm_num) hhS_diff hhN_diff.continuous hhSN
    refine ⟨fun ζ hζ => ?_, fun ξ hξ => ?_⟩
    · have hζ65 : ‖ζ‖ < 6 / 5 := mem_ball_zero_iff.mp hζ
      by_cases hz2 : ‖ζ‖ < 11 / 10
      · have h1 := hN0 ζ
        rwa [show hN ζ = gN ζ from ite_eq_left_iff.mpr (fun h => (h hz2).elim)] at h1
      · have h1 := hN0 ζ
        rw [show hN ζ = ζ ^ (-5 : ℤ) * gS ζ⁻¹ from ite_eq_right_iff.mpr (fun h => (hz2 h).elim)] at h1
        change gN ζ = 0
        rw [hrelNS ζ (by linarith [not_lt.mp hz2]) hζ65]
        exact h1
    · have hξ65 : ‖ξ‖ < 6 / 5 := mem_ball_zero_iff.mp hξ
      by_cases hz2 : ‖ξ‖ < 11 / 10
      · have h1 := hS0 ξ
        rwa [show hS ξ = gS ξ from ite_eq_left_iff.mpr (fun h => (h hz2).elim)] at h1
      · have h1 := hS0 ξ
        rw [show hS ξ = ξ ^ (-5 : ℤ) * gN ξ⁻¹ from ite_eq_right_iff.mpr (fun h => (hz2 h).elim)] at h1
        change gS ξ = 0
        rw [hrelSN ξ (by linarith [not_lt.mp hz2]) hξ65]
        exact h1
  refine ⟨fun p hp A => ?_, fun p hp A => ?_⟩
  · rw [e1p_relDerivE_eq_sum_relDerivL]
    apply Finset.sum_eq_zero; intro C _
    rw [(hrelL_zero p.1 hp.1 C).1 p.2 hp.2, mul_zero]
  · rw [e1p_relDerivE_eq_sum_relDerivL]
    apply Finset.sum_eq_zero; intro C _
    rw [(hrelL_zero p.1 hp.1 C).2 p.2 hp.2, mul_zero]

private theorem e1p_exists_tube_delta_prod {P : (Fin 2 → ℂ) × (Fin 3 → ℂ) → Prop}
    (hopen : IsOpen {q : (Fin 2 → ℂ) × (Fin 3 → ℂ) | P q}) {ρ_dir : ℝ} (hρ : 0 ≤ ρ_dir)
    (haxis : ∀ ζ ∈ closedBall (0 : ℂ) ρ_dir, P (0, ![0, 0, ζ])) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (lam : Fin 2 → ℂ) (z : Fin 3 → ℂ),
        ‖lam‖ ≤ δ → ‖z 0‖ ≤ δ → ‖z 1‖ ≤ δ → ‖z 2‖ ≤ ρ_dir → P (lam, z) := by
  have hη : ∀ ζ : closedBall (0 : ℂ) ρ_dir,
      ∃ η : ℝ, 0 < η ∧ ball ((0 : Fin 2 → ℂ), (![0, 0, ζ.1] : Fin 3 → ℂ)) η ⊆ {q | P q} := by
    intro ζ
    exact Metric.isOpen_iff.mp hopen (0, ![0, 0, ζ.1]) (haxis ζ.1 ζ.2)
  choose η hη_pos hη_sub using hη
  have hcov : closedBall (0 : ℂ) ρ_dir ⊆ ⋃ ζ : closedBall (0 : ℂ) ρ_dir, ball ζ.1 (η ζ) := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hη_pos ⟨w, hw⟩)⟩
  obtain ⟨t, ht_cov⟩ := (isCompact_closedBall (0 : ℂ) ρ_dir).elim_finite_subcover
    (fun ζ : closedBall (0 : ℂ) ρ_dir => ball ζ.1 (η ζ)) (fun _ => isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) ρ_dir := mem_closedBall_zero_iff.mpr (by simpa using hρ)
    obtain ⟨ζ, hζt, _⟩ := Set.mem_iUnion₂.mp (ht_cov h0)
    exact ⟨ζ, hζt⟩
  set m := t.inf' ht_ne η
  have hm_pos : 0 < m := (Finset.lt_inf'_iff ht_ne).mpr (fun ζ _ => hη_pos ζ)
  refine ⟨m / 2, by linarith, ?_⟩
  intro lam z hlam hz0 hz1 hz2
  have hz2_mem : z 2 ∈ closedBall (0 : ℂ) ρ_dir := mem_closedBall_zero_iff.mpr hz2
  obtain ⟨ζ, hζt, hz_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hz2_mem)
  have hm_le : m ≤ η ζ := Finset.inf'_le η hζt
  have hdist_lam : dist lam 0 < η ζ := by
    rw [dist_zero_right]; linarith
  have hdist_z : dist z (![0, 0, ζ.1] : Fin 3 → ℂ) < η ζ := by
    rw [dist_pi_lt_iff (hη_pos ζ)]
    intro i
    fin_cases i
    · change dist (z 0) 0 < η ζ; rw [dist_zero_right]; linarith
    · change dist (z 1) 0 < η ζ; rw [dist_zero_right]; linarith
    · exact hz_ball
  have hmem : (lam, z) ∈ ball ((0 : Fin 2 → ℂ), (![0, 0, ζ.1] : Fin 3 → ℂ)) (η ζ) := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hdist_lam hdist_z
  exact hη_sub ζ hmem

private theorem e1p_coboundary_clause_gen (hAnnCauchy : T_holo_annulus_cauchy_integral)
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hNegZero : T_holo_entire_negative_growth_zero)
    (hOsgood : T_holo_osgood)
    {g : MetricField} {E : Point → Matrix Index Index ℂ} {R₀ r ε : ℝ}
    {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ) :
    ∃ (δ' C_cob : ℝ), 0 < δ' ∧ δ' < ε ∧ 0 < C_cob ∧
      (∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U a) ∧
      (∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O false true) →
        (∀ x ∈ ball (0 : Point) ε, ∀ B, e1CurvedContour2Chart g E H Γ b x B = 0) →
        (∀ a : Bool, AnalyticOnNhd ℂ (e1CoboundaryCochain g E H Γ b a)
          (e1QuotientBox δ' (11 / 10 : ℝ))) ∧
        (∀ z ∈ O false true, z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
          φ false true z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
          b z = e1QuotientLineTrans g E φ Γ z ^ 6 *
              e1CoboundaryCochain g E H Γ b true (φ false true z) -
            e1CoboundaryCochain g E H Γ b false z) ∧
        (∀ (r_sub : ℝ), 0 < r_sub → r_sub ≤ δ' → ∀ M : ℝ, 0 ≤ M →
          (∀ x ∈ closedBall (0 : Point) r_sub, ∀ w : ℂ, (5 / 6 : ℝ) ≤ ‖w‖ → ‖w‖ ≤ 6 / 5 →
            ‖b (H false (x, w))‖ ≤ M) →
          ∀ a : Bool, ∀ z ∈ e1QuotientBox r_sub (11 / 10 : ℝ),
            ‖e1CoboundaryCochain g E H Γ b a z‖ ≤ C_cob * M)) := by
  have hAtlas := hData.2.2.2.2.1
  have hPFN := e1p_parallel_frame hIntFDeriv hOsgood hData false
  set S_good : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ)) :=
    {q | q.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) ∧ q.2 ∈ U false ∧ q.2 ∈ U true ∧
      (Γ false q.1 q.2).1 ∈ ball (0 : Point) ε ∧ (Γ false q.1 q.2).2 ∈ ball (0 : ℂ) (6 / 5 : ℝ) ∧
      (Γ true q.1 q.2).1 ∈ ball (0 : Point) ε ∧ (Γ true q.1 q.2).2 ∈ ball (0 : ℂ) (6 / 5 : ℝ)}
  have hS_open : IsOpen S_good := by
    have hΩ : ∀ a : Bool, IsOpen (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a) := fun a =>
      isOpen_ball.prod (hAtlas.1 a)
    have hpre : ∀ a : Bool, IsOpen
        {q : (Fin 2 → ℂ) × (Fin 3 → ℂ) | q ∈ ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a ∧
          Γ a q.1 q.2 ∈ ball (0 : Point) ε ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)} := fun a =>
      (hData.2.2.2.2.2.1 a).1.continuousOn.isOpen_inter_preimage (hΩ a)
        (isOpen_ball.prod isOpen_ball)
    have heq : S_good =
        {q | q ∈ ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U false ∧
          Γ false q.1 q.2 ∈ ball (0 : Point) ε ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)} ∩
        {q | q ∈ ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U true ∧
          Γ true q.1 q.2 ∈ ball (0 : Point) ε ×ˢ ball (0 : ℂ) (6 / 5 : ℝ)} := by
      ext q; simp only [S_good, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod]; tauto
    rw [heq]
    exact (hpre false).inter (hpre true)
  have haxis : ∀ ζ ∈ closedBall (0 : ℂ) (11 / 10 : ℝ),
      (0, (![0, 0, ζ] : Fin 3 → ℂ)) ∈ S_good := by
    intro ζ hζ
    have hζ43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr (by
      have := mem_closedBall_zero_iff.mp hζ; linarith)
    have hU0 : (![0, 0, ζ] : Fin 3 → ℂ) ∈ U false := (hData.2.2.2.2.2.2.2.2.2.1 false ζ hζ43).2
    have hU1 : (![0, 0, ζ] : Fin 3 → ℂ) ∈ U true := (hData.2.2.2.2.2.2.2.2.2.1 true ζ hζ43).2
    have hΓ0 := (hData.2.2.2.2.2.1 false).2.2.1 ![0, 0, ζ] hU0 |>.1
    have hΓ1 := (hData.2.2.2.2.2.1 true).2.2.1 ![0, 0, ζ] hU1 |>.1
    have h0_2r : (0 : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith [hData.2.1, hData.2.2.1])
    have h0_ε : (0 : Point) ∈ ball (0 : Point) ε :=
      mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hData.2.1)
    have hζ65 : ζ ∈ ball (0 : ℂ) (6 / 5 : ℝ) := mem_ball_zero_iff.mpr (by
      have := mem_closedBall_zero_iff.mp hζ; linarith)
    have hsec0 : (e1AlphaSection false ![0, 0, ζ]).1 = 0 ∧ (e1AlphaSection false ![0, 0, ζ]).2 = ζ := by
      refine ⟨?_, rfl⟩
      funext idx; rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A' <;> rfl
    have hsec1 : (e1AlphaSection true ![0, 0, ζ]).1 = 0 ∧ (e1AlphaSection true ![0, 0, ζ]).2 = ζ := by
      refine ⟨?_, rfl⟩
      funext idx; rcases idx with ⟨A, A'⟩; fin_cases A <;> fin_cases A' <;> rfl
    refine ⟨h0_2r, hU0, hU1, ?_, ?_, ?_, ?_⟩
    · rw [hΓ0, hsec0.1]; exact h0_ε
    · rw [hΓ0, hsec0.2]; exact hζ65
    · rw [hΓ1, hsec1.1]; exact h0_ε
    · rw [hΓ1, hsec1.2]; exact hζ65
  obtain ⟨δ_tube, hδ_tube_pos, hδ_tube⟩ := e1p_exists_tube_delta_prod hS_open
    (by norm_num : (0 : ℝ) ≤ 11 / 10) haxis
  set δ' := min (ε / 2) δ_tube
  have hδ'_pos : 0 < δ' := lt_min (by linarith [hData.2.1]) hδ_tube_pos
  have hδ'_lt : δ' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith [hData.2.1])
  have hδ'_le : δ' ≤ δ_tube := min_le_right _ _
  set K_ann : Set ℂ := closedBall (0 : ℂ) (6 / 5 : ℝ) ∩ {w : ℂ | (5 / 6 : ℝ) ≤ ‖w‖}
  have hK_ann_comp : IsCompact K_ann :=
    (isCompact_closedBall (0 : ℂ) (6 / 5 : ℝ)).inter_right (isClosed_le continuous_const continuous_norm)
  set K_pb : Set (Point × ℂ) := closedBall (0 : Point) δ' ×ˢ K_ann
  have hK_pb_comp : IsCompact K_pb := (isCompact_closedBall (0 : Point) δ').prod hK_ann_comp
  have ht_pb_cont : ContinuousOn
      (fun p : Point × ℂ => e1ParallelFactor6 g E Γ false (e1AlphaFree false p.1) (H false p)) K_pb := by
    intro p hp
    have hpx : p.1 ∈ ball (0 : Point) ε := closedBall_subset_ball hδ'_lt hp.1
    have hpr : p.1 ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hpx
    have hp2 : p.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by
      have := mem_closedBall_zero_iff.mp hp.2.1; linarith)
    have hp43 : p.2 ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr (by
      have := mem_closedBall_zero_iff.mp hp.2.1; linarith)
    have hHU : H false p ∈ U false := (hData.2.2.2.2.2.2.2.2.1 false p.1 hpx p.2 hp43).1
    have hfree : e1AlphaFree false p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      ((hData.2.2.2.2.2.1 false).2.2.2.2.2 p ⟨hpr, hp2⟩ hHU).1
    have hfree_c : ContinuousAt (fun q : Point × ℂ => e1AlphaFree false q.1) p :=
      continuousAt_pi.mpr (fun B => (continuous_apply (B, (1 : SpinIndex))).continuousAt.comp continuousAt_fst)
    have hH_c : ContinuousAt (H false) p :=
      ((hData.2.2.2.2.2.1 false).2.1 p ⟨hpr, hp2⟩).continuousAt
    have hc := e1p_contAt_comp (hfree_c.prodMk hH_c)
      (hPFN.2.1 (e1AlphaFree false p.1, H false p) ⟨hfree, hHU⟩).continuousAt
    exact hc.continuousWithinAt
  obtain ⟨Ct0, hCt0⟩ := hK_pb_comp.exists_bound_of_continuousOn ht_pb_cont
  set Ct := max 1 Ct0
  have hCt_pos : 0 < Ct := lt_of_lt_of_le one_pos (le_max_left 1 Ct0)
  have hbox_U : ∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U a := by
    intro a z hz
    have h := hδ_tube 0 z (by rw [norm_zero]; exact le_of_lt hδ_tube_pos)
      (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
    cases a
    · exact h.2.1
    · exact h.2.2.1
  refine ⟨δ', 12 * Ct, hδ'_pos, hδ'_lt, by positivity, hbox_U, ?_⟩
  intro b hb hPzero
  set F := e1QuotientPullback g E H Γ b
  have hF_diff : DifferentiableOn ℂ F
      (ball (0 : Point) ε ×ˢ {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3}) := by
    intro p hp
    have hov := hData.2.2.2.2.2.2.2.1 p.1 hp.1 p.2 hp.2.1 hp.2.2
    have hpr : p.1 ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hp.1
    have hp2 : p.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith [hp.2.2])
    have hpU : H false p ∈ U false := (hAtlas.2.1 false true).2 hov.1
    have hfree : e1AlphaFree false p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      ((hData.2.2.2.2.2.1 false).2.2.2.2.2 p ⟨hpr, hp2⟩ hpU).1
    have hH_d : DifferentiableAt ℂ (H false) p :=
      ((hData.2.2.2.2.2.1 false).2.1 p ⟨hpr, hp2⟩).differentiableAt
    have hfree_d : DifferentiableAt ℂ (fun q : Point × ℂ => e1AlphaFree false q.1) p :=
      differentiableAt_pi.mpr (fun B =>
        ((ContinuousLinearMap.proj (B, (1 : SpinIndex)) : Point →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ Point ℂ)).differentiableAt)
    have ht_d := e1p_diffAt_comp (hfree_d.prodMk hH_d)
      (hPFN.2.1 (e1AlphaFree false p.1, H false p) ⟨hfree, hpU⟩).differentiableAt
    have hb_d := e1p_diffAt_comp hH_d
      (hb.differentiableAt ((hAtlas.2.1 false true).1.mem_nhds hov.1))
    exact (ht_d.fun_mul hb_d).differentiableWithinAt
  have hF_horiz : ∀ p ∈ ball (0 : Point) ε ×ˢ {z : ℂ | (4 / 3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4 / 3},
      ∀ C : SpinIndex, e1RelDerivL g E false C (-6) F p = 0 := by
    intro p hp C
    have hov := hData.2.2.2.2.2.2.2.1 p.1 hp.1 p.2 hp.2.1 hp.2.2
    have hpr : p.1 ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hp.1
    have hp2 : p.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith [hp.2.2])
    have hpU : H false p ∈ U false := (hAtlas.2.1 false true).2 hov.1
    have hb_at : DifferentiableAt ℂ b (H false p) :=
      hb.differentiableAt ((hAtlas.2.1 false true).1.mem_nhds hov.1)
    have hpR0 : p.1 ∈ ball (0 : Point) R₀ :=
      ball_subset_ball (by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1]) hp.1
    have hp4 : p.2 ∈ ball (0 : ℂ) 4 := mem_ball_zero_iff.mpr (by linarith [hp.2.2])
    exact e1p_relDerivL_zero_of_relDerivE_zero g E hData.1 false (-6) ⟨hpR0, hp4⟩
      (fun A => e1p_quotient_pullback_horiz hIntFDeriv hOsgood hData false ⟨hpr, hp2⟩ hpU hb_at A) C
  have hzero_m : ∀ x ∈ ball (0 : Point) ε, ∀ j : Fin 5,
      circleIntegral (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) 0 1 = 0 := by
    intro x hx j
    set Bj : Fin 4 → SpinIndex := fun i => if (i : ℕ) < (j : ℕ) then 1 else 0
    have hcnt : e1pSpinCount4 Bj = (j : ℕ) := by fin_cases j <;> decide
    have h0 := hPzero x hx Bj
    unfold e1CurvedContour2Chart e1Spin4Contour at h0
    have hcongr : Set.EqOn (fun z : ℂ => (∏ i : Fin 4, e1AlphaPiLow false z (Bj i)) * F (x, z))
        (fun z : ℂ => z ^ (j : ℕ) * F (x, z)) (sphere (0 : ℂ) 1) := by
      intro z _
      change (∏ i : Fin 4, e1AlphaPiLow false z (Bj i)) * F (x, z) = z ^ (j : ℕ) * F (x, z)
      rw [e1p_prod_piLow4_eq_pow Bj z, hcnt]
    rw [circleIntegral.integral_congr zero_le_one hcongr] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero e1p_two_pi_I_ne_zero)
  have hL_holo := e1p_laurent_holo hCircDiff hOsgood hF_diff
  have hL_horiz := e1p_laurent_horiz hAnnCauchy hCircDiff hNegZero hOsgood hF_diff hF_horiz hzero_m
  have hsec_in_ball : ∀ (a : Bool) (z : Fin 3 → ℂ), z ∈ e1QuotientBox δ' (11 / 10 : ℝ) →
      (e1AlphaSection a z).1 ∈ closedBall (0 : Point) δ' ∧
      (e1AlphaSection a z).1 ∈ ball (0 : Point) ε ∧
      (e1AlphaSection a z).2 ∈ ball (0 : ℂ) (6 / 5 : ℝ) := by
    intro a z hz
    have hnorm : ‖(e1AlphaSection a z).1‖ < δ' := by
      rw [pi_norm_lt_iff hδ'_pos]
      intro idx; rcases idx with ⟨A, A'⟩
      cases a <;> fin_cases A <;> fin_cases A' <;>
        simp [e1AlphaSection, e1AlphaMkPoint, hz.1, hz.2.1, hδ'_pos]
    have h2 : (e1AlphaSection a z).2 = z 2 := by cases a <;> rfl
    exact ⟨mem_closedBall_zero_iff.mpr (le_of_lt hnorm),
      mem_ball_zero_iff.mpr (hnorm.trans hδ'_lt),
      mem_ball_zero_iff.mpr (by rw [h2]; linarith [hz.2.2])⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a z hz
    have hsec_an : AnalyticAt ℂ (e1AlphaSection a) z := by
      have h1 : AnalyticAt ℂ (fun w : Fin 3 → ℂ => (e1AlphaSection a w).1) z :=
        AnalyticAt.pi (fun idx => by
          rcases idx with ⟨A, A'⟩
          cases a <;> fin_cases A <;> fin_cases A'
          · exact (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
          · exact analyticAt_const
          · exact (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
          · exact analyticAt_const
          · exact analyticAt_const
          · exact (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
          · exact analyticAt_const
          · exact (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z)
      have h2 : AnalyticAt ℂ (fun w : Fin 3 → ℂ => (e1AlphaSection a w).2) z := by
        have heq : (fun w : Fin 3 → ℂ => (e1AlphaSection a w).2) = fun w => w 2 :=
          funext (fun w => by cases a <;> rfl)
        rw [heq]
        exact (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt z
      exact e1p_analyticAt_prodMk h1 h2
    have hmem := hsec_in_ball a z hz
    unfold e1CoboundaryCochain
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hc := e1p_analyticAt_comp hsec_an
        (hL_holo.1 (e1AlphaSection false z) ⟨hmem.2.1, hmem.2.2⟩)
      exact hc
    · simp only [↓reduceIte]
      have hc := e1p_analyticAt_comp hsec_an
        (hL_holo.2 (e1AlphaSection true z) ⟨hmem.2.1, hmem.2.2⟩)
      exact hc
  · intro z hzO hzV hφV
    set x := (e1AlphaSection false z).1
    set ζ := z 2
    set w := φ false true z
    have hxm := hsec_in_ball false z hzV
    have hxε : x ∈ ball (0 : Point) ε := hxm.2.1
    have hxr : x ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hxε
    have hov_z := hData.2.2.2.2.2.2.1 false z hzO
    have hζ0 : ζ ≠ 0 := hov_z.1
    have hζinv2 : ζ⁻¹ ∈ ball (0 : ℂ) 2 := hov_z.2.1
    have hHS_eq : H true (x, ζ⁻¹) = w := hov_z.2.2
    have hwU : w ∈ U true := hbox_U true hφV
    have hΓS_eq : Γ true ![z 0, z 1] w = (x, ζ⁻¹) := by
      have h := ((hData.2.2.2.2.2.1 true).2.2.2.2.2 (x, ζ⁻¹) ⟨hxr, hζinv2⟩
        (by rw [hHS_eq]; exact hwU)).2
      rwa [e1p_alphaFree_section_opp, hHS_eq] at h
    have hlam_le : ‖(![z 0, z 1] : Fin 2 → ℂ)‖ ≤ δ_tube := by
      rw [pi_norm_le_iff_of_nonneg (le_of_lt hδ_tube_pos)]
      intro i; fin_cases i
      · change ‖z 0‖ ≤ δ_tube; exact (le_of_lt hzV.1).trans hδ'_le
      · change ‖z 1‖ ≤ δ_tube; exact (le_of_lt hzV.2.1).trans hδ'_le
    have hS_seg : ∀ s ∈ Icc (0 : ℝ) 1,
        ((s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ), w) ∈ S_good := fun s hs => by
      have hsn : ‖(s : ℂ) • (![z 0, z 1] : Fin 2 → ℂ)‖ ≤ δ_tube := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans (by linarith)
      exact hδ_tube _ w hsn ((le_of_lt hφV.1).trans hδ'_le)
        ((le_of_lt hφV.2.1).trans hδ'_le) (le_of_lt hφV.2.2)
    have hζinv65 : ζ⁻¹ ∈ ball (0 : ℂ) (6 / 5 : ℝ) := by
      have h1 := (hS_seg 1 (right_mem_Icc.mpr zero_le_one)).2.2.2.2.2.2
      simp only [Complex.ofReal_one, one_smul] at h1
      rwa [hΓS_eq] at h1
    have hζ1 : (5 / 6 : ℝ) < ‖ζ‖ := by
      have h1 : ‖ζ⁻¹‖ < 6 / 5 := mem_ball_zero_iff.mp hζinv65
      rw [norm_inv] at h1
      have hlt := inv_strictAnti₀ (by positivity : (0 : ℝ) < ‖ζ‖⁻¹) h1
      have hinv : ((6 / 5 : ℝ))⁻¹ = (5 / 6 : ℝ) := by norm_num
      simpa only [inv_inv, hinv] using hlt
    have hζ2 : ‖ζ‖ < 6 / 5 := mem_ball_zero_iff.mp hxm.2.2
    have hFx : DifferentiableOn ℂ (fun t => F (x, t))
        {t : ℂ | (4 / 3 : ℝ)⁻¹ < ‖t‖ ∧ ‖t‖ < 4 / 3} :=
      hF_diff.comp ((differentiable_const x).prodMk differentiable_id).differentiableOn
        (fun t ht => ⟨hxε, ht⟩)
    have hsplit := e1p_laurent_split_at hAnnCauchy hFx (hzero_m x hxε) hζ1 hζ2
    have hlam2r : (![z 0, z 1] : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      (hS_seg 1 (right_mem_Icc.mpr zero_le_one) |> fun h => by
        simpa only [Complex.ofReal_one, one_smul] using h.1)
    have hconstS := e1p_horiz_leaf_const hIntFDeriv hOsgood hData true hwU hlam2r
      (F := e1LaurentSouth F)
      (fun s hs => (hL_holo.2 (Γ true ((s : ℂ) • ![z 0, z 1]) w)
        ⟨(hS_seg s hs).2.2.2.2.2.1, (hS_seg s hs).2.2.2.2.2.2⟩).differentiableAt)
      (fun s hs A => hL_horiz.2 (Γ true ((s : ℂ) • ![z 0, z 1]) w)
        ⟨(hS_seg s hs).2.2.2.2.2.1, (hS_seg s hs).2.2.2.2.2.2⟩ A)
    rw [hΓS_eq, (hData.2.2.2.2.2.1 true).2.2.1 w hwU |>.1] at hconstS
    have hF_val : F (x, ζ) = b z := by
      unfold F e1QuotientPullback
      have hx_eq : e1AlphaFree false x = 0 := e1p_alphaFree_section_self false z
      have hH_eq : H false (x, ζ) = z := ((hData.2.2.2.2.2.1 false).2.2.1 z (hbox_U false hzV)).2.2.2
      rw [hx_eq, hH_eq, (hPFN.2.2.1 z (hbox_U false hzV)).2, one_mul]
    have hlam6 : ζ ^ (-6 : ℤ) * e1ParallelFactor6 g E Γ true ![z 0, z 1] w =
        e1QuotientLineTrans g E φ Γ z ^ 6 := by
      unfold e1QuotientLineTrans e1ParallelFactor6
      change ζ ^ (-6 : ℤ) * (e1ParallelFactor1 g E Γ true ![z 0, z 1] w) ^ (6 : ℕ) =
        (ζ⁻¹ * e1ParallelFactor1 g E Γ true ![z 0, z 1] w) ^ (6 : ℕ)
      rw [mul_pow, inv_pow, show ζ ^ (-6 : ℤ) = (ζ ^ (6 : ℕ))⁻¹ by
        rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]]
    rw [hF_val, hconstS] at hsplit
    unfold e1CoboundaryCochain
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hlam6]
    change b z = ζ ^ (-6 : ℤ) * e1ParallelFactor6 g E Γ true ![z 0, z 1] w *
        e1LaurentSouth F (e1AlphaSection true w) - e1LaurentNorth F (x, ζ)
    linear_combination hsplit
  · intro r_sub hrsub_pos hrsub_le M hM hb_le a z hzV
    set x := (e1AlphaSection a z).1
    have hx_norm : ‖x‖ < r_sub := by
      rw [pi_norm_lt_iff hrsub_pos]
      intro idx; rcases idx with ⟨A, A'⟩
      cases a <;> fin_cases A <;> fin_cases A' <;>
        simp [x, e1AlphaSection, e1AlphaMkPoint, hzV.1, hzV.2.1, hrsub_pos]
    have hx_sub : x ∈ closedBall (0 : Point) r_sub := mem_closedBall_zero_iff.mpr (le_of_lt hx_norm)
    have hx_δ' : x ∈ closedBall (0 : Point) δ' := closedBall_subset_closedBall hrsub_le hx_sub
    have hF_le : ∀ w ∈ K_ann, ‖F (x, w)‖ ≤ Ct * M := by
      intro w hw
      have hmem : (x, w) ∈ K_pb := ⟨hx_δ', hw⟩
      have ht : ‖e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, w))‖ ≤ Ct :=
        (hCt0 (x, w) hmem).trans (le_max_right 1 Ct0)
      have hb_w : ‖b (H false (x, w))‖ ≤ M := hb_le x hx_sub w hw.2 (mem_closedBall_zero_iff.mp hw.1)
      unfold F e1QuotientPullback
      rw [norm_mul]
      exact mul_le_mul ht hb_w (norm_nonneg _) (le_of_lt hCt_pos)
    have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    unfold e1CoboundaryCochain
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, e1LaurentNorth]
      rw [norm_mul, norm_neg, h2pi_norm]
      have hbound : ∀ w ∈ sphere (0 : ℂ) (6 / 5 : ℝ),
          ‖(w - z 2)⁻¹ * F (x, w)‖ ≤ 10 * (Ct * M) := by
        intro w hw
        have hw1 : ‖w‖ = 6 / 5 := mem_sphere_zero_iff_norm.mp hw
        have hw_K : w ∈ K_ann := ⟨mem_closedBall_zero_iff.mpr (by linarith), show (5 / 6 : ℝ) ≤ ‖w‖ by linarith⟩
        have hsub_ge : (1 / 10 : ℝ) ≤ ‖w - z 2‖ := by
          have htri := norm_sub_norm_le w (z 2)
          linarith [hzV.2.2]
        have hinv_le : ‖(w - z 2)⁻¹‖ ≤ 10 := by
          rw [norm_inv]
          have hle := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 10) hsub_ge
          linarith
        rw [norm_mul]
        exact mul_le_mul hinv_le (hF_le w hw_K) (norm_nonneg _) (by norm_num)
      have hint := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num : (0 : ℝ) ≤ 6 / 5) hbound
      change (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (6 / 5 : ℝ)), (w - z 2)⁻¹ * F (x, w)‖ ≤ 12 * Ct * M
      calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (6 / 5 : ℝ)), (w - z 2)⁻¹ * F (x, w)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (6 / 5 : ℝ) * (10 * (Ct * M))) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 12 * Ct * M := by
            have hpi_cancel : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi_ne
            linear_combination (6 / 5 * 10 * Ct * M) * hpi_cancel
    · simp only [↓reduceIte, e1LaurentSouth]
      rw [norm_mul, h2pi_norm]
      have hbound : ∀ w ∈ sphere (0 : ℂ) (5 / 6 : ℝ),
          ‖w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * F (x, w)‖ ≤ 12 * (Ct * M) := by
        intro w hw
        have hw1 : ‖w‖ = 5 / 6 := mem_sphere_zero_iff_norm.mp hw
        have hw_K : w ∈ K_ann := ⟨mem_closedBall_zero_iff.mpr (by linarith), show (5 / 6 : ℝ) ≤ ‖w‖ by linarith⟩
        have hsub_ge : (1 / 12 : ℝ) ≤ ‖1 - z 2 * w‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (z 2 * w)
          rw [norm_one, norm_mul, hw1] at htri
          linarith [hzV.2.2]
        have hinv_le : ‖(1 - z 2 * w)⁻¹‖ ≤ 12 := by
          rw [norm_inv]
          have hle := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 12) hsub_ge
          linarith
        have hpow_le : ‖w ^ (5 : ℕ)‖ ≤ 1 := by
          rw [norm_pow, hw1]; norm_num
        rw [norm_mul, norm_mul]
        have h1 : ‖w ^ (5 : ℕ)‖ * ‖(1 - z 2 * w)⁻¹‖ ≤ 1 * 12 :=
          mul_le_mul hpow_le hinv_le (norm_nonneg _) zero_le_one
        exact mul_le_mul (by linarith) (hF_le w hw_K) (norm_nonneg _) (by norm_num)
      have hint := circleIntegral.norm_integral_le_of_norm_le_const (by norm_num : (0 : ℝ) ≤ 5 / 6) hbound
      change (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (5 / 6 : ℝ)), w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * F (x, w)‖ ≤ 12 * Ct * M
      calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, (5 / 6 : ℝ)), w ^ (5 : ℕ) * (1 - z 2 * w)⁻¹ * F (x, w)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (5 / 6 : ℝ) * (12 * (Ct * M))) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 10 * (Ct * M) := by
            have hpi_cancel : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi_ne
            linear_combination (5 / 6 * 12 * Ct * M) * hpi_cancel
        _ ≤ 12 * Ct * M := by nlinarith [mul_nonneg (le_of_lt hCt_pos) hM]

/-! ### Section 7: Shrinking lemma, Cauchy derivative bound, Clause (5b) left-inverse with uniform bounds, `OrdinaryClassEquiv`, and final theorem -/

private theorem e1p_path_stays_in_ball {γ γ' : ℝ → Point} {B : ℝ}
    (hB : 0 < B)
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hcont' : ContinuousOn γ' (Icc (0 : ℝ) 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (h0 : ‖γ 0‖ < B / 2)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ B → ‖γ' t‖ < B / 2) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ < B := by
  by_contra h
  push Not at h
  set S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | B ≤ ‖γ s‖}
  have hS_ne : S.Nonempty := h
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro s hs
    have hsIcc : s ∈ Icc (0 : ℝ) 1 :=
      isClosed_Icc.closure_subset (closure_mono (fun _ ht => ht.1) hs)
    refine ⟨hsIcc, ?_⟩
    have hlim : Filter.Tendsto (fun t => ‖γ t‖) (𝓝[S] s) (𝓝 ‖γ s‖) :=
      (hcont.norm s hsIcc).mono_left (nhdsWithin_mono s (fun _ ht => ht.1))
    have : (𝓝[S] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs
    exact ge_of_tendsto hlim
      (Filter.Eventually.filter_mono (inf_le_right : 𝓝[S] s ≤ Filter.principal S)
        (Filter.eventually_principal.mpr (fun _ ht => ht.2)))
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun _ ht => ht.1)
  obtain ⟨s₀, hs₀S, hs₀_min⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
  have hs₀_pos : 0 < s₀ := by
    rcases eq_or_lt_of_le hs₀S.1.1 with h0eq | hlt
    · exfalso; rw [← h0eq] at hs₀S; linarith [hs₀S.2]
    · exact hlt
  have hleft : ∀ t ∈ Ioo (0 : ℝ) s₀, ‖γ t‖ ≤ B := by
    intro t ht
    by_contra hgt
    push Not at hgt
    have htS : t ∈ S := ⟨⟨le_of_lt ht.1, (le_of_lt ht.2).trans hs₀S.1.2⟩, le_of_lt hgt⟩
    have hle : s₀ ≤ t := hs₀_min htS
    linarith [ht.2]
  have hs₀_le_B : ‖γ s₀‖ ≤ B := by
    have hmem_cl : s₀ ∈ closure (Ioo (0 : ℝ) s₀) := by
      rw [closure_Ioo (ne_of_lt hs₀_pos)]
      exact right_mem_Icc.mpr (le_of_lt hs₀_pos)
    have : (𝓝[Ioo (0 : ℝ) s₀] s₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    have hlim : Filter.Tendsto (fun t => ‖γ t‖) (𝓝[Ioo (0 : ℝ) s₀] s₀) (𝓝 ‖γ s₀‖) :=
      (hcont.norm s₀ hs₀S.1).mono_left
        (nhdsWithin_mono s₀ (fun t ht => ⟨le_of_lt ht.1, (le_of_lt ht.2).trans hs₀S.1.2⟩))
    exact le_of_tendsto hlim
      (Filter.Eventually.filter_mono
        (inf_le_right : 𝓝[Ioo (0 : ℝ) s₀] s₀ ≤ Filter.principal (Ioo (0 : ℝ) s₀))
        (Filter.eventually_principal.mpr hleft))
  have hle_on : ∀ t ∈ Icc (0 : ℝ) s₀, ‖γ t‖ ≤ B := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith
    · rcases eq_or_lt_of_le ht.2 with rfl | hts
      · exact hs₀_le_B
      · exact hleft t ⟨ht0, hts⟩
  have hint_eq : ∫ t in (0 : ℝ)..s₀, γ' t = γ s₀ - γ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro t ht
      rw [Set.uIcc_of_le (le_of_lt hs₀_pos)] at ht
      exact hderiv t ⟨ht.1, ht.2.trans hs₀S.1.2⟩
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (le_of_lt hs₀_pos)]
      exact hcont'.mono (fun t ht => ⟨ht.1, ht.2.trans hs₀S.1.2⟩)
  have hnorm_diff : ‖γ s₀ - γ 0‖ ≤ B / 2 := by
    rw [← hint_eq]
    have hb : ∀ t ∈ Set.uIoc (0 : ℝ) s₀, ‖γ' t‖ ≤ B / 2 := by
      intro t ht
      rw [Set.uIoc_of_le (le_of_lt hs₀_pos)] at ht
      have ht' : t ∈ Icc (0 : ℝ) s₀ := ⟨le_of_lt ht.1, ht.2⟩
      exact le_of_lt (hbound t ⟨ht'.1, ht'.2.trans hs₀S.1.2⟩ (hle_on t ht'))
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hs₀_pos] at h1
    have h2 : B / 2 * s₀ ≤ B / 2 * 1 := mul_le_mul_of_nonneg_left hs₀S.1.2 (by linarith)
    linarith
  have htri : ‖γ s₀‖ ≤ ‖γ s₀ - γ 0‖ + ‖γ 0‖ := by
    have heq : γ s₀ = (γ s₀ - γ 0) + γ 0 := by abel
    conv_lhs => rw [heq]
    exact norm_add_le _ _
  linarith [hs₀S.2]

private theorem e1p_shrink_shortLeafData
    {g : MetricField} {E : Point → Matrix Index Index ℂ} {R₀ r ε : ℝ}
    {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ) :
    ∃ (r₁ ε₁ : ℝ) (U' : Bool → Set (Fin 3 → ℂ)) (O' : Bool → Bool → Set (Fin 3 → ℂ)),
      (∀ a, U' a ⊆ U a) ∧ (∀ a b, O' a b ⊆ O a b) ∧
      (∀ z ∈ O false true, z ∈ U' false → φ false true z ∈ U' true → z ∈ O' false true) ∧
      IsE2ShortLeafData g E (ε / 2) r₁ ε₁ U' O' φ H Γ := by
  have hAtlas := hData.2.2.2.2.1
  have hε_pos : 0 < ε := hData.2.1
  have hεr : ε < r := hData.2.2.1
  have h2rR0 : 2 * r < R₀ := hData.2.2.2.1
  set K_E : Set (Point × ℂ) := closedBall (0 : Point) (ε / 4) ×ˢ closedBall (0 : ℂ) 2
  have hK_E_comp : IsCompact K_E :=
    (isCompact_closedBall (0 : Point) (ε / 4)).prod (isCompact_closedBall (0 : ℂ) 2)
  have hK_E_sub : K_E ⊆ ball (0 : Point) R₀ ×ˢ ball (0 : ℂ) 4 := fun q hq =>
    ⟨mem_ball_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hq.1; linarith),
     mem_ball_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hq.2; linarith)⟩
  have hE_cont : ContinuousOn (fun q : Point × ℂ =>
      ∑ a : Bool, ∑ A : SpinIndex, ‖(e1AlphaFieldNorm g E a A q).1‖) K_E := by
    refine continuousOn_finsetSum _ (fun a _ => continuousOn_finsetSum _ (fun A _ => ?_))
    intro q hq
    have hq' := hK_E_sub hq
    have hc := e1p_contAt_comp ((hData.1.2 a q hq'.1 hq'.2).2.1 A).1.continuousAt
      continuous_fst.continuousAt
    exact hc.norm.continuousWithinAt
  obtain ⟨ME0, hME0⟩ := hK_E_comp.exists_bound_of_continuousOn hE_cont
  set M_E := max 1 ME0
  have hME_pos : 0 < M_E := lt_of_lt_of_le one_pos (le_max_left 1 ME0)
  have hME_le : ∀ a A, ∀ q ∈ K_E, ‖(e1AlphaFieldNorm g E a A q).1‖ ≤ M_E := by
    intro a A q hq
    have h1 : ‖(e1AlphaFieldNorm g E a A q).1‖ ≤
        ∑ a' : Bool, ∑ A' : SpinIndex, ‖(e1AlphaFieldNorm g E a' A' q).1‖ := by
      have s1 := Finset.single_le_sum (f := fun A' => ‖(e1AlphaFieldNorm g E a A' q).1‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ A)
      have s2 := Finset.single_le_sum (f := fun a' => ∑ A' : SpinIndex, ‖(e1AlphaFieldNorm g E a' A' q).1‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ a)
      exact s1.trans s2
    have hnn : 0 ≤ ∑ a' : Bool, ∑ A' : SpinIndex, ‖(e1AlphaFieldNorm g E a' A' q).1‖ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    have h2 := hME0 q hq
    rw [Real.norm_of_nonneg hnn] at h2
    exact h1.trans (h2.trans (le_max_right 1 ME0))
  set r₁ := min (ε / 8) (ε / (32 * M_E))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hr₁_ε8 : r₁ ≤ ε / 8 := min_le_left _ _
  have hr₁_M : r₁ ≤ ε / (32 * M_E) := min_le_right _ _
  have hr₁_r : r₁ < r := by linarith
  have h2r₁_ε2 : 2 * r₁ < ε / 2 := by linarith
  set ε₁ := min (r₁ / 4) (r₁ / (16 * M_E))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁_r4 : ε₁ ≤ r₁ / 4 := min_le_left _ _
  have hε₁_M : ε₁ ≤ r₁ / (16 * M_E) := min_le_right _ _
  have hε₁_r₁ : ε₁ < r₁ := by linarith
  have hε₁_ε : ε₁ < ε := by linarith
  set U' : Bool → Set (Fin 3 → ℂ) := fun a =>
    {z ∈ U a | (e1AlphaSection a z).1 ∈ ball (0 : Point) r₁}
  set O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
    if a = b then U' a else {z ∈ O a b | z ∈ U' a ∧ φ a b z ∈ U' b}
  have hmemO' : ∀ z, z ∈ O false true → z ∈ U' false → φ false true z ∈ U' true →
      z ∈ O' false true := fun z h1 h2 h3 => by
    simp only [O', Bool.false_eq_true, ↓reduceIte]
    exact ⟨h1, h2, h3⟩
  have hU'_open : ∀ a, IsOpen (U' a) := fun a => by
    have hsec_c : Continuous (fun z : Fin 3 → ℂ => (e1AlphaSection a z).1) :=
      continuous_pi (fun idx => by
        rcases idx with ⟨A, A'⟩
        cases a <;> fin_cases A <;> fin_cases A' <;>
          first | exact continuous_apply _ | exact continuous_const)
    exact (hAtlas.1 a).inter (isOpen_ball.preimage hsec_c)
  have hU'_sub : ∀ a, U' a ⊆ U a := fun a _ hz => hz.1
  have hO'_sub : ∀ a b, O' a b ⊆ O a b := by
    intro a b z hz
    by_cases hab : a = b
    · subst hab
      simp only [O', ↓reduceIte] at hz
      rw [(hAtlas.2.2.1 a).1]
      exact hz.1
    · simp only [O', hab, ↓reduceIte] at hz
      exact hz.1
  have hO'_open : ∀ a b, IsOpen (O' a b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp only [O', ↓reduceIte]; exact hU'_open a
    · simp only [O', hab, ↓reduceIte]
      have hpre : IsOpen {z : Fin 3 → ℂ | z ∈ O a b ∧ φ a b z ∈ U' b} :=
        (hAtlas.2.2.2.1 a b).continuousOn.isOpen_inter_preimage (hAtlas.2.1 a b).1 (hU'_open b)
      have heq : {z ∈ O a b | z ∈ U' a ∧ φ a b z ∈ U' b} =
          U' a ∩ {z | z ∈ O a b ∧ φ a b z ∈ U' b} := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
      rw [heq]; exact (hU'_open a).inter hpre
  have hAtlas' : IsHoloAtlas 3 U' O' φ := by
    refine ⟨hU'_open, fun i j => ⟨hO'_open i j, ?_⟩, fun i => ?_, fun i j => ?_,
      fun i j => ?_, fun i j x hx => ?_, fun i j l x hx hxj => ?_, fun i j x hx y hy hseq => ?_⟩
    · intro z hz
      by_cases hij : i = j
      · subst hij; simpa only [O', ↓reduceIte] using hz
      · simp only [O', hij, ↓reduceIte] at hz; exact hz.2.1
    · refine ⟨by simp [O'], fun x hx => (hAtlas.2.2.1 i).2 x (hU'_sub i hx)⟩
    · exact (hAtlas.2.2.2.1 i j).mono (hO'_sub i j)
    · intro x hx
      by_cases hij : i = j
      · subst hij
        simp only [O', ↓reduceIte] at hx ⊢
        rwa [(hAtlas.2.2.1 i).2 x (hU'_sub i hx)]
      · have hji : j ≠ i := Ne.symm hij
        simp only [O', hij, hji, ↓reduceIte] at hx ⊢
        refine ⟨hAtlas.2.2.2.2.1 i j hx.1, hx.2.2, ?_⟩
        rw [hAtlas.2.2.2.2.2.1 i j x hx.1]
        exact hx.2.1
    · exact hAtlas.2.2.2.2.2.1 i j x (hO'_sub i j hx)
    · have h1 := hAtlas.2.2.2.2.2.2.1 i j l x (hO'_sub i j hx) (hO'_sub j l hxj)
      refine ⟨?_, h1.2⟩
      by_cases hil : i = l
      · subst hil
        simp only [O', ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simpa only [O', ↓reduceIte] using hx
        · simp only [O', hij, ↓reduceIte] at hx; exact hx.2.1
      · simp only [O', hil, ↓reduceIte]
        have hxU : x ∈ U' i := by
          by_cases hij : i = j
          · subst hij; simpa only [O', ↓reduceIte] using hx
          · simp only [O', hij, ↓reduceIte] at hx; exact hx.2.1
        have hφl : φ j l (φ i j x) ∈ U' l := by
          by_cases hjl : j = l
          · subst hjl
            simp only [O', ↓reduceIte] at hxj
            rwa [(hAtlas.2.2.1 j).2 _ (hU'_sub j hxj)]
          · simp only [O', hjl, ↓reduceIte] at hxj; exact hxj.2.2
        exact ⟨h1.1, hxU, by rw [← h1.2]; exact hφl⟩
    · obtain ⟨s, hs_mem, hs_x, hs_y⟩ := hseq
      have h1 := hAtlas.2.2.2.2.2.2.2 i j x (hU'_sub i hx) y (hU'_sub j hy)
        ⟨s, fun m => hO'_sub i j (hs_mem m), hs_x, hs_y⟩
      refine ⟨?_, h1.2⟩
      by_cases hij : i = j
      · subst hij; simpa only [O', ↓reduceIte] using hx
      · simp only [O', hij, ↓reduceIte]
        exact ⟨h1.1, hx, by rw [h1.2]; exact hy⟩
  have hfwd : ∀ (a : Bool) (z : Fin 3 → ℂ), z ∈ U' a →
      ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₁), (Γ a lam z).1 ∈ ball (0 : Point) (ε / 2) := by
    intro a z hz lam hlam
    have hlam2r : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := ball_subset_ball (by linarith) hlam
    have hΓ_an := (hData.2.2.2.2.2.1 a).1
    have hΓ_prop := (hData.2.2.2.2.2.1 a).2.2.2.1
    set γ : ℝ → Point := fun s => (Γ a ((s : ℂ) • lam) z).1
    set γ' : ℝ → Point := fun s =>
      lam 0 • (e1AlphaFieldNorm g E a 0 (Γ a ((s : ℂ) • lam) z)).1 +
      lam 1 • (e1AlphaFieldNorm g E a 1 (Γ a ((s : ℂ) • lam) z)).1
    have hpath_c : Continuous (fun s : ℝ => ((s : ℂ) • lam, z)) :=
      (Complex.continuous_ofReal.smul continuous_const).prodMk continuous_const
    have hΓ_c : ContinuousOn (fun s : ℝ => Γ a ((s : ℂ) • lam) z) (Icc (0 : ℝ) 1) :=
      hΓ_an.continuousOn.comp hpath_c.continuousOn (fun s hs => ⟨e1p_smul_mem_ball hlam2r hs, hz.1⟩)
    have hcont : ContinuousOn γ (Icc (0 : ℝ) 1) := continuous_fst.comp_continuousOn hΓ_c
    have hcont' : ContinuousOn γ' (Icc (0 : ℝ) 1) := by
      have hterm : ∀ A : SpinIndex, ContinuousOn
          (fun s : ℝ => (e1AlphaFieldNorm g E a A (Γ a ((s : ℂ) • lam) z)).1) (Icc (0 : ℝ) 1) := by
        intro A s hs
        have hmem := hΓ_prop z hz.1 ((s : ℂ) • lam) (e1p_smul_mem_ball hlam2r hs)
        have h4 : (Γ a ((s : ℂ) • lam) z).2 ∈ ball (0 : ℂ) 4 :=
          ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.2.1
        have hc := e1p_contAt_comp
          ((hData.1.2 a (Γ a ((s : ℂ) • lam) z) hmem.1 h4).2.1 A).1.continuousAt
          continuous_fst.continuousAt
        exact e1p_contWithinAt_comp (hΓ_c s hs) hc
      intro s hs
      exact ((continuousWithinAt_const (b := lam 0)).smul (hterm 0 s hs)).add
        ((continuousWithinAt_const (b := lam 1)).smul (hterm 1 s hs))
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := e1p_hasDerivAt_ofReal t
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • lam) lam t := by
        simpa only [one_smul] using h1.smul_const lam
      have h3' := ((hΓ_prop z hz.1 _ (e1p_smul_mem_ball hlam2r ht)).2.2.2.restrictScalars ℝ).comp_hasDerivAt t h2
      have h3 : HasDerivAt (fun s : ℝ => Γ a ((s : ℂ) • lam) z)
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 0 (Γ a ((t : ℂ) • lam) z)) +
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 1 (Γ a ((t : ℂ) • lam) z))) lam) t := h3'
      have h4' := ((ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h3
      have hval : ((ContinuousLinearMap.fst ℂ Point ℂ).restrictScalars ℝ)
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 0 (Γ a ((t : ℂ) • lam) z)) +
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 1 (Γ a ((t : ℂ) • lam) z))) lam) = γ' t := rfl
      rw [hval] at h4'
      exact h4'
    have h0 : ‖γ 0‖ < (ε / 4) / 2 := by
      have hΓ0 : Γ a 0 z = e1AlphaSection a z := ((hData.2.2.2.2.2.1 a).2.2.1 z hz.1).1
      change ‖(Γ a (((0 : ℝ) : ℂ) • lam) z).1‖ < _
      rw [Complex.ofReal_zero, zero_smul, hΓ0]
      have h1 : ‖(e1AlphaSection a z).1‖ < r₁ := mem_ball_zero_iff.mp hz.2
      linarith
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ ε / 4 → ‖γ' t‖ < (ε / 4) / 2 := by
      intro t ht hγt
      have h2 := mem_ball_zero_iff.mp (hΓ_prop z hz.1 _ (e1p_smul_mem_ball hlam2r ht)).2.1
      have hqK : Γ a ((t : ℂ) • lam) z ∈ K_E :=
        ⟨mem_closedBall_zero_iff.mpr hγt, mem_closedBall_zero_iff.mpr (le_of_lt h2)⟩
      have h0le : ‖lam 0 • (e1AlphaFieldNorm g E a 0 (Γ a ((t : ℂ) • lam) z)).1‖ ≤ ‖lam‖ * M_E := by
        rw [norm_smul]
        exact mul_le_mul (e1p_norm_fin2_le lam 0) (hME_le a 0 _ hqK) (norm_nonneg _) (norm_nonneg _)
      have h1le : ‖lam 1 • (e1AlphaFieldNorm g E a 1 (Γ a ((t : ℂ) • lam) z)).1‖ ≤ ‖lam‖ * M_E := by
        rw [norm_smul]
        exact mul_le_mul (e1p_norm_fin2_le lam 1) (hME_le a 1 _ hqK) (norm_nonneg _) (norm_nonneg _)
      have hlam_lt : ‖lam‖ < 2 * r₁ := mem_ball_zero_iff.mp hlam
      have hprod_lt : 2 * ‖lam‖ * M_E < 4 * r₁ * M_E := by nlinarith
      have h4rM : 4 * r₁ * M_E ≤ ε / 8 := by
        have h := mul_le_mul_of_nonneg_right hr₁_M (by positivity : (0 : ℝ) ≤ 4 * M_E)
        have hME_ne : M_E ≠ 0 := ne_of_gt hME_pos
        have heq : ε / (32 * M_E) * (4 * M_E) = ε / 8 := by
          rw [div_mul_eq_mul_div, show (32 * M_E : ℝ) = 8 * (4 * M_E) by ring,
            mul_div_mul_right _ _ (mul_ne_zero (by norm_num) hME_ne)]
        linarith
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hstay := e1p_path_stays_in_ball (by positivity : (0 : ℝ) < ε / 4) hcont hcont' hderiv h0 hbound
      1 (right_mem_Icc.mpr zero_le_one)
    simp only [γ, Complex.ofReal_one, one_smul] at hstay
    exact mem_ball_zero_iff.mpr (by linarith)
  have hbwd : ∀ (a : Bool) (x : Point), x ∈ ball (0 : Point) ε₁ →
      ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ),
        ∀ s ∈ Icc (0 : ℝ) 1,
          (Γ a ((s : ℂ) • e1AlphaFree a x) (H a (x, ζ))).1 ∈ ball (0 : Point) r₁ := by
    intro a x hx ζ hζ
    have hxε : x ∈ ball (0 : Point) ε := ball_subset_ball (le_of_lt hε₁_ε) hx
    have hxr : x ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hεr) hxε
    have hζ2 : ζ ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num : (4 / 3 : ℝ) ≤ 2) hζ
    have hHU : H a (x, ζ) ∈ U a := (hData.2.2.2.2.2.2.2.2.1 a x hxε ζ hζ).1
    have hfree2r : e1AlphaFree a x ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      ((hData.2.2.2.2.2.1 a).2.2.2.2.2 (x, ζ) ⟨hxr, hζ2⟩ hHU).1
    have hΓ1 : Γ a (e1AlphaFree a x) (H a (x, ζ)) = (x, ζ) :=
      ((hData.2.2.2.2.2.1 a).2.2.2.2.2 (x, ζ) ⟨hxr, hζ2⟩ hHU).2
    have hΓ_an := (hData.2.2.2.2.2.1 a).1
    have hΓ_prop := (hData.2.2.2.2.2.1 a).2.2.2.1
    set lam := e1AlphaFree a x
    set z := H a (x, ζ)
    set γ : ℝ → Point := fun t => (Γ a (((1 - t : ℝ) : ℂ) • lam) z).1
    set γ' : ℝ → Point := fun t =>
      -(lam 0 • (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1 +
        lam 1 • (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1)
    have hsub_mem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hpath_c : Continuous (fun t : ℝ => (((1 - t : ℝ) : ℂ) • lam, z)) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
        continuous_const).prodMk continuous_const
    have hΓ_c : ContinuousOn (fun t : ℝ => Γ a (((1 - t : ℝ) : ℂ) • lam) z) (Icc (0 : ℝ) 1) :=
      hΓ_an.continuousOn.comp hpath_c.continuousOn
        (fun t ht => ⟨e1p_smul_mem_ball hfree2r (hsub_mem t ht), hHU⟩)
    have hcont : ContinuousOn γ (Icc (0 : ℝ) 1) := continuous_fst.comp_continuousOn hΓ_c
    have hcont' : ContinuousOn γ' (Icc (0 : ℝ) 1) := by
      have hterm : ∀ A : SpinIndex, ContinuousOn
          (fun t : ℝ => (e1AlphaFieldNorm g E a A (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1) (Icc (0 : ℝ) 1) := by
        intro A t ht
        have hmem := hΓ_prop z hHU (((1 - t : ℝ) : ℂ) • lam) (e1p_smul_mem_ball hfree2r (hsub_mem t ht))
        have h4 : (Γ a (((1 - t : ℝ) : ℂ) • lam) z).2 ∈ ball (0 : ℂ) 4 :=
          ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hmem.2.1
        have hc := e1p_contAt_comp
          ((hData.1.2 a (Γ a (((1 - t : ℝ) : ℂ) • lam) z) hmem.1 h4).2.1 A).1.continuousAt
          continuous_fst.continuousAt
        exact e1p_contWithinAt_comp (hΓ_c t ht) hc
      intro t ht
      exact (((continuousWithinAt_const (b := lam 0)).smul (hterm 0 t ht)).add
        ((continuousWithinAt_const (b := lam 1)).smul (hterm 1 t ht))).neg
    have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
      intro t ht
      have h1c : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t :=
        e1p_hasDerivAt_ofReal_one_sub t
      have h2 : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ) • lam) (-lam) t := by
        simpa only [neg_one_smul] using h1c.smul_const lam
      have h3' := ((hΓ_prop z hHU _ (e1p_smul_mem_ball hfree2r (hsub_mem t ht))).2.2.2.restrictScalars ℝ).comp_hasDerivAt t h2
      have h3 : HasDerivAt (fun s : ℝ => Γ a (((1 - s : ℝ) : ℂ) • lam) z)
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)) +
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z))) (-lam)) t := h3'
      have h4' := ((ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h3
      have hval : ((ContinuousLinearMap.fst ℂ Point ℂ).restrictScalars ℝ)
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)) +
            (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
              (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z))) (-lam)) = γ' t := by
        change (-(lam 0)) • (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1 +
            (-(lam 1)) • (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1 = γ' t
        simp only [γ', neg_smul]
        abel
      rw [hval] at h4'
      exact h4'
    have h0 : ‖γ 0‖ < (r₁ / 2) / 2 := by
      change ‖(Γ a (((1 - (0 : ℝ) : ℝ) : ℂ) • lam) z).1‖ < _
      rw [sub_zero, Complex.ofReal_one, one_smul, hΓ1]
      have h1 : ‖x‖ < ε₁ := mem_ball_zero_iff.mp hx
      linarith
    have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ r₁ / 2 → ‖γ' t‖ < (r₁ / 2) / 2 := by
      intro t ht hγt
      have h2 := mem_ball_zero_iff.mp (hΓ_prop z hHU _ (e1p_smul_mem_ball hfree2r (hsub_mem t ht))).2.1
      have hqK : Γ a (((1 - t : ℝ) : ℂ) • lam) z ∈ K_E :=
        ⟨mem_closedBall_zero_iff.mpr (by change ‖γ t‖ ≤ ε / 4; linarith),
         mem_closedBall_zero_iff.mpr (le_of_lt h2)⟩
      have hlam_lt : ‖lam‖ < ε₁ := (e1p_alphaFree_norm_le a x).trans_lt (mem_ball_zero_iff.mp hx)
      have h0le : ‖lam 0 • (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1‖ ≤ ‖lam‖ * M_E := by
        rw [norm_smul]
        exact mul_le_mul (e1p_norm_fin2_le lam 0) (hME_le a 0 _ hqK) (norm_nonneg _) (norm_nonneg _)
      have h1le : ‖lam 1 • (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1‖ ≤ ‖lam‖ * M_E := by
        rw [norm_smul]
        exact mul_le_mul (e1p_norm_fin2_le lam 1) (hME_le a 1 _ hqK) (norm_nonneg _) (norm_nonneg _)
      have h2εM : 2 * ε₁ * M_E ≤ r₁ / 4 := by
        have h := mul_le_mul_of_nonneg_right hε₁_M (by positivity : (0 : ℝ) ≤ 2 * M_E)
        have hME_ne : M_E ≠ 0 := ne_of_gt hME_pos
        have heq : r₁ / (16 * M_E) * (2 * M_E) = r₁ / 8 := by
          rw [div_mul_eq_mul_div, show (16 * M_E : ℝ) = 8 * (2 * M_E) by ring,
            mul_div_mul_right _ _ (mul_ne_zero (by norm_num) hME_ne)]
        linarith
      have hprod_lt : 2 * ‖lam‖ * M_E < 2 * ε₁ * M_E := by nlinarith
      rw [show ‖γ' t‖ = ‖lam 0 • (e1AlphaFieldNorm g E a 0 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1 +
          lam 1 • (e1AlphaFieldNorm g E a 1 (Γ a (((1 - t : ℝ) : ℂ) • lam) z)).1‖ from norm_neg _]
      exact (norm_add_le _ _).trans_lt (by linarith)
    intro s hs
    have hstay := e1p_path_stays_in_ball (by positivity : (0 : ℝ) < r₁ / 2) hcont hcont' hderiv h0 hbound
      (1 - s) (hsub_mem s hs)
    simp only [γ, lam, z, sub_sub_cancel] at hstay
    exact mem_ball_zero_iff.mpr (by linarith)
  have hH_in_U' : ∀ (a : Bool) (x : Point), x ∈ ball (0 : Point) ε₁ →
      ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ), H a (x, ζ) ∈ U' a := by
    intro a x hx ζ hζ
    have hxε : x ∈ ball (0 : Point) ε := ball_subset_ball (le_of_lt hε₁_ε) hx
    have hHU : H a (x, ζ) ∈ U a := (hData.2.2.2.2.2.2.2.2.1 a x hxε ζ hζ).1
    have h0 := hbwd a x hx ζ hζ 0 (left_mem_Icc.mpr zero_le_one)
    rw [Complex.ofReal_zero, zero_smul, ((hData.2.2.2.2.2.1 a).2.2.1 _ hHU).1] at h0
    exact ⟨hHU, h0⟩
  refine ⟨r₁, ε₁, U', O', hU'_sub, hO'_sub, hmemO', ?_⟩
  refine ⟨⟨by positivity, fun a p hp1 hp2 => hData.1.2 a p (ball_subset_ball (by linarith) hp1) hp2⟩,
    hε₁_pos, hε₁_r₁, h2r₁_ε2, hAtlas', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have ha := hData.2.2.2.2.2.1 a
    refine ⟨ha.1.mono (Set.prod_mono (ball_subset_ball (by linarith)) (hU'_sub a)),
      ha.2.1.mono (Set.prod_mono (ball_subset_ball (le_of_lt hr₁_r)) Subset.rfl),
      fun z hz => ⟨(ha.2.2.1 z hz.1).1, hz.2, (ha.2.2.1 z hz.1).2.2.1, (ha.2.2.1 z hz.1).2.2.2⟩,
      fun z hz lam hlam => ?_,
      fun p hp A => ha.2.2.2.2.1 p ⟨ball_subset_ball (le_of_lt hr₁_r) hp.1, hp.2⟩ A,
      fun p hp hHp => ?_⟩
    · have hm := ha.2.2.2.1 z hz.1 lam (ball_subset_ball (by linarith) hlam)
      exact ⟨hfwd a z hz lam hlam, hm.2.1, hm.2.2.1, hm.2.2.2⟩
    · have hfree : e1AlphaFree a p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r₁) := by
        rw [mem_ball_zero_iff]
        exact (e1p_alphaFree_norm_le a p.1).trans_lt ((mem_ball_zero_iff.mp hp.1).trans (by linarith))
      exact ⟨hfree, (ha.2.2.2.2.2 p ⟨ball_subset_ball (le_of_lt hr₁_r) hp.1, hp.2⟩ (hU'_sub a hHp)).2⟩
  · intro a z hz
    exact hData.2.2.2.2.2.2.1 a z (hO'_sub a (!a) hz)
  · intro x hx ζ hζ1 hζ2
    have hxε : x ∈ ball (0 : Point) ε := ball_subset_ball (le_of_lt hε₁_ε) hx
    have hov := hData.2.2.2.2.2.2.2.1 x hxε ζ hζ1 hζ2
    have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr hζ2
    have hζi_43 : ζ⁻¹ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by
      rw [mem_ball_zero_iff, norm_inv]
      have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ1
      simpa only [inv_inv] using hlt
    have hHN : H false (x, ζ) ∈ U' false := hH_in_U' false x hx ζ hζ_43
    have hHS : H true (x, ζ⁻¹) ∈ U' true := hH_in_U' true x hx ζ⁻¹ hζi_43
    refine ⟨hmemO' _ hov.1 hHN (by rw [← hov.2.1]; exact hHS), hov.2.1, fun s hs => ?_⟩
    have hseg := hov.2.2 s hs
    exact ⟨hbwd false x hx ζ hζ_43 s hs, hseg.2.1, hseg.2.2.1, hseg.2.2.2.1,
      hseg.2.2.2.2.1, hseg.2.2.2.2.2⟩
  · intro a x hx ζ hζ
    have hxε : x ∈ ball (0 : Point) ε := ball_subset_ball (le_of_lt hε₁_ε) hx
    refine ⟨hH_in_U' a x hx ζ hζ, fun s hs =>
      ⟨hbwd a x hx ζ hζ s hs, (hData.2.2.2.2.2.2.2.2.1 a x hxε ζ hζ).2 s hs |>.2⟩⟩
  · intro a ζ hζ
    have h0 := hData.2.2.2.2.2.2.2.2.2.1 a ζ hζ
    refine ⟨h0.1, h0.2, ?_⟩
    have hsec0 : (e1AlphaSection a ![0, 0, ζ]).1 = 0 := by
      funext idx; rcases idx with ⟨A, A'⟩; cases a <;> fin_cases A <;> fin_cases A' <;> rfl
    rw [hsec0]
    exact mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hr₁_pos)
  · intro ζ hζ1 hζ2
    have h0 := hData.2.2.2.2.2.2.2.2.2.2 ζ hζ1 hζ2
    have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr hζ2
    have hζi_43 : ζ⁻¹ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by
      rw [mem_ball_zero_iff, norm_inv]
      have hlt := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ1
      simpa only [inv_inv] using hlt
    have hsec0 : ∀ a : Bool, ∀ w : ℂ, (e1AlphaSection a ![0, 0, w]).1 = 0 := fun a w => by
      funext idx; rcases idx with ⟨A, A'⟩; cases a <;> fin_cases A <;> fin_cases A' <;> rfl
    refine ⟨hmemO' _ h0.1
      ⟨(hData.2.2.2.2.2.2.2.2.2.1 false ζ hζ_43).2,
        by rw [hsec0]; exact mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hr₁_pos)⟩
      (by rw [h0.2]; exact ⟨(hData.2.2.2.2.2.2.2.2.2.1 true ζ⁻¹ hζi_43).2,
        by rw [hsec0]; exact mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hr₁_pos)⟩), h0.2⟩

private theorem e1p_analyticAt_deriv {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) :
    AnalyticAt ℂ (deriv f) c := by
  have h1 : AnalyticAt ℂ (fun z => fderiv ℂ f z (1 : ℂ)) c :=
    e1p_analyticAt_comp hf.fderiv ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt (fderiv ℂ f c))
  refine h1.congr ?_
  filter_upwards [hf.eventually_analyticAt] with z hfz
  have h := hfz.differentiableAt.hasDerivAt.hasFDerivAt.fderiv
  rw [h]
  simp

private theorem e1p_dslope_analyticOnNhd
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {g : ℂ → ℂ} {r : ℝ} (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) r)) :
    AnalyticOnNhd ℂ (dslope g 0) (ball (0 : ℂ) r) := by
  have hg'_an : AnalyticOnNhd ℂ (deriv g) (ball (0 : ℂ) r) := fun z hz =>
    e1p_analyticAt_deriv (hg z hz)
  set F : ℂ → ℝ → ℂ := fun z s => deriv g ((s : ℂ) * z)
  have hmem : ∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * z ∈ ball (0 : ℂ) r := by
    intro z hz s hs
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    calc s * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < r := mem_ball_zero_iff.mp hz
  have hF_cont : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (ball (0 : ℂ) r ×ˢ Icc (0 : ℝ) 1) :=
    hg'_an.continuousOn.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst).continuousOn
      (fun p hp => hmem p.1 hp.1 p.2 hp.2)
  have hF_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z => F z s) (ball (0 : ℂ) r) :=
    fun s hs => hg'_an.differentiableOn.comp
      (differentiable_id.const_mul (s : ℂ)).differentiableOn (fun z hz => hmem z hz s hs)
  have hI_an : AnalyticOnNhd ℂ (fun z => ∫ s in (0 : ℝ)..1, F z s) (ball (0 : ℂ) r) :=
    hOsgood ℂ (ball (0 : ℂ) r) _ isOpen_ball
      (hIntFDeriv ℂ (ball (0 : ℂ) r) F 0 1 isOpen_ball zero_le_one hF_cont hF_diff).1
  have heq : ∀ z ∈ ball (0 : ℂ) r, (∫ s in (0 : ℝ)..1, F z s) = dslope g 0 z := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp only [dslope_same, F, mul_zero, intervalIntegral.integral_const, sub_zero, one_smul]
    · have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => g ((t : ℂ) * z)) (F z s * z) s := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z s := by
          simpa only [one_mul] using (e1p_hasDerivAt_ofReal s).mul_const z
        have hfd := ((hg _ (hmem z hz s hs)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1
        have hval : (ContinuousLinearMap.restrictScalars ℝ
            (ContinuousLinearMap.toSpanSingleton ℂ (deriv g ((s : ℂ) * z)))) z = F z s * z := by
          change z • deriv g ((s : ℂ) * z) = deriv g ((s : ℂ) * z) * z
          rw [smul_eq_mul, mul_comm]
        exact hfd.congr_deriv hval
      have hcont : ContinuousOn (fun s : ℝ => F z s * z) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hc : ContinuousOn (fun s : ℝ => F z s) (Icc (0 : ℝ) 1) :=
          hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hz, hs⟩)
        exact hc.mul continuousOn_const
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at hint
      rw [intervalIntegral.integral_mul_const] at hint
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, ← hint, mul_div_cancel_right₀ _ hz0]
  intro z hz
  exact (hI_an z hz).congr (Filter.Eventually.mono (isOpen_ball.mem_nhds hz) heq)

private theorem e1p_cauchy_deriv_zero_bound
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {h : ℂ → ℂ} {ρ₀ M₀ : ℝ} (hρ₀ : 0 < ρ₀) (_hM₀ : 0 ≤ M₀)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) ρ₀))
    (hbd : ∀ t ∈ ball (0 : ℂ) ρ₀, ‖h t‖ ≤ M₀) :
    ‖deriv h 0‖ ≤ (4 / ρ₀) * M₀ := by
  set s := ρ₀ / 2
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < ρ₀ := half_lt_self hρ₀
  set q := dslope h 0
  have hq_an : AnalyticOnNhd ℂ q (ball (0 : ℂ) ρ₀) := e1p_dslope_analyticOnNhd hIntFDeriv hOsgood hh
  have hq_diff0 : DifferentiableAt ℂ q 0 := (hq_an 0 (mem_ball_self hρ₀)).differentiableAt
  have hq_cont : ContinuousOn q (closedBall (0 : ℂ) s) :=
    hq_an.continuousOn.mono (closedBall_subset_ball hs_lt)
  have hr_cont : ContinuousOn (dslope q 0) (closedBall (0 : ℂ) s) :=
    (continuousOn_dslope (closedBall_mem_nhds 0 hs_pos)).2 ⟨hq_cont, hq_diff0⟩
  have hr_diff : ∀ z ∈ ball (0 : ℂ) s \ ({0} : Set ℂ), DifferentiableAt ℂ (dslope q 0) z := by
    intro z hz
    have hne : z ≠ 0 := Set.mem_singleton_iff.not.mp hz.2
    exact (differentiableAt_dslope_of_ne hne).2 (hq_an z (ball_subset_ball (le_of_lt hs_lt) hz.1)).differentiableAt
  have hzero : circleIntegral (dslope q 0) 0 s = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (le_of_lt hs_pos)
      (Set.countable_singleton 0) hr_cont hr_diff
  have hne_sph : ∀ z ∈ sphere (0 : ℂ) s, z ≠ 0 := by
    intro z hz h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith
  have hinv_cont : ContinuousOn (fun z : ℂ => z⁻¹) (sphere (0 : ℂ) s) :=
    continuousOn_id.inv₀ hne_sph
  have hq_sph : ContinuousOn q (sphere (0 : ℂ) s) :=
    hq_cont.mono Metric.sphere_subset_closedBall
  have hcongr : Set.EqOn (dslope q 0) (fun z : ℂ => z⁻¹ * q z - q 0 * z⁻¹) (sphere (0 : ℂ) s) := by
    intro z hz
    rw [dslope_of_ne q (hne_sph z hz), slope_def_field, sub_zero]
    ring
  have i1 : CircleIntegrable (fun z : ℂ => z⁻¹ * q z) 0 s :=
    (hinv_cont.mul hq_sph).circleIntegrable (le_of_lt hs_pos)
  have i2 : CircleIntegrable (fun z : ℂ => q 0 * z⁻¹) 0 s :=
    (continuousOn_const.mul hinv_cont).circleIntegrable (le_of_lt hs_pos)
  have hinv_int : circleIntegral (fun z : ℂ => z⁻¹) 0 s = 2 * Real.pi * Complex.I := by
    have h1 := circleIntegral.integral_sub_inv_of_mem_ball (w := (0 : ℂ)) (c := (0 : ℂ)) (mem_ball_self hs_pos)
    have h2 : Set.EqOn (fun z : ℂ => (z - 0)⁻¹) (fun z : ℂ => z⁻¹) (sphere (0 : ℂ) s) :=
      fun z _ => by simp
    rwa [circleIntegral.integral_congr (le_of_lt hs_pos) h2] at h1
  rw [circleIntegral.integral_congr (le_of_lt hs_pos) hcongr,
    circleIntegral.integral_sub i1 i2, circleIntegral.integral_const_mul, hinv_int] at hzero
  have hformula : q 0 * (2 * Real.pi * Complex.I) = circleIntegral (fun z : ℂ => z⁻¹ * q z) 0 s := by
    linear_combination -hzero
  have hsph_bd : ∀ z ∈ sphere (0 : ℂ) s, ‖z⁻¹ * q z‖ ≤ 2 * M₀ / s ^ 2 := by
    intro z hz
    have hzn : ‖z‖ = s := mem_sphere_zero_iff_norm.mp hz
    have hz0 : z ≠ 0 := hne_sph z hz
    have hz_ball : z ∈ ball (0 : ℂ) ρ₀ := mem_ball_zero_iff.mpr (by linarith)
    have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) ρ₀ := mem_ball_self hρ₀
    have hqz : q z = (h z - h 0) / z := by
      rw [show q = dslope h 0 from rfl, dslope_of_ne h hz0, slope_def_field, sub_zero]
    rw [hqz, norm_mul, norm_inv, norm_div, hzn]
    have hdiff : ‖h z - h 0‖ ≤ 2 * M₀ := by
      calc ‖h z - h 0‖ ≤ ‖h z‖ + ‖h 0‖ := norm_sub_le _ _
        _ ≤ M₀ + M₀ := add_le_add (hbd z hz_ball) (hbd 0 h0_ball)
        _ = 2 * M₀ := by ring
    have h1 : s⁻¹ * (‖h z - h 0‖ / s) ≤ s⁻¹ * (2 * M₀ / s) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff (le_of_lt hs_pos)) (by positivity)
    have h2 : s⁻¹ * (2 * M₀ / s) = 2 * M₀ / s ^ 2 := by ring
    linarith
  have hint := circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hs_pos) hsph_bd
  rw [← hformula, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)] at hint
  have hq0 : q 0 = deriv h 0 := dslope_same h 0
  rw [hq0] at hint
  have hpi2_pos : 0 < 2 * Real.pi := by positivity
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hρ_ne : ρ₀ ≠ 0 := ne_of_gt hρ₀
  have hrhs : 2 * Real.pi * s * (2 * M₀ / s ^ 2) = (4 / ρ₀) * M₀ * (2 * Real.pi) := by
    have hsq : s * (2 * M₀ / s ^ 2) = (4 / ρ₀) * M₀ := by
      have h1 : s ^ 2 = s * s := sq s
      rw [h1, show 2 * M₀ / (s * s) = (2 * M₀ / s) / s by rw [div_div]]
      have h2 : s * (2 * M₀ / s / s) = 2 * M₀ / s := by
        rw [mul_comm, div_mul_cancel₀ _ hs_ne]
      rw [h2]
      change 2 * M₀ / (ρ₀ / 2) = (4 / ρ₀) * M₀
      rw [div_div_eq_mul_div, div_mul_eq_mul_div]
      ring
    linarith [congrArg (fun x => 2 * Real.pi * x) hsq]
  rw [hrhs] at hint
  exact le_of_mul_le_mul_right hint hpi2_pos

private theorem e1p_cauchy_fderiv_bound
    (hIntFDeriv : T_holo_interval_integral_fderiv) (hOsgood : T_holo_osgood)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {r R M₀ : ℝ} (hrR : r < R) (hM₀ : 0 ≤ M₀)
    (hf : AnalyticOnNhd ℂ f (ball (0 : E) R))
    (hbd : ∀ y ∈ ball (0 : E) R, ‖f y‖ ≤ M₀) :
    ∀ x ∈ closedBall (0 : E) r, ‖fderiv ℂ f x‖ ≤ (4 / (R - r)) * M₀ := by
  have hρ₀ : 0 < R - r := sub_pos.mpr hrR
  intro x hx
  have hxR : x ∈ ball (0 : E) R := closedBall_subset_ball hrR hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : E := ((‖v‖ : ℂ)⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv_pos)]
      exact inv_mul_cancel₀ (ne_of_gt hv_pos)
    set h : ℂ → ℂ := fun t => f (x + t • u)
    have hmap : ∀ t ∈ ball (0 : ℂ) (R - r), x + t • u ∈ ball (0 : E) R := by
      intro t ht
      rw [mem_ball_zero_iff] at ht ⊢
      calc ‖x + t • u‖ ≤ ‖x‖ + ‖t • u‖ := norm_add_le _ _
        _ = ‖x‖ + ‖t‖ * ‖u‖ := by rw [norm_smul]
        _ = ‖x‖ + ‖t‖ := by rw [hu_norm, mul_one]
        _ < R := by linarith [mem_closedBall_zero_iff.mp hx]
    have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) (R - r)) := fun t ht =>
      e1p_analyticAt_comp (analyticAt_const.add ((analyticAt_id (𝕜 := ℂ)).smul analyticAt_const))
        (hf _ (hmap t ht))
    have hderiv0 : deriv h 0 = fderiv ℂ f x u := by
      have hline : HasDerivAt (fun t : ℂ => x + t • u) u 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const u).const_add x
      have hcomp := (hf (x + (0 : ℂ) • u) (by simpa only [zero_smul, add_zero] using hxR)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hline
      have hderiv_eq : deriv h 0 = fderiv ℂ f (x + (0 : ℂ) • u) u := hcomp.deriv
      simpa only [zero_smul, add_zero] using hderiv_eq
    have h1 := e1p_cauchy_deriv_zero_bound hIntFDeriv hOsgood hρ₀ hM₀ hh_an
      (fun t ht => hbd _ (hmap t ht))
    rw [hderiv0] at h1
    have hv_eq : v = (‖v‖ : ℂ) • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hv_pos)), one_smul]
    conv_lhs => rw [hv_eq]
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv_pos)]
    calc ‖v‖ * ‖fderiv ℂ f x u‖ ≤ ‖v‖ * ((4 / (R - r)) * M₀) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hv_pos)
      _ = (4 / (R - r)) * M₀ * ‖v‖ := by ring

private theorem e1p_left_inverse_clause (hStage2 : T_e_1_complete_fiber_splitting)
    (hCobZero : T_cousin_p1_coboundary_contour_zero)
    (hAnnCauchy : T_holo_annulus_cauchy_integral)
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hNegZero : T_holo_entire_negative_growth_zero)
    (hOsgood : T_holo_osgood)
    {Λ : ℂ} {g : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) (hE : IsRadialFrameOn g ρ E)
    {R₀ r ε δ' : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hR₀ : R₀ ≤ ρ) (hData : IsE2ShortLeafData g E R₀ r ε U O φ H Γ)
    (hδ'_pos : 0 < δ') (hδ'_U : ∀ a : Bool, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U a) :
    ∃ (O_in : Set (Fin 3 → ℂ)) (δ'' C' C_b : ℝ),
      IsOpen O_in ∧ O_in ⊆ O false true ∧ 0 < δ'' ∧ δ'' ≤ δ' ∧ 0 < C' ∧ 0 < C_b ∧
      (∀ z ∈ O false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
        φ false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) → z ∈ O_in) ∧
      ∀ b : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ b (O false true) →
        let KPb := e1PenroseInverse g E φ Γ (e1CurvedContour2Chart g E H Γ b)
        let d := fun z => KPb z - b z
        AnalyticOnNhd ℂ KPb O_in ∧
        (∀ x ∈ ball (0 : Point) δ'', ∀ B, e1CurvedContour2Chart g E H Γ d x B = 0) ∧
        (∀ a : Bool, AnalyticOnNhd ℂ (e1CoboundaryCochain g E H Γ d a)
          (e1QuotientBox δ'' (11 / 10 : ℝ))) ∧
        (∀ z ∈ O false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
          φ false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
          KPb z - b z = e1QuotientLineTrans g E φ Γ z ^ 6 *
              e1CoboundaryCochain g E H Γ d true (φ false true z) -
            e1CoboundaryCochain g E H Γ d false z) ∧
        (∀ M : ℝ, 0 ≤ M →
          (∀ x ∈ closedBall (0 : Point) δ'', ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
            ‖d (H false (x, ζ))‖ ≤ M) →
          ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
            ‖e1CoboundaryCochain g E H Γ d a z‖ ≤ C' * M) ∧
        (∀ M : ℝ, 0 ≤ M →
          (∀ x ∈ closedBall (0 : Point) (ε / 2), ∀ ζ : ℂ, (4 / 3 : ℝ)⁻¹ < ‖ζ‖ → ‖ζ‖ < 4 / 3 →
            ‖b (H false (x, ζ))‖ ≤ M) →
          ∀ a : Bool, ∀ z ∈ e1QuotientBox δ'' (11 / 10 : ℝ),
            ‖e1CoboundaryCochain g E H Γ d a z‖ ≤ C_b * M) ∧
        OrdinaryClassEquiv U O φ (e1QuotientSkyLine H) (e1TwoChartBundleTrans g E φ Γ)
          (e1TwoChartCocycle g E φ Γ KPb) (e1TwoChartCocycle g E φ Γ b) := by
  have hAtlas := hData.2.2.2.2.1
  have hPFN := e1p_parallel_frame hIntFDeriv hOsgood hData false
  have hLam := e1p_quotientLineTrans_props hIntFDeriv hOsgood hData
  have hPz := e1p_curvedContour2Chart_props hStage2 hCobZero hIntFDeriv hOsgood hg hE hR₀ hData
  obtain ⟨r₁, ε₁, U', O', _, hO'_sub, hO'_mem, hData'⟩ := e1p_shrink_shortLeafData hData
  have hε2_ρ : ε / 2 ≤ ρ := by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1, hR₀]
  have hε_ρ : ε ≤ ρ := by linarith [hData.2.1, hData.2.2.1, hData.2.2.2.1, hR₀]
  have hPz' := e1p_curvedContour2Chart_props hStage2 hCobZero hIntFDeriv hOsgood hg hE hε2_ρ hData'
  obtain ⟨δ_s, C_s, hδs_pos, hδs_lt, hCs_pos, hδs_U', hCob'⟩ :=
    e1p_coboundary_clause_gen hAnnCauchy hCircDiff hIntFDeriv hNegZero hOsgood hData'
  set δ'' := min δ' δ_s
  have hδ''_pos : 0 < δ'' := lt_min hδ'_pos hδs_pos
  have hδ''_le_δ' : δ'' ≤ δ' := min_le_left _ _
  have hδ''_le_δs : δ'' ≤ δ_s := min_le_right _ _
  have hδ''_lt_ε₁ : δ'' < ε₁ := lt_of_le_of_lt hδ''_le_δs hδs_lt
  have hδ''_lt_ε2 : δ'' < ε / 2 := by linarith [hData'.2.1, hData'.2.2.1, hData'.2.2.2.1]
  have hbox_sub_s : e1QuotientBox δ'' (11 / 10 : ℝ) ⊆ e1QuotientBox δ_s (11 / 10 : ℝ) :=
    fun z hz => ⟨lt_of_lt_of_le hz.1 hδ''_le_δs, lt_of_lt_of_le hz.2.1 hδ''_le_δs, hz.2.2⟩
  have hbox_sub_d' : e1QuotientBox δ'' (11 / 10 : ℝ) ⊆ e1QuotientBox δ' (11 / 10 : ℝ) :=
    fun z hz => ⟨lt_of_lt_of_le hz.1 hδ''_le_δ', lt_of_lt_of_le hz.2.1 hδ''_le_δ', hz.2.2⟩
  have hOin_mem : ∀ z ∈ O false true, z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) →
      φ false true z ∈ e1QuotientBox δ'' (11 / 10 : ℝ) → z ∈ O' false true := fun z hzO hzV hφV =>
    hO'_mem z hzO (hδs_U' false (hbox_sub_s hzV)) (hδs_U' true (hbox_sub_s hφV))
  set K_ann : Set ℂ := closedBall (0 : ℂ) (6 / 5 : ℝ) ∩ {w : ℂ | (5 / 6 : ℝ) ≤ ‖w‖}
  have hK_ann_comp : IsCompact K_ann :=
    (isCompact_closedBall (0 : ℂ) (6 / 5 : ℝ)).inter_right (isClosed_le continuous_const continuous_norm)
  set K_dom : Set (Point × ℂ) := closedBall (0 : Point) δ'' ×ˢ K_ann
  have hK_dom_comp : IsCompact K_dom := (isCompact_closedBall (0 : Point) δ'').prod hK_ann_comp
  have hK_dom_sub : K_dom ⊆ ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 2 := fun p hp =>
    ⟨closedBall_subset_ball (lt_trans hδ''_lt_ε₁ hData'.2.2.1) hp.1,
     mem_ball_zero_iff.mpr (by have := mem_closedBall_zero_iff.mp hp.2.1; linarith)⟩
  set K_H : Set (Fin 3 → ℂ) := H false '' K_dom
  have hKH_comp : IsCompact K_H :=
    hK_dom_comp.image_of_continuousOn ((hData'.2.2.2.2.2.1 false).2.1.continuousOn.mono hK_dom_sub)
  have hKH_sub : K_H ⊆ O' false true := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hData'.2.2.2.2.2.2.2.1 p.1 (closedBall_subset_ball hδ''_lt_ε₁ hp.1) p.2
      (by have h56 : (5 / 6 : ℝ) ≤ ‖p.2‖ := hp.2.2; linarith)
      (by have := mem_closedBall_zero_iff.mp hp.2.1; linarith)).1
  obtain ⟨r_K, C_K, hrK_pos, hrK_lt, hCK_pos, hK_bd⟩ :=
    e1p_penroseInverse_bound hStage2 hIntFDeriv hOsgood hg hE hε2_ρ hData' hKH_comp hKH_sub
  set K_1 : Set (Point × ℂ) := closedBall (0 : Point) (ε / 2) ×ˢ sphere (0 : ℂ) 1
  have hK1_comp : IsCompact K_1 :=
    (isCompact_closedBall (0 : Point) (ε / 2)).prod (isCompact_sphere (0 : ℂ) 1)
  have ht1_cont : ContinuousOn
      (fun p : Point × ℂ => e1ParallelFactor6 g E Γ false (e1AlphaFree false p.1) (H false p)) K_1 := by
    intro p hp
    have hpx : p.1 ∈ ball (0 : Point) ε := closedBall_subset_ball (by linarith [hData.2.1]) hp.1
    have hpr : p.1 ∈ ball (0 : Point) r := ball_subset_ball (le_of_lt hData.2.2.1) hpx
    have hp1 : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
    have hp2 : p.2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith)
    have hp43 : p.2 ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr (by linarith)
    have hHU : H false p ∈ U false := (hData.2.2.2.2.2.2.2.2.1 false p.1 hpx p.2 hp43).1
    have hfree : e1AlphaFree false p.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      ((hData.2.2.2.2.2.1 false).2.2.2.2.2 p ⟨hpr, hp2⟩ hHU).1
    have hfree_c : ContinuousAt (fun q : Point × ℂ => e1AlphaFree false q.1) p :=
      continuousAt_pi.mpr (fun B => (continuous_apply (B, (1 : SpinIndex))).continuousAt.comp continuousAt_fst)
    have hH_c : ContinuousAt (H false) p :=
      ((hData.2.2.2.2.2.1 false).2.1 p ⟨hpr, hp2⟩).continuousAt
    exact (e1p_contAt_comp (hfree_c.prodMk hH_c)
      (hPFN.2.1 (e1AlphaFree false p.1, H false p) ⟨hfree, hHU⟩).continuousAt).continuousWithinAt
  obtain ⟨Ct10, hCt10⟩ := hK1_comp.exists_bound_of_continuousOn ht1_cont
  set Ct1 := max 1 Ct10
  have hCt1_pos : 0 < Ct1 := lt_of_lt_of_le one_pos (le_max_left 1 Ct10)
  have hmargin_pos : 0 < ε / 2 - r_K := sub_pos.mpr hrK_lt
  set C_b := C_s * (C_K * (1 + 4 / (ε / 2 - r_K)) * Ct1 + 1)
  have hCb_pos : 0 < C_b := by positivity
  refine ⟨O' false true, δ'', C_s, C_b, (hData'.2.2.2.2.1.2.1 false true).1, hO'_sub false true,
    hδ''_pos, hδ''_le_δ', hCs_pos, hCb_pos, hOin_mem, ?_⟩
  intro b hb
  set KPb := e1PenroseInverse g E φ Γ (e1CurvedContour2Chart g E H Γ b)
  set d := fun z => KPb z - b z
  have hψ : IsNegMasslessOn g E ε (e1CurvedContour2Chart g E H Γ b) := hPz.2.1 b hb
  have hε2_le_ε : ε / 2 ≤ ε := by linarith [hData.2.1]
  have hKz := e1p_penroseInverse_props hStage2 hCobZero hIntFDeriv hOsgood hg hE hε2_ρ hData'
    hε2_le_ε hε_ρ hψ
  have hd_diff : DifferentiableOn ℂ d (O' false true) :=
    hKz.1.differentiableOn.sub (hb.mono (hO'_sub false true))
  have hd_zero : ∀ x ∈ ball (0 : Point) ε₁, ∀ B, e1CurvedContour2Chart g E H Γ d x B = 0 := by
    intro x hx B
    have heq : d = fun z => (1 : ℂ) * KPb z + (-1 : ℂ) * b z := by funext z; simp [d]; ring
    rw [heq, hPz'.1 1 (-1) KPb b hKz.1.differentiableOn (hb.mono (hO'_sub false true)) x hx B,
      hKz.2.2 x hx B]
    ring
  have hcob_d := hCob' d hd_diff hd_zero
  refine ⟨hKz.1, fun x hx B => hd_zero x (ball_subset_ball (le_of_lt hδ''_lt_ε₁) hx) B,
    fun a => (hcob_d.1 a).mono hbox_sub_s,
    fun z hzO hzV hφV => hcob_d.2.1 z (hOin_mem z hzO hzV hφV) (hbox_sub_s hzV) (hbox_sub_s hφV),
    ?_, ?_, ?_⟩
  · intro M hM hd_le
    exact hcob_d.2.2 δ'' hδ''_pos hδ''_le_δs M hM (fun x hx w hw1 hw2 =>
      hd_le x hx w (by linarith) (by linarith))
  · intro M hM hb_le
    have h2pi_norm : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hP_le : ∀ x ∈ ball (0 : Point) (ε / 2), ∀ B,
        ‖e1CurvedContour2Chart g E H Γ b x B‖ ≤ Ct1 * M := by
      intro x hx B
      have hx_cl : x ∈ closedBall (0 : Point) (ε / 2) := ball_subset_closedBall hx
      unfold e1CurvedContour2Chart e1Spin4Contour
      rw [norm_mul, h2pi_norm]
      have hsph_bd : ∀ w ∈ sphere (0 : ℂ) 1,
          ‖(∏ i : Fin 4, e1AlphaPiLow false w (B i)) * e1QuotientPullback g E H Γ b (x, w)‖ ≤
            Ct1 * M := by
        intro w hw
        have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
        rw [e1p_prod_piLow4_eq_pow B w, norm_mul, norm_pow, hw1, one_pow, one_mul]
        unfold e1QuotientPullback
        rw [norm_mul]
        have ht_le : ‖e1ParallelFactor6 g E Γ false (e1AlphaFree false x) (H false (x, w))‖ ≤ Ct1 :=
          (hCt10 (x, w) ⟨hx_cl, hw⟩).trans (le_max_right 1 Ct10)
        have hb_w : ‖b (H false (x, w))‖ ≤ M :=
          hb_le x hx_cl w (by rw [hw1]; norm_num) (by rw [hw1]; norm_num)
        exact mul_le_mul ht_le hb_w (norm_nonneg _) (le_of_lt hCt1_pos)
      have hint := circleIntegral.norm_integral_le_of_norm_le_const zero_le_one hsph_bd
      calc (2 * Real.pi)⁻¹ *
            ‖∮ w in C(0, (1 : ℝ)),
              (∏ i : Fin 4, e1AlphaPiLow false w (B i)) * e1QuotientPullback g E H Γ b (x, w)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * (Ct1 * M)) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = Ct1 * M := by
            have hpi_cancel : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ hpi_ne
            linear_combination (Ct1 * M) * hpi_cancel
    have hP_fderiv : ∀ x ∈ closedBall (0 : Point) r_K, ∀ B,
        ‖e1CurvedContour2Chart g E H Γ b x B‖ ≤ Ct1 * M ∧
        ‖fderiv ℂ (fun y => e1CurvedContour2Chart g E H Γ b y B) x‖ ≤
          (4 / (ε / 2 - r_K)) * (Ct1 * M) := by
      intro x hx B
      refine ⟨hP_le x (closedBall_subset_ball hrK_lt hx) B, ?_⟩
      exact e1p_cauchy_fderiv_bound hIntFDeriv hOsgood hrK_lt (by positivity)
        ((hψ.2.1 B).mono (ball_subset_ball hε2_le_ε))
        (fun y hy => hP_le y hy B) x hx
    have hd_ann : ∀ x ∈ closedBall (0 : Point) δ'', ∀ w : ℂ, (5 / 6 : ℝ) ≤ ‖w‖ → ‖w‖ ≤ 6 / 5 →
        ‖d (H false (x, w))‖ ≤ (C_K * (1 + 4 / (ε / 2 - r_K)) * Ct1 + 1) * M := by
      intro x hx w hw1 hw2
      have hwK : w ∈ K_ann := ⟨mem_closedBall_zero_iff.mpr hw2, hw1⟩
      have hH_mem : H false (x, w) ∈ K_H := ⟨(x, w), ⟨hx, hwK⟩, rfl⟩
      have hK_val := hK_bd ε (e1CurvedContour2Chart g E H Γ b) (Ct1 * M)
        ((4 / (ε / 2 - r_K)) * (Ct1 * M)) hε2_le_ε hε_ρ hψ (by positivity) (by positivity)
        hP_fderiv (H false (x, w)) hH_mem
      have hb_val : ‖b (H false (x, w))‖ ≤ M :=
        hb_le x (closedBall_subset_closedBall (le_of_lt hδ''_lt_ε2) hx) w
          (by linarith) (by linarith)
      have htri : ‖d (H false (x, w))‖ ≤ ‖KPb (H false (x, w))‖ + ‖b (H false (x, w))‖ :=
        norm_sub_le _ _
      have heq_rhs : C_K * (Ct1 * M + (4 / (ε / 2 - r_K)) * (Ct1 * M)) + M =
          (C_K * (1 + 4 / (ε / 2 - r_K)) * Ct1 + 1) * M := by ring
      linarith
    intro a z hz
    have hres := hcob_d.2.2 δ'' hδ''_pos hδ''_le_δs
      ((C_K * (1 + 4 / (ε / 2 - r_K)) * Ct1 + 1) * M) (by positivity) hd_ann a z hz
    have hmul : C_s * ((C_K * (1 + 4 / (ε / 2 - r_K)) * Ct1 + 1) * M) = C_b * M := by
      simp only [C_b]; ring
    linarith
  · refine ⟨fun _ => e1QuotientBox δ'' (11 / 10 : ℝ), e1CoboundaryCochain g E H Γ d, ?_, ?_, ?_⟩
    · refine ⟨fun i => ⟨?_, hbox_sub_d'.trans (hδ'_U i)⟩, ?_⟩
      · have h0 : IsOpen {z : Fin 3 → ℂ | ‖z 0‖ < δ''} :=
          isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const
        have h1 : IsOpen {z : Fin 3 → ℂ | ‖z 1‖ < δ''} :=
          isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const
        have h2 : IsOpen {z : Fin 3 → ℂ | ‖z 2‖ < 11 / 10} :=
          isOpen_lt (continuous_norm.comp (continuous_apply 2)) continuous_const
        exact h0.inter (h1.inter h2)
      · rintro p ⟨a, ζ, rfl⟩
        refine ⟨e1QuotientSkyLine H 0 a ζ, ?_, ?_⟩
        · unfold e1QuotientSkyLine
          by_cases hζ : ‖ζ‖ ≤ 1
          · simp only [hζ, ↓reduceIte]
            have h43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr (by linarith)
            have h0 := hData.2.2.2.2.2.2.2.2.2.1 a ζ h43
            refine ⟨?_, ?_⟩
            · rw [(hAtlas.2.2.1 a).1, h0.1]; exact h0.2
            · exact (hAtlas.2.2.1 a).2 _ (by rw [h0.1]; exact h0.2)
          · simp only [hζ, ↓reduceIte]
            have hgt : 1 < ‖ζ‖ := not_le.mp hζ
            have h43 : ζ⁻¹ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by
              rw [mem_ball_zero_iff, norm_inv]
              have := inv_lt_one_of_one_lt₀ hgt
              linarith
            have h0 := hData.2.2.2.2.2.2.2.2.2.1 (!a) ζ⁻¹ h43
            refine ⟨?_, ?_⟩
            · rw [(hAtlas.2.2.1 (!a)).1, h0.1]; exact h0.2
            · exact (hAtlas.2.2.1 (!a)).2 _ (by rw [h0.1]; exact h0.2)
        · unfold e1QuotientSkyLine
          by_cases hζ : ‖ζ‖ ≤ 1
          · simp only [hζ, ↓reduceIte]
            have h43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr (by linarith)
            rw [(hData.2.2.2.2.2.2.2.2.2.1 a ζ h43).1]
            exact ⟨by simpa using hδ''_pos, by simpa using hδ''_pos,
              by simpa using lt_of_le_of_lt hζ (by norm_num : (1 : ℝ) < 11 / 10)⟩
          · simp only [hζ, ↓reduceIte]
            have hgt : 1 < ‖ζ‖ := not_le.mp hζ
            have hinv_lt : ‖ζ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
            have h43 : ζ⁻¹ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := mem_ball_zero_iff.mpr (by linarith)
            rw [(hData.2.2.2.2.2.2.2.2.2.1 (!a) ζ⁻¹ h43).1]
            exact ⟨by simpa using hδ''_pos, by simpa using hδ''_pos,
              by simpa using hinv_lt.trans (by norm_num : (1 : ℝ) < 11 / 10)⟩
    · intro i
      exact ((hcob_d.1 i).mono hbox_sub_s).differentiableOn
    · intro i j y hyO hyV hφV
      cases i <;> cases j
      · simp only [e1TwoChartCocycle, e1TwoChartBundleTrans, ↓reduceIte, sub_self, one_pow, one_mul]
        rw [(hAtlas.2.2.1 false).2 y (hδ'_U false (hbox_sub_d' hyV)), sub_self]
      · simp only [e1TwoChartCocycle, e1TwoChartBundleTrans, Bool.false_eq_true, ↓reduceIte]
        exact hcob_d.2.1 y (hOin_mem y hyO hyV hφV) (hbox_sub_s hyV) (hbox_sub_s hφV)
      · simp only [e1TwoChartCocycle, e1TwoChartBundleTrans, Bool.true_eq_false, ↓reduceIte]
        set z := φ true false y
        have hzO : z ∈ O false true := hAtlas.2.2.2.2.1 true false hyO
        have hφz : φ false true z = y := hAtlas.2.2.2.2.2.1 true false y hyO
        have hcob_z := hcob_d.2.1 z (hOin_mem z hzO hφV (by rw [hφz]; exact hyV))
          (hbox_sub_s hφV) (hbox_sub_s (by rw [hφz]; exact hyV))
        rw [hφz] at hcob_z
        change KPb z - b z = e1QuotientLineTrans g E φ Γ z ^ 6 *
            e1CoboundaryCochain g E H Γ d true y -
          e1CoboundaryCochain g E H Γ d false z at hcob_z
        have hlam_ne : e1QuotientLineTrans g E φ Γ z ^ 6 ≠ 0 := pow_ne_zero 6 (hLam.2.1 z hzO)
        have hcancel : (e1QuotientLineTrans g E φ Γ z ^ 6)⁻¹ * e1QuotientLineTrans g E φ Γ z ^ 6 = 1 :=
          inv_mul_cancel₀ hlam_ne
        rw [inv_pow]
        linear_combination -(e1QuotientLineTrans g E φ Γ z ^ 6)⁻¹ * hcob_z -
          e1CoboundaryCochain g E H Γ d true y * hcancel
      · simp only [e1TwoChartCocycle, e1TwoChartBundleTrans, ↓reduceIte, sub_self, one_pow, one_mul]
        rw [(hAtlas.2.2.1 true).2 y (hδ'_U true (hbox_sub_d' hyV)), sub_self]

/-! ### Final Stage 3 theorem -/

theorem S_e_1_penrose_inverse_v1
    (hStage2 : T_e_1_complete_fiber_splitting)
    (hCobZero : T_cousin_p1_coboundary_contour_zero)
    (hAnnCauchy : T_holo_annulus_cauchy_integral)
    (hCircDiff : T_holo_circle_integral_differentiable)
    (hIntFDeriv : T_holo_interval_integral_fderiv)
    (hNegZero : T_holo_entire_negative_growth_zero)
    (hOsgood : T_holo_osgood) :
    T_e_1_penrose_inverse := by
  intro Λ g ρ E R₀ r ε U O φ H Γ hg hE hR₀ hData
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun a => e1p_parallel_frame hIntFDeriv hOsgood hData a,
      e1p_quotientLineTrans_props hIntFDeriv hOsgood hData⟩
  · exact ⟨fun ρ' ψ hR₀ρ' hρ' hψ a =>
        e1p_radialPrimitive_props hStage2 hIntFDeriv hOsgood hg hE hR₀ hData hR₀ρ' hρ' hψ a,
      fun a K hK hKsub =>
        e1p_radialPrimitive_bound hStage2 hIntFDeriv hOsgood hg hE hR₀ hData a hK hKsub⟩
  · exact ⟨fun ρ' c₁ c₂ ψ₁ ψ₂ hR₀ρ' hρ' hψ₁ hψ₂ z hz =>
        e1p_penroseInverse_linear hStage2 hIntFDeriv hOsgood hg hE hR₀ hData c₁ c₂ hR₀ρ' hρ' hψ₁ hψ₂ hz,
      fun ρ' ψ hR₀ρ' hρ' hψ =>
        e1p_penroseInverse_props hStage2 hCobZero hIntFDeriv hOsgood hg hE hR₀ hData hR₀ρ' hρ' hψ,
      fun K hK hKsub =>
        e1p_penroseInverse_bound hStage2 hIntFDeriv hOsgood hg hE hR₀ hData hK hKsub⟩
  · exact e1p_curvedContour2Chart_props hStage2 hCobZero hIntFDeriv hOsgood hg hE hR₀ hData
  · obtain ⟨δ', C_cob, hδ'_pos, hδ'_lt, hC_pos, hδ'_U, hCob⟩ :=
      e1p_coboundary_clause_gen hAnnCauchy hCircDiff hIntFDeriv hNegZero hOsgood hData
    refine ⟨δ', C_cob, hδ'_pos, hδ'_lt, hC_pos, hδ'_U,
      fun b hb hPzero =>
        ⟨(hCob b hb hPzero).1, (hCob b hb hPzero).2.1, fun M hM hb_le =>
          (hCob b hb hPzero).2.2 δ' hδ'_pos le_rfl M hM (fun x hx w hw1 hw2 =>
            hb_le x hx w (by linarith) (by linarith))⟩,
      e1p_left_inverse_clause hStage2 hCobZero hAnnCauchy hCircDiff hIntFDeriv hNegZero hOsgood
        hg hE hR₀ hData hδ'_pos hδ'_U⟩

end ProjectiveTwistorEinsteinGerms.Cards
