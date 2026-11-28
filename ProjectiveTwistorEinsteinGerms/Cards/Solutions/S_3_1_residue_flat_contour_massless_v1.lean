module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_massless
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_derivatives
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_incidence_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The incidence of a coordinate direction: `E_{AA'} π = π_{A'} e_A`. -/
theorem S_3_1_residue_flat_contour_massless_v1.incU (A A' : Fin 2) (z : ℂ) :
    residueFlatIncidence (residueFlatUnit A A') z =
      residueNorthSpinor z A' • (Pi.single A (1 : ℂ) : CechFiber) := by
  funext B
  fin_cases A <;> fin_cases A' <;> fin_cases B <;>
    simp [residueFlatIncidence, residueFlatUnit, residueNorthSpinor]

/-- The direction vector `(e₀, e₁, e_{B₀}, e_{B₁}, e_{B₂})`. -/
def S_3_1_residue_flat_contour_massless_v1.U (B : Fin 3 → Fin 2) : Fin 5 → CechFiber :=
  fun i => Pi.single (Matrix.vecCons 0 (Matrix.vecCons 1 B) i) (1 : ℂ)

theorem S_3_1_residue_flat_contour_massless_v1.vecL (c : ℂ) (B : Fin 3 → Fin 2) :
    (Fin.append (fun _ : Fin 1 => c • (Pi.single 0 (1 : ℂ) : CechFiber))
        (fun i : Fin 4 => (Pi.single (Matrix.vecCons 1 B i) (1 : ℂ) : CechFiber)) :
        Fin 5 → CechFiber) =
      Function.update (S_3_1_residue_flat_contour_massless_v1.U B) 0
        (c • S_3_1_residue_flat_contour_massless_v1.U B 0) := by
  funext i
  fin_cases i <;> rfl

theorem S_3_1_residue_flat_contour_massless_v1.vecR (c : ℂ) (B : Fin 3 → Fin 2) :
    (Fin.append (fun _ : Fin 1 => c • (Pi.single 1 (1 : ℂ) : CechFiber))
        (fun i : Fin 4 => (Pi.single (Matrix.vecCons 0 B i) (1 : ℂ) : CechFiber)) :
        Fin 5 → CechFiber) =
      Function.update (S_3_1_residue_flat_contour_massless_v1.U B ∘ Equiv.swap 0 1) 0
        (c • (S_3_1_residue_flat_contour_massless_v1.U B ∘ Equiv.swap 0 1) 0) := by
  funext i
  fin_cases i <;> rfl

theorem S_3_1_residue_flat_contour_massless_v1.swap01
    (M : ContinuousMultilinearMap ℂ (fun _ : Fin 5 => CechFiber) ℂ)
    (hM : ∀ v : Fin 5 → CechFiber, M (v ∘ Equiv.swap 0 1) = M v) (c : ℂ)
    (U : Fin 5 → CechFiber) :
    M (Function.update U 0 (c • U 0)) =
      M (Function.update (U ∘ Equiv.swap 0 1) 0 (c • (U ∘ Equiv.swap 0 1) 0)) := by
  rw [M.map_update_smul, M.map_update_smul, Function.update_eq_self, Function.update_eq_self,
    hM]

theorem S_3_1_residue_flat_contour_massless_v1.helperP (G : CechFiber → ℂ) (p : CechFiber)
    (hG : AnalyticAt ℂ G p) (z : ℂ) (A' : Fin 2) (B : Fin 3 → Fin 2) :
    iteratedFDeriv ℂ 5 G p
        (Fin.append (fun _ : Fin 1 => residueFlatIncidence (residueFlatUnit 0 A') z)
          (fun i : Fin 4 => (Pi.single (Matrix.vecCons 1 B i) (1 : ℂ) : CechFiber))) =
      iteratedFDeriv ℂ 5 G p
        (Fin.append (fun _ : Fin 1 => residueFlatIncidence (residueFlatUnit 1 A') z)
          (fun i : Fin 4 => (Pi.single (Matrix.vecCons 0 B i) (1 : ℂ) : CechFiber))) := by
  rw [S_3_1_residue_flat_contour_massless_v1.incU, S_3_1_residue_flat_contour_massless_v1.incU,
    S_3_1_residue_flat_contour_massless_v1.vecL, S_3_1_residue_flat_contour_massless_v1.vecR]
  exact S_3_1_residue_flat_contour_massless_v1.swap01 _
    (fun v => hG.contDiffAt.iteratedFDeriv_comp_perm v _) _ _

theorem S_3_1_residue_flat_contour_massless_v1.helperN (G : CechFiber → ℂ) (p : CechFiber)
    (z : ℂ) (A : Fin 2) (B : Fin 3 → Fin 2) :
    (∏ i : Fin 4, residueNorthSpinor z (Matrix.vecCons 1 B i)) *
        iteratedFDeriv ℂ 1 G p (fun _ => residueFlatIncidence (residueFlatUnit A 0) z) =
      (∏ i : Fin 4, residueNorthSpinor z (Matrix.vecCons 0 B i)) *
        iteratedFDeriv ℂ 1 G p (fun _ => residueFlatIncidence (residueFlatUnit A 1) z) := by
  have hprod : ∀ b : Fin 2, ∏ i : Fin 4, residueNorthSpinor z (Matrix.vecCons b B i) =
      residueNorthSpinor z b * ∏ i : Fin 3, residueNorthSpinor z (B i) :=
    fun b => Fin.prod_univ_succ _
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
    S_3_1_residue_flat_contour_massless_v1.incU, S_3_1_residue_flat_contour_massless_v1.incU,
    map_smul, map_smul, hprod 1, hprod 0]
  simp only [smul_eq_mul]
  ring

theorem S_3_1_residue_flat_contour_massless_v1 (h₁ : T_holo_osgood)
    (h₂ : T_3_1_residue_flat_contour_derivatives) (h₃ : T_3_1_residue_flat_incidence_overlap)
    (h₄ : T_3_1_cech_domain_geometry) : T_3_1_residue_flat_contour_massless := by
  unfold T_3_1_residue_flat_contour_massless
  unfold T_holo_osgood at h₁
  unfold T_3_1_residue_flat_contour_derivatives at h₂
  unfold T_3_1_residue_flat_incidence_overlap at h₃
  unfold T_3_1_cech_domain_geometry at h₄
  intro δ ρ F hF
  have hder := h₂ δ ρ F hF
  obtain ⟨hδ, hρ, hdiff⟩ := hF
  refine ⟨fun x hx A' B => ?_, fun x hx A B => ?_⟩
  · have eL : fderiv ℂ (fun y => residueFlatContourPlus F y (Matrix.vecCons 1 B)) x
          (residueFlatUnit 0 A') =
        iteratedFDeriv ℂ 1 (fun y => residueFlatContourPlus F y (Matrix.vecCons 1 B)) x
          (fun _ => residueFlatUnit 0 A') :=
          (iteratedFDeriv_one_apply (fun _ => residueFlatUnit 0 A')).symm
    have eR : fderiv ℂ (fun y => residueFlatContourPlus F y (Matrix.vecCons 0 B)) x
          (residueFlatUnit 1 A') =
        iteratedFDeriv ℂ 1 (fun y => residueFlatContourPlus F y (Matrix.vecCons 0 B)) x
          (fun _ => residueFlatUnit 1 A') :=
          (iteratedFDeriv_one_apply (fun _ => residueFlatUnit 1 A')).symm
    rw [eL, eR, hder.1 x hx _ 1 _, hder.1 x hx _ 1 _]
    congr 1
    refine circleIntegral.integral_congr zero_le_one (fun z hz => ?_)
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hopen : IsOpen {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} :=
      (h₄ δ ρ).2.1.preimage (continuous_id.prodMk continuous_const)
    have hd : DifferentiableOn ℂ (fun w : CechFiber => F (w, z))
        {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} :=
      hdiff.comp (differentiable_id.prodMk (differentiable_const z)).differentiableOn
        (fun _ hw => hw)
    have hmem : residueFlatIncidence x z ∈ {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} :=
      h₃.1 δ ρ hδ hρ x hx z hz1
    exact S_3_1_residue_flat_contour_massless_v1.helperP _ _
      (h₁ CechFiber _ _ hopen hd _ hmem) z A' B
  · have eL : fderiv ℂ (fun y => residueFlatContourMinus F y (Matrix.vecCons 1 B)) x
          (residueFlatUnit A 0) =
        iteratedFDeriv ℂ 1 (fun y => residueFlatContourMinus F y (Matrix.vecCons 1 B)) x
          (fun _ => residueFlatUnit A 0) :=
          (iteratedFDeriv_one_apply (fun _ => residueFlatUnit A 0)).symm
    have eR : fderiv ℂ (fun y => residueFlatContourMinus F y (Matrix.vecCons 0 B)) x
          (residueFlatUnit A 1) =
        iteratedFDeriv ℂ 1 (fun y => residueFlatContourMinus F y (Matrix.vecCons 0 B)) x
          (fun _ => residueFlatUnit A 1) :=
          (iteratedFDeriv_one_apply (fun _ => residueFlatUnit A 1)).symm
    rw [eL, eR, hder.2 x hx _ 1 _, hder.2 x hx _ 1 _]
    congr 1
    exact circleIntegral.integral_congr zero_le_one (fun z _ =>
      S_3_1_residue_flat_contour_massless_v1.helperN _ _ z A B)

end ProjectiveTwistorEinsteinGerms.Cards
