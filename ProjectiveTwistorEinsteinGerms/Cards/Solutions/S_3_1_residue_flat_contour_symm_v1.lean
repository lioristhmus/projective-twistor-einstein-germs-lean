module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_incidence_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_flat_contour_symm_v1 (h₁ : T_holo_osgood)
    (h₂ : T_3_1_residue_flat_incidence_overlap) (h₃ : T_3_1_cech_domain_geometry) :
    T_3_1_residue_flat_contour_symm := by
  unfold T_3_1_residue_flat_contour_symm
  unfold T_holo_osgood at h₁
  unfold T_3_1_residue_flat_incidence_overlap at h₂
  unfold T_3_1_cech_domain_geometry at h₃
  intro δ ρ F hF
  obtain ⟨hδ, hρ, hdiff⟩ := hF
  refine ⟨?_, ?_⟩
  · intro x hx A σ
    unfold residueFlatContourPlus
    congr 1
    refine circleIntegral.integral_congr zero_le_one (fun z hz => ?_)
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hopen : IsOpen {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} :=
      (h₃ δ ρ).2.1.preimage (continuous_id.prodMk continuous_const)
    have hd : DifferentiableOn ℂ (fun w : CechFiber => F (w, z))
        {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} :=
      hdiff.comp (differentiable_id.prodMk (differentiable_const z)).differentiableOn
        (fun _ hw => hw)
    have hmem : residueFlatIncidence x z ∈ {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} :=
      h₂.1 δ ρ hδ hρ x hx z hz1
    exact ((h₁ CechFiber _ _ hopen hd _ hmem).contDiffAt).iteratedFDeriv_comp_perm
      (fun i => Pi.single (A i) (1 : ℂ)) σ
  · intro x _ B σ
    have hprod : ∀ z : ℂ, (∏ i : Fin 4, residueNorthSpinor z ((B ∘ σ) i)) =
        ∏ i : Fin 4, residueNorthSpinor z (B i) :=
      fun z => Equiv.prod_comp σ (fun i => residueNorthSpinor z (B i))
    simp only [residueFlatContourMinus, hprod]

end ProjectiveTwistorEinsteinGerms.Cards
