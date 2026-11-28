module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_nine_covectors
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_north_gradient
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_north_graph_covector_apply
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

open scoped Topology

/-- Supply exactly the flat hypothesis of the nine-direction recovery theorem
from the actual north–north stored graph in the four-evaluation coordinates. -/
private theorem centralStoredNineCovectors (centralStoredNorthGradient : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_local → T_6_3_central_stored_north_gradient) (northGraphCovector_apply : T_6_3_north_graph_covector_apply)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) (localBranch : T_4_2_sky_local)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) (normalized : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) normalized)
    (center : IsActualCentralStorage D Y normalized)
    (geom : IsStoredRayGeometry D Y normalized)
    (analytic : IsNorthStorageAnalytic D Y)
    (smalls : ∀ j : Fin 9, let d : ℂ × ℂ := nineDirectionGrid j
      ‖storedNorthOldAngle Y 0 ![d.1, d.2]‖ < D.directionRadius)
    (sameInverse : ∀ j : Fin 9, let d : ℂ × ℂ := nineDirectionGrid j
      IsActualNorthInverse P Y F γ R T ![d.1, d.2]) :
    ∀ j i, nineSpinEntries (nineGraphCovectors
      (fun x q => Y (.graph (false, false)) (x, q)) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i) := by
  unfold T_6_3_north_graph_covector_apply at northGraphCovector_apply
  intro j i
  let d : ℂ × ℂ := nineDirectionGrid j
  let q : K5Dir := ![d.1, d.2]
  have hq : ‖q‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro l
    fin_cases j <;> fin_cases l <;> norm_num [q, d, nineDirectionGrid]
  have grad (a : Index) :
      fderiv ℂ (fun x => Y (.graph (false, false)) (x, q)) 0 (Pi.single a 1) =
        northGraphCovector q (Pi.single a 1) :=
    centralStoredNorthGradient branch est localBranch P present D Y normalized Λ g F γ A ρ R K T
      data tr dom stored center geom analytic q hq (smalls j) (sameInverse j) (Pi.single a 1)
  change nineSpinEntries (fun a => fderiv ℂ (fun x => Y (.graph (false, false)) (x, q)) 0
    (Pi.single a 1)) i = _
  simp_rw [grad]
  fin_cases i <;> fin_cases j <;>
    norm_num [nineSpinEntries, northGraphCovector_apply, nineFlatCovectors, nineDirectionGrid,
      q, d, Pi.single_apply]

/-- The card `T_6_3_central_stored_nine_covectors`. -/
theorem S_6_3_central_stored_nine_covectors_v1
    (h1 : T_6_3_central_stored_north_gradient)
    (h2 : T_6_3_north_graph_covector_apply)
    (h3 : T_4_2_sky_branch)
    (h4 : T_4_2_hit_estimates)
    (h5 : T_4_2_sky_local) :
    T_6_3_central_stored_nine_covectors := by
  unfold T_6_3_central_stored_nine_covectors
  intro P present D Y normalized Λ g F γ A ρ R K T data tr dom stored center geom analytic smalls sameInverse
  exact @centralStoredNineCovectors (fun _ _ _ => h1) h2 h3 h4 h5 P present D Y normalized Λ g F γ A ρ R K T data tr dom stored center geom analytic smalls sameInverse

end ProjectiveTwistorEinsteinGerms.Cards
