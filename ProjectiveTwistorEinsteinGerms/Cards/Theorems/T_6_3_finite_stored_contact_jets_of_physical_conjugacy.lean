module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields PlaneWaves Amplitude Filter
open scoped Topology

/-- Read the very transition stored by each normalizer at its moving physical
hit. Source, middle and destination maps each have a distinct base point.
The common-overlap hypotheses refer to the two actual normalized atlases. -/
def T_6_3_finite_stored_contact_jets_of_physical_conjugacy : Prop :=
  ∀ (N : ℕ), ∀ (P : GenerationPresentation), ∀ (Df : GenerationDomains), ∀ (Dc : GenerationDomains), ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (Z : ℂ → StoredRayTuple ℂ), ∀ (R : ℂ → RayTuple K5Chart), ∀ (S : ℂ → RayTuple K5Chart), ∀ (H : ℂ → RayTuple K5Chart), ∀ (K : ℂ → RayTuple K5Chart), ∀ (X : StoredRayTuple (JetAlgebra N)), ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (z : P9Pt), (∀ᶠ e in 𝓝 (0:ℂ), IsLaunchChartNormalization P Df (Y e) (R e) (S e) ∧ IsStoredRayGeometry Df (Y e) (S e)) → (∀ᶠ e in 𝓝 (0:ℂ), IsLaunchChartNormalization P Dc (Z e) (H e) (K e) ∧ IsStoredRayGeometry Dc (Z e) (K e)) → (contactOverlapGerm S i j z) → (contactOverlapGerm K i j z) → (∀ q x, x ∈ Df.core (.contact i j q) → X (.contact i j q) x = jetTrunc N (fun e => Y e (.contact i j q) x)) → (let U := contactFrameMap Y i false
    let V := contactFrameMap Z i false
    let F := physicalContactMap R i j
    let G := physicalContactMap H i j
    let I := contactFrameMap Y j true
    let J := contactFrameMap Z j true
    let w := U (0,z)
    let y := F (0,w)
    AnalyticAt ℂ U (0,z) → AnalyticAt ℂ V (0,z) →
    AnalyticAt ℂ F (0,w) → AnalyticAt ℂ G (0,w) →
    AnalyticAt ℂ I (0,y) → AnalyticAt ℂ J (0,y) →
    (∀ᶠ x in 𝓝 z, jetTruncVec N (fun e => U (e,x)) = jetTruncVec N (fun e => V (e,x))) →
    (∀ᶠ x in 𝓝 w, jetTruncVec N (fun e => F (e,x)) = jetTruncVec N (fun e => G (e,x))) →
    (∀ᶠ x in 𝓝 y, jetTruncVec N (fun e => I (e,x)) = jetTruncVec N (fun e => J (e,x))) →
    ∀ q, X (.contact i j q) =ᶠ[𝓝 z] fun x => jetTrunc N (fun e => Z e (.contact i j q) x))

end ProjectiveTwistorEinsteinGerms.Cards
