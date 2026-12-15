module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_sections
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

/-- H.3, lines 4649–4695. For the given holomorphic family of original
parametrized skies the complete relative support keeps those exact maps
on the zero point section. Normal jets, joint and vertical incidence rank,
four-point detection and the analytic image classifier refer to this family.
The parameter statement is local at zero, with arbitrary analytic base change. -/
def T_h_3_centered_geometry_v6 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι) (S : B → RawCentralContactSeed ι),
    S 0 = s.central →
    (∀ᶠ b in 𝓝 0, (S b).O = s.O b ∧ (S b).phi = s.phi b) →
    (∀ a b z i, AtlasInChart (s.O 0) (s.sky a b z) i →
      (∀ᶠ p in 𝓝 ((0 : B),z), AtlasInChart (s.O p.1) ((S p.1).sky a b p.2) i) ∧
      AnalyticAt ℂ (fun p : B × (ℂ × ℂ) =>
        atlasCoord (s.phi p.1) ((S p.1).sky a b p.2) i) (0,z)) →
    ∃ Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
    (∀ b, Q (b,0) = (S b).sky) ∧
    Q 0 = s.sky ∧
    (∀ᶠ ρ in 𝓝 (0 : B), IsSkyIncidence (s.U ρ) (s.O ρ) (s.phi ρ) (s.alpha ρ)
      (s.c ρ) (fun x => Q (ρ,x))) ∧
    (∀ᶠ t in 𝓝 (0 : B × MPt), t.1 ∈ s.V ∧
      IsSkyAt (s.O t.1) (s.phi t.1) (s.alpha t.1) (s.c t.1) (fun x => Q (t.1,x)) t.2 ∧
      (let N := fun (v : MPt) a b (z : ℂ × ℂ) i =>
          (skyTangentRange (s.phi t.1) (Q t) a b z i).mkQ
            (fderiv ℂ (fun y => atlasCoord (s.phi t.1) (Q (t.1,y) a b z) i) t.2 v);
        (∀ v, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) (N v)) ∧
        (∀ n, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) n →
          ∃! v, ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i → n a b z i = N v a b z i) ∧
        ∃ μ, IsSkyLineSection (s.O t.1) (s.phi t.1) (s.c t.1) (Q t) (-1) (-1) μ ∧ SkyNowhereZero (s.O t.1) (Q t) μ ∧
        ∃ L : RawCentralBilinear ≃ₗ[ℂ] MPt,
          (∀ v : RawCentralBilinear, (∀ w, rawCentralPolar v w = 0) → v = 0) ∧
          (∀ v : RawCentralBilinear, v 0 * v 3 = v 1 * v 2 ↔
            ∃ a b z, ∃ k : ℂ, v = k • rawBilinearKernelGen a b z) ∧
          ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
            (∀ v, skyKod (s.phi t.1) (s.alpha t.1) (fun x => Q (t.1,x)) t.2 (L v) a b z i = μ a b z i * rawBilinearValue a b v z) ∧
            (∃ R : ((Fin 5 → ℂ) ⧸ skyTangentRange (s.phi t.1) (Q t) a b z i) ≃ₗ[ℂ] (Fin 3 → ℂ),
              ∀ v, R (N (L v) a b z i) = rawBilinearJet a b z v) ∧
            Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
            ∀ v, N (L v) a b z i = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
      ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
        s.HolAt Q a b t z i ∧
        let f := fun p : (B × MPt) × (ℂ × ℂ) => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i
        let d := fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f ((t.1,p.1),p.2)) (t.2,z)
        let D := fderiv ℂ (fun p : (B × MPt) × (ℂ × ℂ) => (p.1.1,f p)) (t,z)
        Function.Surjective d ∧ Function.Surjective D ∧
        Module.finrank ℂ (LinearMap.ker d.toLinearMap) = 1 ∧
        Module.finrank ℂ (LinearMap.ker D.toLinearMap) = 1) ∧
    let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
    (∀ᶠ t in 𝓝 (0 : (B × MPt) × MPt),
      (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
        (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2) ∧
    ∀ {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
      (ρ : R → B) (F : R → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
      AnalyticAt ℂ ρ 0 → ρ 0 = 0 →
      (∀ a b z, AtlasSame (s.O 0) (s.phi 0) (F 0 a b z) (s.sky a b z)) →
      (∀ᶠ r in 𝓝 0, IsSkyChartCompatible (s.O (ρ r)) (s.phi (ρ r)) (F r)) →
      (∀ a b z i, AtlasInChart (s.O 0) (s.sky a b z) i →
        (∀ᶠ p in 𝓝 ((0 : R),z), AtlasInChart (s.O (ρ p.1)) (F p.1 a b p.2) i) ∧
        AnalyticAt ℂ (fun p : R × (ℂ × ℂ) =>
          atlasCoord (s.phi (ρ p.1)) (F p.1 a b p.2) i) (0,z)) →
      let image := fun (x : R → MPt) (r : R) =>
        (∀ a b z, ∃ c d w, AtlasSame (s.O (ρ r)) (s.phi (ρ r))
          (F r a b z) (Q (ρ r,x r) c d w)) ∧
        (∀ a b z, ∃ c d w, AtlasSame (s.O (ρ r)) (s.phi (ρ r))
          (Q (ρ r,x r) a b z) (F r c d w))
      ∃ x : R → MPt, AnalyticAt ℂ x 0 ∧ x 0 = 0 ∧ (∀ᶠ r in 𝓝 0, image x r) ∧
        ∀ y : R → MPt, ContinuousAt y 0 → y 0 = 0 →
          (∀ᶠ r in 𝓝 0, image y r) → y =ᶠ[𝓝 0] x

end ProjectiveTwistorEinsteinGerms.Cards
