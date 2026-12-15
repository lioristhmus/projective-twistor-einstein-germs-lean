module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set Topology

/-- H.3. One marked compact simple module on an ordered central support
generates the locally classifying relative support germ. On its central ambient fibre the
retained geometric half-canonical calibration gives actual normalized
triple comparisons from the given simple module. Their normalized maps
act on sections with joint holomorphy and uniform compact Gevrey bounds. There is no family of
module actions or comparisons in the input. -/
def T_h_3_single_sky_module_extension_v4 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι) (A : H3InitialSimpleV4 s.central), A.Valid →
    ∃ Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
      HasH3RelativeGeometryV4 s Q ∧
      (∀ {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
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
             (∀ᶠ r in 𝓝 0, image y r) → y =ᶠ[𝓝 0] x) ∧
      ∀ (τ : ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ) (b : ι → ι → MPt → ℂ),
        (∀ i j, τ i j 0 = A.rootTrans i j) →
        (∀ i j, b i j 0 = A.baseCanonFactor i j) →
        let O := A.along (fun x => Q (0,x)) τ b
        H3RootDataV4 O →
        h4ReindexPointV1 O (fun _ => 0) = A.central ∧
        OpIsLocallyStandardModuleAtV2 O 0 ∧ IsH3PointAlgebroidV4 0 O ∧
        HasH3PointTransportV4 O

end ProjectiveTwistorEinsteinGerms.Cards
end
