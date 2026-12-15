module
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_physical_diagram_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_charts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_moving_return_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_cover_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_prepared_h2_generators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_centered_geometry_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_finite_return_boxes_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_generated_identity_parent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_retained_identity_diagram_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_pull_relative_sky_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_retained_return_v6


@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxHeartbeats 9800000
set_option maxRecDepth 12000

private def given6 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P),
    let pick := tracedRootedSourceSelection src
    D_9_12_v2_payload_at_v1_projective_v1 P pick Can β →
    HasGeneratedProjectiveReturnV4 src →
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι) (S : D → RawCentralContactSeed ι)
    (A : ∀ b, H3InitialSimpleV4 (S b)), S 0 = s.central → (A 0).Valid →
    ∀ Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
        (
          Q 0 = s.sky ∧
          (∀ᶠ ρ in 𝓝 (0 : D), IsSkyIncidence (s.U ρ) (s.O ρ) (s.phi ρ) (s.alpha ρ)
            (s.c ρ) (fun x => Q (ρ,x))) ∧
          (∀ᶠ t in 𝓝 (0 : D × MPt), t.1 ∈ s.V ∧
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
              let f := fun p : (D × MPt) × (ℂ × ℂ) => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i
              let d := fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f ((t.1,p.1),p.2)) (t.2,z)
              let derivFamily := fderiv ℂ (fun p : (D × MPt) × (ℂ × ℂ) => (p.1.1,f p)) (t,z)
              Function.Surjective d ∧ Function.Surjective derivFamily ∧
              Module.finrank ℂ (LinearMap.ker d.toLinearMap) = 1 ∧
              Module.finrank ℂ (LinearMap.ker derivFamily.toLinearMap) = 1) ∧
          let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
          (∀ᶠ t in 𝓝 (0 : (D × MPt) × MPt),
            (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
              (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2)) →
    ∀ (Ω : Set D) (L : D → ℂ)
      (τ : D → ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
      (c : D → ι → ι → MPt → ℂ) (lift : D → MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
    IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
    (∀ b ∈ Ω, (S b).U = s.U b ∧ (S b).O = s.O b ∧ (S b).phi = s.phi b ∧
      (S b).alpha = s.alpha b ∧ (S b).c = s.c b ∧ Q (b,0) = (S b).sky) →
    (∀ b ∈ Ω, (A b).Valid ∧
      (∀ i j, τ b i j 0 = (A b).rootTrans i j) ∧
      (∀ i j, c b i j 0 = (A b).baseCanonFactor i j)) →
    (∀ i j, AnalyticOnNhd ℂ (fun p : D × (Fin 5 → ℂ) => (A p.1).u1Shift i j p.2)
      {p | p.1 ∈ Ω ∧ p.2 ∈ s.O p.1 i j}) →
    let J := fun b => (A b).along (fun x => Q (b,x)) (τ b) (c b)
    let O₀ := fun b => { J b with tau := lift b }
    (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O₀ b))) →
    let O := fun b => O₀ (Ω.indicator id b)
    ∀ (Pₛ : Set (D × MPt)) (R : ∀ b, H3GeometricRootV4 (O b)),
      IsOpen Pₛ → 0 ∈ Pₛ → (∀ μ ∈ Pₛ, μ.1 ∈ Ω ∧ μ.2 ∈ (R μ.1).base) →
      (∀ i, ∀ b ∈ Ω, ∀ᶠ b' in 𝓝 b, (O b').modPatch i = (O b).modPatch i) →
      (∀ μ ∈ Pₛ, ∀ i, ∀ q : H3ModQ, ((q 0,q 1), (1 : ℂ)) ∈ (O μ.1).modDom μ.2 i →
        AnalyticAt ℂ (fun t : (D × MPt) × H3ModQ =>
          (R t.1.1).squareCoord t.1.2 i (t.2 0,t.2 1)) (μ,q)) →
      let inChart := fun (μ : D × MPt) (σ : P1P1Chart) w i =>
        AtlasInChart (O μ.1).OY ((O μ.1).Q μ.2 σ.1 σ.2 w) i
      let f := fun i j (μ : D × MPt) (σ : P1P1Chart) w =>
        (O μ.1).rootTrans i j μ.2 σ.1 σ.2 w
      (∀ μ ∈ Pₛ, ∀ i j σ w, inChart μ σ w i → inChart μ σ w j →
        AnalyticAt ℂ (fun p : (D × MPt) × (ℂ × ℂ) => f i j p.1 σ p.2) (μ,w) ∧
        f i j μ σ w ≠ 0) →
      (∀ μ ∈ Pₛ, ∀ i σ w, inChart μ σ w i → f i i μ σ w = 1) →
      (∀ μ ∈ Pₛ, ∀ i j k σ w, inChart μ σ w i → inChart μ σ w j → inChart μ σ w k →
        f i j μ σ w * f j k μ σ w = f i k μ σ w) →
      (∀ μ ∈ Pₛ, ∀ i j σ σ' (w : ℂ × ℂ),
        (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
        inChart μ σ w i → inChart μ σ w j →
        f i j μ σ w = f i j μ σ' (p1p1Coord σ σ' w)) →
    (∀ b ∈ Ω, ∀ i j, ∀ y ∈ (A b).OOp i j,
      ∃ (Δ : Set D) (U : Set F1PhasePt), b ∈ Δ ∧ Δ ⊆ Ω ∧ y ∈ U ∧
        (∀ p ∈ Δ, U ⊆ (A p).OOp i j) ∧
        ∀ l : Fin 3, f4FamilyIsAnalytic 0 Δ U (fun p => (A p).phiOp i j (f1ZCoordY l))) →
      let back := fun b i j => h4AdUnit ((A b).OOp j i)
        (f1ZAdjoint 0 (f1ZProd 0 0 ((A b).COp j i j) ((A b).COp j j j))) ∘ (A b).phiOp j i
      H3PassiveInvertibleEdgesV5 Ω O back ∧
      (∀ b ∈ Ω, h4ReindexPointV1 (J b) (fun _ => 0) = (A b).central ∧
        OpIsLocallyStandardModuleAtV2 (O₀ b) 0 ∧ H3OriginAlgebraV4 (L b) (O₀ b)) ∧
      ∃ (G W : Set (D × MPt)) (V₀ : Set D),
        IsOpen G ∧ 0 ∈ G ∧ G ⊆ Pₛ ∧
        (∀ μ ∈ G, IsSkyChartCompatible (O μ.1).OY (O μ.1).phiY ((O μ.1).Q μ.2) ∧
          O μ.1 = O₀ μ.1 ∧ (O μ.1).Q μ.2 = Q μ ∧
          (O μ.1).coneLocSys μ.2 = (A μ.1).coneLocSys ∧
          (O μ.1).coneFrame μ.2 = (A μ.1).coneFrame ∧
          (O μ.1).coneFrame μ.2 ≠ 0) ∧
        (AnalyticOnNhd ℂ (fun b => (A b).coneFrame) Ω →
          AnalyticOnNhd ℂ (fun p => (O p.1).coneFrame p.2) G) ∧
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ Pₛ ∧ IsOpen V₀ ∧ 0 ∈ V₀ ∧

        ∃ (K : Set D) (V : Set (D × MPt)) (Qh : H1SkyHomogeneousPtV1 D → ι × (Fin 5 → ℂ)),
        IsOpen K ∧ 0 ∈ K ∧ K ⊆ Ω ∧
        H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O₀ b)) Qh ∧
        ∀ B : Set D, B.Nonempty → IsCompact B → B ⊆ K →
          ∃ (σᵢ Eᵢ : Type) (_ : Fintype σᵢ) (_ : Fintype Eᵢ)
            (Hᵢ : H3OriginAtlasV6 D ι σᵢ Eᵢ) (rᵢ ηᵢ tᵢ : ℝ),
            (∀ e, Hᵢ.liveEdge O e) ∧ Hᵢ.liveTriangles O ∧ Hᵢ.valid O R G B rᵢ ηᵢ tᵢ ∧
            H4OriginCoverV6 s Ω O Hᵢ ∧
            (
              let φ := fun i j p => f1ContactSymplect ((O p).phiY i j) ((O p).cY i j)
              let mul := f1ZProd 0 0
              let adj := f1ZAdjoint 0
              (∀ {i j k : ι} {B B' : Set D} {W I L W' I' L' : Set F1PhasePt}
                  {a b c a' b' c' : D → F1ZSym → F1ZSym} {U V R C U' V' R' C' : D → F1ZSym},
                H4OriginTriangleV6 O i j k B W I L a b c U V R C →
                H4OriginTriangleV6 O i j k B' W' I' L' a' b' c' U' V' R' C' →
                ∀ (Δ : Set D) (X Y Z : Set F1PhasePt), IsOpen Δ → Δ ⊆ Ω → Δ ⊆ B ∩ B' →
                IsOpen X → f1IsConic X → X ⊆ W ∩ W' →
                IsOpen Y → f1IsConic Y → Y ⊆ I ∩ I' →
                IsOpen Z → f1IsConic Z → Z ⊆ L ∩ L' →
                (∀ p ∈ Δ, MapsTo (φ i j p) X Y) → (∀ p ∈ Δ, MapsTo (φ j k p) Y Z) →
                let r := fun p => mul (adj (U p)) (U' p)
                let s := fun p => mul (adj (V p)) (V' p)
                let t := fun p => mul (adj (R p)) (R' p)
                let M := fun p => mul (r p) (a' p (s p))
                let H := fun p => mul (C p) (t p)
                H4OriginGaugeV6 Δ Y X (φ i j) a a' r ∧
                H4OriginGaugeV6 Δ Z Y (φ j k) b b' s ∧
                H4OriginGaugeV6 Δ Z X (φ i k) c c' t ∧
                h912SymbolEquationV1 0 Δ X (fun p => mul (M p) (C' p)) H ∧
                h912SymbolEquationV1 0 Δ X C' (fun p => mul (adj (M p)) (H p)) ∧
                (∀ p ∈ Δ, ∀ Q, g5IsNormalizedUnitary X Q →
                  (∀ A F, IsOpen A → f1IsConic A → A ⊆ Z →
                    IsOpen F → f1IsConic F → F ⊆ X → MapsTo (φ i k p) F A →
                    ∀ m P, f1ZIsAnalytic m A P → f1ZEqOn F (a' p (b' p P)) (g5Ad Q m (c' p P))) →
                  f1ZEqOn X Q (C' p)) ∧
                (a = a' → b = b' → c = c' → h912SymbolEquationV1 0 Δ X C C')) ∧
              ∀ {i j k l : ι} {B₁ B₂ B₃ B₄ : Set D}
                {W₁ I₁ L₁ W₂ I₂ L₂ W₃ I₃ L₃ W₄ I₄ L₄ : Set F1PhasePt}
                {a b c d e f : D → F1ZSym → F1ZSym}
                {U₁ V₁ R₁ C₁ U₂ V₂ R₂ C₂ U₃ V₃ R₃ C₃ U₄ V₄ R₄ C₄ : D → F1ZSym},
                H4OriginTriangleV6 O i j k B₁ W₁ I₁ L₁ a b c U₁ V₁ R₁ C₁ →
                H4OriginTriangleV6 O i k l B₂ W₂ I₂ L₂ c d f U₂ V₂ R₂ C₂ →
                H4OriginTriangleV6 O i j l B₃ W₃ I₃ L₃ a e f U₃ V₃ R₃ C₃ →
                H4OriginTriangleV6 O j k l B₄ W₄ I₄ L₄ b d e U₄ V₄ R₄ C₄ →
                ∀ (Δ : Set D) (X Y : Set F1PhasePt), IsOpen Δ → Δ ⊆ Ω →
                Δ ⊆ B₁ ∩ B₂ ∩ B₃ ∩ B₄ →
                IsOpen X → f1IsConic X → X ⊆ W₁ ∩ W₂ ∩ W₃ →
                IsOpen Y → f1IsConic Y → Y ⊆ I₁ ∩ W₄ → (∀ p ∈ Δ, MapsTo (φ i j p) X Y) →
                let H := fun p => mul (C₁ p) (C₂ p)
                let K := fun p => mul (a p (C₄ p)) (C₃ p)
                (∀ p ∈ Δ, g5IsNormalizedUnitary X (H p) ∧ g5IsNormalizedUnitary X (K p)) ∧
                h912SymbolEquationV1 0 Δ X H K) ∧
            (
              let H := Hᵢ
              let E := Eᵢ
              ∀ (e f g : E), H.left f = H.left e → H.right f = H.right e →
                H.left g = H.right f → H.right g = H.right e →
              let i := H.left e
              let j := H.right e
              let F := fun p => f1ContactSymplect ((O p).phiY (H.lab i) (H.lab j))
                  ((O p).cY (H.lab i) (H.lab j))
              let A := fun p => (O p).phiOp (H.lab i) (H.lab j)
              let M := fun p : D × MPt => h3FibreMoveV5 (O p.1) (H.lab i) (H.lab j)
              ∀ (Ω Δ : Set D) (S W S' W' : Set F1PhasePt)
                (a b : D → F1ZSym → F1ZSym) (U V : D → F1ZSym),
              H4OriginGaugeV6 Ω S W F A a U → H4OriginGaugeV6 Δ S' W' F A b V →
              ∀ (L : Set D) (X Y : Set F1PhasePt),
              IsOpen L → L ⊆ Ω ∩ Δ →
              IsOpen X → f1IsConic X → X ⊆ S ∩ S' →
              IsOpen Y → f1IsConic Y → Y ⊆ W ∩ W' → (∀ p ∈ L, MapsTo (F p) Y X) →
              let mul := f1ZProd 0 0
              let adj := f1ZAdjoint 0
              let R := fun p => mul (adj (U p)) (V p)
              H4OriginGaugeV6 L X Y F a b R ∧
              h912SymbolEquationV1 0 L Y (fun p => mul (U p) (R p)) V ∧
              (∀ H : D → F1ZSym, f4FamilyIsAnalytic 0 L Y H →
                h912SymbolEquationV1 0 L Y (fun p => mul (R p) (mul (adj (V p)) (H p)))
                  (fun p => mul (adj (U p)) (H p))) ∧
              (∀ p ∈ L, ∀ Z, IsOpen Z → f1IsConic Z → Z ⊆ Y →
                (∀ Q, f1FirstUnitClass Z Q →
                  f1ModFNeg2 Z (g5Ad (U p) 0 Q) Q ∧ f1ModFNeg2 Z (g5Ad (V p) 0 Q) Q ∧
                  f1ModFNeg2 Z (g5Ad (R p) 0 Q) Q) ∧
                ∀ I, IsOpen I → f1IsConic I → I ⊆ X → MapsTo (F p) Z I →
                ∀ P, f1ZIsAnalytic 0 I P → f1FirstUnitClass I P →
                  f1FirstUnitClass Z (A p P) ∧ f1FirstUnitClass Z (a p P) ∧
                  f1FirstUnitClass Z (b p P) ∧
                  ∀ q ∈ Z, f1UnitLog (A p P) q = f1UnitLog P (F p q) ∧
                    f1UnitLog (a p P) q = f1UnitLog (A p P) q ∧
                    f1UnitLog (b p P) q = f1UnitLog (A p P) q) ∧

              ∀ p ∈ (H.tile e).W ∩ (H.tile f).W, p ∈ (H.tile g).W →
                p.1 ∈ L → ∀ q ∈ (H.tile e).X ∩ (H.tile f).X,
                (H.N i).f p (![0,q 0,q 1],![1,0,0]) ∈ Y →
                let y := M p q
                y ∈ (H.tile g).X →
                ∀ (N₀ : Set (D × MPt)) (C₀ J₀ : Set H3ModQ),
                  IsOpen N₀ → p ∈ N₀ → IsOpen C₀ → q ∈ C₀ → IsOpen J₀ → y ∈ J₀ →
                ∃ (N : Set (D × MPt)) (s : ℝ) (J : Set H3ModQ) (w : ℝ),
                  let C := ball q s
                  let t := (H.tile e).send
                  let u := (H.tile f).send
                  let twisted := h4OriginTwistV6 (H.N i)
                  let act := h3OriginActionV6 (H.N i)
                  IsOpen N ∧ p ∈ N ∧ N ⊆ N₀ ∧ N ⊆ (H.tile e).W ∩ (H.tile f).W ∧
                  0 < s ∧ C ⊆ C₀ ∧ C ⊆ (H.tile e).X ∩ (H.tile f).X ∧
                  IsOpen J ∧ y ∈ J ∧ J ⊆ J₀ ∧ J ⊆ (H.tile e).S ∩ (H.tile f).S ∧ 0 < w ∧
                  (∀ m ∈ N, m.1 ∈ L ∧ MapsTo (M m) C J ∧ MapsTo ((H.N i).f m) (h3Tube C s s) Y ∧
                    H3OriginSemilinearV6 (H.N i) m (H.N j) m C J s s w w (F m.1) (A m.1) (t m) ∧
                    H3OriginSemilinearV6 (H.N i) m (H.N j) m C J s s w w (F m.1) (A m.1) (u m) ∧
                    ∀ d v, opModIsAnalytic d (h1SymbolCone J) v →
                      opModEqOn (h1SymbolCone C) (t m v) (u m v)) ∧
                  ∀ (d : ℤ) (v : D × MPt → OpModSec), h4JointModuleFamilyV1 N J d v →
                    H4OriginModuleEquationV6 N C d (fun m => t m (v m)) (fun m => u m (v m)) ∧
                    H4OriginModuleEquationV6 N C d (fun m => twisted U t m (v m))
                      (fun m => act m (R m.1) (twisted V u m (v m)))) ∧
            (
              let H := Hᵢ
              let meets := fun l m (q w : H3ModQ) =>
                P1P1Same (H.angle l).1 (H.angle l).2 (q 0,q 1) (H.angle m).1 (H.angle m).2 (w 0,w 1)
              let pair := fun l m => {y | y ∈ H.core l ∧ ∃ w, (y.1,w) ∈ H.core m ∧ meets l m y.2 w}
              let K := fun l m n => pair l m ∩ pair l n
              let M := fun x y (p : D × MPt) => h3FibreMoveV5 (O p.1) (H.lab x) (H.lab y)
              let F := fun x y t => f1ContactSymplect ((O t).phiY (H.lab x) (H.lab y))
                ((O t).cY (H.lab x) (H.lab y))
              let A := fun x y t => (O t).phiOp (H.lab x) (H.lab y)
              let jets := fun (Δ : Set D) (A : Set F1PhasePt) (U : D → F1ZSym) =>
                h912SymbolEquationV1 0 Δ A (fun p => f1ZProd 0 0 (f1ZAdjoint 0 (U p)) (U p))
                  (fun _ => f1ZOne) ∧
                h912SymbolEquationV1 0 Δ A (fun p => f1ZProd 0 0 (U p) (f1ZAdjoint 0 (U p)))
                  (fun _ => f1ZOne) ∧
                ∀ L G, IsOpen L → L ⊆ Δ → IsOpen G → f1IsConic G → G ⊆ A →
                  ∀ Q : D → F1ZSym, (∀ p ∈ L, f1ZEqOn G (Q p) (U p)) →
                    h912SymbolEquationV1 0 L G U Q ∧ h912SymbolEquationV1 0 L G
                      (fun p => f1ZAdjoint 0 (U p)) (fun p => f1ZAdjoint 0 (Q p))
              let choice := fun (b : D) (i j : ι) (z : F1PhasePt) (T : Set D)
                  (S N V W : Set F1PhasePt) (k l : D → F1ZSym → F1ZSym) =>
                let f := fun p => f1ContactSymplect (s.phi p i j) (s.c p i j)
                let g := fun p => f1ContactSymplect (s.phi p j i) (fun w => (s.c p i j (s.phi p j i w))⁻¹)
                b ∈ T ∧ T ⊆ Ω ∧ z ∈ W ∧ f b z ∈ V ∧ S ⊆ f1ConicSector ∧ N ⊆ f1ConicSector ∧
                h912InverseEdgeV1 T S N V W f g k l ∧ H3ConicPairV5 T W V f g k l ∧
                (∀ p ∈ T, ∀ q ∈ V, f p (g p q) = q) ∧
                ∀ (O : D → IndependentOperatorTuple ι) (back : D → ι → ι → F1ZSym → F1ZSym),
                  (∀ p ∈ Ω, (O p).phiY = s.phi p ∧ (O p).cY = s.c p) →
                  H3PassiveInvertibleEdgesV5 Ω O back → z ∈ (O b).OOp i j →
                  let F := fun p => f1ContactSymplect ((O p).phiY i j) ((O p).cY i j)
                  ∃ (Δ : Set D) (A B : Set F1PhasePt) (U : D → F1ZSym),
                    b ∈ Δ ∧ Δ ⊆ T ∧ z ∈ A ∧ A ⊆ W ∧ B ⊆ V ∧
                    (∀ p ∈ Δ, A ⊆ (O p).OOp i j ∧ B ⊆ (O p).OOp j i) ∧
                    H4OriginGaugeV6 Δ B A F (fun p => (O p).phiOp i j) k U ∧ jets Δ A U
              let retained := fun (p : D) (u v : ι) (x : F1PhasePt) (Δ : Set D) (A B : Set F1PhasePt)
                  (a : D → F1ZSym → F1ZSym) (U : D → F1ZSym) =>
                (∃ T S N Y X l, choice p u v x T S N Y X a l ∧ Δ ⊆ T ∧ A ⊆ X ∧ B ⊆ Y) ∧
                (∀ q ∈ Δ, A ⊆ (O q).OOp u v ∧ B ⊆ (O q).OOp v u) ∧ jets Δ A U

              let fits := fun (l m n : Fin H.M) (δ : ℝ) (window : Set ((D × MPt) × H3ModQ)) =>
                ∃ x ∈ K l m n, ∃ e f g,
                  H.left e = H.slot l ∧ H.right e = H.slot n ∧ H.left f = H.slot l ∧
                  H.right f = H.slot m ∧ H.left g = H.slot m ∧ H.right g = H.slot n ∧
                  let p := x.1
                  let q := x.2
                  let i := H.left e
                  let j := H.right f
                  let k := H.right e
                  let y := M i j p q
                  let w := M i k p q
                  let z := (H.N i).f p (![0,q 0,q 1], ![1,0,0])
                  (p,y) ∈ H.core m ∧ (p,w) ∈ H.core n ∧ M j k p y = w ∧
                  ∃ a b c U V R' Δ W I L Ct,
                    p.1 ∈ Δ ∧ z ∈ W ∧ F i j p.1 z ∈ I ∧ F i k p.1 z ∈ L ∧ Δ ⊆ Ω ∧
                    H4OriginTriangleV6 O (H.lab i) (H.lab j) (H.lab k) Δ W I L a b c U V R' Ct ∧
                    retained p.1 (H.lab i) (H.lab j) z Δ W I a U ∧
                    retained p.1 (H.lab j) (H.lab k) (F i j p.1 z) Δ I L b V ∧
                    retained p.1 (H.lab i) (H.lab k) z Δ W L c R' ∧
                    ∃ (N : Set (D × MPt)) (r t u : ℝ), window = N ×ˢ ball q r ∧
                      let X := ball q r
                      let Y := ball y t
                      let Z := ball w u
                      let T := (H.tile f).send
                      let B := (H.tile g).send
                      let J := (H.tile e).send
                      let K := fun d => (O d).COp (H.lab i) (H.lab j) (H.lab k)
                      let act := h3OriginActionV6 (H.N i)
                      let T' := h4OriginTwistV6 (H.N i) U T
                      let B' := h4OriginTwistV6 (H.N j) V B
                      let J' := h4OriginTwistV6 (H.N i) R' J
                      IsOpen N ∧ p ∈ N ∧ N ⊆ (H.tile e).W ∩ (H.tile f).W ∩ (H.tile g).W ∧
                      0 < r ∧ 0 < t ∧ 0 < u ∧ r ≤ δ ∧ t ≤ δ ∧ u ≤ δ ∧
                      (∀ m ∈ N, m.1 ∈ Δ ∧ MapsTo ((H.N i).f m) (h3Tube X r r) W ∧
                        MapsTo ((H.N j).f m) (h3Tube Y t t) I ∧ MapsTo ((H.N k).f m) (h3Tube Z u u) L ∧
                        MapsTo (M i j m) X Y ∧ MapsTo (M j k m) Y Z ∧ MapsTo (M i k m) X Z) ∧
                      H4OriginSideV6 (H.N i) (H.N j) N X Y r t (F i j) (A i j) a U T ∧
                      H4OriginSideV6 (H.N j) (H.N k) N Y Z t u (F j k) (A j k) b V B ∧
                      H4OriginSideV6 (H.N i) (H.N k) N X Z r u (F i k) (A i k) c R' J ∧
                      (∀ m ∈ N, ∀ d v, opModIsAnalytic d (h1SymbolCone Z) v →
                        opModEqOn (h1SymbolCone X) (T m (B m v)) (act m (K m.1) (J m v)) ∧
                        opModEqOn (h1SymbolCone X) (T' m (B' m v)) (act m (Ct m.1) (J' m v))) ∧
                      ∀ d v, h4JointModuleFamilyV1 N Z d v →
                        H4OriginModuleEquationV6 N X d (fun m => T m (B m (v m)))
                          (fun m => act m (K m.1) (J m (v m))) ∧
                        H4OriginModuleEquationV6 N X d (fun m => T' m (B' m (v m)))
                          (fun m => act m (Ct m.1) (J' m (v m)))

              ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧
                ∃ pool : Fin H.M → Fin H.M → Fin H.M → Finset (Set ((D × MPt) × H3ModQ)),
                (∀ l m n, ∀ w ∈ pool l m n, IsOpen w ∧ fits l m n δ w) ∧
                (∀ l m n, ∀ x ∈ K l m n, ∃ w ∈ pool l m n, closedBall x ρ ⊆ w) ∧
                (∀ {I : Type} (p : I → D × MPt) (θ : I → P1P1Chart) (q : I → ℂ × ℂ),
                  (∀ i, p i ∈ B ×ˢ closedBall (0 : MPt) rᵢ) →
                  ∃ (l : I → Fin H.M) (u : I → H3ModQ) (W : I → Set ((D × MPt) × H3ModQ)),
                    ∀ i, P1P1Same (θ i).1 (θ i).2 (q i) (H.angle (l i)).1 (H.angle (l i)).2
                        (u i 0, u i 1) ∧ closedBall (p i,u i) ηᵢ ⊆ H.core (l i) ∧
                      W i ∈ pool (l i) (l i) (l i) ∧ closedBall (p i,u i) ρ ⊆ W i) ∧
                ∀ {X I : Type} [MetricSpace X] [Finite I] (C : Set X)
                  (p : I → X → (D × MPt) × H3ModQ), IsCompact C → (∀ i, ContinuousOn (p i) C) →
                  ∃ (ε : ℝ) (A : Finset C), 0 < ε ∧
                    (∀ x ∈ C, ∃ y ∈ A, closedBall x ε ⊆ ball y.val (2*ε)) ∧
                    ∀ y ∈ A, ∀ i, ∀ l m n, p i y.val ∈ K l m n →
                      ∃ w ∈ pool l m n, ∀ x ∈ C ∩ closedBall y.val (2*ε),
                        closedBall (p i x) (ρ/2) ⊆ w) ∧
            ∃ (k : ℕ) (e : GenerationParam k ≃L[ℂ] D) (W : Set D) (r : ℝ) (g₀ : D → MetricField)
              (a : GenerationInput k),
              IsOpen W ∧ B ⊆ W ∧ IsCompact (closure W) ∧ closure W ⊆ Ω ∧
              0 < r ∧ W ×ˢ ball (0 : MPt) r ⊆ V ∧
              (∀ i j, AnalyticOnNhd ℂ (fun p : D × MPt => g₀ p.1 p.2 i j) (W ×ˢ ball 0 r)) ∧
              (∀ b ∈ W, CalibratedAffineRecovers (opToCalibratedAffine (O₀ b)) (g₀ b) ∧
                IsMarkedEinsteinGerm (L b) (g₀ b)) ∧
              IsBoundedGenerationInput a ∧ a.retained = e ⁻¹' closure W ∧
              (∀ b, a.label (e.symm b) = L b) ∧
              (∀ b ∈ W, generationPlus (a.input (e.symm b)) = germPlusRecord (L b) (g₀ b) ∧
                generationMinus (a.input (e.symm b)) = germMinusRecord (L b) (g₀ b)) ∧
              ∃ (ha : IsGenerationInput a) (u : SameSourceAnalyticRequest P a)
                (v : SameSourceOverlapRequest u.Tc) (d : ℝ) (N : ℕ)
                (Y : GenerationParam k → ℂ → IndependentOperatorTuple (Fin N)),
                0 < d ∧
                (∀ r₀ : ℝ, 1 < r₀ → ∃ Δ : ConditionedDiagramData k Empty Empty Empty Empty,
                  IsConditionedFiniteDiagram a r₀ Δ) ∧
                ∀ {I J B' M : Type} [Fintype I] [Fintype J] [Fintype B'] [Fintype M]
                  (r₀ : ℝ) (Δ : ConditionedDiagramData k I J B' M),
                IsConditionedFiniteDiagram a r₀ Δ →
                ∃ (W' : Set (GenerationParam k)) (Tin : ℝ) (m : ℕ) (γ : Type) (fin : Fintype γ),
                letI := fin
                let a₀ := {a with base := W'}
                let sites := (a.retained ×ˢ closedBall (0 : ℂ) 1) ×ˢ ({0} : Set MPt)
                1 < Tin ∧ Tin ≤ r₀ ∧ W' ⊆ a.base ∧ a.retained ⊆ W' ∧ IsGenerationInput a₀ ∧
                IsConditionedFiniteDiagram a₀ Tin Δ ∧
                (∀ i j l v, IsOpen {z : (GenerationParam k × ℂ) × F1PhasePt |
                  z.1 ∈ W' ×ˢ ball (0 : ℂ) Tin ∧ z.2 ∈ (Y z.1.1 z.1.2).O4Op i j l v}) ∧
                ∃ H : H1BoundedIndependentFamilyRelativeV2 (α := γ) (β := Fin m)
                    a₀ Tin 1 Δ (fun p t => t * a.label p) Y sites,
                  (let Kβ := a₀.retained ×ˢ Metric.closedBall (0 : ℂ) 1
                      let Zβ := Kβ ×ˢ ({0} : Set MPt)
                      ∃ (H₀ : H1BoundedIndependentFamilyRelativeV2 (α := γ) (β := Fin m) a₀ Tin 1 Δ (fun p (t : ℂ) => t * a.label p) Y Zβ)
                        (nβ : γ → ℕ) (wβ : ∀ c, Fin (nβ c) → Thm912QuantizedWindowV1 k (Fin N)),
                        H₀.base.pointCore = Zβ ∧
                        H₀.base.pointCore = H.base.pointCore ∩ {s | s.2 = 0} ∧
                        (∀ i, H₀.base.labelledCore i = H.base.labelledCore i ∩ {u | u.1.2 = 0}) ∧
                        (∀ c, H₀.base.rootCore c = H.base.rootCore c ∩ {u | u.1.2 = 0}) ∧
                        H₀.param = H.param ∧ H₀.skyParent = H.skyParent ∧
                        H₀.torsorParent = H.torsorParent ∧ H₀.base.pointParent = H.base.pointParent ∧
                        H₀.base.opParent = H.base.opParent ∧ H₀.base.localGenerator = H.base.localGenerator ∧
                        H₀.base.rootAtlas.index = H.base.rootAtlas.index ∧
                        H₀.base.rootAtlas.X = H.base.rootAtlas.X ∧ H₀.base.rootAtlas.V = H.base.rootAtlas.V ∧
                        H₀.base.rootAtlas.standard = H.base.rootAtlas.standard ∧
                        H₀.base.rootAtlas.flat = H.base.rootAtlas.flat ∧
                        (∀ c, HEq (H₀.base.rootAtlas.line c) (H.base.rootAtlas.line c)) ∧
                        Thm912QuantizedBetaCoverV1Projective Can β H₀ nβ wβ ∧
                        (∀ s ∈ H₀.base.pointCore, ∃ e : MPt ≃L[ℂ] MPt,
                          let P := thm912MarkInV1 s.2 e
                          P 0 = s.2 ∧ IsIndependentOperatorObjectV2 ((fun p (t : ℂ) => t * a.label p) s.1.1 s.1.2)
                            (h4ReindexPointV1 (Y s.1.1 s.1.2) P)) ∧
                        ∀ p ∈ Kβ,
                          let s : H1PassivePointV1 k := (p,0)
                          let Q := Y p.1 p.2
                          let Λ := (fun p (t : ℂ) => t * a.label p) p.1 p.2
                          ∃ hQ : IsIndependentOperatorObjectV2 Λ Q,
                            (∃ old : H4OriginalRootAtEndpointV1 (α := γ) Q 0,
                              h4EndpointKeepsRootAtlasV1 H.base.rootAtlas s old) ∧
                            ∀ old : H4OriginalRootAtEndpointV1 (α := γ) Q 0,
                              (h4EndpointKeepsRootAtlasV1 H.base.rootAtlas s old ↔
                                h4EndpointKeepsRootAtlasV1 H₀.base.rootAtlas s old) ∧
                              Thm912ReindexedRootV1 (O := Q) id old old ∧
                              Thm912PhysicalSkyV1Projective Can β H₀ nβ wβ s Λ id id old hQ) ∧
                  IsH1SeparatedAtRetainedIncidenceV1Projective H ∧
                  H4WholeIncidenceMovingAtV1Projective H ∧
                  Thm912LorentzWithSharedRootsAtV2Projective P pick Can β H ∧
                  Thm912EveryRetainedFibreAtV2Projective P pick Can β H ∧
                  H.base.pointCore = sites ∧ H.param = W' ×ˢ ball (0 : ℂ) Tin ∧
                  H.skyParent = (W' ×ˢ ball (0 : ℂ) Tin) ×ˢ ball (0 : MPt) d ∧
                  let Z := fun b => Y (e.symm b) 1
                  (∀ b ∈ W, ∀ x ∈ ball (0 : MPt) d,
                    OpIsLocallyStandardModuleAtV2 (Z b) x ∧ (h4HasOrder0SymbolLawAt (Z b) x ∧
              ((∀ i j q, (Z b).rootTrans i j x ((Z b).modPatch i).1 ((Z b).modPatch i).2 q =
                h4P1RootTrans ((Z b).modPatch i) ((Z b).modPatch j)
                  (p1p1Coord ((Z b).modPatch i) ((Z b).modPatch i) q)) ∧
              (Z b).coneFrame x = 1 ∧
              (∀ i (q : ℂ × ℂ) (V : Set H3ModQ), IsOpen V → IsPreconnected V →
                (![q.1,q.2] : H3ModQ) ∈ V → IsCompact (closure V) →
                (∀ z ∈ closure V, ((z 0,z 1),(1 : ℂ)) ∈ (Z b).modDom x i) →
                  ∃ r θ φ st, H1ChosenStraighteningV1 (Z b) x i q V r θ φ st id id))) ∧
              (∀ i j, (Z b).OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ (Z b).OY i j}) ∧
              (∀ i j l, (Z b).O3Op i j l = {q ∈ f1ConicSector |
                f1PhaseToContact q ∈ (Z b).OY i j ∧
                (Z b).phiY i j (f1PhaseToContact q) ∈ (Z b).OY j l ∧ f1PhaseToContact q ∈ (Z b).OY i l})) ∧
                  ∃ (ρ : ℝ) (g₁ : D → MetricField), 0 < ρ ∧
                    (∀ i j, AnalyticOnNhd ℂ (fun p : D × MPt => g₁ p.1 p.2 i j) (W ×ˢ ball 0 ρ)) ∧
                    (∀ b ∈ W, IsIndependentOperatorObjectV2 (L b) (Z b) ∧
                      CalibratedAffineRecovers (opToCalibratedAffine (Z b)) (g₁ b) ∧
                      IsMarkedEinsteinGerm (L b) (g₁ b) ∧
                      germPlusRecord (L b) (g₁ b) = germPlusRecord (L b) (g₀ b) ∧
                      germMinusRecord (L b) (g₁ b) = germMinusRecord (L b) (g₀ b) ∧
                      ∃ hp : e.symm b ∈ pick.domain a ha u v,
                        HasGeneratedFibreReturnV4 (L b) (pick.operator a ha u v (e.symm b) hp) (Z b) (g₁ b)) ∧
                    ∃ (s : Finset B) (U : B → Set D) (ε η lo hi δ : ℝ),

                      0 < δ ∧ δ < η ∧ δ ≤ rᵢ ∧
                      0 < ε ∧ 0 < η ∧ η ≤ ε ∧ 0 < lo ∧ lo ≤ hi ∧
                      (B ⊆ ⋃ t ∈ s, U t) ∧
                      (∃ J : Finset (Set D), (∀ K ∈ J, IsCompact K ∧ ∃ t ∈ s, K ⊆ B ∩ U t) ∧
                        ∃ ρ : ℝ, 0 < ρ ∧ ∀ b ∈ B, ∃ K ∈ J, B ∩ closedBall b ρ ⊆ K) ∧
                      ∀ t ∈ s, IsOpen (U t) ∧ t.val ∈ U t ∧
                        IsCompact (closure (U t)) ∧ closure (U t) ⊆ W ∧
                        ∃ F G : D × MPt → MPt,

                          (∀ b ∈ B ∩ closure (U t), ∀ x ∈ closedBall (0 : MPt) δ,
                            O b = O₀ b ∧ (b,x) ∈ B ×ˢ closedBall (0 : MPt) rᵢ ∧
                            let y : H1PassivePointV1 k := ((e.symm b, 1),F (b,x))
                            y ∈ H.base.pointParent ∧
                            G (b,F (b,x)) = x ∧ F (b,G (b,x)) = x ∧
                            ∀ l m w, ∃ (u : Fin Hᵢ.M) (z : H3ModQ) (c : γ) (w' : H3ModQ),
                              let A := H.base.rootAtlas
                              let j := A.index c
                              let i := Hᵢ.slot u
                              let φ := (Z b).modPatch j
                              P1P1Same l m w (Hᵢ.angle u).1 (Hᵢ.angle u).2 (z 0,z 1) ∧
                              closedBall ((b,x),z) ηᵢ ⊆ Hᵢ.core u ∧ ((b,x),z) ∈ Hᵢ.U i ∧
                              Hᵢ.g i (b,x) z ≠ 0 ∧
                              Hᵢ.g i (b,x) z ^ 2 = (R b).squareCoord x (Hᵢ.lab i) (z 0,z 1) ∧
                              P1P1Same l m w φ.1 φ.2 (w' 0,w' 1) ∧ y ∈ A.X c ∧ w' ∈ A.V c ∧
                              opModPrincipal 0 (A.standard c y (H.base.localGenerator c y)) (w' 0,w' 1) 1 ≠ 0) ∧
                          (∀ y ∈ closure (U t) ×ˢ closedBall (0 : MPt) ε,
                            AnalyticAt ℂ F y ∧ AnalyticAt ℂ G y ∧
                            G (y.1,F y) = y.2 ∧ F (y.1,G y) = y.2 ∧
                            ∀ n, h5JetEq n y Prod.snd (fun z => G (z.1,F z)) ∧
                              h5JetEq n y Prod.snd (fun z => F (z.1,G z))) ∧
                          (∀ (V : Set D) (s : ℝ) (F' G' : D × MPt → MPt),
                            IsOpen V → V ⊆ W → 0 < s →
                            (∀ b ∈ V, IsFixedMarkIsometryVia (fun x => F' (b,x)) (g₀ b) (g₁ b)) →
                            (∀ y ∈ V ×ˢ ball (0 : MPt) s, AnalyticAt ℂ F' y ∧ AnalyticAt ℂ G' y ∧
                              G' (y.1, F' y) = y.2 ∧ F' (y.1, G' y) = y.2) →
                            ∀ y ∈ (U t ∩ V) ×ˢ ball (0 : MPt) (min ε s),
                              F y = F' y ∧ G y = G' y ∧
                              F =ᶠ[𝓝 y] F' ∧ G =ᶠ[𝓝 y] G' ∧
                              (∀ n, h5JetEq n y F F' ∧ h5JetEq n y G G') ∧
                              ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
                                (read : D × MPt → X),
                                AnalyticAt ℂ (fun q : D × MPt => read (q.1,F q)) y →
                                ∀ n, h5JetEq n y (fun q => read (q.1,F q)) (fun q => read (q.1,F' q))) ∧
                          (∀ b ∈ closure (U t), ∀ x ∈ ball (0 : MPt) η,
                            let A := H.base.rootAtlas
                            let s : H1PassivePointV1 k := ((e.symm b,1),0)
                            let t : H1PassivePointV1 k := ((e.symm b,1),F (b,x))
                            let Zb := Z b
                            t ∈ H.base.pointParent ∧ OpIsLocallyStandardModuleAtV2 Zb t.2 ∧
                            ∀ l m (q : ℂ × ℂ), ∃ (c : γ) (u : H3ModQ),
                              let i := A.index c
                              let Z := (A.line c).frame
                              (s,u) ∈ H.base.rootCore c ∧
                              (Zb.modPatch i = (Y s.1.1 s.1.2).modPatch i) ∧
                              P1P1Same l m q (Zb.modPatch i).1 (Zb.modPatch i).2 (u 0,u 1) ∧
                              t ∈ A.X c ∧ u ∈ A.V c ∧ ((u 0,u 1),(1 : ℂ)) ∈ Zb.modDom t.2 i ∧
                              opModPrincipal 0 (A.standard c t (H.base.localGenerator c t)) (u 0,u 1) 1 ≠ 0 ∧
                              lo ≤ ‖Z.line (t,u) 1‖ ∧ ‖Z.line (t,u) 1‖ ≤ hi ∧
                              lo ≤ ‖Z.relativeSquare (t,u)‖ ∧ ‖Z.relativeSquare (t,u)‖ ≤ hi ∧
                              lo ≤ ‖Z.baseFrame t‖ ∧ ‖Z.baseFrame t‖ ≤ hi) ∧
                          let ξ := fun p : D × MPt => ((e.symm p.1,(1 : ℂ)),F p)
                          (∃ S : Set (D × MPt),
                            IsOpen S ∧ S = U t ×ˢ ball (0 : MPt) η ∧
                            MapsTo ξ S H.skyParent ∧
                            (∀ p ∈ S, OpIsLocallyStandardModuleAtV2 (Z p.1) (F p)) ∧
                            AnalyticOnNhd ℂ (fun p => (Z p.1).coneFrame (F p)) S ∧
                            ∃ R : H1SlitProjectiveCalibrationAtlasV1 (α := γ)
                                (fun p : D × MPt => Z p.1) F (fun p i q => p ∈ S ∧ (ξ p,q) ∈ H.base.labelledCore i),
                              R.flat = H.base.rootAtlas.flat ∘ ξ ∧
                              ∀ c, R.index c = H.base.rootAtlas.index c ∧
                                R.X c = S ∩ ξ ⁻¹' H.base.rootAtlas.X c ∧ R.V c = H.base.rootAtlas.V c ∧
                                (∀ p, R.standard c p = H.base.rootAtlas.standard c (ξ p)) ∧
                                (∀ p q, (R.line c).frame.line (p,q) = (H.base.rootAtlas.line c).frame.line (ξ p,q)) ∧
                                (∀ p q, (R.line c).frame.relativeSquare (p,q) =
                                  (H.base.rootAtlas.line c).frame.relativeSquare (ξ p,q)) ∧
                                (∀ p, (R.line c).frame.baseFrame p = (H.base.rootAtlas.line c).frame.baseFrame (ξ p)) ∧
                                (∀ p ∈ R.X c, ∀ q ∈ R.V c,
                                  opModPrincipal 0 (R.standard c p (H.base.localGenerator c (ξ p))) (q 0,q 1) 1 ≠ 0) ∧
                                h4JointModuleFamilyV1 (R.X c) (R.V c) 0
                                  (fun p => R.standard c p (H.base.localGenerator c (ξ p))) ∧
                                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ =>
                                  (Z p.1.1).skyFrame (F p.1) (R.index c) (p.2 0,p.2 1)) (R.X c ×ˢ R.V c) ∧
                                ∀ j : Fin 5, AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ =>
                                  h1CoordSymbolActionReadV2 H.base c j (ξ p.1,p.2)) (R.X c ×ˢ R.V c)) ∧
                          ∃ hmap : D → CalibratedAffineHom ι (Fin N),
                            (∀ b ∈ B ∩ U t, ∀ (l : Fin Hᵢ.M) (v : H3ModQ), ((b,(0 : MPt)),v) ∈ Hᵢ.core l →
                              let s := ((e.symm b,(1 : ℂ)),(0 : MPt))
                              let A := H.base.rootAtlas
                              let i := Hᵢ.lab (Hᵢ.slot l)
                              let φ := (O b).modPatch i
                              let C := Hᵢ.N (Hᵢ.slot l)
                              ∃ (c : γ) (w : H3ModQ) (m : H3JointVertexV5 (D × MPt)),
                                let j := A.index c
                                let ψ := (Z b).modPatch j
                                let ct := fun y => Hᵢ.g (Hᵢ.slot l) y v
                                let cs := fun y : D × MPt =>
                                  (A.line c).frame.line (((e.symm y.1,1),F y),w) 1
                                (s,w) ∈ H.base.rootCore c ∧
                                AtlasMapsTo (O b).OY (O b).phiY (Z b).OY (Z b).phiY (hmap b).Vsrc (hmap b).f
                                  ((O b).Q 0 φ.1 φ.2 (v 0,v 1)) ((Z b).Q 0 ψ.1 ψ.2 (w 0,w 1)) ∧
                                m.V ⊆ A.V c ∧ (∀ y ∈ m.W, ((e.symm y.1,1),F y) ∈ A.X c ∩ H.skyParent) ∧
                                H4MovingReturnAtV6 O Z F hmap i j C m b v w ct cs) ∧
                            (∀ K : Set D, IsCompact K → K ⊆ B ∩ U t →
                            let fits := fun (l : Fin Hᵢ.M) (box : Set ((D × MPt) × H3ModQ)) =>
                              ∃ b ∈ K, ∃ v : H3ModQ, ((b,(0 : MPt)),v) ∈ Hᵢ.core l ∧
                              let s := ((e.symm b,(1 : ℂ)),(0 : MPt))
                              let A := H.base.rootAtlas
                              let i := Hᵢ.lab (Hᵢ.slot l)
                              let φ := (O b).modPatch i
                              let C := Hᵢ.N (Hᵢ.slot l)
                              ∃ (c : γ) (w : H3ModQ) (m : H3JointVertexV5 (D × MPt)),
                                let j := A.index c
                                let ψ := (Z b).modPatch j
                                let ct := fun y => Hᵢ.g (Hᵢ.slot l) y v
                                let cs := fun y : D × MPt =>
                                  (A.line c).frame.line (((e.symm y.1,1),F y),w) 1
                                (s,w) ∈ H.base.rootCore c ∧
                                AtlasMapsTo (O b).OY (O b).phiY (Z b).OY (Z b).phiY (hmap b).Vsrc (hmap b).f
                                  ((O b).Q 0 φ.1 φ.2 (v 0,v 1)) ((Z b).Q 0 ψ.1 ψ.2 (w 0,w 1)) ∧
                                m.V ⊆ A.V c ∧ (∀ y ∈ m.W, ((e.symm y.1,1),F y) ∈ A.X c ∩ H.skyParent) ∧
                                H4MovingReturnBoxV6 O Z F hmap i j C m b v w ct cs box
                            ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ δ ∧ ρ ≤ rᵢ ∧ ∀ l,
                              ∃ A : Finset (Set ((D × MPt) × H3ModQ)),
                                (∀ W ∈ A, IsOpen W ∧ fits l W) ∧
                                ∀ b ∈ K, ∀ x ∈ closedBall (0 : MPt) ρ, ∀ v, ((b,x),v) ∈ Hᵢ.core l →
                                  ∃ W ∈ A, closedBall ((b,x),v) ρ ⊆ W) ∧
                          ∀ b ∈ closure (U t),
                            let h := hmap b
                            let O1 := O₀ b
                            let O2 := Z b
                            let C := opToCalibratedAffine O1
                            let D := opToCalibratedAffine O2
                            let Lam := L b
                            IsFixedMarkIsometryVia (fun x => F (b,x)) (g₀ b) (g₁ b) ∧
                            ∃ (g : CalibratedAffineHom (Fin N) ι)
                              (R : H4OriginalRootAtEndpointV1 (α := γ) O2 0),
                              h4EndpointKeepsRootAtlasV1 H.base.rootAtlas ((e.symm b, 1), 0) R ∧
                              (∃ hZ : IsIndependentOperatorObjectV2 Lam O2,
                                let B₀ := β Lam O2 R hZ
                                IsValidJ6eObjectBetaEntry Lam O2 R Can B₀ ∧
                                g₁ b =ᶠ[𝓝 (0 : MPt)] B₀.gE ∧
                                ∃ h₁ : IsMarkedEinsteinGerm Lam (g₁ b),
                                  Can Lam (g₁ b) h₁ = Can Lam B₀.gE B₀.hgE) ∧
                              IsCalibratedAffineComparison C D h ∧ IsCalibratedAffineComparison D C g ∧
                              h.base =ᶠ[𝓝 (0 : MPt)] (fun x => F (b,x)) ∧
                              g.base =ᶠ[𝓝 (0 : MPt)] (fun x => G (b,x)) ∧
                              (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id ∧ (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id ∧
                              (
                                let Y := h4ReindexPointV1 O2 (fun x => F (b,x))
                                let D' := opToCalibratedAffine Y
                                let h' := {h with base := id}
                                let g' := {g with base := id}
                                IsIndependentOperatorObjectV2 Lam Y ∧
                                IsCalibratedAffineComparison C D' h' ∧ IsCalibratedAffineComparison D' C g' ∧
                                CalibratedAffineComparisonGermEq C C (h4CompAffHom D' h' g') (idCalibratedAffineHom C) ∧
                                CalibratedAffineComparisonGermEq D' D' (h4CompAffHom C g' h') (idCalibratedAffineHom D') ∧
                                h4ReindexPointV1 Y (fun _ => 0) = h4ReindexPointV1 O2 (fun _ => 0) ∧
                                (∀ x, h4ReindexPointV1 Y (fun _ => x) = h4ReindexPointV1 O2 (fun _ => F (b,x))) ∧
                                ∀ x, Y.Q x = O2.Q (F (b,x)) ∧ Y.tau x = O2.tau (F (b,x)) ∧
                                  Y.modDom x = O2.modDom (F (b,x)) ∧ Y.modAct x = O2.modAct (F (b,x)) ∧
                                  Y.tauMod x = O2.tauMod (F (b,x)) ∧
                                  (∀ i j, Y.rootTrans i j x = O2.rootTrans i j (F (b,x)) ∧
                                    Y.rootSquareId i j x = O2.rootSquareId i j (F (b,x)) ∧
                                    Y.baseCanonFactor i j x = O2.baseCanonFactor i j (F (b,x)) ∧
                                    Y.totalCanonCocycle i j x = O2.totalCanonCocycle i j (F (b,x))) ∧
                                  Y.coneLocSys x = O2.coneLocSys (F (b,x)) ∧ Y.coneFrame x = O2.coneFrame (F (b,x)) ∧
                                  Y.skyFrame x = O2.skyFrame (F (b,x)) ∧
                                  (OpIsLocallyStandardModuleAtV2 Y x ↔ OpIsLocallyStandardModuleAtV2 O2 (F (b,x)))) ∧
                              (let Λ := Lam
                               let Z := O2
                               let O := O1
                               let κ := Fin N
                               let Y := h4ReindexPointV1 Z (fun x => F (b,x))
                               ∃ (hZ : IsIndependentOperatorObjectV2 Λ Z) (hY : IsIndependentOperatorObjectV2 Λ Y),
                                 ∃ S : H4OriginalRootAtEndpointV1 (α := γ) Y 0,
                                   S.keep = R.keep ∧ j6eTransportedRootAt R.atlas S.atlas ∧
                                   let B := β Λ Y S hY
                                   let D := β Λ Z R hZ
                                   let M := Can Λ B.gE B.hgE
                                   let N := Can Λ D.gE D.hgE
                                   let A := opToCalibratedAffine Y
                                   let E := opToCalibratedAffine Z
                                   let P := opToCalibratedAffine M.Q_can
                                   let Q := opToCalibratedAffine N.Q_can
                                     let i := {h with base := id}
                                     let j := {g with base := id}
                                     (∀ a, CalibratedAffineRecovers C a → a =ᶠ[𝓝 (0 : MPt)] B.gE) ∧
                                     ∀ {m n : ℕ} {r : Fin m → ι} {s : Fin n → κ}
                                       {U : Fin m → Set P9Pt} {V : Fin n → Set P9Pt}
                                       (R₁ : H3OriginRefinementV4 Λ O r U) (R₂ : H3OriginRefinementV4 Λ Z s V)
                                       (p : CalibratedAffineHom (Fin m) (Fin n)) (q : CalibratedAffineHom (Fin n) (Fin m)),
                                       let C₁ := opToCalibratedAffine R₁.object
                                       let C₂ := opToCalibratedAffine R₂.object
                                       p.base = h.base → q.base = g.base →
                                       IsCalibratedAffineComparison C₁ C₂ p → IsCalibratedAffineComparison C₂ C₁ q →
                                       let f := h4CompAffHom C₂ (h4CompAffHom C₁ (h4CompAffHom C j R₁.toHom) p) R₂.fromHom
                                       let u := h4CompAffHom C (h4CompAffHom C₁ (h4CompAffHom C₂ R₂.toHom q) R₁.fromHom) i
                                       let v := h4CompAffHom E (h4CompAffHom A B.data.h_betaInv f) D.data.h_beta
                                       let w := h4CompAffHom A (h4CompAffHom E D.data.h_betaInv u) B.data.h_beta
                                       let a := h4CompAffHom A i B.data.h_beta
                                       let a₁ := h4CompAffHom C R₁.fromHom a
                                       let a₂ := h4CompAffHom E R₂.fromHom D.data.h_beta
                                       IsCalibratedAffineComparison A E f ∧ IsCalibratedAffineComparison E A u ∧
                                       f.base = h.base ∧ u.base = g.base ∧
                                       CalibratedAffineComparisonGermEq A E f (h4CompAffHom C j h) ∧
                                       CalibratedAffineComparisonGermEq E A u (h4CompAffHom C g i) ∧
                                       IsFixedMarkIsometryVia f.base B.gE D.gE ∧ IsFixedMarkIsometryVia u.base D.gE B.gE ∧
                                       IsCalibratedAffineComparison P Q v ∧ IsCalibratedAffineComparison Q P w ∧
                                       v.base = h.base ∧ w.base = g.base ∧
                                       CalibratedAffineComparisonGermEq P P (h4CompAffHom Q v w) (idCalibratedAffineHom P) ∧
                                       CalibratedAffineComparisonGermEq Q Q (h4CompAffHom P w v) (idCalibratedAffineHom Q) ∧
                                       CalibratedAffineComparisonGermEq C Q (h4CompAffHom E h D.data.h_beta) (h4CompAffHom P a v) ∧
                                       CalibratedAffineComparisonGermEq E P (h4CompAffHom C g a) (h4CompAffHom Q D.data.h_beta w) ∧
                                       CalibratedAffineComparisonGermEq C₁ Q (h4CompAffHom C₂ p a₂) (h4CompAffHom P a₁ v) ∧
                                       CalibratedAffineComparisonGermEq C₂ P (h4CompAffHom C₁ q a₁) (h4CompAffHom Q a₂ w) ∧
                                       CalibratedAffineComparisonGermEq A Q
                                         (h4CompAffHom E f D.data.h_beta) (h4CompAffHom P B.data.h_beta v) ∧
                                       CalibratedAffineComparisonGermEq E P
                                         (h4CompAffHom A u B.data.h_beta) (h4CompAffHom Q D.data.h_beta w) ∧
                                       ∃ (hM : (0 : MPt) ∈ M.W_can) (hN : (0 : MPt) ∈ N.W_can)
                                         (L : J6eFixedMarkLegData Λ Y Z) (K : J6eFixedMarkLegData Λ M.Q_can N.Q_can),
                                         let S' := M.oldQ_can 0 hM
                                         let R' := N.oldQ_can 0 hN
                                         IsValidJ6eFixedMarkLegData Λ Y Z f u S R L ∧
                                         IsValidJ6eFixedMarkLegData Λ M.Q_can N.Q_can v w S' R' K ∧
                                         IsValidJ6eFixedMarkLegData Λ Y M.Q_can B.data.h_beta B.data.h_betaInv S S' B.data.betaLeg ∧
                                         IsValidJ6eFixedMarkLegData Λ Z N.Q_can D.data.h_beta D.data.h_betaInv R R' D.data.betaLeg ∧
                                         J6eFixedMarkLegSquare Λ Y Z M.Q_can N.Q_can S R' L K B.data.betaLeg D.data.betaLeg ∧
                                         J6eFixedMarkLegSquare Λ Z Y N.Q_can M.Q_can R S' L.symm K.symm D.data.betaLeg B.data.betaLeg) ∧
                              let rt := fun (_ : MPt) (i : Fin N) (q : H3ModQ) =>
                                (∃ a, (id : Fin N → Fin N) a = i) ∧ ((q 0,q 1),(1 : ℂ)) ∈ O2.modDom 0 i
                              ∃ Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin N × γ)
                                  (fun _ : MPt => O2) (fun _ => (0 : MPt)) rt,
                                h4RootSliceStandardAtV1 Ct ∧ (∀ s, Ct.flat s = R.atlas.flat 0) ∧
                                (∀ i b, Ct.index (i,b) = i) ∧
                                Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 ∧
                                ∀ {α : Type} [Fintype α] {rs : MPt → ι → H3ModQ → Prop}
                                   (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs),
                                   h4RootSliceStandardAtV1 Cs →
                                   (∀ i (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O1.modDom 0 i → rs 0 i ![q.1,q.2]) →
                                   Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
                                 ∃ (m n : ℕ) (ref1 : Fin m → ι) (ref2 : Fin n → (Fin N))
                                   (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
                                   (R1 : H3OriginRefinementV4 Lam O1 ref1 U1) (R2 : H3OriginRefinementV4 Lam O2 ref2 U2)
                                   (hTo : CalibratedAffineHom (Fin m) (Fin n)) (hFrom : CalibratedAffineHom (Fin n) (Fin m))
                                   (kTo : Fin m → Fin n → F1ZSym → F1ZSym) (kFrom : Fin n → Fin m → F1ZSym → F1ZSym)
                                   (TTo : Fin m → Fin m → Fin n → Fin n → F1ZSym)
                                   (TFrom : Fin n → Fin n → Fin m → Fin m → F1ZSym),
                                   let C' := opToCalibratedAffine R1.object
                                   let D' := opToCalibratedAffine R2.object
                                   IsOpFiniteRefinementV2 O1 R1.object ref1 ∧ IsOpFiniteRefinementV2 O2 R2.object ref2 ∧
                                   h4c2cIsQuantizedOperatorArrow R1.object R2.object 1 (fun _ => 1) id id hTo 1 kTo ∧
                                   h4c2cIsQuantizedOperatorArrow R2.object R1.object 1 (fun _ => 1) id id hFrom 1 kFrom ∧
                                   h4c2cHasOperatorOverlapUnits R1.object R2.object hTo kTo TTo ∧
                                   h4c2cHasOperatorOverlapUnits R2.object R1.object hFrom kFrom TFrom ∧
                                   hTo.base = h.base ∧ hFrom.base = g.base ∧
                                   CalibratedAffinePhysicalArrowGermEq C' D' (hTo, 1)
                                     (h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom, 1) ∧
                                   CalibratedAffinePhysicalArrowGermEq D' C' (hFrom, 1)
                                     (h4CompAffHom C (h4CompAffHom D R2.fromHom g) R1.toHom, 1) ∧
                                   CalibratedAffineComparisonGermEq C' C'
                                     (h4CompAffHom D' hTo hFrom) (idCalibratedAffineHom C') ∧
                                   CalibratedAffineComparisonGermEq D' D'
                                     (h4CompAffHom C' hFrom hTo) (idCalibratedAffineHom D') ∧
                                   ∃ (hTo0 : hTo.base 0 = 0) (hFrom0 : hFrom.base 0 = 0)
                                     (α' β' : Type) (fa : Fintype α') (fb : Fintype β'),
                                     letI := fa
                                     letI := fb
                                     let retain1 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
                                     let retain2 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a
                                     ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
                                       (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
                                       (old1 : α' → α) (old2 : β' → (Fin N × γ)),
                                       let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => hTo.base 0) retain2 :=
                                         hTo0.symm ▸ N2
                                       let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => hFrom.base 0) retain1 :=
                                         hFrom0.symm ▸ N1
                                       (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                                       (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                                       (∀ a s q, (N1.line a).frame.line (s,q) = (Cs.line (old1 a)).frame.line (0,q)) ∧
                                       (∀ a s q, (N2.line a).frame.line (s,q) = (Ct.line (old2 a)).frame.line (0,q)) ∧
                                       (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                                       h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
                                       IsCalibratedAffineComparison C' D' hTo ∧ IsCalibratedAffineComparison D' C' hFrom ∧
                                       h4HasSliceGluedModuleMapsV1 R1.object R2.object hTo kTo TTo N1 Cto ∧
                                       h4HasSliceGluedModuleMapsV1 R2.object R1.object hFrom kFrom TFrom N2 Cfrom



open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxHeartbeats 18500000
set_option maxRecDepth 14000


private theorem part6
    (raw : T_h_4_retained_identity_diagram_v6)
    (kept : T_h_4_retained_return_v6)
    (pull : T_h_4_pull_relative_sky_v6)
    (boxes : T_h_4_finite_return_boxes_v6) :
    given6 := by
  classical
  intro Can β pres src pick payload ret D ι _ _ _ seed S A init hA Q geom
  have o := @raw Can β pres src payload ret D ι _ _ _ seed S A init hA Q geom
  intro Ω L τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang tests back
  have q := o Ω L τ c lift hΩ h₀ hsub hs ha hu hcal P R op hp subP loc sq an units coc ang tests
  obtain ⟨G,W,V₀,a⟩ := q.2.2
  obtain ⟨K,V,Qh,h⟩ := a.2.2.2.2.2.2.2.2.2.2
  refine ⟨q.1,q.2.1,G,W,V₀,a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2.2.2.1,
    K,V,Qh,h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro B ne cB sub
  obtain ⟨σ,E,fs,fe,H,r,η,t,hb⟩ := h.2.2.2.2 B ne cB sub
  refine ⟨σ,E,fs,fe,H,r,η,t,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2.1,hb.2.2.2.2.2.2.1,?_⟩
  refine Exists.imp ?_ hb.2.2.2.2.2.2.2
  intro k h1x0
  refine Exists.imp ?_ h1x0
  intro e h1x1
  refine Exists.imp ?_ h1x1
  intro W₀ h1x2
  refine Exists.imp ?_ h1x2
  intro r₀ h1x3
  refine Exists.imp ?_ h1x3
  intro g₀ h1x4
  refine Exists.imp ?_ h1x4
  intro a₀ h1
  refine ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.1,h1.2.2.2.2.1,h1.2.2.2.2.2.1,h1.2.2.2.2.2.2.1,h1.2.2.2.2.2.2.2.1,h1.2.2.2.2.2.2.2.2.1,h1.2.2.2.2.2.2.2.2.2.1,h1.2.2.2.2.2.2.2.2.2.2.1,h1.2.2.2.2.2.2.2.2.2.2.2.1,?_⟩
  refine Exists.imp ?_ h1.2.2.2.2.2.2.2.2.2.2.2.2
  intro ha₀ h2x0
  refine Exists.imp ?_ h2x0
  intro u h2x1
  refine Exists.imp ?_ h2x1
  intro v h2x2
  refine Exists.imp ?_ h2x2
  intro d h2x3
  refine Exists.imp ?_ h2x3
  intro N h2x4
  refine Exists.imp ?_ h2x4
  intro Y h2
  refine ⟨h2.1,h2.2.1,?_⟩

  intro I J' B' M _ _ _ _ r₁ Δ good
  refine Exists.imp ?_ (h2.2.2 r₁ Δ good)
  intro W₁ h3x0
  refine Exists.imp ?_ h3x0
  intro Tin h3x1
  refine Exists.imp ?_ h3x1
  intro m h3x2
  refine Exists.imp ?_ h3x2
  intro γ h3x3
  refine Exists.imp ?_ h3x3
  intro fin h3
  refine ⟨h3.1,h3.2.1,h3.2.2.1,h3.2.2.2.1,h3.2.2.2.2.1,h3.2.2.2.2.2.1,h3.2.2.2.2.2.2.1,?_⟩
  refine Exists.imp ?_ h3.2.2.2.2.2.2.2
  intro H₀ h4
  refine ⟨h4.1,h4.2.1,h4.2.2.1,h4.2.2.2.1,h4.2.2.2.2.1,h4.2.2.2.2.2.1,h4.2.2.2.2.2.2.1,h4.2.2.2.2.2.2.2.1,h4.2.2.2.2.2.2.2.2.1,?_⟩
  refine Exists.imp ?_ h4.2.2.2.2.2.2.2.2.2
  intro ρ h5x0
  refine Exists.imp ?_ h5x0
  intro g₁ h5
  refine ⟨h5.1,h5.2.1,h5.2.2.1,?_⟩
  refine Exists.imp ?_ h5.2.2.2
  intro s h6x0
  refine Exists.imp ?_ h6x0
  intro U h6x1
  refine Exists.imp ?_ h6x1
  intro ε h6x2
  refine Exists.imp ?_ h6x2
  intro η₀ h6x3
  refine Exists.imp ?_ h6x3
  intro lo h6x4
  refine Exists.imp ?_ h6x4
  intro hi h6x5
  refine Exists.imp ?_ h6x5
  intro δ h6
  refine ⟨h6.1,h6.2.1,h6.2.2.1,h6.2.2.2.1,h6.2.2.2.2.1,h6.2.2.2.2.2.1,h6.2.2.2.2.2.2.1,h6.2.2.2.2.2.2.2.1,h6.2.2.2.2.2.2.2.2.1,
    boxes.2.2 B s U cB (fun t ht => (h6.2.2.2.2.2.2.2.2.2 t ht).1) h6.2.2.2.2.2.2.2.2.1,?_⟩

  intro j hj
  have h7 := h6.2.2.2.2.2.2.2.2.2 j hj
  refine ⟨h7.1,h7.2.1,h7.2.2.1,h7.2.2.2.1,?_⟩
  refine Exists.imp ?_ h7.2.2.2.2
  intro F h8x0
  refine Exists.imp ?_ h8x0
  intro G₁ h8
  refine ⟨h8.1,h8.2.1,h8.2.2.1,h8.2.2.2.1,h8.2.2.2.2.1,?_⟩

  have on := h8.2.2.2.2.2
  let hmap := fun b : D => if hb : b ∈ closure (U j) then (on b hb).2.choose
    else (on j.val (subset_closure h7.2.1)).2.choose
  have eq (b : D) (hb : b ∈ closure (U j)) :
      hmap b = (on b hb).2.choose := dite_eq_left hb
  let _ : Fintype γ := fin
  let Z := fun b => Y (e.symm b) 1
  have each : ∀ b ∈ B ∩ U j, ∀ (l : Fin H.M) (v : H3ModQ), ((b,(0 : MPt)),v) ∈ H.core l →
                              let s := ((e.symm b,(1 : ℂ)),(0 : MPt))
                              let A := H₀.base.rootAtlas
                              let i := H.lab (H.slot l)
                              let φ := (O b).modPatch i
                              let C := H.N (H.slot l)
                              ∃ (c : γ) (w : H3ModQ) (m : H3JointVertexV5 (D × MPt)),
                                let j₀ := A.index c
                                let ψ := (Z b).modPatch j₀
                                let ct := fun y => H.g (H.slot l) y v
                                let cs := fun y : D × MPt =>
                                  (A.line c).frame.line (((e.symm y.1,1),F y),w) 1
                                (s,w) ∈ H₀.base.rootCore c ∧
                                AtlasMapsTo (O b).OY (O b).phiY (Z b).OY (Z b).phiY (hmap b).Vsrc (hmap b).f
                                  ((O b).Q 0 φ.1 φ.2 (v 0,v 1)) ((Z b).Q 0 ψ.1 ψ.2 (w 0,w 1)) ∧
                                m.V ⊆ A.V c ∧ (∀ y ∈ m.W, ((e.symm y.1,1),F y) ∈ A.X c ∩ H₀.skyParent) ∧
                                H4MovingReturnAtV6 O Z F hmap i j₀ C m b v w ct cs := by
    intro b bm
    let ξ := fun y : D => (e.symm y,(1 : ℂ))
    have ax : AnalyticAt ℂ ξ b := (e.symm.analyticAt _).prod analyticAt_const
    have bW := h7.2.2.2.1 (subset_closure bm.2)
    have bΩ := h1.2.2.2.1 (subset_closure bW)
    have bp : (b,(0:MPt)) ∈ V := h1.2.2.2.2.2.1 ⟨bW,mem_ball_self h1.2.2.2.2.1⟩
    have anF := (h8.2.1 (b,0) ⟨subset_closure bm.2,mem_closedBall_self
      (le_of_lt h6.2.2.2.1)⟩).1
    have center : (ξ b, (0:MPt)) ∈ H₀.base.pointCore := by
      rw [h4.2.2.2.2.2.1]
      refine ⟨⟨?_,by simp [ξ,Metric.mem_closedBall]⟩,rfl⟩
      change e.symm b ∈ a₀.retained
      rw [h1.2.2.2.2.2.2.2.2.2.1]
      change e (e.symm b) ∈ closure W₀
      rw [e.apply_symm_apply]
      exact subset_closure bW
    have same (x : D) (hx : x ∈ Ω) : O x = O₀ x := by
      dsimp only [O]
      rw [Set.indicator_of_mem hx]
      rfl
    have co := pull (@id D) (fun p => opToCalibratedAffine (O p)) hΩ
      (fun _ h => h) (fun _ _ => analyticAt_id)
      (fun y hy => congrArg opToCalibratedAffine (same y hy)) h.2.2.2.1
    refine kept H₀ H O R ξ F hmap L b hb.2.2.1 co ⟨bΩ,bp⟩ bm.1 ax anF center
      (fun i => loc i b bΩ) ?_
    filter_upwards [h7.1.eventually_mem bm.2,hΩ.eventually_mem bΩ] with y hy hΩy
    have comp := (on y (subset_closure hy)).2.choose_spec
    obtain ⟨g,R₂,hr⟩ := comp
    rw [same y hΩy,eq _ (subset_closure hy)]
    exact ⟨hcal y hΩy,(q.2.1 y hΩy).2.2,hr.2.2.1,hr.2.2.2.2.1⟩
  refine ⟨hmap,each,?_,?_⟩
  · intro K₀ cp sub fits
    have core := hb.2.2.1.2.2.2.2.2.1
    obtain ⟨ρ,pos,pool⟩ := boxes.2.1 H.core K₀ fits (fun l => (core l).1) cp (by
      intro b bb l v hv
      obtain ⟨c,w,n,hc,mc,sv,sw,rc⟩ := each b (sub bb) l v hv
      obtain ⟨W,o,m,eq⟩ := boxes.1 _ _ _ _ _ _ _ _ _ _ _ _ _ rc
      exact ⟨W,o,m,b,bb,v,hv,c,w,n,hc,mc,sv,sw,eq⟩)
    have hp := h6.1
    refine ⟨min ρ δ,lt_min pos hp,min_le_right _ _,(min_le_right _ _).trans h6.2.2.1,?_⟩
    intro l
    obtain ⟨A,valid,choose⟩ := pool l
    refine ⟨A,valid,?_⟩
    intro b h x hx v hv
    obtain ⟨W,m,g⟩ := choose b h x (closedBall_subset_closedBall (min_le_left _ _) hx) v hv
    exact ⟨W,m,(closedBall_subset_closedBall (min_le_left _ _)).trans g⟩
  · intro b bU
    dsimp only
    rw [eq b bU]
    exact ⟨(on b bU).1,(on b bU).2.choose_spec⟩



open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 9500000
set_option maxRecDepth 12000

theorem S_h_4_generated_identity_parent_v6_v1
    (hyp0 : T_h_4_retained_identity_diagram_v6)
    (hyp1 : T_h_4_retained_return_v6)
    (hyp2 : T_h_4_pull_relative_sky_v6)
    (hyp3 : T_h_4_finite_return_boxes_v6)
    (hyp4 : T_h_3_centered_geometry_v6) :
    T_h_4_generated_identity_parent_v6 := by
  have prescribed := (part6 hyp0 hyp1 hyp2 hyp3)
  have center : T_h_3_centered_geometry_v6 := hyp4
  intro Can β P src pick shared generated D ι _ _ _ s S A init hA hS ana
  obtain ⟨Q,hc,h0,hi,hg,hgrid,classifies⟩ := center s S init hS ana
  refine ⟨Q,hc,h0,hi,hg,hgrid,@classifies,?_⟩
  intro Ω L τ c lift ho hz hs h
  refine prescribed Can β src shared generated s S A init hA Q
    ⟨h0,hi,hg,hgrid⟩ Ω L τ c lift ho hz hs ?_
  intro b hb
  obtain ⟨u,o,p,a,k⟩ := h b hb
  exact ⟨u,o,p,a,k,hc b⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
