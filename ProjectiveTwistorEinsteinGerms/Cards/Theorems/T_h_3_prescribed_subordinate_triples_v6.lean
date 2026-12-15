module
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_prepared_h2_generators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_single_simple_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

/-- The subordinate triples of H.3 for any prescribed relative incidence.
Only geometric regularity and separation of the four marked images are
used. The ten-dimensional auxiliary normalization is not imposed on the sky. -/
def T_h_3_prescribed_subordinate_triples_v6 : Prop :=
  let Germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
      (p : F) (q q' : F1PhasePt) (K : F → F1ZSym → F1ZSym) :=
    ∃ (Ω : Set F) (S U : Set F1PhasePt)
      (Φ Ψ : F → P9Pt → P9Pt) (c : F → P9Pt → ℂ),
      let f := fun μ => f1ContactSymplect (Φ μ) (c μ)
      IsOpen Ω ∧ p ∈ Ω ∧ IsOpen S ∧ f1IsConic S ∧ S ⊆ f1ConicSector ∧
      IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector ∧ q ∈ U ∧ f p q = q' ∧
      (∀ μ ∈ Ω, MapsTo (f μ) U S) ∧
      (∀ μ ∈ Ω, f1IsSheafLocalOpMap S U (K μ) (f μ)) ∧
      (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun μ => K μ (f1ZCoordY l))) ∧
      ∀ μ ∈ Ω, ∀ z ∈ U,
        let y := f1PhaseToContact z
        ∃ (B : Set F) (r : ℝ),
          IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          c μ y ≠ 0 ∧
          (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
            p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2)
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι) (Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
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
    ∀ (Ω : Set D) (L : D → ℂ) (S : D → RawCentralContactSeed ι)
      (A : ∀ b, H3InitialSimpleV4 (S b))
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
    ∀ (P : Set (D × MPt)) (R : ∀ b, H3GeometricRootV4 (O b)),
      IsOpen P → 0 ∈ P → (∀ μ ∈ P, μ.1 ∈ Ω ∧ μ.2 ∈ (R μ.1).base) →
      (∀ i, ∀ b ∈ Ω, ∀ᶠ b' in 𝓝 b, (O b').modPatch i = (O b).modPatch i) →
      (∀ μ ∈ P, ∀ i, ∀ q : H3ModQ, ((q 0,q 1), (1 : ℂ)) ∈ (O μ.1).modDom μ.2 i →
        AnalyticAt ℂ (fun t : (D × MPt) × H3ModQ =>
          (R t.1.1).squareCoord t.1.2 i (t.2 0,t.2 1)) (μ,q)) →
      let inChart := fun (μ : D × MPt) (σ : P1P1Chart) w i =>
        AtlasInChart (O μ.1).OY ((O μ.1).Q μ.2 σ.1 σ.2 w) i
      let f := fun i j (μ : D × MPt) (σ : P1P1Chart) w =>
        (O μ.1).rootTrans i j μ.2 σ.1 σ.2 w
      (∀ μ ∈ P, ∀ i j σ w, inChart μ σ w i → inChart μ σ w j →
        AnalyticAt ℂ (fun p : (D × MPt) × (ℂ × ℂ) => f i j p.1 σ p.2) (μ,w) ∧
        f i j μ σ w ≠ 0) →
      (∀ μ ∈ P, ∀ i σ w, inChart μ σ w i → f i i μ σ w = 1) →
      (∀ μ ∈ P, ∀ i j k σ w, inChart μ σ w i → inChart μ σ w j → inChart μ σ w k →
        f i j μ σ w * f j k μ σ w = f i k μ σ w) →
      (∀ μ ∈ P, ∀ i j σ σ' (w : ℂ × ℂ),
        (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
        inChart μ σ w i → inChart μ σ w j →
        f i j μ σ w = f i j μ σ' (p1p1Coord σ σ' w)) →
      let Old := fun (μ : D × MPt) =>
            let Y := O μ.1
            f1IsStructuredQuantization Y.UOp Y.OOp Y.O3Op Y.O4Op Y.phiOp Y.COp
              (opClassicalSymbolMap Y.phiY Y.cY) ∧
            (∀ i j, f1IsSheafLocalOpMap (Y.UOp j) (Y.OOp i j) (Y.phiOp i j)
              (f1ContactSymplect (Y.phiY i j) (Y.cY i j))) ∧
            (∀ i j k X Z,
              IsOpen X → f1IsConic X → X ⊆ Y.UOp k →
              IsOpen Z → f1IsConic Z → Z ⊆ Y.O3Op i j k →
              MapsTo (f1ContactSymplect (Y.phiY i k) (Y.cY i k)) Z X →
              ∀ m P, f1ZIsAnalytic m X P →
                f1ZEqOn Z (Y.phiOp i j (Y.phiOp j k P))
                  (g5Ad (Y.COp i j k) m (Y.phiOp i k P))) ∧
            (∀ (a b c : ι) (σ : P1P1Chart) (w : ℂ × ℂ),
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) c →
              Y.rootTrans a b μ.2 σ.1 σ.2 w * Y.rootTrans b c μ.2 σ.1 σ.2 w =
                Y.rootTrans a c μ.2 σ.1 σ.2 w) ∧
            (∀ (a b : ι) (σ σ' : P1P1Chart) (w : ℂ × ℂ),
              (σ.1 ≠ σ'.1 → w.1 ≠ 0) → (σ.2 ≠ σ'.2 → w.2 ≠ 0) →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) a →
              AtlasInChart Y.OY (Y.Q μ.2 σ.1 σ.2 w) b →
              Y.rootTrans a b μ.2 σ.1 σ.2 w =
                Y.rootTrans a b μ.2 σ'.1 σ'.2 (p1p1Coord σ σ' w))
      (∀ μ ∈ P, Old μ ∧ O μ.1 = O₀ μ.1 ∧ (O μ.1).Q μ.2 = Q μ) ∧
      (∀ b, (b,(0 : MPt)) ∈ P →
        H3RootDataV4 (O b) ∧ IsH3PointAlgebroidV4 (L b) (O b) ∧
        let O := O b
        let x : MPt := 0
        ∃ (n : ℕ) (j : Fin n → ι) (z : Fin n → ℂ × ℂ) (r : Fin n → ℝ),
          let same := fun (β : P1P1Chart) (w : ℂ × ℂ) (l : Fin n) (y : ℂ × ℂ) =>
            P1P1Same β.1 β.2 w (O.modPatch (j l)).1 (O.modPatch (j l)).2 y
          let K := fun (β : P1P1Chart) (a : Fin 3 → Fin n) =>
            {u : H3ModQ | u ∈ closedBall 0 2 ∧ ∀ b, ∃ y ∈ closedBall (z (a b)) (r (a b)),
              same β (u 0, u 1) (a b) y}
          (∀ l, 0 < r l ∧ ∀ y ∈ closedBall (z l) (r l), (y, (1 : ℂ)) ∈ O.modDom x (j l)) ∧
          (∀ (β : P1P1Chart) w, ∃ l, ∃ y ∈ ball (z l) (r l), same β w l y) ∧
          (∀ β a, IsCompact (K β a)) ∧
          (∀ (a : Fin 3 → Fin n) (β : P1P1Chart) w,
            (∀ b, ∃ y ∈ closedBall (z (a b)) (r (a b)), same β w (a b) y) →
            ∃ γ, ∃ u ∈ K γ a, P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1)) ∧
          ∀ (Rcal : H3GeometricRootV4 O) (R : ℝ), 1 < R →
          let patch := fun (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι)
              (A : Set H3ModQ) (δ : ℝ) =>
            ∃ (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
              (U X Parent : Fin 3 → Set F1PhasePt)
              (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
              (F FInv : Fin 3 → OpModSec → OpModSec)
              (Clock : ∀ a, H3ActualChartClockV1 (G a) R (Parent a))
              (frame : Fin 3 → MPt × H3ModQ → ℂ)
              (Ω : Set MPt) (r : ℝ) (V Vouter : Fin 3 → Set G1Q)
              (χ η : Fin 3 → Fin 3 → MPt → ℂ → G1Q → G1Q)
              (lam J : Fin 3 → Fin 3 → MPt → ℂ → G1Q → ℂ)
              (Nphase : Fin 3 → Set F1PhasePt) (rPhase : Fin 3 → ℝ)
              (MI : Fin 3 → Fin 3 → OpModSec → OpModSec)
              (Vflow0 Vflow1 Vflow2 VflowB : Fin 3 → Fin 3 → Set G1Q)
              (Astd : Set H3ModQ) (Cstd Dstd : Fin 3 → Set F1PhasePt),
              (1 + δ < r ∧ closedBall (0 : MPt) δ ⊆ Ω ∧
                ∀ z ∈ closedBall (0 : MPt) (2*δ), ∀ w ∈ A, ∀ a : Fin 3,
                  let q := ((G a).point z w).2.1
                  z ∈ (G a).W ∧ w ∈ (G a).VOld ∧
                  AtlasInChart O.OY (O.Q z β.1 β.2 (w 0,w 1)) (I a) ∧
                  q ∈ V a ∧ q ∈ (G a).VNew ∧ (G a).U (z,q) = w) ∧
              (
               let p₀ := h4ReferenceSkyPhaseV1 0 1
               let D := Metric.ball (0 : ℂ) r
               let ai := fun a => h4CentralContactLiftV1 (G a).J (G a).d
               let aiInv := fun a => h4CentralContactLiftV1 (G a).JInv (fun y => ((G a).d ((G a).JInv y))⁻¹)
               let Γ := fun a b t μ p =>
                 h4ContractionPhaseV1 (G b).contracted (-1) t μ
                   (aiInv b (f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
                     (ai a (h4ContractionPhaseV1 (G a).contracted 1 t μ p))))
               let φ := fun a b => (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
               let ψ := fun a b t μ => (Clock a).L t μ ∘ φ a b ∘ (Clock b).K t μ
               let B := fun a t μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 (G a).contracted (t,μ,q))
               let Δ := fun a b t μ => f1ZSub (B a t μ) (ψ a b t μ (B b t μ))
               let C := fun t μ => (Clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2)))
               let M := fun a b d f =>
                 opModToH3Form d ((F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) (opModOfH3Form d f))
               let raw := fun a b t μ d f =>
                 g2TangentEvol (fun v => Δ a b v μ) (χ a b μ) (η a b μ)
                   (lam a b μ) (J a b μ) (M a b d f) t
               let point := fun a z => ((G a).point z u).2.1
               let oldAngle := fun a z v =>
                 p1p1Coord β (O.modPatch (I a)) (((G a).U (z, v)) 0, ((G a).U (z, v)) 1)
               let e := fun a b t μ => g3LeadingCoeff (raw a b t μ 0) (point a (x + t • μ),1)
               let root := fun a b z q =>
                 let w := (G a).U (z,q)
                 let q' := ((G b).point z w).2.1
                 O.rootTrans (I a) (I b) z β.1 β.2 (w 0,w 1) * frame b (z,q') / frame a (z,q)
               let s := fun a b t μ => root a b (x + t • μ) (point a (x + t • μ))
               let τ := fun a b t μ d f => g1ModSmul (s a b t μ / e a b t μ) (raw a b t μ d f)
               let τInv := fun a b t μ d f =>
                 g1ModSmul (e a b t μ / s a b t μ)
                   (opModToH3Form d (MI a b (opModOfH3Form d
                     (g2TangentEvolInv (fun v => Δ a b v μ) (χ a b μ) (η a b μ)
                       (lam a b μ) (J a b μ) t f))))
               IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧ 1 < r ∧ r < R ∧
               (∀ a, IsOpen (V a) ∧ (0 : G1Q) ∈ V a ∧ V a ⊆ Vouter a ∧ IsOpen (Vouter a)) ∧
               (∀ a, IsOpen (U a) ∧ f1IsConic (U a) ∧ U a ⊆ f1ConicSector ∧ p₀ ∈ U a ∧
                 IsOpen (X a) ∧ f1IsConic (X a) ∧ X a ⊆ O.UOp (I a) ∧ Parent a ⊆ U a ∧
                 0 < rPhase a ∧ IsOpen (Nphase a) ∧ f1IsConic (Nphase a) ∧ p₀ ∈ Nphase a ∧
                 g1Tube (Vouter a) (rPhase a) (rPhase a) ⊆ Nphase a) ∧
               Nphase 0 ⊆ (Clock 0).Tgt ∧ Nphase 1 ⊆ (Clock 1).Inv ∧ Nphase 2 ⊆ (Clock 2).Inv ∧
               IsOpen Astd ∧ (0 : H3ModQ) ∈ Astd ∧
               (∀ a, let χstd := fun q : H3ModQ =>
                   let w := p1p1Coord β (O.modPatch (I a)) ((q + u) 0, (q + u) 1); (![w.1, w.2] : H3ModQ)
                 let Wstd := h1SymbolCone (χstd '' Astd); let Zstd := h1SymbolCone Astd
                 IsOpen (Cstd a) ∧ f1IsConic (Cstd a) ∧ Cstd a ⊆ U a ∧
                 IsOpen (Dstd a) ∧ f1IsConic (Dstd a) ∧ Dstd a ⊆ X a ∧
                 OpModDomLiftsInto O x (I a) (Dstd a) Wstd ∧
                 h4IsOpModSemiOn (Dstd a) Wstd Zstd (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
                 h4IsOpModSemiOn (Cstd a) Zstd Wstd h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
                 (∀ d v, opModIsAnalytic d Wstd v → opModEqOn Wstd (FInv a (F a v)) v) ∧
                 (∀ d v, opModIsAnalytic d Zstd v → opModEqOn Zstd (F a (FInv a v)) v)) ∧
               (∀ a b : Fin 3, a < b →
                 IsOpen (Vflow0 a b) ∧ (0 : G1Q) ∈ Vflow0 a b ∧ V a ⊆ Vflow1 a b ∧ Vflow2 a b ⊆ Vouter b ∧
                 (∀ A', IsOpen A' → A' ⊆ VflowB a b →
                   let Z := h1SymbolCone A'
                   let Mraw := F a ∘ O.tauMod x (I a) (I b) ∘ FInv b
                   h4IsOpModSemiOn (Nphase b) Z Z h4GermStdModAct h4GermStdModAct (φ a b) Mraw ∧
                   (∀ d v, opModIsAnalytic d Z v →
                     opModIsAnalytic d Z (Mraw v) ∧ opModIsAnalytic d Z (MI a b v) ∧
                     opModEqOn Z (MI a b (Mraw v)) v ∧ opModEqOn Z (Mraw (MI a b v)) v)) ∧
                 (F a ∘ O.tauMod x (I a) (I b) ∘ FInv b) opModGen0 0 (0, 0) 1 ≠ 0 ∧
                 (∀ i : Fin 2,
                   AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => χ a b p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
                   AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => η a b p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ VflowB a b)) ∧
                 AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => lam a b p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
                 AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => J a b p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ VflowB a b) ∧
                 (∀ μ ∈ Ω, g2IsTangentConeFlow D (Vflow0 a b) (Vflow1 a b) (Vflow2 a b) (VflowB a b)
                   (fun t => Δ a b t μ) (χ a b μ) (η a b μ) (lam a b μ) (J a b μ) ∧
                   ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                     g1ModEqOn (g1ConeDom (Vflow1 a b)) (raw a b 0 μ d f) (M a b d f))) ∧
               (∀ a b : Fin 3, a < b →
                 ∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                   (∀ n, AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1ModPt =>
                     τ a b p.1.2 p.1.1 d f n p.2.1 p.2.2) ((Ω ×ˢ D) ×ˢ g1ConeDom (Vflow1 a b))) ∧
                   (∀ (K : Set MPt) (A : Set ℂ) (B : Set G1ModPt), IsCompact K → K ⊆ Ω →
                     IsCompact A → A ⊆ D → (∀ t ∈ A, ∀ r ∈ Set.Icc (0 : ℝ) 1, (r : ℂ) * t ∈ A) →
                     IsCompact B → B ⊆ g1ConeDom (Vflow1 a b) →
                     ∃ M R, g1ModHasUniformGevrey (K ×ˢ A) B (fun p => τ a b p.2 p.1 d f) M R)) ∧
               ∀ t ∈ D, ∀ μ ∈ Ω,
                 let z := x + t • μ
                 z ∈ Rcal.base ∧
                 (∀ a, point a z ∈ V a ∧ AnalyticOnNhd ℂ (fun q => frame a (z, q)) (V a) ∧
                   ∀ q ∈ V a, frame a (z, q) ≠ 0 ∧
                     frame a (z, q) ^ 2 * Rcal.squareCoord z (I a) (oldAngle a z q) *
                       (g2JacQ (fun v => h1ProjectiveAngleV1 (oldAngle a z v, 1)) q).det = 1) ∧
                 f1IsLocalOpMap (Nphase 1) (Nphase 0) (ψ 0 1 t μ) (fun f p => f (Γ 0 1 t μ p)) ∧
                 f1IsLocalOpMap (Nphase 2) (Nphase 1) (ψ 1 2 t μ) (fun f p => f (Γ 1 2 t μ p)) ∧
                 f1IsLocalOpMap (Nphase 2) (Nphase 0) (ψ 0 2 t μ) (fun f p => f (Γ 0 2 t μ p)) ∧
                 f1ZIsAnalytic 0 (Nphase 0) (C t μ) ∧ f1FirstUnitClass (Nphase 0) (C t μ) ∧
                 f1ZEqOn (Nphase 0) (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
                 f1ZEqOn (Nphase 0) (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne ∧
                 (∀ m P, f1ZIsAnalytic m (Nphase 2) P →
                   f1ZEqOn (Nphase 0) (ψ 0 1 t μ (ψ 1 2 t μ P))
                     (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ)))) ∧
                 s 0 1 t μ * s 1 2 t μ = s 0 2 t μ ∧
                 (∀ q ∈ V 0, χ 0 1 μ t q ∈ V 1 →
                   root 0 1 z q * root 1 2 z (χ 0 1 μ t q) = root 0 2 z q) ∧
                 (∀ a b : Fin 3, a < b →
                   let Wsrc := g1ConeDom (Vouter b)
                   let Wtgt := g1ConeDom (Vouter a)
                   MapsTo (χ a b μ t) (V a) (Vouter b) ∧
                   (∀ q ∈ V a, χ a b μ t q = ((G b).point z ((G a).U (z, q))).2.1) ∧
                   (∀ q ∈ VflowB a b, η a b μ t q = ((G a).point z ((G b).U (z, q))).2.1) ∧
                   e a b t μ ≠ 0 ∧ s a b t μ ≠ 0 ∧
                   AnalyticOnNhd ℂ (root a b z) (V a) ∧
                   (∀ q ∈ V a, root a b z q ≠ 0 ∧ (root a b z q) ^ 2 = (g2JacQ (χ a b μ t) q).det ∧
                     g3LeadingCoeff (τ a b t μ 0) (q, 1) = root a b z q) ∧
                   (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g →
                     g1ModEqOn Wsrc f g → g1ModEqOn Wtgt (τ a b t μ d f) (τ a b t μ d g)) ∧
                   (∀ d f, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wtgt (τ a b t μ d f)) ∧
                   (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g →
                     g1ModEqOn Wtgt (τ a b t μ d (g1ModAdd f g)) (g1ModAdd (τ a b t μ d f) (τ a b t μ d g))) ∧
                   (∀ d c f, g1ModIsAnalytic d Wsrc f →
                     g1ModEqOn Wtgt (τ a b t μ d (g1ModSmul c f)) (g1ModSmul c (τ a b t μ d f))) ∧
                   (∀ m d P f, f1ZIsAnalytic m (Nphase b) P → g1ModIsAnalytic d Wsrc f →
                     g1ModEqOn Wtgt (τ a b t μ (m + d) (g1Act m P f)) (g1Act m (ψ a b t μ P) (τ a b t μ d f))) ∧
                   (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vflow2 a b)) f →
                     g1ModIsAnalytic d (g1ConeDom (Vflow1 a b)) (τInv a b t μ d f) ∧
                     g1ModEqOn (g1ConeDom (Vflow0 a b)) (τInv a b t μ d (τ a b t μ d f)) f ∧
                     g1ModEqOn (g1ConeDom (Vflow0 a b)) (τ a b t μ d (τInv a b t μ d f)) f)) ∧
                 (∀ d f, g1ModIsAnalytic d (g1ConeDom (Vouter 2)) f →
                   g1ModEqOn (g1ConeDom (V 0)) (τ 0 1 t μ d (τ 1 2 t μ d f))
                     (g3ActDeg0 (C t μ) (τ 0 2 t μ d f))))
          ∃ δ : ℝ, 0 < δ ∧ 1 + δ < R ∧
            (∀ μ ∈ closedBall (0 : MPt) δ, ∀ t ∈ closedBall (0 : ℂ) (1 + δ),
              x + t • μ ∈ closedBall (0 : MPt) (2 * δ)) ∧
            ∀ β a, ∃ (s : Finset (K β a)) (A : K β a → Set H3ModQ),
              (K β a ⊆ ⋃ u ∈ s, A u) ∧
              ∀ u ∈ s, IsOpen (A u) ∧ u.val ∈ A u ∧
                patch β u (j ∘ a) (A u) δ) ∧
      ∃ W : Set (D × MPt), IsOpen W ∧ 0 ∈ W ∧ W ⊆ P ∧
        ∀ B : Set D, IsCompact B → (∀ b ∈ B, (b,(0 : MPt)) ∈ W) →
          let X₀ := fun i => {p : (D × MPt) × H3ModQ | p.1 ∈ W ∧
            ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 i}
          ∀ {γ : Type} (lab : γ → ι) (dom : γ → Set ((D × MPt) × H3ModQ)),
            (∀ j, IsOpen (dom j)) →
            (∀ b ∈ B, ∀ i, ∀ u : H3ModQ, ((b,0),u) ∈ X₀ i →
              ∃ j, lab j = i ∧ ((b,0),u) ∈ dom j) →
          ∃ (n : ℕ) (slot : Fin n → γ) (σ : Fin n → P1P1Chart)
            (K : Fin n → Set ((D × MPt) × H3ModQ)) (r : ℝ),
            let ref := lab ∘ slot
            let same := fun (β : P1P1Chart) w (l : Fin n) (u : H3ModQ) =>
              P1P1Same β.1 β.2 w (σ l).1 (σ l).2 (u 0,u 1)
            let star := fun {m : ℕ} (a : Fin (m+1) → Fin n) (β : P1P1Chart) =>
              {t : (D × MPt) × H3ModQ | t.2 ∈ closedBall 0 2 ∧
                ∀ b, ∃ y : H3ModQ, (t.1,y) ∈ K (a b) ∧ same β (t.2 0,t.2 1) (a b) y}
            0 < r ∧
            (∀ i, IsCompact (K i) ∧ ∀ p ∈ K i, p ∈ dom (slot i) ∧ p ∈ X₀ (ref i) ∧ (O p.1.1).modPatch (ref i) = σ i) ∧
            (∀ p ∈ B ×ˢ ({0} : Set MPt), ∀ (β : P1P1Chart) w, ∃ i, ∃ u : H3ModQ, same β w i u ∧
              closedBall (p,u) r ⊆ K i) ∧
            (∀ m (a : Fin (m+1) → Fin n) β, IsCompact (star a β)) ∧
            (∀ m (a : Fin (m+1) → Fin n) p (β : P1P1Chart) w,
              (∀ b, ∃ y, (p,y) ∈ K (a b) ∧ same β w (a b) y) →
              ∃ γ, ∃ u : H3ModQ, (p,u) ∈ star a γ ∧ P1P1Same β.1 β.2 w γ.1 γ.2 (u 0,u 1)) ∧
          let X := fun a => X₀ (ref a) ∩ dom (slot a)
          let square := fun a (p : (D × MPt) × H3ModQ) =>
            (R p.1.1).squareCoord p.1.2 (ref a) (p.2 0, p.2 1)
          let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
            let s := (O μ.1).modPatch (ref a)
            let t := (O μ.1).modPatch (ref b)
            let u := p1p1Coord s t (q 0, q 1)
            (![u.1, u.2] : H3ModQ)
          let root := fun a b (μ : D × MPt) (q : H3ModQ) =>
            let A := O μ.1
            let s := A.modPatch (ref a)
            A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1)
          let edge := fun a b (p : (D × MPt) × H3ModQ) =>
            ((p.2 0, p.2 1), (1 : ℂ)) ∈ opModDomOv (O p.1.1) p.1.2 (ref a) (ref b)
          (∀ a, IsCompact (K a) ∧ K a ⊆ X a ∧ IsOpen (X a) ∧
            AnalyticOnNhd ℂ (square a) (X a) ∧
            ∀ p ∈ X a, p.1.2 ∈ (R p.1.1).base ∧
              ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1.1).modDom p.1.2 (ref a)) ∧
          (∀ a b, ∀ p ∈ X a, (p.1, move a b p.1 p.2) ∈ X b → edge a b p →
            let A := O p.1.1
            let s := A.modPatch (ref a)
            let r₂ := A.rootSquareId (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1)
            AnalyticAt ℂ (fun y : (D × MPt) × H3ModQ => root a b y.1 y.2) p ∧
            root a b p.1 p.2 ≠ 0 ∧ root a b p.1 p.2 ^ 2 = r₂ ∧
            A.totalCanonCocycle (ref a) (ref b) p.1.2 s.1 s.2 (p.2 0, p.2 1) =
              r₂ * A.baseCanonFactor (ref a) (ref b) p.1.2) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ S : ∀ a, Finset ↥(K a),
          let β := Σ a, ↥(S a)
          ∃ (Ω : β → Set (D × MPt)) (V : β → Set H3ModQ)
            (g : β → (D × MPt) → H3ModQ → ℂ),
            let U := fun i => Ω i ×ˢ V i
            let χ := fun (i j : β) => move i.1 j.1
            let value := fun (f : β → (D × MPt) → H3ModQ → ℂ) (i j : β) (μ : D × MPt) q =>
              root i.1 j.1 μ q * f i μ q / f j μ (χ i j μ q)
            let frame := fun (f : β → (D × MPt) → H3ModQ → ℂ) =>
              ∀ i, AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => f i p.1 p.2) (U i) ∧
                ∀ p ∈ U i, f i p.1 p.2 ≠ 0 ∧ f i p.1 p.2 ^ 2 = square i.1 p
            (∀ i, IsOpen (Ω i) ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
              i.2.val.val ∈ U i ∧ U i ⊆ X i.1) ∧
            (∀ a, ∀ z ∈ K a, ∃ c : ↥(S a), closedBall z δ ⊆ U ⟨a,c⟩) ∧
            frame g ∧
            (∀ i j (W : Set ((D × MPt) × H3ModQ)), W ⊆ U i →
              MapsTo (fun p => (p.1, χ i j p.1 p.2)) W (U j) →
              (∀ p ∈ W, edge i.1 j.1 p) →
              AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => χ i j p.1 p.2) W →
              AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => value g i j p.1 p.2) W ∧
              ∀ p ∈ W,
                let μ := p.1
                let q := p.2
                let A := O μ.1
                let a := ref i.1
                let b := ref j.1
                let s := A.modPatch a
                value g i j μ q ≠ 0 ∧
                value g i j μ q ^ 2 =
                  (fderiv ℂ (fun w => χ i j μ w 0) q ![1,0] * fderiv ℂ (fun w => χ i j μ w 1) q ![0,1] -
                   fderiv ℂ (fun w => χ i j μ w 0) q ![0,1] * fderiv ℂ (fun w => χ i j μ w 1) q ![1,0]) ∧
                A.totalCanonCocycle a b μ.2 s.1 s.2 (q 0, q 1) * square i.1 p =
                  value g i j μ q ^ 2 * square j.1 (μ, χ i j μ q) * A.baseCanonFactor a b μ.2) ∧
            (∀ f, frame f →
              let ε := fun i (p : (D × MPt) × H3ModQ) => f i p.1 p.2 / g i p.1 p.2
              (∀ i, AnalyticOnNhd ℂ (ε i) (U i) ∧ ∀ p ∈ U i, ε i p ^ 2 = 1) ∧
              ∀ i j, ∀ p ∈ U i, (p.1, χ i j p.1 p.2) ∈ U j →
                value f i j p.1 p.2 =
                  value g i j p.1 p.2 * ε i p / ε j (p.1, χ i j p.1 p.2)) ∧
            let patch := fun (a : β) (p : D × MPt) => (O p.1).modPatch (ref a.1)
            let shaft := B ×ˢ closedBall (0 : MPt) r
            ∃ (M : ℕ) (index : Fin M → β) (angle : Fin M → P1P1Chart)
              (core : Fin M → Set ((D × MPt) × H3ModQ)) (η : ℝ),
            let meets := fun (γ : P1P1Chart) w (l : Fin M) (u : H3ModQ) =>
              P1P1Same γ.1 γ.2 w (angle l).1 (angle l).2 (u 0,u 1)
            0 < η ∧
            (∀ l, IsCompact (core l) ∧ ∀ p ∈ core l,
              p ∈ U (index l) ∧ patch (index l) p.1 = angle l) ∧
            (∀ p ∈ shaft, ∀ (γ : P1P1Chart) w, ∃ l, ∃ u : H3ModQ, meets γ w l u ∧
              closedBall (p,u) η ⊆ core l) ∧
            let pair := fun (a b : Fin M) => {p : (D × MPt) × H3ModQ | p ∈ core a ∧
              ∃ y : H3ModQ, (p.1,y) ∈ core b ∧ meets (angle a) (p.2 0,p.2 1) b y}
            (∀ a b, IsCompact (pair a b)) ∧
            ∀ (I : Type)
              (lift lower : β → (D × MPt) → F1ZSym → F1ZSym)
              (back : D → ι → ι → F1ZSym → F1ZSym)
              (i k : I → β) (Ω : I → Set (D × MPt)) (Vs Vt : I → Set H3ModQ)
              (zs ts zt tt : I → ℝ)
              (Φ ΦInv : I → (D × MPt) → F1PhasePt → F1PhasePt)
              (χInv : I → (D × MPt) → H3ModQ → H3ModQ) (scale : I → (D × MPt) → H3ModQ → ℂ),
              let ref := fun i : β => ref i.1
              let send := fun a b (μ : D × MPt) P =>
                lift a μ ((O μ.1).phiOp (ref a) (ref b) (lower b μ P))
              let rev := fun a b (μ : D × MPt) P =>
                lift b μ (back μ.1 (ref a) (ref b) (lower a μ P))
              let move := fun a b (μ : D × MPt) (q : H3ModQ) =>
                let s := (O μ.1).modPatch (ref a)
                let t := (O μ.1).modPatch (ref b)
                let u := p1p1Coord s t (q 0, q 1)
                (![u.1, u.2] : H3ModQ)
              let value := fun a b (μ : D × MPt) (q : H3ModQ) =>
                let A := O μ.1
                let s := A.modPatch (ref a)
                A.rootTrans (ref a) (ref b) μ.2 s.1 s.2 (q 0, q 1) *
                  g a μ q / g b μ (move a b μ q)
              let Tile := Set (D × MPt) × Set H3ModQ × Set H3ModQ × Set H3ModQ ×
                ℝ × ℝ × ℝ × ℝ × ℝ × ((D × MPt) → OpModSec → OpModSec) ×
                ((D × MPt) → OpModSec → OpModSec)
              let Good := fun (e : I) (z : (D × MPt) × H3ModQ) (c : Tile) =>
                let Ω' := c.1
                let V_t' := c.2.1
                let V_s' := c.2.2.1
                let V₀ := c.2.2.2.1
                let rZ' := c.2.2.2.2.1
                let rTh' := c.2.2.2.2.2.1
                let sZ := c.2.2.2.2.2.2.1
                let sTh := c.2.2.2.2.2.2.2.1
                let ρ := c.2.2.2.2.2.2.2.2.1
                let τ := c.2.2.2.2.2.2.2.2.2.1
                let τInv := c.2.2.2.2.2.2.2.2.2.2
                IsOpen Ω' ∧ z.1 ∈ Ω' ∧ Ω' ⊆ (Ω e) ∧
                IsOpen V_t' ∧ IsPreconnected V_t' ∧ z.2 ∈ V_t' ∧ V_t' ⊆ (Vt e) ∧
                IsOpen V_s' ∧ IsPreconnected V_s' ∧ (move (i e) (k e)) z.1 z.2 ∈ V_s' ∧ V_s' ⊆ (Vs e) ∧
                0 < rZ' ∧ rZ' ≤ (zt e) ∧ 0 < rTh' ∧ rTh' ≤ (tt e) ∧
                0 < sZ ∧ sZ ≤ (zs e) ∧ 0 < sTh ∧ sTh ≤ (ts e) ∧
                IsOpen V₀ ∧ IsPreconnected V₀ ∧ z.2 ∈ V₀ ∧ V₀ ⊆ V_t' ∧
                0 < ρ ∧ ρ ≤ rZ' ∧ ρ ≤ rTh' ∧
                (∀ μ ∈ Ω',
                  Set.MapsTo ((χInv e) μ) V_s' V_t' ∧
                  (∀ q ∈ V_s', (move (i e) (k e)) μ ((χInv e) μ q) = q) ∧
                  Set.MapsTo ((ΦInv e) μ) (h3Tube V_s' sZ sTh) (h3Tube V_t' rZ' rTh') ∧
                  (∀ p ∈ h3Tube V_s' sZ sTh, (Φ e) μ ((ΦInv e) μ p) = p) ∧
                  Set.MapsTo ((move (i e) (k e)) μ) V₀ V_s' ∧
                  Set.MapsTo ((Φ e) μ) (h3Tube V₀ ρ ρ) (h3Tube V_s' sZ sTh) ∧
                  (∀ pt ∈ h1SymbolCone V_t',
                    opModPrincipal 0 (τ μ opModGen0) pt.1 pt.2 = (value (i e) (k e)) μ ![pt.1.1, pt.1.2]) ∧
                  (∀ d v, opModIsAnalytic d (h1SymbolCone V_s') v →
                    opModEqOn (h1SymbolCone V_s') (τInv μ (τ μ v)) v) ∧
                  (∀ d w, opModIsAnalytic d (h1SymbolCone V_t') w →
                    opModEqOn (h1SymbolCone V₀) (τ μ (τInv μ w)) w) ∧
                  (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ (Vs e) → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    Set.MapsTo ((move (i e) (k e)) μ) V2 V1 →
                    Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) W1 W2
                      h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) (τ μ)) ∧
                  (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    Set.MapsTo ((χInv e) μ) V1 V2 →
                    Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) W2 W1
                      h4GermStdModAct h4GermStdModAct ((rev (i e) (k e)) μ) (τInv μ)) ∧
                  (∀ (V1 V2 : Set H3ModQ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    Set.MapsTo ((move (i e) (k e)) μ) V2 V1 → Set.MapsTo ((χInv e) μ) V1 V2 →
                    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
                    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
                    (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv μ (τ μ v)) v) ∧
                    (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ μ (τInv μ w)) w)) ∧
                  (∀ (Vk₀ Vi Vi₀ : Set H3ModQ),
                    IsOpen Vk₀ → Vk₀ ⊆ V_s' → IsOpen Vi → Vi ⊆ V_t' → Vi₀ ⊆ V_t' →
                    Set.MapsTo ((χInv e) μ) Vk₀ Vi → Set.MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                    ∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
                      opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w)) ∧
                (∀ B, IsOpen B → B ⊆ Ω' →
                  ∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
                    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
                    0 < rZ1 → rZ1 ≤ (zs e) → 0 < rTh1 → rTh1 ≤ (ts e) →
                    0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
                    ((∀ μ ∈ B, Set.MapsTo ((move (i e) (k e)) μ) V2 V1) →
                      (∀ μ ∈ B, Set.MapsTo ((Φ e) μ) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1)) →
                      ∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V1 d v →
                        h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
                    ((∀ μ ∈ B, Set.MapsTo ((χInv e) μ) V1 V2) →
                      (∀ μ ∈ B, Set.MapsTo ((ΦInv e) μ) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2)) →
                      ∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 B V2 d w →
                        h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ)))) ∧
                (∀ (d : ℤ) (v : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_s' d v →
                  h4JointModuleFamilyV1 Ω' V₀ d (fun μ => τ μ (v μ))) ∧
                (∀ (d : ℤ) (w : (D × MPt) → OpModSec), h4JointModuleFamilyV1 Ω' V_t' d w →
                  h4JointModuleFamilyV1 Ω' V_s' d (fun μ => τInv μ (w μ))) ∧
                (∀ μ ∈ Ω', ∀ (A X : Set F1PhasePt) (pa pk rk : F1PhasePt → F1PhasePt),
                  let Y := O μ.1
                  let ia := ref (i e)
                  let kc := ref (k e)
                  let Ui := h3Tube V₀ ρ ρ
                  let Uk := h3Tube V_s' sZ sTh
                  IsOpen A → f1IsConic A → A ⊆ Y.OOp ia kc →
                  IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                  MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                  f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                  f1IsLocalOpMap X Uk (lift (k e) μ) (fun f q => f (pk q)) →
                  f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rk q)) →
                  (∀ m Q, f1ZIsAnalytic m X Q → f1ZEqOn X (lower (k e) μ (lift (k e) μ Q)) Q) →
                  h4IsOpModSemiOn X (h1SymbolCone V_s') (h1SymbolCone V₀)
                    (fun P => h4GermStdModAct (lift (k e) μ P))
                    (fun P => h4GermStdModAct (lift (i e) μ P)) (Y.phiOp ia kc) (τ μ)) ∧
                (∀ μ ∈ Ω', ∀ (Vi₀ Vi Vk₀ Vk : Set H3ModQ) (zi₀ ti₀ zi ti zk₀ tk₀ zk tk : ℝ)
                  (q : H3ModQ),
                  let Ui := h3Tube Vi zi ti
                  let Uk₀ := h3Tube Vk₀ zk₀ tk₀
                  let Uk := h3Tube Vk zk tk
                  let Wi₀ := h1SymbolCone Vi₀
                  let Wi := h1SymbolCone Vi
                  let Wk := h1SymbolCone Vk
                  Vi ⊆ V_t' → Vk₀ ⊆ V_s' → Vk ⊆ (Vs e) → q ∈ Vi₀ →
                  zi ≤ rZ' → ti ≤ rTh' → zk₀ ≤ sZ → tk₀ ≤ sTh →
                  zk ≤ (zs e) → tk ≤ (ts e) →
                  MapsTo ((move (i e) (k e)) μ) Vi Vk → MapsTo ((χInv e) μ) Vk₀ Vi → MapsTo ((move (i e) (k e)) μ) Vi₀ Vk₀ →
                  MapsTo ((Φ e) μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
                  0 < zi₀ → 0 < ti₀ → zi₀ ≤ rZ' → ti₀ ≤ rTh' →
                  IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
                  Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
                  0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
                  MapsTo ((Φ e) μ) Ui Uk → MapsTo ((ΦInv e) μ) Uk₀ Ui →
                  (∀ F : OpModSec → OpModSec,
                    h4IsOpModSemiOn Uk Wk Wi h4GermStdModAct h4GermStdModAct ((send (i e) (k e)) μ) F →
                    opModPrincipal 0 (F opModGen0) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q →
                    ∀ d v, opModIsAnalytic d Wk v → opModEqOn Wi₀ (F v) ((τ μ) v)) ∧
                  (∀ (j : β) (Vj : Set H3ModQ) (zj tj : ℝ) (Φij Φjk : F1PhasePt → F1PhasePt)
                    (τij τjk : OpModSec → OpModSec)
                    (A B X : Set F1PhasePt) (pa rb pb rc : F1PhasePt → F1PhasePt) (lam : ℂ),
                    let Y := O μ.1
                    let ia := ref (i e)
                    let jb := ref j
                    let kc := ref (k e)
                    let χij := move (i e) j μ
                    let σ := Y.modPatch ia
                    let π := Y.modPatch jb
                    let sky := Y.Q μ.2 σ.1 σ.2 (q 0, q 1)
                    let C := lift (i e) μ ((O μ.1).COp (ref (i e)) (ref j) (ref (k e)))
                    let ψij := send (i e) j μ
                    let ψjk := send j (k e) μ
                    let Jij := value (i e) j μ
                    let Jjk := value j (k e) μ
                    let Uj := h3Tube Vj zj tj
                    let Wj := h1SymbolCone Vj
                    IsOpen Vj → 0 < zj → 0 < tj →
                    MapsTo Φij Ui Uj → MapsTo Φjk Uj Uk →
                    f1IsSheafLocalOpMap Uj Ui ψij Φij → f1IsSheafLocalOpMap Uk Uj ψjk Φjk →
                    IsOpen A → f1IsConic A → A ⊆ Y.O3Op ia jb kc →
                    IsOpen B → f1IsConic B → B ⊆ Y.OOp jb kc →
                    IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                    MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) A B →
                    MapsTo (f1ContactSymplect (Y.phiY jb kc) (Y.cY jb kc)) B X →
                    MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                    MapsTo pa Ui A →
                    f1IsLocalOpMap A Ui (lift (i e) μ) (fun f q => f (pa q)) →
                    f1IsLocalOpMap Uj B (lower j μ) (fun f q => f (rb q)) →
                    f1IsLocalOpMap B Uj (lift j μ) (fun f q => f (pb q)) →
                    f1IsLocalOpMap Uk X (lower (k e) μ) (fun f q => f (rc q)) →
                    (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
                    h4IsOpModSemiOn Uj Wj Wi h4GermStdModAct h4GermStdModAct ψij τij →
                    h4IsOpModSemiOn Uk Wk Wj h4GermStdModAct h4GermStdModAct ψjk τjk →
                    Φij (![0, q 0, q 1], ![1, 0, 0]) =
                      (![0, χij q 0, χij q 1], ![lam, 0, 0]) →
                    opModPrincipal 0 (τij opModGen0) (q 0, q 1) 1 = Jij q →
                    opModPrincipal 0 (τjk opModGen0) (χij q 0, χij q 1) lam = Jjk (χij q) →
                    AtlasInChart Y.OY sky ia → AtlasInChart Y.OY sky jb → AtlasInChart Y.OY sky kc →
                    (σ.1 ≠ π.1 → q 0 ≠ 0) → (σ.2 ≠ π.2 → q 1 ≠ 0) →
                    g j μ (χij q) ≠ 0 →
                    g5IsNormalizedUnitary Ui C ∧
                    opModPrincipal 0 (τij (τjk opModGen0)) (q 0, q 1) 1 = ((value (i e) (k e)) μ) q ∧
                    ∀ d v, opModIsAnalytic d Wk v →
                      opModEqOn Wi₀ (τij (τjk v)) (h4GermStdModAct C ((τ μ) v))))
              (∀ a b, ∀ p ∈ pair a b, ∃ e, i e = index a ∧ k e = index b ∧
                p ∈ Ω e ×ˢ Vt e) →
              (∀ e, Ω e ⊆ P) →
              (∀ e,
                IsOpen (Ω e) ∧
                IsOpen (Vs e) ∧ IsPreconnected (Vs e) ∧
                IsOpen (Vt e) ∧ IsPreconnected (Vt e) ∧
                0 < (zs e) ∧ 0 < (ts e) ∧ 0 < (zt e) ∧ 0 < (tt e) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (Φ e) p.1 p.2)
                  ((Ω e) ×ˢ h3Tube (Vt e) (zt e) (tt e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × F1PhasePt => (ΦInv e) p.1 p.2)
                  ((Ω e) ×ˢ h3Tube (Vs e) (zs e) (ts e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (move (i e) (k e)) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (χInv e) p.1 p.2) ((Ω e) ×ˢ (Vs e)) ∧
                AnalyticOnNhd ℂ (fun p : (D × MPt) × H3ModQ => (scale e) p.1 p.2) ((Ω e) ×ˢ (Vt e)) ∧
                ((Ω e) ×ˢ (Vt e)) ⊆ U (i e) ∧
                MapsTo (fun p => (p.1, move (i e) (k e) p.1 p.2)) ((Ω e) ×ˢ (Vt e)) (U (k e)) ∧
                (∀ p ∈ (Ω e) ×ˢ (Vt e), edge (i e).1 (k e).1 p) ∧
                (∀ μ ∈ (Ω e), ∀ q ∈ (Vt e),
                  (move (i e) (k e)) μ q ∈ (Vs e) ∧ (χInv e) μ ((move (i e) (k e)) μ q) = q ∧ (scale e) μ q ≠ 0) ∧
                (∀ μ ∈ (Ω e),
                  Set.MapsTo ((Φ e) μ) (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), (ΦInv e) μ ((Φ e) μ pt) = pt) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ c : ℂ, c ≠ 0 →
                    (Φ e) μ (pt.1, c • pt.2) = (((Φ e) μ pt).1, c • ((Φ e) μ pt).2)) ∧
                  (∀ pt ∈ h3Tube (Vt e) (zt e) (tt e), ∀ v : F1PhasePt,
                    ∑ a : Fin 3, ((Φ e) μ pt).2 a * (fderiv ℂ ((Φ e) μ) pt v).1 a =
                      ∑ a : Fin 3, pt.2 a * v.1 a) ∧
                  (∀ q ∈ (Vt e), ∀ t : ℂ, t ≠ 0 →
                    (Φ e) μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, (move (i e) (k e)) μ q 0, (move (i e) (k e)) μ q 1], ![(scale e) μ q * t, 0, 0]))) ∧
                (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vs e) (zs e) (ts e)) (h3Tube (Vt e) (zt e) (tt e)) ((send (i e) (k e)) μ) ((Φ e) μ)) ∧
                (∀ μ ∈ (Ω e), f1IsSheafLocalOpMap (h3Tube (Vt e) (zt e) (tt e)) (h3Tube (Vs e) (zs e) (ts e)) ((rev (i e) (k e)) μ) ((ΦInv e) μ)) ∧
                (∀ μ ∈ (Ω e), ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (Vs e) (zs e) (ts e) →
                  IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Vt e) (zt e) (tt e) →
                  Set.MapsTo ((Φ e) μ) V2 V1 → Set.MapsTo ((ΦInv e) μ) V1 V2 →
                  (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 ((rev (i e) (k e)) μ ((send (i e) (k e)) μ P)) P) ∧
                  (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 ((send (i e) (k e)) μ ((rev (i e) (k e)) μ Q)) Q)) ∧
                (∀ μ ∈ Ω e, ∀ q ∈ h3Tube (Vt e) (zt e) (tt e),
                  Φ e μ q ∈ h3Tube (Vs e) (zs e) (ts e) →
                  ∃ y x, Germ μ q y (lift (i e)) ∧
                    Germ μ.1 y x (fun b => (O b).phiOp (ref (i e)) (ref (k e))) ∧
                    Germ μ x (Φ e μ q) (lower (k e))) ∧
                (∀ μ ∈ Ω e, ∀ q ∈ h3Tube (Vs e) (zs e) (ts e),
                  ΦInv e μ q ∈ h3Tube (Vt e) (zt e) (tt e) →
                  ∃ y x, Germ μ q y (lift (k e)) ∧
                    Germ μ.1 y x (fun b => back b (ref (i e)) (ref (k e))) ∧
                    Germ μ x (ΦInv e μ q) (lower (i e)))) →
              ∃ (J : Type) (_ : Fintype J) (l : J → I) (L : J → Set ((D × MPt) × H3ModQ))
                (t : ℝ) (keep : ∀ e, Finset ↥(L e)) (atlas : ∀ e, ↥(L e) → Tile),
                let left := i ∘ l
                let right := k ∘ l
                0 < t ∧
                (∀ j, IsCompact (L j) ∧ L j ⊆ Ω (l j) ×ˢ Vt (l j)) ∧
                (∀ e, ∀ a ∈ keep e, Good (l e) a.1 (atlas e a)) ∧
                (∀ a b, ∀ p ∈ pair a b, ∃ e, left e = index a ∧ right e = index b ∧
                  p ∈ L e ∧ ∃ v ∈ keep e, closedBall p t ⊆
                    (atlas e v).1 ×ˢ (atlas e v).2.2.2.1) ∧
                (∀ (e e₁ e₂ : J) (a : ↥(L e)) (b : ↥(L e₁)) (c : ↥(L e₂)),
                  a ∈ keep e → b ∈ keep e₁ → c ∈ keep e₂ →
                  left e₁ = left e → left e₂ = right e₁ → right e₂ = right e →
                  let z := atlas e a
                  let z₁ := atlas e₁ b
                  let z₂ := atlas e₂ c
                  let j := right e₁
                  let τik := z.2.2.2.2.2.2.2.2.2.1
                  let τij := z₁.2.2.2.2.2.2.2.2.2.1
                  let τjk := z₂.2.2.2.2.2.2.2.2.2.1
                  ∀ μ ∈ z.1, μ ∈ z₁.1 → μ ∈ z₂.1 →
                  ∀ (Vi₀ Vi Vk₀ Vk Vj : Set H3ModQ)
                    (zi₀ ti₀ zi ti zk₀ tk₀ zk tk zj tj : ℝ) (q : H3ModQ)
                    (A B X : Set F1PhasePt) (pa rb pb rc : F1PhasePt → F1PhasePt),
                    let Ui := h3Tube Vi zi ti
                    let Uk₀ := h3Tube Vk₀ zk₀ tk₀
                    let Uk := h3Tube Vk zk tk
                    let Uj := h3Tube Vj zj tj
                    let Wi₀ := h1SymbolCone Vi₀
                    let Wk := h1SymbolCone Vk
                    let Y := O μ.1
                    let ia := ref (left e)
                    let jb := ref j
                    let kc := ref (right e)
                    let C := lift (left e) μ (Y.COp ia jb kc)
                    Vi ⊆ z.2.1 → Vk₀ ⊆ z.2.2.1 → Vk ⊆ Vs (l e) → q ∈ Vi₀ →
                    zi ≤ z.2.2.2.2.1 → ti ≤ z.2.2.2.2.2.1 →
                    zk₀ ≤ z.2.2.2.2.2.2.1 → tk₀ ≤ z.2.2.2.2.2.2.2.1 →
                    zk ≤ zs (l e) → tk ≤ ts (l e) →
                    MapsTo (move (left e) (right e) μ) Vi Vk →
                    MapsTo (χInv (l e) μ) Vk₀ Vi →
                    MapsTo (move (left e) (right e) μ) Vi₀ Vk₀ →
                    MapsTo (Φ (l e) μ) (h3Tube Vi₀ zi₀ ti₀) Uk₀ →
                    0 < zi₀ → 0 < ti₀ → zi₀ ≤ z.2.2.2.2.1 → ti₀ ≤ z.2.2.2.2.2.1 →
                    IsOpen Vi₀ → Vi₀ ⊆ Vi → IsOpen Vi → IsOpen Vk₀ → IsPreconnected Vk₀ →
                    Vk₀.Nonempty → Vk₀ ⊆ Vk → IsOpen Vk →
                    0 < zi → 0 < ti → 0 < zk₀ → 0 < tk₀ → zk₀ ≤ zk → tk₀ ≤ tk →
                    MapsTo (Φ (l e) μ) Ui Uk → MapsTo (ΦInv (l e) μ) Uk₀ Ui →
                    Vi ⊆ z₁.2.1 → zi ≤ z₁.2.2.2.2.1 → ti ≤ z₁.2.2.2.2.2.1 →
                    Vj ⊆ Vs (l e₁) → zj ≤ zs (l e₁) → tj ≤ ts (l e₁) →
                    Vj ⊆ z₂.2.1 → zj ≤ z₂.2.2.2.2.1 → tj ≤ z₂.2.2.2.2.2.1 →
                    Vk ⊆ Vs (l e₂) → zk ≤ zs (l e₂) → tk ≤ ts (l e₂) →
                    IsOpen Vj → 0 < zj → 0 < tj →
                    MapsTo (move (left e) j μ) Vi Vj → MapsTo (move j (right e) μ) Vj Vk →
                    MapsTo (Φ (l e₁) μ) Ui Uj → MapsTo (Φ (l e₂) μ) Uj Uk →
                    IsOpen A → f1IsConic A → A ⊆ Y.O3Op ia jb kc →
                    IsOpen B → f1IsConic B → B ⊆ Y.OOp jb kc →
                    IsOpen X → f1IsConic X → X ⊆ Y.UOp kc →
                    MapsTo (f1ContactSymplect (Y.phiY ia jb) (Y.cY ia jb)) A B →
                    MapsTo (f1ContactSymplect (Y.phiY jb kc) (Y.cY jb kc)) B X →
                    MapsTo (f1ContactSymplect (Y.phiY ia kc) (Y.cY ia kc)) A X →
                    MapsTo pa Ui A →
                    f1IsLocalOpMap A Ui (lift (left e) μ) (fun f q => f (pa q)) →
                    f1IsLocalOpMap Uj B (lower j μ) (fun f q => f (rb q)) →
                    f1IsLocalOpMap B Uj (lift j μ) (fun f q => f (pb q)) →
                    f1IsLocalOpMap Uk X (lower (right e) μ) (fun f q => f (rc q)) →
                    (∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
                    g5IsNormalizedUnitary Ui C ∧
                    opModPrincipal 0 (τij μ (τjk μ opModGen0)) (q 0,q 1) 1 =
                      value (left e) (right e) μ q ∧
                    ∀ d v, opModIsAnalytic d Wk v →
                      opModEqOn Wi₀ (τij μ (τjk μ v)) (h4GermStdModAct C (τik μ v))) ∧
                (∀ (e e₁ e₂ : J) (a : ↥(L e)) (b : ↥(L e₁)) (c : ↥(L e₂)),
                  a ∈ keep e → b ∈ keep e₁ → c ∈ keep e₂ →
                  left e₁ = left e → left e₂ = right e₁ → right e₂ = right e →
                  let z := atlas e a
                  let z₁ := atlas e₁ b
                  let z₂ := atlas e₂ c
                  let j := right e₁
                  let τik := z.2.2.2.2.2.2.2.2.2.1
                  let τij := z₁.2.2.2.2.2.2.2.2.2.1
                  let τjk := z₂.2.2.2.2.2.2.2.2.2.1
                  ∀ μ₀ ∈ z.1, μ₀ ∈ z₁.1 → μ₀ ∈ z₂.1 →
                  ∀ q₀ ∈ z.2.2.2.1, q₀ ∈ z₁.2.2.2.1 →
                  let qj := move (left e) j μ₀ q₀
                  let qk := move (left e) (right e) μ₀ q₀
                  let ax := fun q : H3ModQ => ((![0,q 0,q 1], ![1,0,0]) : F1PhasePt)
                  qj ∈ z₂.2.2.2.1 →
                  move j (right e) μ₀ qj = qk ∧
                  ∀ Di Dj Dk : Set F1PhasePt,
                  IsOpen Di → f1IsConic Di → ax q₀ ∈ Di →
                  IsOpen Dj → f1IsConic Dj → ax qj ∈ Dj →
                  IsOpen Dk → f1IsConic Dk → ax qk ∈ Dk →
                  ∃ (N : Set (D × MPt)) (ri₀ ri rj rk₀ rk : ℝ),
                    let Vi₀ := ball q₀ ri₀
                    let Vi := ball q₀ ri
                    let Vj := ball qj rj
                    let Vk₀ := ball qk rk₀
                    let Vk := ball qk rk
                    let Ui₀ := h3Tube Vi₀ ri₀ ri₀
                    let Ui := h3Tube Vi ri ri
                    let Uj := h3Tube Vj rj rj
                    let Uk₀ := h3Tube Vk₀ rk₀ rk₀
                    let Uk := h3Tube Vk rk rk
                    IsOpen N ∧ μ₀ ∈ N ∧ N ⊆ z.1 ∩ z₁.1 ∩ z₂.1 ∧
                    0 < ri₀ ∧ ri₀ ≤ ri ∧ 0 < ri ∧ 0 < rj ∧ 0 < rk₀ ∧ rk₀ ≤ rk ∧ 0 < rk ∧
                    Vi ⊆ z.2.1 ∧ Vi ⊆ z₁.2.1 ∧ Vj ⊆ z₂.2.1 ∧ Vj ⊆ Vs (l e₁) ∧
                    Vk ⊆ z.2.2.1 ∧ Vk ⊆ Vs (l e) ∧ Vk ⊆ Vs (l e₂) ∧
                    ri ≤ z.2.2.2.2.1 ∧ ri ≤ z.2.2.2.2.2.1 ∧
                    ri ≤ z₁.2.2.2.2.1 ∧ ri ≤ z₁.2.2.2.2.2.1 ∧
                    rj ≤ z₂.2.2.2.2.1 ∧ rj ≤ z₂.2.2.2.2.2.1 ∧
                    rj ≤ zs (l e₁) ∧ rj ≤ ts (l e₁) ∧
                    rk ≤ z.2.2.2.2.2.2.1 ∧ rk ≤ z.2.2.2.2.2.2.2.1 ∧
                    rk ≤ zs (l e) ∧ rk ≤ ts (l e) ∧ rk ≤ zs (l e₂) ∧ rk ≤ ts (l e₂) ∧
                    Ui ⊆ Di ∧ Uj ⊆ Dj ∧ Uk ⊆ Dk ∧
                    ∀ μ ∈ N,
                    let Y := O μ.1
                    let ia := ref (left e)
                    let jb := ref j
                    let kc := ref (right e)
                    let C := lift (left e) μ (Y.COp ia jb kc)
                    MapsTo (move (left e) j μ) Vi Vj ∧ MapsTo (move j (right e) μ) Vj Vk ∧
                    MapsTo (move (left e) (right e) μ) Vi Vk ∧
                    MapsTo (χInv (l e) μ) Vk₀ Vi ∧ MapsTo (move (left e) (right e) μ) Vi₀ Vk₀ ∧
                    MapsTo (Φ (l e₁) μ) Ui Uj ∧ MapsTo (Φ (l e₂) μ) Uj Uk ∧
                    MapsTo (Φ (l e) μ) Ui Uk ∧ MapsTo (ΦInv (l e) μ) Uk₀ Ui ∧
                    MapsTo (Φ (l e) μ) Ui₀ Uk₀ ∧
                    ∀ (pa pb pc : OpenPartialHomeomorph F1PhasePt F1PhasePt),
                      let chart := fun (p : OpenPartialHomeomorph F1PhasePt F1PhasePt) D M =>
                        D ⊆ p.source ∧ MapsTo p D M ∧
                        ∀ x ∈ D, ∀ c : ℂ, c ≠ 0 → p (x.1, c • x.2) = ((p x).1, c • (p x).2)
                      let R := fun s t => f1ContactSymplect (Y.phiY s t) (Y.cY s t)
                      chart pa Di (Y.O3Op ia jb kc) →
                      chart pb Dj (Y.OOp jb kc) → chart pc Dk (Y.UOp kc) →
                      (∀ x ∈ Di, Φ (l e₁) μ x ∈ Dj → R ia jb (pa x) = pb (Φ (l e₁) μ x)) →
                      (∀ x ∈ Dj, Φ (l e₂) μ x ∈ Dk → R jb kc (pb x) = pc (Φ (l e₂) μ x)) →
                      (∀ x ∈ Di, Φ (l e) μ x ∈ Dk → R ia kc (pa x) = pc (Φ (l e) μ x)) →
                      f1IsSheafLocalOpMap pa.target Di (lift (left e) μ) pa →
                      f1IsSheafLocalOpMap Dj pb.target (lower j μ) pb.symm →
                      f1IsSheafLocalOpMap pb.target Dj (lift j μ) pb →
                      f1IsSheafLocalOpMap Dk pc.target (lower (right e) μ) pc.symm →
                      (∀ B U, IsOpen B → f1IsConic B → B ⊆ pb.target →
                        IsOpen U → f1IsConic U → U ⊆ Dj → MapsTo pb U B → MapsTo pb.symm B U →
                        ∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B ((lower j μ) ((lift j μ) Q)) Q) →
                      g5IsNormalizedUnitary Ui C ∧
                      (∀ q ∈ Vi₀, opModPrincipal 0 (τij μ (τjk μ opModGen0)) (q 0,q 1) 1 =
                        value (left e) (right e) μ q) ∧
                      ∀ d v, opModIsAnalytic d (h1SymbolCone Vk) v →
                        opModEqOn (h1SymbolCone Vi₀) (τij μ (τjk μ v))
                          (h4GermStdModAct C (τik μ v))) ∧
              ∀ {β : Type} [Fintype β]
                (S : Set (D × MPt)) (lab : β → F1ConeCoverIdx) (Z : β → Set F1QuadricPt)
                (V : β → Set H3ModQ) (r t : β → ℝ) (anchor : β → F1QuadricPt)
                (g₁ g₂ : (D × MPt) → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
                (u v : (D × MPt) → β → F1QuadricPt → ℂ)
                (ψ : (D × MPt) → β → F1ZSym → F1ZSym)
                (F G : (D × MPt) → β → OpModSec → OpModSec)
                (υ : (D × MPt) → β → β → OpModSec → OpModSec) (P : (D × MPt) → β → β → F1ZSym)
                (X Y : (D × MPt) → β → β → F1QuadricPt → Set H3ModQ)
                (σ : (D × MPt) → F1QuadricPt) (m : (D × MPt) → β) (x y : (D × MPt) → ℂ)
                (edge : β → β → J) (patch : β → β → Tile),
                let τ := fun s i j => (patch i j).2.2.2.2.2.2.2.2.2.1 s
                let U := fun i => f1SkyConeSet ∩ Z i
                let W := h1SymbolCone
                let p := fun i => h1RootOpMarkV1 (lab i)
                let read := fun i z (w : OpModSec) => opModPrincipal 0 w (p i z).1 (p i z).2
                let a := fun s i => read i (anchor i) (F s i opModGen0) * v s i (anchor i) / u s i (anchor i)
                let T := fun s i j w => h4GermStdModAct (P s i j) (υ s i j w)
                let semi := fun A B z l f H =>
                  h4IsOpModSemiOn (h3Tube A z l) (W A) (W B) h4GermStdModAct h4GermStdModAct f H
                let inv := fun A B (H K : OpModSec → OpModSec) =>
                  (∀ d w, opModIsAnalytic d (W A) w → opModEqOn (W A) (K (H w)) w) ∧
                  (∀ d w, opModIsAnalytic d (W B) w →
                    opModIsAnalytic d (W A) (K w) ∧ opModEqOn (W B) (H (K w)) w) ∧
                  (∀ d w w', opModIsAnalytic d (W B) w → opModIsAnalytic d (W B) w' →
                    opModEqOn (W B) w w' → opModEqOn (W A) (K w) (K w')) ∧
                  (∀ d c w, opModIsAnalytic d (W B) w →
                    opModEqOn (W A) (K (opModSmul c w)) (opModSmul c (K w)))
                let glue := fun s (testMod : β → OpModSec → OpModSec) =>
                  ∀ i j, ∀ z ∈ U i ∩ U j, ∀ d w, opModIsAnalytic d (W (X s i j z)) w →
                    opModEqOn (W (Y s i j z)) (testMod i (τ s i j w)) (T s i j (testMod j w))
                let localHom := fun s (testMod : β → OpModSec → OpModSec) =>
                  (∀ i, semi (V i) (V i) (r i) (t i) (ψ s i) (testMod i)) ∧
                  ∀ i j, ∀ z ∈ U i ∩ U j, read i z (testMod i (τ s i j opModGen0)) =
                    read i z (testMod i opModGen0) * read i z (τ s i j opModGen0)
                let carries := fun s (testMod : β → OpModSec → OpModSec) =>
                  let i := m s
                  read i (σ s) (testMod i (opModSmul (x s / u s i (σ s)) opModGen0)) = y s / v s i (σ s)
                let J := fun s a b z =>
                  let pt := p a z
                  value (left (edge a b)) (right (edge a b)) s ![pt.1.1,pt.1.2]
                (∀ a b, ∀ z ∈ U a ∩ U b,
                  (∃ r ∈ keep (edge a b), patch a b = atlas (edge a b) r) ∧
                  S ⊆ (patch a b).1 ∧ p a z ∈ W (patch a b).2.1) →
                g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
                (∀ i, IsOpen (Z i) ∧ anchor i ∈ U i ∧ IsOpen (V i) ∧ IsPreconnected (V i) ∧
                  0 < r i ∧ 0 < t i ∧ ∀ z ∈ U i, z ∈ f1SkyConeSlitDom (lab i) ∧ p i z ∈ W (V i)) →
                (∀ z ∈ f1SkyConeSet, ∃ i, z ∈ U i) →
                AnalyticOnNhd ℂ σ S → (∀ s ∈ S, σ s ∈ U (m s)) →
                (∀ s ∈ S, ∀ᶠ s' in 𝓝 s, lab (m s') = lab (m s)) →
                g4IsWholeParamFrame S (fun s => lab (m s)) σ x →
                g4IsWholeParamFrame S (fun s => lab (m s)) σ y →
                (∀ i, AnalyticOnNhd ℂ (fun s => u s i (anchor i)) S ∧
                  AnalyticOnNhd ℂ (fun s => v s i (anchor i)) S ∧
                  h4JointModuleFamilyV1 S (V i) 0 (fun s => F s i opModGen0) ∧
                  (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
                    h4JointModuleFamilyV1 S (V i) d (fun s => F s i (w s)) ∧
                    h4JointModuleFamilyV1 S (V i) d (fun s => G s i (w s)))) →
                (∀ s ∈ S, ∀ i,
                  semi (V i) (V i) (r i) (t i) (ψ s i) (F s i) ∧ inv (V i) (V i) (F s i) (G s i) ∧
                  (∀ l Q, f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) Q →
                    f1ZIsAnalytic l (h3Tube (V i) (r i) (t i)) (ψ s i Q)) ∧
                  (∀ z ∈ U i, u s i z ≠ 0 ∧ v s i z ≠ 0 ∧ read i z (F s i opModGen0) ≠ 0 ∧
                    read i z (F s i opModGen0) * v s i z = a s i * u s i z)) →
                (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
                  let A := X s i j z
                  let B := Y s i j z
                  let L := F s i ∘ τ s i j
                  let R := T s i j ∘ F s j
                  IsOpen A ∧ IsPreconnected A ∧ A ⊆ V j ∧ p j z ∈ W A ∧
                  IsOpen B ∧ B ⊆ V i ∧ p i z ∈ W B ∧
                  ∃ (b c e f : ℝ) (φ : F1ZSym → F1ZSym) (K : OpModSec → OpModSec),
                    0 < b ∧ 0 < c ∧ 0 < e ∧ 0 < f ∧
                    semi A B b c φ L ∧ semi A B b c φ R ∧ inv A B L K ∧
                    f1ZIsAnalytic 0 (h3Tube B e f) (P s i j) ∧ f1FirstUnitClass (h3Tube B e f) (P s i j) ∧
                    (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) (F s j w)) ∧
                    (∀ d w, opModIsAnalytic d (W A) w → opModIsAnalytic d (W B) (υ s i j w)) ∧
                    (∀ d w w', opModIsAnalytic d (W A) w → opModIsAnalytic d (W A) w' →
                      opModEqOn (W A) w w' → opModEqOn (W B) (υ s i j w) (υ s i j w')) ∧
                    (∀ d l w, opModIsAnalytic d (W A) w →
                      opModEqOn (W B) (υ s i j (opModSmul l w)) (opModSmul l (υ s i j w))) ∧
                    J s i j z * u s i z = g₁ s (lab i) (lab j) z * u s j z ∧
                    read i z (L opModGen0) =
                      read i z (F s i opModGen0) * read i z (τ s i j opModGen0) ∧
                    ∀ w, opModIsAnalytic 0 (W (V j)) w → read i z (υ s i j w) * v s i z =
                      g₂ s (lab i) (lab j) z * (read j z w * v s j z)) →
                (∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j, read i z (τ s i j opModGen0) = J s i j z) ∧
                ∃ (b : (D × MPt) → F1ConeCoverIdx → ℂ) (k : (D × MPt) → ℂ),
                  let scale := fun s i => k s * b s (lab i) / a s i
                  let N := fun s i w => opModSmul (scale s i) (F s i w)
                  let M := fun s i w => opModSmul (scale s i)⁻¹ (G s i w)
                  g4IsRelConeLocalSystemIso S g₂ g₁ (fun s J _ => b s J) ∧
                  AnalyticOnNhd ℂ k S ∧ (∀ s ∈ S, k s ≠ 0) ∧
                  g4PreservesWholeFrame S (fun s => lab (m s)) σ y x (fun s J _ => k s * b s J) ∧
                  (∀ i, AnalyticOnNhd ℂ (fun s => a s i) S ∧ AnalyticOnNhd ℂ (fun s => scale s i) S ∧
                    (∀ d w, h4JointModuleFamilyV1 S (V i) d w →
                      h4JointModuleFamilyV1 S (V i) d (fun s => N s i (w s)) ∧
                      h4JointModuleFamilyV1 S (V i) d (fun s => M s i (w s)))) ∧
                  (∀ s ∈ S, (∀ i, scale s i ≠ 0 ∧
                    semi (V i) (V i) (r i) (t i) (ψ s i) (N s i) ∧
                    inv (V i) (V i) (N s i) (M s i) ∧
                    ∀ z ∈ U i, read i z (N s i opModGen0) * v s i z = k s * b s (lab i) * u s i z) ∧
                    localHom s (N s) ∧ glue s (N s) ∧ carries s (N s)) ∧
                  (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
                    localHom s testMod → glue s testMod →
                    ∃! l : ℂ, ∀ i d w, opModIsAnalytic d (W (V i)) w →
                      opModEqOn (W (V i)) (testMod i w) (opModSmul l (N s i w))) ∧
                  (∀ s ∈ S, ∀ testMod : β → OpModSec → OpModSec,
                    localHom s testMod → glue s testMod → carries s testMod →
                    ∀ i d w, opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod i w) (N s i w)) ∧
                  (∀ testMod : (D × MPt) → β → OpModSec → OpModSec,
                    (∀ s ∈ S, localHom s (testMod s) ∧ glue s (testMod s)) →
                    (∀ i, AnalyticOnNhd ℂ (fun s => read i (anchor i) (testMod s i opModGen0)) S) →
                    ∃ l : (D × MPt) → ℂ, AnalyticOnNhd ℂ l S ∧ ∀ s ∈ S, ∀ i d w,
                      opModIsAnalytic d (W (V i)) w → opModEqOn (W (V i)) (testMod s i w) (opModSmul (l s) (N s i w))) ∧
                  ∀ l : (D × MPt) → ℂ, (∀ s ∈ S, l s * b s (lab (m s)) * x s = y s) → EqOn l k S

end ProjectiveTwistorEinsteinGerms.Cards
end
