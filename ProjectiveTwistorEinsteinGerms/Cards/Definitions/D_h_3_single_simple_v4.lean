module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_graded_root_admission_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_tangent_fields_on
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_sky_sup_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_actual_chart_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_projective_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_point_operator_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set Topology TopologicalSpace H3SkySup

/-- One module on the indicated sky in one contact atlas. There is no
point parameter on the local actions, transitions or cone vector. -/
structure H3InitialSimpleV4 {ι : Type} (s : RawCentralContactSeed ι) where
  UOp : ι → Set F1PhasePt
  OOp : ι → ι → Set F1PhasePt
  O3Op : ι → ι → ι → Set F1PhasePt
  O4Op : ι → ι → ι → ι → Set F1PhasePt
  phiOp : ι → ι → F1ZSym → F1ZSym
  COp : ι → ι → ι → F1ZSym
  u1Torsor : ι → ι → F1ZSym
  u1Shift : ι → ι → (Fin 5 → ℂ) → ℂ
  e0 : ℂ
  beta0 : ℂ
  modPatch : ι → P1P1Chart
  modAct : ι → F1ZSym → OpModSec → OpModSec
  tauMod : ι → ι → OpModSec → OpModSec
  rootTrans : ι → ι → Bool → Bool → ℂ × ℂ → ℂ
  baseCanonFactor : ι → ι → ℂ
  coneLocSys : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ
  coneFrame : ℂ
  skyFrame : ι → ℂ × ℂ → ℂ

namespace H3InitialSimpleV4
variable {ι : Type} {s : RawCentralContactSeed ι} (A : H3InitialSimpleV4 s)

/-- Carrier for applying the local point theorem. Only the value at 0 of
the three module slots is read. Moving module maps are constructed by
transport, not by the constant filler of these slots. -/
def along (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (τ : ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ) (b : ι → ι → MPt → ℂ) :
    IndependentOperatorTuple ι where
  UOp := A.UOp
  OOp := A.OOp
  O3Op := A.O3Op
  O4Op := A.O4Op
  phiOp := A.phiOp
  COp := A.COp
  UY := s.U
  OY := s.O
  phiY := s.phi
  alphaY := s.alpha
  cY := s.c
  u1Torsor := A.u1Torsor
  u1Shift := A.u1Shift
  Q := Q
  tau := fun _ _ _ _ _ => 0
  e0 := A.e0
  beta0 := A.beta0
  modPatch := A.modPatch
  modDom := fun x i => {p | p.2 ≠ 0 ∧
    AtlasInChart s.O (Q x (A.modPatch i).1 (A.modPatch i).2 p.1) i}
  modAct := fun _ => A.modAct
  tauMod := fun _ => A.tauMod
  rootTrans := τ
  rootSquareId := fun i j x a c z => τ i j x a c z ^ 2
  baseCanonFactor := b
  totalCanonCocycle := fun i j x a c z => τ i j x a c z ^ 2 * b i j x
  coneLocSys := fun _ => A.coneLocSys
  coneFrame := fun _ => A.coneFrame
  skyFrame := fun _ => A.skyFrame

def central : IndependentOperatorTuple ι :=
  A.along (fun _ => s.sky) (fun i j _ => A.rootTrans i j) (fun i j _ => A.baseCanonFactor i j)

/-- Single-sky admission in a Darboux presentation. Ambient sectors here
are the conic lifts of the contact charts and their genuine intersections. -/
def Valid : Prop :=
  let O := A.central
  f1IsStructuredQuantization O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
    (opClassicalSymbolMap O.phiY O.cY) ∧
  -- Sheaf-locality of overlap morphisms and sheaf-local triple associator conjugation.
  (∀ i j,
    f1IsSheafLocalOpMap (O.UOp j) (O.OOp i j) (O.phiOp i j)
      (f1ContactSymplect (O.phiY i j) (O.cY i j))) ∧
  (∀ i j k V_k V_i,
    IsOpen V_k → f1IsConic V_k → V_k ⊆ O.UOp k →
    IsOpen V_i → f1IsConic V_i → V_i ⊆ O.O3Op i j k →
    Set.MapsTo (f1ContactSymplect (O.phiY i k) (O.cY i k)) V_i V_k →
    ∀ m P, f1ZIsAnalytic m V_k P →
      f1ZEqOn V_i (O.phiOp i j (O.phiOp j k P))
        (f1ZProd m 0 (f1ZProd 0 m (O.COp i j k) (O.phiOp i k P)) (f1ZAdjoint 0 (O.COp i j k)))) ∧
  -- Exact Darboux contact form normalization matching f1ContactSymplect and opCompPhaseMap.
  (∀ i, ∀ y ∈ O.UY i, ∀ w : Fin 5 → ℂ, O.alphaY i y w = p81ContactForm y w) ∧
  -- Conic chart / symmetric overlap / triple / quadruple phase-space compatibility.
  (∀ i, O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i)) ∧
  (∀ i j, Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i)) ∧
  (∀ i j k,
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.O3Op i j k) (O.OOp j k)) ∧
  (∀ i j k l,
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.O4Op i j k l) (O.O3Op j k l)) ∧
  (∀ p : ι × (Fin 5 → ℂ), ∀ t : ℂ, t ≠ 0 →
    (∀ i, AtlasInChart O.OY p i →
      f1ContactToPhase (atlasCoord O.phiY p i) t ∈ O.UOp i) ∧
    (∀ i j, AtlasInChart O.OY p i → AtlasInChart O.OY p j →
      f1ContactToPhase (atlasCoord O.phiY p i) t ∈ O.OOp i j) ∧
    (∀ i j k, AtlasInChart O.OY p i →
      AtlasInChart O.OY p j → AtlasInChart O.OY p k →
      f1ContactToPhase (atlasCoord O.phiY p i) t ∈ O.O3Op i j k) ∧
    (∀ i j k l, AtlasInChart O.OY p i →
      AtlasInChart O.OY p j → AtlasInChart O.OY p k →
      AtlasInChart O.OY p l →
      f1ContactToPhase (atlasCoord O.phiY p i) t ∈ O.O4Op i j k l)) ∧
  -- Intrinsic 𝒰₁-torsor cocycle linked directly to phiOp and affine shift u1Shift.
  (∀ i j,
    f1ZIsAnalytic 0 (O.OOp i j) (O.u1Torsor i j) ∧
    f1FirstUnitClass (O.OOp i j) (O.u1Torsor i j) ∧
    ∀ q ∈ O.OOp i j,
      f1UnitLog (O.u1Torsor i j) q =
        O.cY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * O.u1Shift i j (f1PhaseToContact q)) ∧
  (∀ i, f1ModFNeg2 (O.OOp i i) (O.u1Torsor i i) f1ZOne) ∧
  (∀ i j k,
    f1ModFNeg2 (O.O3Op i j k) (O.u1Torsor i k)
      (f1ZProd 0 0 (O.phiOp i j (O.u1Torsor j k)) (O.u1Torsor i j))) ∧
  OpIsLocallyStandardModuleAtV2 O 0 ∧ f1IsConeLocalSystem A.coneLocSys ∧
  A.coneFrame ≠ 0

end H3InitialSimpleV4

/-- The analytic incidence, including the four-point and ten-marking descriptions. -/
def HasH3RelativeGeometryV4 {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] (s : RelativeContactSeed B ι)
    (Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) : Prop :=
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
    ∃ (I : Type) (_ : Fintype I) (U : I → Opens SkySpinPoint)
      (A : I → ι) (q : B × MPt → I → SkySpinPoint → Fin 5 → ℂ)
      (C : Fin 4 → ι) (e : Fin 4 ≃ FixedTangent.Index),
      (∀ x, ∃ i, x ∈ U i) ∧
      (∀ i a b z, skySpinChart a b z ∈ U i →
        AtlasInChart (s.O 0) (s.sky a b z) (A i) ∧
        q 0 i (skySpinChart a b z) = atlasCoord (s.phi 0) (s.sky a b z) (A i)) ∧
      (∀ᶠ t in 𝓝 (0 : B × MPt),
        (∀ i a b z, skySpinChart a b z ∈ U i →
          DifferentiableAt ℂ (fun p : (B × MPt) × (ℂ × ℂ) => q p.1 i (skySpinChart a b p.2)) (t,z)) ∧
        ∀ i j x, x ∈ U i → x ∈ U j →
          q t i x ∈ s.O t.1 (A i) (A j) ∧ s.phi t.1 (A i) (A j) (q t i x) = q t j x) ∧
      (∀ j, AtlasInChart (s.O 0) (s.sky false false (grid j)) (C j)) ∧
      (∀ v : MPt, ∃ w,
        IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) (s.O 0) (s.phi 0) s.sky w ∧
        (∀ i a b z, skySpinChart a b z ∈ U i →
          fderiv ℂ (fun t => q (0,t) i (skySpinChart a b z)) 0 v = w a b z (A i)) ∧
        ∀ j, s.alpha 0 (C j) (atlasCoord (s.phi 0) (s.sky false false (grid j)) (C j))
          (w false false (grid j) (C j)) = v (e j)) ∧
      (∀ w, IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) (s.O 0) (s.phi 0) s.sky w →
        ((∀ j, s.alpha 0 (C j) (atlasCoord (s.phi 0) (s.sky false false (grid j)) (C j))
          (w false false (grid j) (C j)) = 0) ↔
        ∀ a b z F, AtlasInChart (s.O 0) (s.sky a b z) F →
          (skyTangentRange (s.phi 0) s.sky a b z F).mkQ (w a b z F) = 0)) ∧
      let P := (Fin 4 ⊕ Fin 6) → ℂ
      let y := fun (u : H3SkySup U 5) i x => q 0 i x + ev U 5 i x u
      let sol := fun b u => ∀ i j x, x ∈ U i → x ∈ U j →
        y u i x ∈ s.O b (A i) (A j) ∧ s.phi b (A i) (A j) (y u i x) = y u j x
      let slice : MPt → P := fun t => Sum.elim (fun j => t (e j)) (fun _ => 0)
      ∃ (p : B × P → H3SkySup U 5) (mark : H3SkySup U 5 →L[ℂ] P),
        AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧
        (∀ t i x, q t i x = y (p (t.1,slice t.2)) i x) ∧
        (∀ᶠ t in 𝓝 (0 : B × MPt), mark (p (t.1,slice t.2)) = slice t.2 ∧
          ∀ i a b z, skySpinChart a b z ∈ U i →
            AtlasInChart (s.O t.1) (Q t a b z) (A i) ∧
            atlasCoord (s.phi t.1) (Q t a b z) (A i) =
              y (p (t.1,slice t.2)) i (skySpinChart a b z)) ∧
        (∀ᶠ h in 𝓝 (0 : B × P), sol h.1 (p h) ∧ mark (p h) = h.2) ∧
        (∀ᶠ u in 𝓝 (0 : B × H3SkySup U 5), sol u.1 u.2 → p (u.1,mark u.2) = u.2) ∧
        ∀ {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
          (b : R → B) (u : R → H3SkySup U 5), AnalyticAt ℂ b 0 → AnalyticAt ℂ u 0 →
          b 0 = 0 → u 0 = 0 → (∀ᶠ z in 𝓝 0, sol (b z) (u z)) →
          AnalyticAt ℂ (mark ∘ u) 0 ∧ (mark ∘ u) 0 = 0 ∧
          (∀ᶠ z in 𝓝 0, p (b z,mark (u z)) = u z) ∧
          ∀ v : R → P, ContinuousAt v 0 → v 0 = 0 →
            (∀ᶠ z in 𝓝 0, p (b z,v z) = u z) → v =ᶠ[𝓝 0] mark ∘ u

/-- Same algebra, leading root and original module in the central charts,
actual normalized analytic transitions on every retained triple. -/
def HasH3PointTransportV4 {ι : Type} (O : IndependentOperatorTuple ι) : Prop :=
  let x : MPt := 0
  ∀ (Rcal : H3GeometricRootV4 O) (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι),
        x ∈ Rcal.base →
        (∀ a, AtlasInChart O.OY (O.Q x β.1 β.2 (u 0,u 1)) (I a)) →
        (∀ a, (β.1 ≠ (O.modPatch (I a)).1 → u 0 ≠ 0) ∧
          (β.2 ≠ (O.modPatch (I a)).2 → u 1 ≠ 0)) →
        (∀ a, (p1p1Coord β (O.modPatch (I a)) (u 0,u 1), (1 : ℂ)) ∈ O.modDom x (I a)) →
        ∀ R : ℝ, 1 < R →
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
                (g3ActDeg0 (C t μ) (τ 0 2 t μ d f)))

end ProjectiveTwistorEinsteinGerms.Cards
end
