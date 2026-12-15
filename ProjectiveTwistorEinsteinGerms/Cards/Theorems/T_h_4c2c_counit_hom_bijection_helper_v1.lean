module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# H.4 Card 1D2b Helper: Universal Direct Quantizer, Universal Counit, and Operator-Level Hom-Bijection

Helper theorem card isolating Clause 3.3 of `T_h_4c2c_common_refinement_and_hom_bijection_v1`:
- (3c.1) Universal direct quantizer `Q_C = Q(C)` parametrized solely by a calibrated-affine
  tuple `C` (quantified before `∀ O` with `opToCalibratedAffine O = C`), equipped with a
  fixed-mark original root atlas `oldQ` and giving `h4FixedRootChartSelectedPhysicalCounitV1`
  for every independently admitted `O` over `C`.
- (3c.2) Universal fixed-mark rooted physical counit `h4FixedRootChartSelectedPhysicalCounitV1`
  for any two universally quantified independently admitted operator objects `(O, Q_C)` linked
  by a calibrated-affine comparison equivalence `(h_to, h_from)`.
- (3c.3) Genuine operator-level precomposition bijection `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ`
  on the exact Part 2 carrier types `QRootedOpRef` and `QCalAff`, characterized directly on
  operator representatives `(dO, dQ)`, preserving central Spin `(-1, -1)` separation in all
  four quotients, and commuting with every Part 2 Hom-bijection `(eO, eQ)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

def T_h_4c2c_counit_hom_bijection_helper_v1 : Prop :=
   (-- (3c.1) Universal direct quantizer `Q_C = Q(C)` depending ONLY on `C` (quantified before `O`),
    --        carrying the H.4 fixed-mark rooted physical counit for every admitted `O` over `C`.
    (∀ {Lam : ℂ} {ι : Type} (C : CalibratedAffineTuple ι),
       IsCalibratedAffineObject Lam C →
       ∃ (n : ℕ) (Q_C : IndependentOperatorTuple (Fin n))
         (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
         (oldQ : H4OriginalRootAtEndpointV1 (α := Fin n) Q_C 0),
         let C_Q := opToCalibratedAffine Q_C
         IsIndependentOperatorObjectV2 Lam Q_C ∧
         Q_C.e0 = C.e0 ∧ Q_C.beta0 = C.beta0 ∧
         h_to.base = id ∧ h_from.base = id ∧
         IsCalibratedAffineComparison C C_Q h_to ∧
         IsCalibratedAffineComparison C_Q C h_from ∧
         CalibratedAffineComparisonGermEq C C
           (h4CompAffHom C_Q h_to h_from) (idCalibratedAffineHom C) ∧
         CalibratedAffineComparisonGermEq C_Q C_Q
           (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Q) ∧
         (∀ {α₀ : Type} [Fintype α₀]
            (O : IndependentOperatorTuple ι)
            (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0),
            IsIndependentOperatorObjectV2 Lam O →
            opToCalibratedAffine O = C →
            h4FixedRootChartSelectedPhysicalCounitV1 Lam O Q_C 1 (fun _ => 1) id id
              h_to h_from (fun _ => 0) (fun _ => 0) oldS.atlas oldQ.atlas)) ∧
    -- (3c.2) Universal fixed-mark rooted physical counit for ANY two independently admitted
    --        operator objects `(O, Q_C)` linked by a fixed-mark calibrated-affine equivalence.
    (∀ {Lam : ℂ} {ι μ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
       (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
       (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
       (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
       (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι),
       let C := opToCalibratedAffine O
       let C_Q := opToCalibratedAffine Q_C
       IsIndependentOperatorObjectV2 Lam O →
       IsIndependentOperatorObjectV2 Lam Q_C →
       IsCalibratedAffineComparison C C_Q h_to →
       IsCalibratedAffineComparison C_Q C h_from →
       (h_from.base ∘ h_to.base) =ᶠ[𝓝 (0 : MPt)] id →
       (h_to.base ∘ h_from.base) =ᶠ[𝓝 (0 : MPt)] id →
       h4FixedRootChartSelectedPhysicalCounitV1 Lam O Q_C 1 (fun _ => 1) id id
         h_to h_from (fun _ => 0) (fun _ => 0) oldO.atlas oldQ.atlas) ∧
    -- (3c.3) Genuine operator-level precomposition bijection `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ`
    --        on the EXACT Part 2 carrier types `QRootedOpRef` and `QCalAff`, commuting with every
    --        Part 2 Hom-bijection `(eO, eQ)` and preserving central Spin `(-1, -1)` separation.
    (∀ {Lam : ℂ} {ι μ κ α₀ β₀ γ₀ : Type} [Fintype α₀] [Fintype β₀] [Fintype γ₀]
       (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
       (O2 : IndependentOperatorTuple κ)
       (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
       (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
       (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
       (W2 : Set MPt)
       (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := γ₀) O2 x)
       (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι),
       let C := opToCalibratedAffine O
       let C_Q := opToCalibratedAffine Q_C
       let C2 := opToCalibratedAffine O2
       IsIndependentOperatorObjectV2 Lam O →
       IsIndependentOperatorObjectV2 Lam Q_C →
       IsIndependentOperatorObjectV2 Lam O2 →
       h_to.base = id → h_from.base = id →
       IsCalibratedAffineComparison C C_Q h_to →
       IsCalibratedAffineComparison C_Q C h_from →
       CalibratedAffineComparisonGermEq C C
         (h4CompAffHom C_Q h_to h_from) (idCalibratedAffineHom C) →
       CalibratedAffineComparisonGermEq C_Q C_Q
         (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Q) →
       IsOpen W2 →
       (∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u) →
       (∃ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
         (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
           f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
           O2.coneFrame x ≠ 0) ∧
         ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
       (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
         IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h A → h.base 0 ∈ W2) →
       (∀ (h : CalibratedAffineHom μ κ) (A : FullSpinGroup.Spin),
         IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi h A → h.base 0 ∈ W2) →
       let CalAffO := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
         IsCalibratedAffinePhysicalArrow C C2 rho E phi psi q.1 q.2}
       let CalAffGermRelO : CalAffO → CalAffO → Prop := fun q1 q2 =>
         CalibratedAffinePhysicalArrowGermEq C C2 q1.1 q2.1
       let QCalAffO := Quot CalAffGermRelO
       let CalAffQ := {q : CalibratedAffineHom μ κ × FullSpinGroup.Spin //
         IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi q.1 q.2}
       let CalAffGermRelQ : CalAffQ → CalAffQ → Prop := fun q1 q2 =>
         CalibratedAffinePhysicalArrowGermEq C_Q C2 q1.1 q2.1
       let QCalAffQ := Quot CalAffGermRelQ
       let mkRootedOpRef : ∀ {ν α' : Type} [Fintype α']
           (O1 : IndependentOperatorTuple ν),
           H4OriginalRootAtEndpointV1 (α := α') O1 0 → Type :=
         fun {ν α'} fα' O1 oldS =>
           letI := fα'
           let C1 := opToCalibratedAffine O1
           {d : Σ (n1 n2 : ℕ),
              IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
              (Fin n1 → ν) × (Fin n2 → κ) ×
              CalibratedAffineHom (Fin n1) ν × CalibratedAffineHom κ (Fin n2) ×
              OpPhysicalComparison (Fin n1) (Fin n2) //
            let O1' := d.2.2.1
            let O2' := d.2.2.2.1
            let ref1 := d.2.2.2.2.1
            let ref2 := d.2.2.2.2.2.1
            let h_from1 := d.2.2.2.2.2.2.1
            let h_to2 := d.2.2.2.2.2.2.2.1
            let comp := d.2.2.2.2.2.2.2.2
            let x2 := comp.affHom.base 0
            IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O2' ∧
            IsOpFiniteRefinementV2 O1 O1' ref1 ∧ IsOpFiniteRefinementV2 O2 O2' ref2 ∧
            h4HasLocalSkyModuleDataV1 O2' x2 ∧
            h4IsOpRefinementNear O2 O2' ref2 x2 ∧
            h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
            h_from1.f = (fun p => (ref1 p.1, p.2)) ∧
            IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 ∧
            h_to2.base = id ∧ h_to2.Vtgt = O2'.UY ∧
            h_to2.fInv = (fun p => (ref2 p.1, p.2)) ∧
            IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 ∧
            (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
              atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) ∧
            (∃ (h_base : CalibratedAffineHom ν κ),
              IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h_base comp.spin ∧
              h_base.base 0 = x2 ∧
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine O1') (opToCalibratedAffine O2')
                (comp.affHom, comp.spin)
                (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h_base) h_to2, comp.spin)) ∧
            (∃ (hx2 : x2 ∈ W2) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
              letI := fγ
              letI := fδ
              let keepS : MPt → ν → H3ModQ → Prop := fun _ i q =>
                (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
              let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
                (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
              let keep1 : MPt → Fin d.1 → H3ModQ → Prop := fun _ a q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
              let keep2 : MPt → Fin d.2.1 → H3ModQ → Prop := fun _ b q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
              ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.1 × α') (fun _ => O1)
                  (fun _ => (0 : MPt)) keepS)
                (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.2.1 × γ₀) (fun _ => O2)
                  (fun _ => x2) keepT)
                (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1')
                  (fun _ => (0 : MPt)) keep1)
                (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2)
                  keep2)
                (old1 : γ → Fin d.1 × α') (old2 : δ → Fin d.2.1 × γ₀),
                h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
                h4AnchoredEndpointRootV1 (C := oldT x2 hx2) ref2 Ct ∧
                (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
                IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 N2)}
       let mkCommonRefOpEquiv : ∀ {ν α' : Type} [Fintype α']
           (O1 : IndependentOperatorTuple ν)
           (oldS : H4OriginalRootAtEndpointV1 (α := α') O1 0),
           mkRootedOpRef O1 oldS → mkRootedOpRef O1 oldS → Prop :=
         fun {ν _} _ O1 _ d1 d2 =>
           let C1 := opToCalibratedAffine O1
           let O1_A := d1.1.2.2.1
           let O2_A := d1.1.2.2.2.1
           let r1A := d1.1.2.2.2.2.1
           let r2A := d1.1.2.2.2.2.2.1
           let c1 := d1.1.2.2.2.2.2.2.2.2
           let O1_B := d2.1.2.2.1
           let O2_B := d2.1.2.2.2.1
           let r1B := d2.1.2.2.2.2.1
           let r2B := d2.1.2.2.2.2.2.1
           let c2 := d2.1.2.2.2.2.2.2.2.2
           ∃ (m n : ℕ)
             (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
             (p1A : Fin m → Fin d1.1.1) (p2A : Fin n → Fin d1.1.2.1)
             (p1B : Fin m → Fin d2.1.1) (p2B : Fin n → Fin d2.1.2.1)
             (h_from1C : CalibratedAffineHom (Fin m) ν) (h_to2C : CalibratedAffineHom κ (Fin n))
             (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)),
             let r1C : Fin m → ν := r1A ∘ p1A
             let r2C : Fin n → κ := r2A ∘ p2A
             let x2 := c1.affHom.base 0
             IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
             IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
             IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
             h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
             h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
             IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
             h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
             h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
             IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
             (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
               atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
             c1_C.spin = c1.spin ∧ c2_C.spin = c2.spin ∧
             (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
             (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
             (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
             (∀ a b, c2_C.kOp a b =
               O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
                 O1.phiOp (r1B (p1B a)) (r1C a)) ∧
             (∀ a1 a2 b1 b2,
               let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
                 (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
               let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
                 (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
               c2_C.TOp a1 a2 b1 b2 =
                 f1ZProd 0 0
                   (O2.phiOp (r2C b1) (r2B (p2B b1))
                     (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
                       (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2))))
                   dT) ∧
             (∀ a b, c2_C.FMod a b =
               O2.tauMod (c2.affHom.base 0) (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
                 O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
             (∀ h1_O,
               IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O c1.spin →
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
                 (c1.affHom, c1.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 d1.1.2.2.2.2.2.2.1 h1_O) d1.1.2.2.2.2.2.2.2.1,
                   c1.spin) →
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                 (c1_C.affHom, c1_C.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin)) ∧
             (∀ h2_O,
               IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O c2.spin →
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
                 (c2.affHom, c2.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 d2.1.2.2.2.2.2.2.1 h2_O) d2.1.2.2.2.2.2.2.2.1,
                   c2.spin) →
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                 (c2_C.affHom, c2_C.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, c2.spin)) ∧
             (∃ (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
               letI := fγC
               letI := fδC
               ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C)
                   (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
                 (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2)
                   (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
                 (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
                 IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C
                   (h1C0.symm ▸ Ct_C) ∧
                 IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C
                   (h2C0.symm ▸ Ct_C)) ∧
             OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C
       let RootedOpRefO := mkRootedOpRef O oldO
       let CommonRefOpEquivO := mkCommonRefOpEquiv O oldO
       let QRootedOpRefO := Quot CommonRefOpEquivO
       let RootedOpRefQ := mkRootedOpRef Q_C oldQ
       let CommonRefOpEquivQ := mkCommonRefOpEquiv Q_C oldQ
       let QRootedOpRefQ := Quot CommonRefOpEquivQ
       ∃ (Φ_cal : QCalAffO ≃ QCalAffQ) (Φ_op : QRootedOpRefO ≃ QRootedOpRefQ),
         (∀ (q : CalAffO),
           ∃ hq : IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi
               (h4CompAffHom C h_from q.1.1) q.1.2,
             Φ_cal (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C h_from q.1.1, q.1.2), hq⟩) ∧
         (∀ (q : CalAffQ),
           ∃ hq : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi
               (h4CompAffHom C_Q h_to q.1.1) q.1.2,
             Φ_cal.symm (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C_Q h_to q.1.1, q.1.2), hq⟩) ∧
         (∀ (dO : RootedOpRefO) (dQ : RootedOpRefQ),
           Φ_op (Quot.mk _ dO) = Quot.mk _ dQ ↔
             ∃ (hO : CalibratedAffineHom ι κ),
               IsCalibratedAffinePhysicalArrow C C2 rho E phi psi hO dO.1.2.2.2.2.2.2.2.2.spin ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine dO.1.2.2.1) (opToCalibratedAffine dO.1.2.2.2.1)
                 (dO.1.2.2.2.2.2.2.2.2.affHom, dO.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2 (h4CompAffHom C dO.1.2.2.2.2.2.2.1 hO) dO.1.2.2.2.2.2.2.2.1,
                   dO.1.2.2.2.2.2.2.2.2.spin) ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine dQ.1.2.2.1) (opToCalibratedAffine dQ.1.2.2.2.1)
                 (dQ.1.2.2.2.2.2.2.2.2.affHom, dQ.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2
                   (h4CompAffHom C_Q dQ.1.2.2.2.2.2.2.1 (h4CompAffHom C h_from hO))
                   dQ.1.2.2.2.2.2.2.2.1,
                   dO.1.2.2.2.2.2.2.2.2.spin)) ∧
         (∀ (dQ : RootedOpRefQ) (dO : RootedOpRefO),
           Φ_op.symm (Quot.mk _ dQ) = Quot.mk _ dO ↔
             ∃ (hQ : CalibratedAffineHom μ κ),
               IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi hQ dQ.1.2.2.2.2.2.2.2.2.spin ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine dQ.1.2.2.1) (opToCalibratedAffine dQ.1.2.2.2.1)
                 (dQ.1.2.2.2.2.2.2.2.2.affHom, dQ.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2 (h4CompAffHom C_Q dQ.1.2.2.2.2.2.2.1 hQ) dQ.1.2.2.2.2.2.2.2.1,
                   dQ.1.2.2.2.2.2.2.2.2.spin) ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine dO.1.2.2.1) (opToCalibratedAffine dO.1.2.2.2.1)
                 (dO.1.2.2.2.2.2.2.2.2.affHom, dO.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2
                   (h4CompAffHom C dO.1.2.2.2.2.2.2.1 (h4CompAffHom C_Q h_to hQ))
                   dO.1.2.2.2.2.2.2.2.1,
                   dQ.1.2.2.2.2.2.2.2.2.spin)) ∧
         (∀ (h : CalibratedAffineHom ι κ)
           (h1 : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h 1)
           (hC : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h FullSpinGroup.central)
           (d1 dC : RootedOpRefO),
           CalibratedAffinePhysicalArrowGermEq
             (opToCalibratedAffine d1.1.2.2.1) (opToCalibratedAffine d1.1.2.2.2.1)
             (d1.1.2.2.2.2.2.2.2.2.affHom, d1.1.2.2.2.2.2.2.2.2.spin)
             (h4CompAffHom C2 (h4CompAffHom C d1.1.2.2.2.2.2.2.1 h) d1.1.2.2.2.2.2.2.2.1, 1) →
           CalibratedAffinePhysicalArrowGermEq
             (opToCalibratedAffine dC.1.2.2.1) (opToCalibratedAffine dC.1.2.2.2.1)
             (dC.1.2.2.2.2.2.2.2.2.affHom, dC.1.2.2.2.2.2.2.2.2.spin)
             (h4CompAffHom C2 (h4CompAffHom C dC.1.2.2.2.2.2.2.1 h) dC.1.2.2.2.2.2.2.2.1,
               FullSpinGroup.central) →
           (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩ : QCalAffO) ≠
             Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩ ∧
           Φ_cal (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩) ≠
             Φ_cal (Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩) ∧
           (Quot.mk CommonRefOpEquivO d1 : QRootedOpRefO) ≠ Quot.mk CommonRefOpEquivO dC ∧
           Φ_op (Quot.mk CommonRefOpEquivO d1) ≠ Φ_op (Quot.mk CommonRefOpEquivO dC)) ∧
         (∀ (eO : QRootedOpRefO ≃ QCalAffO) (eQ : QRootedOpRefQ ≃ QCalAffQ),
           (∀ (d : RootedOpRefO) (q : CalAffO),
             eO (Quot.mk _ d) = Quot.mk _ q ↔
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                 (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2 (h4CompAffHom C d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                   q.1.2)) →
           (∀ (d : RootedOpRefQ) (q : CalAffQ),
             eQ (Quot.mk _ d) = Quot.mk _ q ↔
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                 (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2 (h4CompAffHom C_Q d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                   q.1.2)) →
           ∀ z : QRootedOpRefO, eQ (Φ_op z) = Φ_cal (eO z))))

end ProjectiveTwistorEinsteinGerms.Cards

end
