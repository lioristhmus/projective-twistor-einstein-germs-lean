module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

/-!
# Theorem J.6d Bridge Card: Unconditional Real-Lorentz Curved Paired-Cocycle Instantiation,
Explicit Operator-Level 2-Isomorphisms Across Simultaneous Comparisons, and Off-Origin
Curved Flag & Pencil Covariance (`T_j_6d_lorentz_real_instantiation_and_2iso_v1`)

Pure statement card (single registered definition import `D_j_6_simultaneous_diagram_v1`; zero
`T_*`, `C_*`, or `S_*` imports; strictly 1 public declaration) discharging Scope Notes #3, #4
(real-Lorentz curved paired-cocycle instantiation), and #5 (off-origin flag & pencil covariance
under `B i w`) of the proof of Theorem J.6 for ALL `Λ : ℝ` /
`Λ : ℂ` (including `Λ = 0`, zero division by `Λ`, zero raw `opModGen0` in hypotheses):

1. **Unconditional Real-Lorentz Curved Paired-Cocycle Instantiation (Scope Note #4, Part V.5a):**
   - Directly from ANY real `Λ : ℝ` (including `Λ = 0`) and ANY Lorentz-real marked Einstein germ
     `IsMarkedEinsteinGerm (Λ : ℂ) g ∧ IsLorentzRealGerm g` (NO assumed paired-frame, paired-flow,
     or paired-transport hypotheses!), constructs radial frame `F`, geodesic flow `γ`, hit-chart
     atlas, and curved Einstein local-twistor transport `P_LT` solving `j6EinsteinLTConn (Λ : ℂ) g F`,
     proves their `LorentzWavePair.sigma`-symmetry (`F (σ y) = σ_mat (F y)`,
     `γ (σ x) (σ k) (star t) = σ (γ x k t)`, `φ (swap i) (swap j) (ι_ray w) = ι_ray (φ i j w)`),
     proves Schwarz-reflected & real-ray Hermitian conservation of `P_LT`, and concludes an
     unconditional `J6CurvedLorentzPairedCocycle O_hit T_LT T_LT Prod.swap ι_ray` globally
     descending `J_LT : (𝒯_{LT,ray})_y → (𝒯_{LT,ray}^*)_{ι(y)}` across every hit-chart overlap.
   - Instantiates the same unconditional curved paired cocycle directly from ANY real-analytic
     Lorentzian Einstein germ `IsMarkedRealLorentzEinsteinGerm Λ gR` (on its unique complexification)
     and from ANY record-real marked Einstein germ `IsLorentzRealRecordPair` (on its fixed-mark
     isometric Lorentz-real representative).
2. **Explicit Operator-Level 2-Isomorphism / `OpPhysicalHomEquivV2` Witnesses Across Simultaneous
   Comparisons (Scope Note #3):**
   - Unconditionally unpacks explicit `IsRootedOpPhysicalComparisonV1` operator/module
     representatives `(cTo, cFrom)` and explicit literal roundtrip composites `cR = cFrom ∘ cTo`,
     `cS = cTo ∘ cFrom` along `(outer, mid)` with `IsOpPhysicalComparisonV2`, F.8 roundtrip units
     `(P, Q)`, explicit `(UR, US)` formulas, and `OpNormalizedCompIsoV2` / `OpPhysicalHomEquivV2`
     witnesses from every `h4FixedRootChartSelectedPhysicalCounitV1` leg;
   - From `J6SimultaneousBetaComparison` (`β_O = Q(θ_O) ∘ ρ_O`, explicitly pinned via `h_theta` and
     `h_Qtheta ≈ h_can_to ∘ h_theta ∘ h_FO_from`) and `J6SourceSideAlphaComparison`
     (`α_A = Can(η_A) ∘ β_{O_A}`, explicitly pinned to `η_A` via `h_CanEta.base =ᶠ[𝓝 0] η_A` and
     `h_alpha.base =ᶠ[𝓝 0] η_A`), unpacks all three rooted operator/module legs + literal roundtrip
     2-isomorphisms and extracts explicit `OpNormalizedCompIsoV2` / `OpPhysicalHomEquivV2` witnesses
     (with `J6NormalizedRepComparison`, sky-covering uniqueness `P' = P`, and `j3RelativeLTMatrix = 1`)
     equating any rooted physical lifts of the composed and direct legs on a shared standard target
     root atlas;
   - From `J6SimultaneousNaturality` (`β₂ ∘ comp = Can(Rf) ∘ β₁`, with full `IsCalibratedAffineComparison`,
     mutual-inverse roundtrip, and moving-point `IsCalibratedAffinePhysicalArrow` constraints on
     `h_beta₁`, `h_beta₂`, `h_CanRf`, and both composites), upgrades the full-spin naturality square
     to an explicit `OpNormalizedCompIsoV2` / `OpPhysicalHomEquivV2` 2-isomorphism (preserving `FMod`,
     exact `J6NormalizedRepComparison` overlap descent, sky-covering uniqueness, and full
     `FullSpinGroup.Spin`, with explicit central-Spin `(-1, -1)` separation).
3. **Off-Origin Raywise Flag `ℓ ⊂ h` & Curved Pencil `j6TransportedPencilPlane` Covariance Under
   `B i w` (Scope Note #5):**
   - From `J6SimultaneousNaturality`, retains ALL curved ray-atlas domain, openness, subset,
     holomorphic `f_ray` mapping, central-sky covering, overlap commutation, hit-transition, ray-ODE,
     `S_Q₂`/`S_Φ` connected-ball lift and frame-intertwining, origin-anchor, and
     `J6MovingBundleComparison` predicates, and proves explicitly for EVERY `i` and EVERY `w ∈ U₁' i`
     (off-origin `y₁ = hitBase i.1 w`, NOT restricted to `y₁ = 0`) that `B i w` intertwines the
     raywise flag vector/covector, `j2FlagLine`, `j2FlagHyperplane`, `j2FlagAnnLine`, and tautological
     pairing `j2FlagLinePairing`, transports `j6TransportedPencilPlane` faithfully into the target
     completed optical pencil `j2FlagLine π₂ ≤ _ ≤ j2FlagHyperplane κ₂` (with unique target pencil
     coordinates `[a' : b']` and arbitrary-`Ex₁` covariance), and preserves `(I_cov, I_contra)` for
     all `Λ : ℂ` (including `Λ = 0` and over `JetAlgebra M`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Theorem J.6d bridge card: unconditional real-Lorentz curved paired-cocycle instantiation,
explicit operator-level `OpNormalizedCompIsoV2` / `OpPhysicalHomEquivV2` 2-isomorphisms across
`β_O`, `α_A`, and the full-spin naturality square (preserving `FMod`, literal roundtrip composites,
and central Spin `(-1, -1)`), and off-origin raywise flag `ℓ ⊂ h` and curved pencil
`j6TransportedPencilPlane` covariance under `B i w` with full sky-covering domain/holomorphy/ODE
predicates (valid for all `Λ : ℝ` / `Λ : ℂ` including `Λ = 0`). -/
def T_j_6d_lorentz_real_instantiation_and_2iso_v1 : Prop :=
  let ι_ray : (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
    fun w => ![star (w 1), star (w 0), star (w 2), star (w 4), star (w 3)]
  let CurvedLorentzRealPackage : ℝ → MetricField → Prop := fun Λ g =>
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (ρ₀ r K Tm : ℝ) (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ := hitTransition F γ Tm r e
      let U := fun i => canonChart r (e i)
      let O_hit := fun i j => hitOverlap F γ Tm r (e i) (e j)
      let T_LT := j2RayLTTransition (fun _ => 1) F γ P_LT Tm e φ
      IsHitFlowData g F γ ρ₀ r K Tm ∧
      IsRadialFrameOn g ρ₀ F ∧
      IsHitTransition F γ Tm r e φ ∧
      (∀ a b : Fin 4, DifferentiableOn ℂ (fun q : Point × Point × ℂ => P_LT q.1 q.2.1 q.2.2 a b)
        (flowDom r K Tm)) ∧
      (∀ x k : Point, ‖x‖ < r → ‖k‖ < K →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) Tm)
          (fun t => j6EinsteinLTConn (Λ : ℂ) g F (γ x k t) (deriv (γ x k) t)) (fun t => P_LT x k t) ∧
        ∀ t : ℂ, ‖t‖ < Tm →
          j3PullbackTwoForm (P_LT x k t) (i3InfinityCov ((Λ : ℂ) / 6)) = i3InfinityCov ((Λ : ℂ) / 6) ∧
          j3PushforwardContraTwoForm (P_LT x k t) (i3InfinityContra ((Λ : ℂ) / 6)) =
            i3InfinityContra ((Λ : ℂ) / 6)) ∧
      J2IsDescendedLTBundleCocycle U O_hit φ T_LT ∧
      (∀ y : Point, ‖y‖ < ρ₀ →
        g (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (g y) ∧
        F (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F y)) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm →
        γ (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) (star t) =
          LorentzWavePair.sigma (γ x k t) ∧
        (P_LT x k (star t)).conjTranspose * j7HermitianH *
          P_LT (LorentzWavePair.sigma x) (LorentzWavePair.sigma k) t = j7HermitianH) ∧
      (∀ (x k : Point) (t : ℝ), ‖x‖ < r → ‖k‖ < K → ‖(t : ℂ)‖ < Tm →
        LorentzWavePair.sigma x = x → LorentzWavePair.sigma k = k →
        (P_LT x k (t : ℂ)).conjTranspose * j7HermitianH * P_LT x k (t : ℂ) = j7HermitianH) ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
        ι_ray w ∈ O_hit i.swap j.swap ∧
        φ i.swap j.swap (ι_ray w) = ι_ray (φ i j w) ∧
        hitTime F γ Tm e φ i.swap j.swap (ι_ray w) = star (hitTime F γ Tm e φ i j w)) ∧
      J6CurvedLorentzPairedCocycle O_hit T_LT T_LT Prod.swap ι_ray ∧
      (∀ (i j : Bool × Bool) (w : Fin 5 → ℂ), w ∈ O_hit i j →
        ∀ Z : Fin 4 → ℂ,
          j7AntilinearDual ((T_LT i j w).mulVec Z) =
            Matrix.vecMul (j7AntilinearDual Z) (T_LT i.swap j.swap (ι_ray w))⁻¹ ∧
          j7AntilinearDualComp (j7AntilinearDual Z) = Z)
  let UnpackedCounitLeg : ∀ {ι κ : Type}, ℂ → IndependentOperatorTuple ι →
      IndependentOperatorTuple κ → CalibratedAffineHom ι κ → CalibratedAffineHom κ ι → Prop :=
    fun {ι κ} Lam O1 O2 h g =>
      let C := opToCalibratedAffine O1
      let D := opToCalibratedAffine O2
      ∃ (m₀ n₀ : ℕ) (ref₁ : Fin m₀ → ι) (ref₂ : Fin n₀ → κ)
        (U₁ : Fin m₀ → Set P9Pt) (U₂ : Fin n₀ → Set P9Pt)
        (R₁ : H4C2cChosenRefinement Lam O1 ref₁ U₁) (R₂ : H4C2cChosenRefinement Lam O2 ref₂ U₂),
        let CO₁ := opToCalibratedAffine R₁.object
        let CO₂ := opToCalibratedAffine R₂.object
        let h₀ := h4CompAffHom D (h4CompAffHom C R₁.fromHom h) R₂.toHom
        let g₀ := h4CompAffHom C (h4CompAffHom D R₂.fromHom g) R₁.toHom
        IsCalibratedAffineComparison CO₁ CO₂ h₀ ∧ IsCalibratedAffineComparison CO₂ CO₁ g₀ ∧
        h₀.base = h.base ∧ g₀.base = g.base ∧
        ∃ (m n : ℕ) (ref1 : Fin m → Fin m₀) (ref2 : Fin n → Fin n₀)
          (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
          (R1 : H4C2cChosenRefinement Lam R₁.object ref1 U1)
          (R2 : H4C2cChosenRefinement Lam R₂.object ref2 U2)
          (γ' δ' : Type) (fγ' : Fintype γ') (fδ' : Fintype δ'),
          letI := fγ'
          letI := fδ'
          let retain1 : MPt → Fin m → H3ModQ → Prop :=
            fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R1.object.modDom 0 a
          let retain2 : MPt → Fin n → H3ModQ → Prop :=
            fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R2.object.modDom 0 a
          ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
            (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
            (cTo : OpPhysicalComparison (Fin m) (Fin n))
            (cFrom : OpPhysicalComparison (Fin n) (Fin m))
            (hTo0 : cTo.affHom.base 0 = 0) (hFrom0 : cFrom.affHom.base 0 = 0),
            let CO₁' := opToCalibratedAffine R1.object
            let CO₂' := opToCalibratedAffine R2.object
            IsOpFiniteRefinementV2 R₁.object R1.object ref1 ∧
            IsOpFiniteRefinementV2 R₂.object R2.object ref2 ∧
            h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
            cTo.spin = 1 ∧ cFrom.spin = 1 ∧
            cTo.affHom.base = h₀.base ∧ cFrom.affHom.base = g₀.base ∧
            IsCalibratedAffineComparison CO₁' CO₂' cTo.affHom ∧
            IsCalibratedAffineComparison CO₂' CO₁' cFrom.affHom ∧
            CalibratedAffinePhysicalArrowGermEq CO₁' CO₂'
              (cTo.affHom, 1) (h4CompAffHom CO₂ (h4CompAffHom CO₁ R1.fromHom h₀) R2.toHom, 1) ∧
            CalibratedAffinePhysicalArrowGermEq CO₂' CO₁'
              (cFrom.affHom, 1) (h4CompAffHom CO₁ (h4CompAffHom CO₂ R2.fromHom g₀) R1.toHom, 1) ∧
            CalibratedAffineComparisonGermEq CO₁' CO₁'
              (h4CompAffHom CO₂' cTo.affHom cFrom.affHom) (idCalibratedAffineHom CO₁') ∧
            CalibratedAffineComparisonGermEq CO₂' CO₂'
              (h4CompAffHom CO₁' cFrom.affHom cTo.affHom) (idCalibratedAffineHom CO₂') ∧
            IsRootedOpPhysicalComparisonV1 R1.object R2.object 1 (fun _ => 1) id id cTo N1 (hTo0.symm ▸ N2) ∧
            IsRootedOpPhysicalComparisonV1 R2.object R1.object 1 (fun _ => 1) id id cFrom N2 (hFrom0.symm ▸ N1) ∧
            ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p))
              (outer : Fin p → Fin m) (mid : Fin p → Fin n)
              (W : Fin m → Set P9Pt) (Z : Fin n → Set P9Pt)
              (P Q : Fin m → Fin n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
              (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
              let cR : OpPhysicalComparison (Fin p) (Fin p) :=
                ⟨idCalibratedAffineHom (opToCalibratedAffine R), 1,
                  fun a b q => cFrom.kOp (mid b) (outer b) (cTo.kOp (outer a) (mid b) q), TR,
                  fun a b v => cFrom.FMod (mid b) (outer b) (cTo.FMod (outer a) (mid b) v)⟩
              let cS : OpPhysicalComparison (Fin p) (Fin p) :=
                ⟨idCalibratedAffineHom (opToCalibratedAffine S), 1,
                  fun a b q => cTo.kOp (outer b) (mid b) (cFrom.kOp (mid a) (outer b) q), TS,
                  fun a b v => cTo.FMod (outer b) (mid b) (cFrom.FMod (mid a) (outer b) v)⟩
              IsOpFiniteRefinementV2 R1.object R outer ∧ IsOpFiniteRefinementV2 R2.object S mid ∧
              IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
              IsAtlasNbhd CO₁'.U CO₁'.O CO₁'.phi W {q | ∃ a b z, q = CO₁'.Q 0 a b z} ∧
              IsAtlasNbhd CO₂'.U CO₂'.O CO₂'.phi Z {q | ∃ a b z, q = CO₂'.Q 0 a b z} ∧
              ((∀ b c, h4IsRoundtripUnitOnV1
                  (h4RoundtripPhaseSideV1 R1.object R2.object cTo.affHom cFrom.affHom W b c ∩
                    opCompPhaseMap R2.object cFrom.affHom c b ⁻¹'
                      h4RoundtripPhaseSideV1 R2.object R1.object cFrom.affHom cTo.affHom Z c b)
                  (cFrom.kOp c b ∘ cTo.kOp b c) (P b c) ∧
                  h4IsRoundtripUnitOnV1
                  (h4RoundtripPhaseSideV1 R2.object R1.object cFrom.affHom cTo.affHom Z c b ∩
                    opCompPhaseMap R1.object cTo.affHom b c ⁻¹'
                      h4RoundtripPhaseSideV1 R1.object R2.object cTo.affHom cFrom.affHom W b c)
                  (cTo.kOp b c ∘ cFrom.kOp c b) (Q b c)) ∧
                IsOpPhysicalComparisonV2 R R 1 (fun _ => 1) id id (h4IdOpComparison R 1) ∧
                IsOpPhysicalComparisonV2 S S 1 (fun _ => 1) id id (h4IdOpComparison S 1) ∧
                IsOpPhysicalComparisonV2 R R 1 (fun _ => 1) id id cR ∧
                IsOpPhysicalComparisonV2 S S 1 (fun _ => 1) id id cS ∧
                OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
                OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
                (∀ a b, UR a b = f1ZProd 0 0
                  (cFrom.kOp (mid b) (outer b) (f1ZProd 0 0
                    (f1ZAdjoint 0 (R2.object.COp (mid b) (mid b) (mid b)))
                    (f1ZAdjoint 0 (cTo.TOp (outer b) (outer a) (mid b) (mid b)))))
                  (P (outer b) (mid b))) ∧
                (∀ a b, US a b = f1ZProd 0 0
                  (cTo.kOp (outer b) (mid b) (f1ZProd 0 0
                    (f1ZAdjoint 0 (R1.object.COp (outer b) (outer b) (outer b)))
                    (f1ZAdjoint 0 (cFrom.TOp (mid b) (mid a) (outer b) (outer b)))))
                  (Q (outer b) (mid b)))) ∧
              OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) cR ∧
              OpPhysicalHomEquivV2 S S (h4IdOpComparison S 1) cS ∧
              j3RelativeLTMatrix (h4IdOpComparison R 1) cR = 1 ∧
              j3RelativeLTMatrix (h4IdOpComparison S 1) cS = 1
  let SkyCoversIso : ∀ {ι κ : Type}, IndependentOperatorTuple ι → IndependentOperatorTuple κ →
      OpPhysicalComparison ι κ → OpPhysicalComparison ι κ → (ι → κ → Set F1PhasePt) → Prop :=
    fun O₁ O₂ c₁ c₂ W_eq =>
      (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
        W_eq i j ⊆ opCompDtgt O₁ O₂ c₁.affHom i j ∩ opCompDtgt O₁ O₂ c₂.affHom i j) ∧
      (∀ (i : _) (j : _) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
        t' ≠ 0 →
        let p := O₁.Q 0 ab1 ab2 z
        let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
        AtlasInChart O₁.OY p i → AtlasInChart O₂.OY p' j →
        atlasCoord O₁.phiY p i ∈ c₁.affHom.Vsrc i →
        atlasCoord O₁.phiY p i ∈ c₂.affHom.Vsrc i →
        atlasCoord O₂.phiY p' j ∈ c₁.affHom.Vtgt j →
        atlasCoord O₂.phiY p' j ∈ c₂.affHom.Vtgt j →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
        f1ContactToPhase (atlasCoord O₂.phiY p' j) t' ∈ W_eq i j)
  let SkyCoversOv : ∀ {ι κ : Type}, IndependentOperatorTuple ι → IndependentOperatorTuple κ →
      OpPhysicalComparison ι κ → OpPhysicalComparison ι κ →
      ι → ι → κ → κ → Set F1PhasePt → Prop :=
    fun O₁ O₂ c₁ c₂ i₁ i₂ j₁ j₂ W_ov =>
      IsOpen W_ov ∧ f1IsConic W_ov ∧
      W_ov ⊆ opCompDov O₁ O₂ c₁.affHom i₁ i₂ j₁ j₂ ∩ opCompDov O₁ O₂ c₂.affHom i₁ i₂ j₁ j₂ ∧
      ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
        t' ≠ 0 →
        let p := O₁.Q 0 ab1 ab2 z
        let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
        AtlasInChart O₁.OY p i₁ → AtlasInChart O₁.OY p i₂ →
        AtlasInChart O₂.OY p' j₁ → AtlasInChart O₂.OY p' j₂ →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
        f1ContactToPhase (atlasCoord O₂.phiY p' j₁) t' ∈ W_ov
  -- =========================================================================
  -- (1) Unconditional Real-Lorentz Curved Paired-Cocycle Instantiation
  --     (Scope Note #4, Theorem J.6 Part V.5a; valid for all Λ : ℝ incl. Λ = 0)
  -- =========================================================================
  ((-- (1a) Direct unconditional instantiation on any Lorentz-real marked Einstein germ (Λ : ℝ, g)
    ∀ (Λ : ℝ) (g : MetricField),
      IsMarkedEinsteinGerm (Λ : ℂ) g →
      IsLorentzRealGerm g →
      CurvedLorentzRealPackage Λ g) ∧
   (-- (1b) Real-analytic Lorentzian Einstein germ instantiation on its unique complexification
    ∀ (Λ : ℝ) (gR : RealMetricField),
      IsMarkedRealLorentzEinsteinGerm Λ gR →
      ∃ g : MetricField,
        IsMarkedEinsteinGerm (Λ : ℂ) g ∧
        IsLorentzRealGerm g ∧
        IsComplexificationOf g gR ∧
        CurvedLorentzRealPackage Λ g) ∧
   (-- (1c) Record-real marked Einstein germ instantiation on its Lorentz-real representative
    ∀ (Λ : ℝ) (g : MetricField),
      IsMarkedEinsteinGerm (Λ : ℂ) g →
      IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) →
      ∃ h : MetricField,
        IsMarkedEinsteinGerm (Λ : ℂ) h ∧
        IsLorentzRealGerm h ∧
        FixedMarkIsometric g h ∧
        FixedMarkIsometric h g ∧
        CurvedLorentzRealPackage Λ h)) ∧
  -- =========================================================================
  -- (2) Explicit Operator-Level 2-Isomorphism / OpPhysicalHomEquivV2 Witnesses
  --     Across Simultaneous Comparisons β_O, α_A, and Full-Spin Naturality (Scope Note #3)
  -- =========================================================================
  ((-- (2a) Unconditional extraction of IsRootedOpPhysicalComparisonV1 & literal roundtrip 2-isos
    --      from h4FixedRootChartSelectedPhysicalCounitV1
    ∀ (Lam : ℂ) {ι κ α β : Type} [Fintype α] [Fintype β]
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
      (x_s x_t : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) x_s rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) x_t rt),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      h4FixedRootChartSelectedPhysicalCounitV1 Lam O1 O2 1 (fun _ => 1) id id h g x_s x_t Cs Ct →
      UnpackedCounitLeg Lam O1 O2 h g) ∧
   (-- (2b) J6SimultaneousBetaComparison (β_O = Q(θ_O) ∘ ρ_O): explicitly pinned Q(F(O))/Q(θ_O),
    --      unpacked rooted representatives & literal roundtrip 2-isos on all three legs + explicit
    --      OpNormalizedCompIsoV2 / OpPhysicalHomEquivV2 witness equating composed and direct legs
    ∀ (Λ : ℂ) {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι) (x_s : MPt → MPt)
      {rs : MPt → ι → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x_s rs)
      (gE : MetricField),
      J6SimultaneousBetaComparison Λ O x_s Cs gE →
      let C := opToCalibratedAffine O
      ∃ (κ_can : Type) (_ : Fintype κ_can) (n_FO n_can : ℕ)
        (S_can : RayTuple κ_can) (C_can : CalibratedAffineTuple κ_can)
        (Q_FO : IndependentOperatorTuple (Fin n_FO))
        (Q_can : IndependentOperatorTuple (Fin n_can))
        (h_FO_to : CalibratedAffineHom ι (Fin n_FO)) (h_FO_from : CalibratedAffineHom (Fin n_FO) ι)
        (h_theta : CalibratedAffineHom ι κ_can) (h_thetaInv : CalibratedAffineHom κ_can ι)
        (h_can_to : CalibratedAffineHom κ_can (Fin n_can)) (h_can_from : CalibratedAffineHom (Fin n_can) κ_can)
        (h_Qtheta : CalibratedAffineHom (Fin n_FO) (Fin n_can))
        (h_QthetaInv : CalibratedAffineHom (Fin n_can) (Fin n_FO))
        (h_beta : CalibratedAffineHom ι (Fin n_can)) (h_betaInv : CalibratedAffineHom (Fin n_can) ι),
        let C_FO := opToCalibratedAffine Q_FO
        let C_Qcan := opToCalibratedAffine Q_can
        J6CanonicalModel Λ gE S_can C_can Q_can h_can_to h_can_from ∧
        IsIndependentOperatorObjectV2 Λ Q_FO ∧
        Q_FO.e0 = O.e0 ∧ Q_FO.beta0 = O.beta0 ∧
        CalibratedAffineRecovers C_FO gE ∧
        IsCalibratedAffineComparison C C_FO h_FO_to ∧ h_FO_to.base = id ∧
        IsCalibratedAffineComparison C_FO C h_FO_from ∧ h_FO_from.base = id ∧
        CalibratedAffineComparisonGermEq C C
          (h4CompAffHom C_FO h_FO_to h_FO_from) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq C_FO C_FO
          (h4CompAffHom C h_FO_from h_FO_to) (idCalibratedAffineHom C_FO) ∧
        IsCalibratedAffineComparison C C_can h_theta ∧ h_theta.base = id ∧
        IsCalibratedAffineComparison C_can C h_thetaInv ∧ h_thetaInv.base = id ∧
        CalibratedAffineComparisonGermEq C C
          (h4CompAffHom C_can h_theta h_thetaInv) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq C_can C_can
          (h4CompAffHom C h_thetaInv h_theta) (idCalibratedAffineHom C_can) ∧
        IsCalibratedAffineComparison C_FO C_Qcan h_Qtheta ∧ h_Qtheta.base =ᶠ[𝓝 (0 : MPt)] id ∧
        IsCalibratedAffineComparison C_Qcan C_FO h_QthetaInv ∧ h_QthetaInv.base =ᶠ[𝓝 (0 : MPt)] id ∧
        CalibratedAffineComparisonGermEq C_FO C_Qcan h_Qtheta
          (h4CompAffHom C_can (h4CompAffHom C h_FO_from h_theta) h_can_to) ∧
        CalibratedAffineComparisonGermEq C_FO C_FO
          (h4CompAffHom C_Qcan h_Qtheta h_QthetaInv) (idCalibratedAffineHom C_FO) ∧
        CalibratedAffineComparisonGermEq C_Qcan C_Qcan
          (h4CompAffHom C_FO h_QthetaInv h_Qtheta) (idCalibratedAffineHom C_Qcan) ∧
        IsCalibratedAffineComparison C C_Qcan h_beta ∧ h_beta.base =ᶠ[𝓝 (0 : MPt)] id ∧
        IsCalibratedAffineComparison C_Qcan C h_betaInv ∧ h_betaInv.base =ᶠ[𝓝 (0 : MPt)] id ∧
        CalibratedAffineComparisonGermEq C C_Qcan h_beta (h4CompAffHom C_FO h_FO_to h_Qtheta) ∧
        CalibratedAffineComparisonGermEq C C
          (h4CompAffHom C_Qcan h_beta h_betaInv) (idCalibratedAffineHom C) ∧
        CalibratedAffineComparisonGermEq C_Qcan C_Qcan
          (h4CompAffHom C h_betaInv h_beta) (idCalibratedAffineHom C_Qcan) ∧
        UnpackedCounitLeg Λ O Q_FO h_FO_to h_FO_from ∧
        UnpackedCounitLeg Λ Q_FO Q_can h_Qtheta h_QthetaInv ∧
        UnpackedCounitLeg Λ O Q_can h_beta h_betaInv ∧
        ∀ {α' β' : Type} [Fintype α'] [Fintype β']
          {rs' : MPt → ι → H3ModQ → Prop} {rt' : MPt → Fin n_can → H3ModQ → Prop}
          (c_comp c_dir : OpPhysicalComparison ι (Fin n_can))
          (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O) (fun _ => (0 : MPt)) rs')
          (Ct_comp : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Q_can)
            (fun _ => c_comp.affHom.base 0) rt')
          (Ct_dir : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Q_can)
            (fun _ => c_dir.affHom.base 0) rt'),
          h4RootSliceStandardAtV1 Ct_comp →
          (∀ h0 : c_comp.affHom.base 0 = c_dir.affHom.base 0, h0 ▸ Ct_comp = Ct_dir) →
          IsRootedOpPhysicalComparisonV1 O Q_can 1 (fun _ => 1) id id c_comp Cs' Ct_comp →
          IsRootedOpPhysicalComparisonV1 O Q_can 1 (fun _ => 1) id id c_dir Cs' Ct_dir →
          CalibratedAffinePhysicalArrowGermEq C C_Qcan
            (c_comp.affHom, c_comp.spin) (h4CompAffHom C_FO h_FO_to h_Qtheta, 1) →
          CalibratedAffinePhysicalArrowGermEq C C_Qcan
            (c_dir.affHom, c_dir.spin) (h_beta, 1) →
          ∃ P : ι → Fin n_can → F1ZSym,
            OpNormalizedCompIsoV2 O Q_can c_comp c_dir P ∧
            OpPhysicalHomEquivV2 O Q_can c_comp c_dir ∧
            j3RelativeLTMatrix c_comp c_dir = 1 ∧
            (∀ P' : ι → Fin n_can → F1ZSym, OpNormalizedCompIsoV2 O Q_can c_comp c_dir P' →
              ∃ W_eq : ι → Fin n_can → Set F1PhasePt,
                SkyCoversIso O Q_can c_comp c_dir W_eq ∧
                ∀ i j, f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
            (∀ (i₁ i₂ : ι) (j₁ j₂ : Fin n_can) (l_i : F1ZSym → F1ZSym) (U_ij V_ij : F1ZSym),
              c_comp.TOp i₁ i₂ j₁ j₂ = j6CompUnit l_i U_ij V_ij →
              ∃ W_ov : Set F1PhasePt,
                SkyCoversOv O Q_can c_comp c_dir i₁ i₂ j₁ j₂ W_ov ∧
                J6NormalizedRepComparison W_ov (Q_can.phiOp j₁ j₂)
                  (c_dir.TOp i₁ i₂ j₁ j₂) (j6CompUnit l_i U_ij V_ij) (P i₁ j₁) (P i₂ j₂))) ∧
   (-- (2c) J6SourceSideAlphaComparison (α_A = Can(η_A) ∘ β_{O_A}): explicitly pinned to η_A,
    --      unpacked rooted representatives & literal roundtrip 2-isos on all three legs + explicit
    --      OpNormalizedCompIsoV2 / OpPhysicalHomEquivV2 witness equating composed and direct legs
    ∀ (Λ : ℂ) {ι α : Type} [Fintype α] (O_A : IndependentOperatorTuple ι) (x_s : MPt → MPt)
      {rs : MPt → ι → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O_A) x_s rs)
      (g_read g_A : MetricField),
      J6SourceSideAlphaComparison Λ O_A x_s Cs g_read g_A →
      let C_A_op := opToCalibratedAffine O_A
      ∃ (η_A : MPt → MPt),
        IsFixedMarkIsometryVia η_A g_read g_A ∧
        ∃ (κ_read : Type) (_ : Fintype κ_read) (n_read : ℕ)
          (S_read : RayTuple κ_read) (C_read : CalibratedAffineTuple κ_read)
          (Q_read : IndependentOperatorTuple (Fin n_read))
          (h_read_to : CalibratedAffineHom κ_read (Fin n_read))
          (h_read_from : CalibratedAffineHom (Fin n_read) κ_read)
          (κ_gA : Type) (_ : Fintype κ_gA) (n_gA : ℕ)
          (S_gA : RayTuple κ_gA) (C_gA : CalibratedAffineTuple κ_gA)
          (Q_gA : IndependentOperatorTuple (Fin n_gA))
          (h_gA_to : CalibratedAffineHom κ_gA (Fin n_gA))
          (h_gA_from : CalibratedAffineHom (Fin n_gA) κ_gA)
          (h_beta : CalibratedAffineHom ι (Fin n_read))
          (h_betaInv : CalibratedAffineHom (Fin n_read) ι)
          (h_CanEta : CalibratedAffineHom (Fin n_read) (Fin n_gA))
          (h_CanEtaInv : CalibratedAffineHom (Fin n_gA) (Fin n_read))
          (h_alpha : CalibratedAffineHom ι (Fin n_gA))
          (h_alphaInv : CalibratedAffineHom (Fin n_gA) ι),
          let C_Qread := opToCalibratedAffine Q_read
          let C_QgA := opToCalibratedAffine Q_gA
          J6CanonicalModel Λ g_read S_read C_read Q_read h_read_to h_read_from ∧
          J6CanonicalModel Λ g_A S_gA C_gA Q_gA h_gA_to h_gA_from ∧
          IsCalibratedAffineComparison C_A_op C_Qread h_beta ∧ h_beta.base =ᶠ[𝓝 (0 : MPt)] id ∧
          IsCalibratedAffineComparison C_Qread C_A_op h_betaInv ∧ h_betaInv.base =ᶠ[𝓝 (0 : MPt)] id ∧
          CalibratedAffineComparisonGermEq C_A_op C_A_op
            (h4CompAffHom C_Qread h_beta h_betaInv) (idCalibratedAffineHom C_A_op) ∧
          CalibratedAffineComparisonGermEq C_Qread C_Qread
            (h4CompAffHom C_A_op h_betaInv h_beta) (idCalibratedAffineHom C_Qread) ∧
          IsCalibratedAffineComparison C_Qread C_QgA h_CanEta ∧ h_CanEta.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
          IsCalibratedAffineComparison C_QgA C_Qread h_CanEtaInv ∧
          (h_CanEtaInv.base ∘ h_CanEta.base) =ᶠ[𝓝 (0 : MPt)] id ∧
          (h_CanEta.base ∘ h_CanEtaInv.base) =ᶠ[𝓝 (0 : MPt)] id ∧
          CalibratedAffineComparisonGermEq C_Qread C_Qread
            (h4CompAffHom C_QgA h_CanEta h_CanEtaInv) (idCalibratedAffineHom C_Qread) ∧
          CalibratedAffineComparisonGermEq C_QgA C_QgA
            (h4CompAffHom C_Qread h_CanEtaInv h_CanEta) (idCalibratedAffineHom C_QgA) ∧
          IsCalibratedAffineComparison C_A_op C_QgA h_alpha ∧ h_alpha.base =ᶠ[𝓝 (0 : MPt)] η_A ∧
          IsCalibratedAffineComparison C_QgA C_A_op h_alphaInv ∧
          (h_alphaInv.base ∘ h_alpha.base) =ᶠ[𝓝 (0 : MPt)] id ∧
          (h_alpha.base ∘ h_alphaInv.base) =ᶠ[𝓝 (0 : MPt)] id ∧
          CalibratedAffineComparisonGermEq C_A_op C_QgA h_alpha (h4CompAffHom C_Qread h_beta h_CanEta) ∧
          CalibratedAffineComparisonGermEq C_A_op C_A_op
            (h4CompAffHom C_QgA h_alpha h_alphaInv) (idCalibratedAffineHom C_A_op) ∧
          CalibratedAffineComparisonGermEq C_QgA C_QgA
            (h4CompAffHom C_A_op h_alphaInv h_alpha) (idCalibratedAffineHom C_QgA) ∧
          UnpackedCounitLeg Λ O_A Q_read h_beta h_betaInv ∧
          UnpackedCounitLeg Λ Q_read Q_gA h_CanEta h_CanEtaInv ∧
          UnpackedCounitLeg Λ O_A Q_gA h_alpha h_alphaInv ∧
          ∀ {α' β' : Type} [Fintype α'] [Fintype β']
            {rs' : MPt → ι → H3ModQ → Prop} {rt' : MPt → Fin n_gA → H3ModQ → Prop}
            (c_comp c_dir : OpPhysicalComparison ι (Fin n_gA))
            (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => O_A) (fun _ => (0 : MPt)) rs')
            (Ct_comp : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Q_gA)
              (fun _ => c_comp.affHom.base 0) rt')
            (Ct_dir : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => Q_gA)
              (fun _ => c_dir.affHom.base 0) rt'),
            h4RootSliceStandardAtV1 Ct_comp →
            (∀ h0 : c_comp.affHom.base 0 = c_dir.affHom.base 0, h0 ▸ Ct_comp = Ct_dir) →
            IsRootedOpPhysicalComparisonV1 O_A Q_gA 1 (fun _ => 1) id id c_comp Cs' Ct_comp →
            IsRootedOpPhysicalComparisonV1 O_A Q_gA 1 (fun _ => 1) id id c_dir Cs' Ct_dir →
            CalibratedAffinePhysicalArrowGermEq C_A_op C_QgA
              (c_comp.affHom, c_comp.spin) (h4CompAffHom C_Qread h_beta h_CanEta, 1) →
            CalibratedAffinePhysicalArrowGermEq C_A_op C_QgA
              (c_dir.affHom, c_dir.spin) (h_alpha, 1) →
            ∃ P : ι → Fin n_gA → F1ZSym,
              OpNormalizedCompIsoV2 O_A Q_gA c_comp c_dir P ∧
              OpPhysicalHomEquivV2 O_A Q_gA c_comp c_dir ∧
              j3RelativeLTMatrix c_comp c_dir = 1 ∧
              (∀ P' : ι → Fin n_gA → F1ZSym, OpNormalizedCompIsoV2 O_A Q_gA c_comp c_dir P' →
                ∃ W_eq : ι → Fin n_gA → Set F1PhasePt,
                  SkyCoversIso O_A Q_gA c_comp c_dir W_eq ∧
                  ∀ i j, f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
              (∀ (i₁ i₂ : ι) (j₁ j₂ : Fin n_gA) (l_i : F1ZSym → F1ZSym) (U_ij V_ij : F1ZSym),
                c_comp.TOp i₁ i₂ j₁ j₂ = j6CompUnit l_i U_ij V_ij →
                ∃ W_ov : Set F1PhasePt,
                  SkyCoversOv O_A Q_gA c_comp c_dir i₁ i₂ j₁ j₂ W_ov ∧
                  J6NormalizedRepComparison W_ov (Q_gA.phiOp j₁ j₂)
                    (c_dir.TOp i₁ i₂ j₁ j₂) (j6CompUnit l_i U_ij V_ij) (P i₁ j₁) (P i₂ j₂))) ∧
   (-- (2d) J6SimultaneousNaturality (β₂ ∘ comp = Can(Rf) ∘ β₁): genuine calibrated-affine &
    --      moving-point physical-arrow naturality square upgraded to an explicit
    --      OpNormalizedCompIsoV2 / OpPhysicalHomEquivV2 2-isomorphism preserving FMod,
    --      J6NormalizedRepComparison overlap descent, and full FullSpinGroup.Spin
    --      (incl. central Spin (-1,-1) separation)
    ∀ (Λ : ℂ) {ι κ : Type}
      (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
      (g₁ g₂ : MetricField) (ρ' : ℝ)
      (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
      (comp : OpPhysicalComparison ι κ),
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsIndependentOperatorObjectV2 Λ O₂ →
      J6SimultaneousNaturality Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp →
      let C_O₁ := opToCalibratedAffine O₁
      let C_O₂ := opToCalibratedAffine O₂
      ∃ (κ_can₁ : Type) (_ : Fintype κ_can₁) (n_can₁ : ℕ)
        (S_can₁ : RayTuple κ_can₁) (C_can₁ : CalibratedAffineTuple κ_can₁)
        (Q_can₁ : IndependentOperatorTuple (Fin n_can₁))
        (h_can_to₁ : CalibratedAffineHom κ_can₁ (Fin n_can₁))
        (h_can_from₁ : CalibratedAffineHom (Fin n_can₁) κ_can₁)
        (κ_can₂ : Type) (_ : Fintype κ_can₂) (n_can₂ : ℕ)
        (S_can₂ : RayTuple κ_can₂) (C_can₂ : CalibratedAffineTuple κ_can₂)
        (Q_can₂ : IndependentOperatorTuple (Fin n_can₂))
        (h_can_to₂ : CalibratedAffineHom κ_can₂ (Fin n_can₂))
        (h_can_from₂ : CalibratedAffineHom (Fin n_can₂) κ_can₂)
        (h_beta₁ : CalibratedAffineHom ι (Fin n_can₁))
        (h_betaInv₁ : CalibratedAffineHom (Fin n_can₁) ι)
        (h_beta₂ : CalibratedAffineHom κ (Fin n_can₂))
        (h_betaInv₂ : CalibratedAffineHom (Fin n_can₂) κ)
        (h_CanRf : CalibratedAffineHom (Fin n_can₁) (Fin n_can₂)),
        let C_Qcan₁ := opToCalibratedAffine Q_can₁
        let C_Qcan₂ := opToCalibratedAffine Q_can₂
        (J6CanonicalModel Λ g₁ S_can₁ C_can₁ Q_can₁ h_can_to₁ h_can_from₁ ∧
          J6CanonicalModel Λ g₂ S_can₂ C_can₂ Q_can₂ h_can_to₂ h_can_from₂ ∧
          IsCalibratedAffineComparison C_O₁ C_Qcan₁ h_beta₁ ∧ h_beta₁.base = id ∧
          IsCalibratedAffineComparison C_Qcan₁ C_O₁ h_betaInv₁ ∧ h_betaInv₁.base = id ∧
          CalibratedAffineComparisonGermEq C_O₁ C_O₁
            (h4CompAffHom C_Qcan₁ h_beta₁ h_betaInv₁) (idCalibratedAffineHom C_O₁) ∧
          CalibratedAffineComparisonGermEq C_Qcan₁ C_Qcan₁
            (h4CompAffHom C_O₁ h_betaInv₁ h_beta₁) (idCalibratedAffineHom C_Qcan₁) ∧
          IsCalibratedAffineComparison C_O₂ C_Qcan₂ h_beta₂ ∧ h_beta₂.base = id ∧
          IsCalibratedAffineComparison C_Qcan₂ C_O₂ h_betaInv₂ ∧ h_betaInv₂.base = id ∧
          CalibratedAffineComparisonGermEq C_O₂ C_O₂
            (h4CompAffHom C_Qcan₂ h_beta₂ h_betaInv₂) (idCalibratedAffineHom C_O₂) ∧
          CalibratedAffineComparisonGermEq C_Qcan₂ C_Qcan₂
            (h4CompAffHom C_O₂ h_betaInv₂ h_beta₂) (idCalibratedAffineHom C_Qcan₂) ∧
          IsCalibratedAffinePhysicalArrow C_Qcan₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂ h_CanRf comp.spin ∧
          h_CanRf.base =ᶠ[𝓝 (0 : MPt)] comp.affHom.base ∧
          IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂
            (h4CompAffHom C_O₂ comp.affHom h_beta₂) comp.spin ∧
          IsCalibratedAffinePhysicalArrow C_O₁ C_Qcan₂ ρ' E₂ φ₂ ψ₂
            (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf) comp.spin ∧
          CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
            (h4CompAffHom C_O₂ comp.affHom h_beta₂, comp.spin)
            (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf, comp.spin)) ∧
        h4HasLocalSkyModuleDataV1 Q_can₂ 0 ∧
        ∀ {α β : Type} [Fintype α] [Fintype β]
          {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → Fin n_can₂ → H3ModQ → Prop}
          (c_top c_bot : OpPhysicalComparison ι (Fin n_can₂))
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O₁) (fun _ => (0 : MPt)) rs)
          (Ct_top : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => Q_can₂)
            (fun _ => c_top.affHom.base 0) rt)
          (Ct_bot : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => Q_can₂)
            (fun _ => c_bot.affHom.base 0) rt),
          h4HasLocalSkyModuleDataV1 Q_can₂ (c_top.affHom.base 0) →
          h4RootSliceStandardAtV1 Ct_top →
          (∀ h0 : c_top.affHom.base 0 = c_bot.affHom.base 0, h0 ▸ Ct_top = Ct_bot) →
          IsRootedOpPhysicalComparisonV1 O₁ Q_can₂ ρ' E₂ φ₂ ψ₂ c_top Cs Ct_top →
          IsRootedOpPhysicalComparisonV1 O₁ Q_can₂ ρ' E₂ φ₂ ψ₂ c_bot Cs Ct_bot →
          CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
            (c_top.affHom, c_top.spin) (h4CompAffHom C_O₂ comp.affHom h_beta₂, comp.spin) →
          CalibratedAffinePhysicalArrowGermEq C_O₁ C_Qcan₂
            (c_bot.affHom, c_bot.spin) (h4CompAffHom C_Qcan₁ h_beta₁ h_CanRf, comp.spin) →
          ∃ P : ι → Fin n_can₂ → F1ZSym,
            OpNormalizedCompIsoV2 O₁ Q_can₂ c_top c_bot P ∧
            OpPhysicalHomEquivV2 O₁ Q_can₂ c_top c_bot ∧
            c_top.spin = comp.spin ∧
            c_bot.spin = comp.spin ∧
            j3InducedLTMatrix c_top = j3InducedLTMatrix comp ∧
            j3InducedLTMatrix c_bot = j3InducedLTMatrix comp ∧
            j3RelativeLTMatrix c_top c_bot = 1 ∧
            (∀ P' : ι → Fin n_can₂ → F1ZSym, OpNormalizedCompIsoV2 O₁ Q_can₂ c_top c_bot P' →
              ∃ W_eq : ι → Fin n_can₂ → Set F1PhasePt,
                SkyCoversIso O₁ Q_can₂ c_top c_bot W_eq ∧
                ∀ i j, f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
            (∀ (i₁ i₂ : ι) (j₁ j₂ : Fin n_can₂) (l_i : F1ZSym → F1ZSym) (U_ij V_ij : F1ZSym),
              c_top.TOp i₁ i₂ j₁ j₂ = j6CompUnit l_i U_ij V_ij →
              ∃ W_ov : Set F1PhasePt,
                SkyCoversOv O₁ Q_can₂ c_top c_bot i₁ i₂ j₁ j₂ W_ov ∧
                J6NormalizedRepComparison W_ov (Q_can₂.phiOp j₁ j₂)
                  (c_bot.TOp i₁ i₂ j₁ j₂) (j6CompUnit l_i U_ij V_ij) (P i₁ j₁) (P i₂ j₂)) ∧
            (∀ c_flip : OpPhysicalComparison ι (Fin n_can₂),
              c_flip.spin = FullSpinGroup.central * comp.spin →
              c_flip.spin ≠ c_top.spin ∧
              j3RelativeLTMatrix c_top c_flip = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
              ¬ OpPhysicalHomEquivV2 O₁ Q_can₂ c_top c_flip))) ∧
  -- =========================================================================
  -- (3) Off-Origin Raywise Flag ℓ ⊂ h & Curved Pencil j6TransportedPencilPlane
  --     Covariance Under B i w (Scope Note #5; all Λ : ℂ incl. Λ = 0 & JetAlgebra M)
  -- =========================================================================
  (∀ (Λ : ℂ) {ι κ : Type}
    (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
    (g₁ g₂ : MetricField) (ρ' : ℝ)
    (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (comp : OpPhysicalComparison ι κ),
    J6SimultaneousNaturality Λ O₁ O₂ g₁ g₂ ρ' E₂ φ₂ ψ₂ comp →
    ∃ (F₁ : Point → Matrix Index Index ℂ) (γ₁ : Point → Point → ℂ → Point)
      (ρ₁ r₁ K₁ T₁ : ℝ) (P_LT₁ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (F₂ : Point → Matrix Index Index ℂ) (γ₂ : Point → Point → ℂ → Point)
      (ρ₂ r₂ K₂ T₂ : ℝ) (P_LT₂ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
      (U₁' : (Bool × Bool) × (Bool × Bool) → Set (Fin 5 → ℂ))
      (f_ray : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (B : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
      (r_Q : ℝ) (S_Φ S_Q₂ : Point → FullSpinGroup.Spin),
      let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
      let φ₁ := hitTransition F₁ γ₁ T₁ r₁ e
      let U₁ := fun i => canonChart r₁ (e i)
      let O_hit₁ := fun i j => hitOverlap F₁ γ₁ T₁ r₁ (e i) (e j)
      let T_LT₁ := j2RayLTTransition (fun _ => 1) F₁ γ₁ P_LT₁ T₁ e φ₁
      let φ₂_hit := hitTransition F₂ γ₂ T₂ r₂ e
      let U₂ := fun i => canonChart r₂ (e i)
      let O_hit₂ := fun i j => hitOverlap F₂ γ₂ T₂ r₂ (e i) (e j)
      let T_LT₂ := j2RayLTTransition (fun _ => 1) F₂ γ₂ P_LT₂ T₂ e φ₂_hit
      let φ₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
          (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun i j w => φ₁ i.1 j.1 w
      let O_hit₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
          Set (Fin 5 → ℂ) := fun i j =>
        {w | w ∈ U₁' i ∧ w ∈ O_hit₁ i.1 j.1 ∧ φ₁ i.1 j.1 w ∈ U₁' j}
      let T_LT₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
          (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun i j w => T_LT₁ i.1 j.1 w
      IsHitFlowData g₁ F₁ γ₁ ρ₁ r₁ K₁ T₁ ∧
      IsRadialFrameOn g₁ ρ₁ F₁ ∧
      IsHitTransition F₁ γ₁ T₁ r₁ e φ₁ ∧
      (∀ x k : Point, ‖x‖ < r₁ → ‖k‖ < K₁ →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₁)
          (fun t => j6EinsteinLTConn Λ g₁ F₁ (γ₁ x k t) (deriv (γ₁ x k) t)) (fun t => P_LT₁ x k t)) ∧
      J2IsDescendedLTBundleCocycle U₁ O_hit₁ φ₁ T_LT₁ ∧
      IsHitFlowData g₂ F₂ γ₂ ρ₂ r₂ K₂ T₂ ∧
      IsRadialFrameOn g₂ ρ₂ F₂ ∧
      IsHitTransition F₂ γ₂ T₂ r₂ e φ₂_hit ∧
      (∀ x k : Point, ‖x‖ < r₂ → ‖k‖ < K₂ →
        J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₂)
          (fun t => j6EinsteinLTConn Λ g₂ F₂ (γ₂ x k t) (deriv (γ₂ x k) t)) (fun t => P_LT₂ x k t)) ∧
      J2IsDescendedLTBundleCocycle U₂ O_hit₂ φ₂_hit T_LT₂ ∧
      0 < r_Q ∧ r_Q ≤ r₂ / 5 ∧ ‖comp.affHom.base 0‖ < r_Q ∧
      S_Q₂ 0 = 1 ∧
      (∀ a b : Fin 2,
        DifferentiableOn ℂ (fun y => (S_Q₂ y).1.val a b) (Metric.ball (0 : Point) r_Q) ∧
        DifferentiableOn ℂ (fun y => (S_Q₂ y).2.val a b) (Metric.ball (0 : Point) r_Q)) ∧
      (∀ y : Point, ‖y‖ < r_Q →
        φ₂ (ψ₂ y) = y ∧
        FullSpinGroup.vectorMatrix (S_Q₂ y) =
          (F₂ y)⁻¹ *
            (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ y) * E₂ (ψ₂ y))) ∧
      S_Φ 0 = S_Q₂ (comp.affHom.base 0) * comp.spin ∧
      (i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)))⁻¹ * i3FullSpinMatrix (S_Φ 0) =
        j3InducedLTMatrix comp ∧
      (∀ a b : Fin 2,
        DifferentiableOn ℂ (fun y => (S_Φ y).1.val a b) (Metric.ball (0 : Point) r₁) ∧
        DifferentiableOn ℂ (fun y => (S_Φ y).2.val a b) (Metric.ball (0 : Point) r₁)) ∧
      (∀ y : Point, ‖y‖ < r₁ →
        ‖comp.affHom.base y‖ < r₂ / 5 ∧
        FullSpinGroup.vectorMatrix (S_Φ y) =
          (F₂ (comp.affHom.base y))⁻¹ *
            ActualNonlinearMetricPullback.jacobian comp.affHom.base y * F₁ y) ∧
      (∀ i, IsOpen (U₁' i) ∧ U₁' i ⊆ U₁ i.1 ∧
        DifferentiableOn ℂ (f_ray i) (U₁' i) ∧ Set.MapsTo (f_ray i) (U₁' i) (U₂ i.2)) ∧
      (∀ (c₁ : Bool × Bool) (z : ℂ × ℂ), ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        ∃ c₂ : Bool × Bool, (![0, 0, 0, z.1, z.2] : Fin 5 → ℂ) ∈ U₁' (c₁, c₂)) ∧
      (∀ i j, ∀ w ∈ O_hit₁' i j,
        f_ray i w ∈ O_hit₂ i.2 j.2 ∧
        f_ray j (φ₁' i j w) = φ₂_hit i.2 j.2 (f_ray i w)) ∧
      J6MovingBundleComparison U₁' O_hit₁' φ₁' T_LT₁' T_LT₂ Prod.snd f_ray B ∧
      ∀ i, ∀ w ∈ U₁' i,
        let y₁ := hitBase i.1 w
        let k₁ := canonDir F₁ i.1 w
        let w₂ := f_ray i w
        let κ₁ := p1Spinor i.1.1 (w 3)
        let π₁ := p1Spinor i.1.2 (w 4)
        let κ₂ := p1Spinor i.2.1 (w₂ 3)
        let π₂ := p1Spinor i.2.2 (w₂ 4)
        let μ₁ := i3SolderMat (nullDir i.1 (hitDir w))
        let μ₂ := i3SolderMat (nullDir i.2 (hitDir w₂))
        ∃ (k₂ : Point) (lam s τ : ℂ), lam ≠ 0 ∧ s ≠ 0 ∧ ‖k₂‖ < K₂ ∧ ‖τ‖ < T₂ ∧
          (ActualNonlinearMetricPullback.jacobian comp.affHom.base y₁).mulVec k₁ = lam • k₂ ∧
          (∀ t : ℂ, ‖t‖ < T₁ → ‖lam * t‖ < T₂ ∧
            comp.affHom.base (γ₁ y₁ k₁ t) = γ₂ (comp.affHom.base y₁) k₂ (lam * t)) ∧
          canonHitAt F₂ γ₂ T₂ (comp.affHom.base y₁) k₂ i.2 w₂ s τ ∧
          B i w = P_LT₂ (comp.affHom.base y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁) ∧
          (y₁ = 0 →
            B i w = P_LT₂ (comp.affHom.base 0) k₂ τ *
              i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)) * j3InducedLTMatrix comp ∧
            (comp.affHom.base 0 = 0 → τ = 0 ∧ B i w = j3InducedLTMatrix comp)) ∧
          (B i w).det = 1 ∧
          -- Off-origin raywise flag ℓ ⊂ h & tautological pairing ℓ ⊗ Ann(h) ≃ ℒ⁻¹ covariance
          (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = lam * s ∧
            (B i w).mulVec (j2FlagVec π₁) = β • j2FlagVec π₂ ∧
            Matrix.vecMul (j2FlagCovec κ₁) (B i w)⁻¹ = α • j2FlagCovec κ₂) ∧
          (Matrix.toLin' (B i w) '' (j2FlagLine π₁ : Set (Fin 4 → ℂ)) =
            (j2FlagLine π₂ : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' (B i w) '' (j2FlagHyperplane κ₁ : Set (Fin 4 → ℂ)) =
            (j2FlagHyperplane κ₂ : Set (Fin 4 → ℂ))) ∧
          (Matrix.toLin' ((B i w)⁻¹).transpose '' (j2FlagAnnLine κ₁ : Set (Fin 4 → ℂ)) =
            (j2FlagAnnLine κ₂ : Set (Fin 4 → ℂ))) ∧
          (∀ v : MPt,
            j2FlagLinePairing ((B i w).mulVec (j2FlagVec π₁))
              (Matrix.vecMul (j2FlagCovec κ₁) (B i w)⁻¹) v =
            (lam * s) * rayKodModel κ₂ π₂ v) ∧
          -- Off-origin curved optical pencil j6TransportedPencilPlane covariance
          (∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
            Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
              j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ)
                (i3SolderMat (FullSpinGroup.vectorAction (S_Φ y₁) (nullDir i.1 (hitDir w)))) a b ∧
            Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
              j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ)
                (i3SolderMat ((F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂)) a (lam * b) ∧
            Module.finrank ℂ
              (Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b)) = 2 ∧
            (Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) :
                Set (Fin 4 → ℂ)) =
              (LinearMap.ker (Matrix.toLin' (j3PullbackTwoForm (B i w) (j4PencilMat μ₁ a b))) :
                Set (Fin 4 → ℂ)) ∧
            j2FlagLine π₂ ≤
              Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) ∧
            Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) ≤
              j2FlagHyperplane κ₂ ∧
            ∃ a' b' : ℂ, (a' ≠ 0 ∨ b' ≠ 0) ∧
              Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
                j6TransportedPencilPlane 1 μ₂ a' b' ∧
              ∀ a'' b'' : ℂ, (a'' ≠ 0 ∨ b'' ≠ 0) →
                j6TransportedPencilPlane 1 μ₂ a'' b'' = j6TransportedPencilPlane 1 μ₂ a' b' →
                ∃ u : ℂˣ, a'' = (u : ℂ) * a' ∧ b'' = (u : ℂ) * b') ∧
          (∀ (Ex₁ : Matrix (Fin 4) (Fin 4) ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ),
            Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane Ex₁ μ a b) =
              j6TransportedPencilPlane (B i w * Ex₁) μ a b) ∧
          (∀ (Ex₁ Ex₂ : Matrix (Fin 4) (Fin 4) ℂ) (S : FullSpinGroup.Spin)
            (v : Point) (a b : ℂ),
            B i w * Ex₁ = Ex₂ * i3FullSpinMatrix S →
            Submodule.map (Matrix.toLin' (B i w))
              (j6TransportedPencilPlane Ex₁ (i3SolderMat v) a b) =
              j6TransportedPencilPlane Ex₂
                (i3SolderMat (FullSpinGroup.vectorAction S v)) a b) ∧
          -- Off-origin infinity pair (I_cov, I_contra) preservation (all Λ incl. Λ = 0 & JetAlgebra M)
          j3PullbackTwoForm (B i w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
          j3PushforwardContraTwoForm (B i w) (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6) ∧
          (Λ = 0 →
            Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2 ∧
            Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 2) ∧
          (Λ ≠ 0 →
            Module.finrank ℂ (LinearMap.range (Matrix.toLin' (i3InfinityCov (Λ / 6)))) = 4) ∧
          ∀ M : ℕ,
            let BM : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) :=
              (B i w).map (algebraMap ℂ (Amplitude.JetAlgebra M))
            let BM_inv : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) :=
              (B i w)⁻¹.map (algebraMap ℂ (Amplitude.JetAlgebra M))
            let cM₀ : Amplitude.JetAlgebra M := algebraMap ℂ (Amplitude.JetAlgebra M) (Λ / 6)
            let LM : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) :=
              (i3FullSpinMatrix (S_Φ y₁)).map (algebraMap ℂ (Amplitude.JetAlgebra M))
            let LM_inv : Matrix (Fin 4) (Fin 4) (Amplitude.JetAlgebra M) :=
              (i3FullSpinMatrix (S_Φ y₁)⁻¹).map (algebraMap ℂ (Amplitude.JetAlgebra M))
            let cM : Amplitude.JetAlgebra M := (Λ / 6 : ℂ) • Amplitude.parameter M
            BM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ * BM_inv =
              i3InfinityCovOver (Amplitude.JetAlgebra M) cM₀ ∧
            BM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ * BM.transpose =
              i3InfinityContraOver (Amplitude.JetAlgebra M) cM₀ ∧
            LM_inv.transpose * i3InfinityCovOver (Amplitude.JetAlgebra M) cM * LM_inv =
              i3InfinityCovOver (Amplitude.JetAlgebra M) cM ∧
            LM * i3InfinityContraOver (Amplitude.JetAlgebra M) cM * LM.transpose =
              i3InfinityContraOver (Amplitude.JetAlgebra M) cM)

end ProjectiveTwistorEinsteinGerms.Cards

end
