module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_retained_incidence_in_open_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_separation_at_retained_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_separated_representative_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_genuine_mixed_relative_contact_read_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- H.1 and H.4. Use the entire original point core and every complex angular
presentation. Construct a single separated representative of the actual open
quotient, retaining the original labels and roots. Two finite open restrictions
of the classical side (in particular those used to form QF) refine on this same
space. Any finite list of such charts at one occurrence has joint analytic
contact comparisons on one open parent, with exactly the original maps.
The same original family gives the paired and real lifts, the latter compared
to the given beta at every original root. This concerns the classical charts
of the restrictions and does not assert an operator counit between two choices. -/
def T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites),
    IsH1SeparatedAtRetainedIncidenceV1Projective F →
    let P := H1PassiveParameterV1 k
    let A := fun i => ↥(h4c2dActualGermChartV1 O F.param i)
    let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
    ∃ (r : Setoid (Sigma A)) (q : ↥S → Quotient r) (π : Quotient r → P),
      IsOpenMap (Quotient.mk r) ∧
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧ AtlasSame (O x.val.1.1 x.val.1.2).OY
            (O x.val.1.1 x.val.1.2).phiY (i,x.val.2) (j,y.val.2)) ∧
      Continuous π ∧ (∀ u, π (q u) = u.val.1.1) ∧ IsCompact (Set.range q) ∧
      (∀ u : ↥S, let y := h4c2dRetainedSkyReadV1 O u.val
            ∃ h : (u.val.1.1,y.2) ∈ h4c2dActualGermChartV1 O F.param y.1,
              q u = h4c2dGermQuotientChartV1 r y.1 ⟨(u.val.1.1,y.2),h⟩) ∧
      ∃ (W : Set (Quotient r)), IsOpen W ∧ ∃ (keep : ∀ u, q u ∈ W) (hT : T2Space ↥W),
        letI := hT
        let w := fun u => (⟨q u,keep u⟩ : ↥W)
        ∃ H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
            (Z := ↥W) F F.param F.base.pointCore ∅ (fun _ => False),
          F.base.pointCore ⊆ H.P_sky ∧
          (∀ i, H.cap i = h4c2dGermRestrictedLocusV1 r W i) ∧
          (∀ i (x : ↥(H.cap i)),
            ((H.coord i).symm x).val.val = h4c2dGermQuotientChartV1 r i x.val) ∧
          (∀ z : ↥W, z ∈ ⋃ i, H.chart i) ∧ IsCompact (Set.range w) ∧
          (∀ (u : ↥S) (i : ι) (y : P9Pt),
            let B := O u.val.1.1.1 u.val.1.1.2
            AtlasSame B.OY B.phiY (h4c2dRetainedSkyReadV1 O u.val) (i,y) ↔
            ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val = (u.val.1.1,y)) ∧
          (∀ u : ↥S,
            let B := O u.val.1.1.1 u.val.1.1.2
            ∃ (i : ι) (v : H3ModQ) (c : α),
              let σ := B.modPatch i
              P1P1Same u.val.2.1 u.val.2.2.1 u.val.2.2.2 σ.1 σ.2 (v 0,v 1) ∧
              (u.val.1,v) ∈ F.base.labelledCore i ∧ F.base.rootAtlas.index c = i ∧
              (u.val.1,v) ∈ F.base.rootCore c ∧
              ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val =
                (u.val.1.1,atlasCoord B.phiY (B.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)) i)) ∧
          (∀ i j (p : P) (y z : P9Pt),
            (p,y) ∈ h4c2dActualGermCapV1 O F.param r W i →
            (p,z) ∈ h4c2dActualGermCapV1 O F.param r W j →
            (∃ (ps : ℕ → P) (ys : ℕ → P9Pt),
              (∀ n, ps n ∈ F.param ∧ ys n ∈ (O (ps n).1 (ps n).2).OY i j) ∧
              Tendsto ps atTop (nhds p) ∧ Tendsto ys atTop (nhds y) ∧
              Tendsto (fun n => (O (ps n).1 (ps n).2).phiY i j (ys n)) atTop (nhds z)) →
            y ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y = z) ∧
          (∀ {I J : Type} [Finite I] [Finite J] (i : I → ι) (j : J → ι)
              (U : I → Set ↥W) (V : J → Set ↥W),
            (∀ b, IsOpen (U b) ∧ U b ⊆ H.chart (i b)) →
            (∀ b, IsOpen (V b) ∧ V b ⊆ H.chart (j b)) →
            Set.range w ⊆ ⋃ b, U b → Set.range w ⊆ ⋃ b, V b →
            ∃ (n : ℕ) (T : Fin n → Set ↥W) (l : Fin n → I) (m : Fin n → J),
              Set.range w ⊆ ⋃ b, T b ∧ ∀ b, IsOpen (T b) ∧
                IsCompact (h4ClosedStar T b) ∧ h4ClosedStar T b ⊆ U (l b) ∩ V (m b) ∧
                h4ClosedStar T b ⊆ H.chart (i (l b)) ∩ H.chart (j (m b))) ∧
          (∀ (u : ↥S) (i₀ : ι) (h₀ : w u ∈ H.chart i₀)
              {J : Type} [Finite J] (i : J → ι) (V : J → Set ↥W)
              (hV : ∀ b, IsOpen (V b) ∧ w u ∈ V b ∧ V b ⊆ H.chart (i b)),
            let c₀ := (H.coord i₀ ⟨w u,h₀⟩).val.val
            let C := fun b (x : ↥(V b)) => (H.coord (i b) ⟨x.val,(hV b).2.2 x.property⟩).val.val
            ∃ (G : Set (P × P9Pt)) (ref : P → P9Pt → ↥W)
              (U : J → Set (P × P9Pt)) (native : J → P → P9Pt → ↥W)
              (B : ∀ b, H4S3OriginalReadOnRelativeOpenV1 G ref (U b) (native b)),
              IsOpen G ∧ c₀ ∈ G ∧ ref c₀.1 c₀.2 = w u ∧
              (∀ x : ↥(H.cap i₀), ref x.val.val.1 x.val.val.2 = ((H.coord i₀).symm x).val) ∧
              ∀ b, IsOpen (Set.range (C b)) ∧ IsOpen (U b) ∧ U b ⊆ Set.range (C b) ∧
                C b ⟨w u,(hV b).2.1⟩ ∈ U b ∧
                (∀ x : ↥(V b), native b (C b x).1 (C b x).2 = x.val) ∧
                (B b).toRef = (fun p v => (O p.1 p.2).phiY (i b) i₀ v) ∧
                (B b).fromRef = (fun p v => (O p.1 p.2).phiY i₀ (i b) v) ∧
                (B b).toFactor = (fun p v => (O p.1 p.2).cY (i b) i₀ v)) ∧
          (∀ (K_sym Ω₀ : Set (H1PassiveParameterV1 k)),
            IsPairedLorentzCompatibleOpFamilyV1Projective F K_sym Ω₀ →
            ∃ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
              (M : ℕ) (paramSwap : Fin M → Fin M)
              (Ω : Fin M → Set (H1PassiveParameterV1 k)) (ρ_base : Fin M → ℝ)
              (n : ℕ) (ref : Fin M → Fin n → ι) (chartSwap : Fin M → Fin n → Fin n)
              (R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
              (h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
              (h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
              (J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
              (J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
              (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
              (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
              (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
              (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
              (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
              (jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
              (comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
              (V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ)
              (q0 : Fin M → Fin n → ℂ × ℂ) (rZ rTh : Fin M → ℝ)
              (phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
              (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
              (iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
              (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
              (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
              (r_G ρ_N r_N K_N Tm_N : ℝ)
              (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
              (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
              (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
              (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
              IsPairedLorentzRealFamilyLiftV1Projective F K_sym Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R
                h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq
                q0 rZ rTh phi_st straight iso isoInv τ_J W_gl P_gl r_G ρ_N r_N K_N Tm_N
                G gN F_N φ_exp ψ_exp γ_N P_LT ∧
              -- B8 is a conclusion for every chart, including its paired chart.
              (∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ Ω m →
                ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n) (y : P9Pt),
                  AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY
                    ((O p.1 p.2).Q 0 ab1 ab2 z) (ref m j, y) →
                  y ∈ (R m p).UY j →
                  AtlasInChart (R m p).OY ((R m p).Q 0 ab1 ab2 z) j)) ∧
          ∀ (realBase realRetained : Set (Fin k → ℝ)) (Can : J6eCanonicalModelAssignment)
            (βChosen : J6eObjectBetaAssignment Can),
            (∀ (Λ : ℂ) (g₁ g₂ : MetricField)
              (hg₁ : IsMarkedEinsteinGerm Λ g₁) (hg₂ : IsMarkedEinsteinGerm Λ g₂),
              g₁ =ᶠ[𝓝 (0 : Point)] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂) →
            (∀ (Λ : ℂ) {j α' : Type} [Fintype α'] (O' : IndependentOperatorTuple j)
              (root : H4OriginalRootAtEndpointV1 (α := α') O' 0) (hO : IsIndependentOperatorObjectV2 Λ O'),
              IsValidJ6eObjectBetaEntry Λ O' root Can (βChosen Λ O' root hO)) →
            IsRealSliceLorentzCompatibleOpFamilyV1Projective F realBase realRetained →
            let K_R : Set (H1PassiveParameterV1 k) :=
              h4OfRealParamV1 '' (realRetained ×ˢ Metric.closedBall (0 : ℝ) Rrad)
            ∃ (Ω₀ : Set (H1PassiveParameterV1 k))
              (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
              (M : ℕ) (paramSwap : Fin M → Fin M)
              (Ω : Fin M → Set (H1PassiveParameterV1 k)) (ρ_base : Fin M → ℝ)
              (n : ℕ) (ref : Fin M → Fin n → ι) (chartSwap : Fin M → Fin n → Fin n)
              (R : Fin M → H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
              (h_to : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
              (h_from : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
              (J_aff_orig : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
              (J_aff : Fin M → H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
              (U_tgt U_sq : Fin M → Fin n → Set F1PhasePt)
              (U_ov : Fin M → Fin n → Fin n → Set F1PhasePt)
              (JOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
              (TOp : Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
              (ZOp : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym)
              (jMod : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
              (comp : Fin M → H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
              (V_mod V_mid V_sq : Fin M → Fin n → Set H3ModQ)
              (q0 : Fin M → Fin n → ℂ × ℂ) (rZ rTh : Fin M → ℝ)
              (phi_st : Fin M → H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
              (straight : Fin M → H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
              (iso isoInv τ_J : Fin M → H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
              (W_gl : Fin M → Fin M → Fin n → Fin n → Set F1PhasePt)
              (P_gl : Fin M → Fin M → H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
              (r_G ρ_N r_N K_N Tm_N : ℝ)
              (G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
              (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
              (γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point)
              (P_LT : H1PassiveParameterV1 k × (Point × Point × ℂ) → Matrix (Fin 4) (Fin 4) ℂ),
              -- Automatic Identity-Theorem upgrade from real slice to paired complex neighborhood Ω₀
              IsPairedLorentzCompatibleOpFamilyV1Projective F K_R Ω₀ ∧
              -- Complete Part 1 paired complex lift verbatim (M1: includes rootAtlas.flat, G uniqueness,
              -- B5 triple-overlap associator cocycle, common uniform Gevrey-1 bounds, J.7, & jets)
              IsPairedLorentzRealFamilyLiftV1Projective F K_R Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R
                h_to h_from J_aff_orig J_aff U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq
                q0 rZ rTh phi_st straight iso isoInv τ_J W_gl P_gl r_G ρ_N r_N K_N Tm_N
                G gN F_N φ_exp ψ_exp γ_N P_LT ∧
              (∀ (m : Fin M) (p : H1PassiveParameterV1 k), p ∈ Ω m →
                ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n) (y : P9Pt),
                  AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY
                    ((O p.1 p.2).Q 0 ab1 ab2 z) (ref m j, y) →
                  y ∈ (R m p).UY j →
                  AtlasInChart (R m p).OY ((R m p).Q 0 ab1 ab2 z) j) ∧
              -- Real-slice real-analyticity, real Lorentzian Einstein family gR, & real-compatible diagram D
              IsRealSliceDiagramAndRealAnalyticCompatV1Projective D L realBase realRetained Rrad M paramSwap Ω n
                chartSwap U_tgt U_sq U_ov V_mod V_sq JOp TOp ZOp straight τ_J
                ρ_N r_N K_N Tm_N gN F_N γ_N P_LT ∧
              ∀ p ∈ K_R, ∀ (root : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0),
                let g : MetricField := fun x => G (p,x)
                let Λ := L p.1 p.2
                ∃ (hO : IsIndependentOperatorObjectV2 Λ (O p.1 p.2)) (hg : IsMarkedEinsteinGerm Λ g),
                  let b := βChosen Λ (O p.1 p.2) root hO
                  CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) g ∧
                  IsValidJ6eObjectBetaEntry Λ (O p.1 p.2) root Can b ∧
                  g =ᶠ[𝓝 (0 : Point)] b.gE ∧ Can Λ g hg = Can Λ b.gE b.hgE

end ProjectiveTwistorEinsteinGerms.Cards
end
