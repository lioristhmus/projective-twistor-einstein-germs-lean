module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_cover_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_generated_projective_return_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix


/-- The origin single simple of H.4 for any prescribed relative incidence.
Only geometric regularity and separation of the four marked images are
used. The ten-dimensional auxiliary normalization is not imposed on the sky. -/
def T_h_4_prescribed_origin_single_simple_v6 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P),
    let pick := tracedRootedSourceSelection src
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) →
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
    ∀ (back : D → ι → ι → F1ZSym → F1ZSym), H3PassiveInvertibleEdgesV5 Ω O back →
      (∀ b ∈ Ω, h4ReindexPointV1 (J b) (fun _ => 0) = (A b).central ∧
        OpIsLocallyStandardModuleAtV2 (O₀ b) 0 ∧ H3OriginAlgebraV4 (L b) (O₀ b)) ∧
      ∃ (G W : Set (D × MPt)) (V₀ : Set D),
        IsOpen G ∧ 0 ∈ G ∧ G ⊆ P ∧
        (∀ μ ∈ G, IsSkyChartCompatible (O μ.1).OY (O μ.1).phiY ((O μ.1).Q μ.2) ∧
          O μ.1 = O₀ μ.1 ∧ (O μ.1).Q μ.2 = Q μ ∧
          (O μ.1).coneLocSys μ.2 = (A μ.1).coneLocSys ∧
          (O μ.1).coneFrame μ.2 = (A μ.1).coneFrame ∧
          (O μ.1).coneFrame μ.2 ≠ 0) ∧
        (AnalyticOnNhd ℂ (fun b => (A b).coneFrame) Ω →
          AnalyticOnNhd ℂ (fun p => (O p.1).coneFrame p.2) G) ∧
        IsOpen W ∧ 0 ∈ W ∧ W ⊆ P ∧ IsOpen V₀ ∧ 0 ∈ V₀ ∧
        ∀ B : Set D, IsCompact B →
          (∀ b ∈ B, (b,(0 : MPt)) ∈ W ∩ G ∧ b ∈ V₀) →
          ∃ (β E : Type) (_ : Fintype β) (_ : Fintype E)
            (H : H3OriginAtlasV6 D ι β E) (r η t : ℝ),
            (∀ e, H.liveEdge O e) ∧ H.liveTriangles O ∧ H.valid O R G B r η t ∧
            H4OriginCoverV6 s Ω O H

end ProjectiveTwistorEinsteinGerms.Cards

end
