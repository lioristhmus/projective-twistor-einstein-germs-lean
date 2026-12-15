module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_atlas_v6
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

/-- H.3. Starting with one actual marked simple per passive parameter,
construct a finite moving atlas for the original algebra over the same
classified supports. All designated points and images in the retained
shaft use the same atlas. Initial recovery uses the chosen root frames
and both directions of the original comparison. -/
def T_h_3_origin_atlas_v6 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P),
    let pick := tracedRootedSourceSelection src
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) →
    HasGeneratedProjectiveReturnV4 src →
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι) (S : D → RawCentralContactSeed ι)
    (A : ∀ b, H3InitialSimpleV4 (S b)), S 0 = s.central → (A 0).Valid →
    ∃ Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
        HasH3RelativeGeometryV4 s Q ∧
        (∀ {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R]
           (ρ : R → D) (F : R → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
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
            H.valid O R G B r η t

end ProjectiveTwistorEinsteinGerms.Cards
end
