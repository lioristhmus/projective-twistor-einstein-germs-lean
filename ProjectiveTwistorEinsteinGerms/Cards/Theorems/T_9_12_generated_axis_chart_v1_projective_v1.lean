module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology Matrix

/-- H.1 and J.6 at the actual generated mark. Use any compatible
ancestor map, in particular the one from the two original refinements.
Lift the angular coordinate change, make the strict Darboux exchange,
then use the actual transition from the compact model label to that
ancestor. The same joint contact chart reads the chosen sky near the
specified angle, with its actual conic domain and all nonzero heights. -/
def T_9_12_generated_axis_chart_v1_projective_v1 : Prop :=
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := pick.domain a ha u v
    let E := H1PassiveParameterV1 k
    let Z := fun q : H3ModQ => (![0, q 0, 0, 0, q 1] : P9Pt)
    let Y := fun z : ℂ × ℂ => (![0, 0, z.1, 0, z.2] : P9Pt)
    let J := fun x : P9Pt => ![x 0 + x 1 * x 2, -x 2, x 1, x 3, x 4]
    let L := fun x : P9Pt => ![x 0 + x 1 * x 2, x 2, -x 1, x 3, x 4]
    let d := fun (a b : Bool) (q t : ℂ) => if a = b then t else -(q^2) * t
    let H := fun (σ τ : P1P1Chart) (x : P9Pt) =>
      ![x 0, p1FactorCoord σ.1 τ.1 (x 1), d σ.1 τ.1 (x 1) (x 2),
        d σ.2 τ.2 (x 4) (x 3), p1FactorCoord σ.2 τ.2 (x 4)]
    ∀ p, ∀ hp : p ∈ Ω,
      let μ : E := (p,1)
      let out := pick.operator a ha u v p hp
      let O := out.tuple
      let S := B.ray p 1
      let y := fun i w => atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 w) i
      let fits := fun (r : Fin out.n → K5Chart) => ∀ i w, (w,(1 : ℂ)) ∈ O.modDom 0 i →
        AtlasSame S.2.1 S.2.2.1 (r i,y i w) (S.2.2.2.2.2.1 0 (O.modPatch i).1 (O.modPatch i).2 w)
      (∃ r, fits r ∧ ∀ i j, O.phiOp i j = D.op (r i) (r j) (1,p)) ∧
      ∀ r, fits r → ∀ i w, (w,(1 : ℂ)) ∈ O.modDom 0 i →
      let σ := O.modPatch i
      let q₀ : H3ModQ := ![w.1,w.2]
      let valid := fun (I : K5Chart) (z : ℂ × ℂ) =>
        P1P1Same σ.1 σ.2 w I.2 I.1 z ∧ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1
      (∃ I z, valid I z) ∧ ∀ I z, valid I z →
      let τ := (I.2,I.1)
      let χ := fun q : H3ModQ => p1p1Coord σ τ (q 0,q 1)
      let K := fun x => J (H σ τ x)
      let Φ := fun (ν : E) x => storedPoint (B.Y ν.1 ν.2) I (r i) (K x)
      let ΦInv := fun (ν : E) x => H τ σ (L (storedPoint (B.Y ν.1 ν.2) (r i) I x))
      let c := fun (ν : E) x => B.Y ν.1 ν.2 (.multiplier I (r i) false) (K x)
      let ψ := fun ν => f1ContactSymplect (Φ ν) (c ν)
      χ q₀ = z ∧ K (Z q₀) = Y z ∧ Φ μ (Z q₀) = y i w ∧
      ∃ (U : Set E) (ρ : ℝ), IsOpen U ∧ μ ∈ U ∧ 0 < ρ ∧
        AnalyticOnNhd ℂ (fun x : E × P9Pt => Φ x.1 x.2) (U ×ˢ ball (Z q₀) ρ) ∧
        AnalyticOnNhd ℂ (fun x : E × P9Pt => ΦInv x.1 x.2) (U ×ˢ ball (Φ μ (Z q₀)) ρ) ∧
        AnalyticOnNhd ℂ (fun x : E × P9Pt => c x.1 x.2) (U ×ˢ ball (Z q₀) ρ) ∧
        c μ (Z q₀) ≠ 0 ∧
        (∀ ν ∈ U, ∀ x ∈ ball (Z q₀) ρ, ∀ b,
          p81ContactForm (Φ ν x) (fderiv ℂ (Φ ν) x b) = c ν x * p81ContactForm x b) ∧
        (∀ᶠ x : E × P9Pt in 𝓝 (μ,Z q₀), ΦInv x.1 (Φ x.1 x.2) = x.2) ∧
        (∀ᶠ x : E × P9Pt in 𝓝 (μ,Φ μ (Z q₀)), Φ x.1 (ΦInv x.1 x.2) = x.2) ∧
        U ⊆ Ω ×ˢ ball (0 : ℂ) v.Re ∧
        (∀ ν ∈ U, ∀ x ∈ ball (Z q₀) ρ,
          let R := B.ray ν.1 ν.2
          K x ∈ R.2.1 I (r i) ∧ R.2.2.1 I (r i) (K x) = Φ ν x ∧
          R.2.2.2.2.1 I (r i) (K x) = c ν x ∧ c ν x ≠ 0 ∧ ΦInv ν (Φ ν x) = x) ∧
        (∀ ν ∈ U, h1ChosenStraighteningLiouvilleV1 (ψ ν)
          {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (Z q₀) ρ}) ∧
        ∀ᶠ q in 𝓝 q₀,
          let b := (q 0,q 1)
          let h := c μ (Z q)
          Z q ∈ ball (Z q₀) ρ ∧ ((b,(1 : ℂ)) ∈ O.modDom 0 i) ∧
          P1P1Same σ.1 σ.2 b τ.1 τ.2 (χ q) ∧ ModelSkyIn B.D (Y (χ q)) ∧
          K (Z q) = Y (χ q) ∧ AtlasSame S.2.1 S.2.2.1 (I,Y (χ q)) (r i,y i b) ∧
          Φ μ (Z q) = y i b ∧ h ≠ 0 ∧
          ∀ t : ℂ, t ≠ 0 →
            h⁻¹ * t ≠ 0 ∧ f1ContactToPhase (y i b) t ∈ O.UOp i ∧
            ψ μ (h1ChosenStraighteningAxisV1 q t) = f1ContactToPhase (y i b) (h⁻¹ * t) ∧
            ψ μ (h1ChosenStraighteningAxisV1 q t) ∈ O.UOp i

end ProjectiveTwistorEinsteinGerms.Cards
end
