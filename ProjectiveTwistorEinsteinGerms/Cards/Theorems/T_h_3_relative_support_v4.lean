module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_tangent_fields_on
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_sky_sup_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology TopologicalSpace H3SkySup

/-- H.3 L4663–4678 and L4691. One central marked Legendrian sky in the original
relative contact atlas gives a common analytic four-parameter incidence
over the smooth base. Both the vertical and total evaluations are
submersions with one-dimensional kernels. Each nearby sky admits point
coordinates on its normal variations in which normal evaluation is the
bilinear jet with its full Segre kernel locus. The same family is the actual
slice of the ten-mark chart for maps with fixed source on the indicated
refinement, whose classifying map keeps the passive parameter. Incidence
of just the four grid points with another nearby member in the same
fibre forces equality of the point parameters. -/
def T_h_3_relative_support_v4 : Prop :=
  ∀ (B ι : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι),
    ∃ Q : B × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ),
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

end ProjectiveTwistorEinsteinGerms.Cards
