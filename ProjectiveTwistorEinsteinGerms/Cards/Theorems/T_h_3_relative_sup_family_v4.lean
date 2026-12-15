module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_tangent_fields_on
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_sky_sup_v5
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology TopologicalSpace H3SkySup

/-- H.3, L4663–4665. Over an arbitrary finite-dimensional smooth base
the fixed-source transition equations have a common analytic chart with
ten marks in each fibre. The first four contact readings give the marked
slice and detect the normal class of the central infinitesimal deformation.
The inverse and classification use the same transition maps and opens. -/
def T_h_3_relative_sup_family_v4 : Prop :=
  ∀ (B ι : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (s : RelativeContactSeed B ι),
    let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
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
