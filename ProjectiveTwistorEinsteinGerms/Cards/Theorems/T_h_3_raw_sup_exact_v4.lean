module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_tangent_fields_on
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_sky_sup_v5

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open TopologicalSpace H3SkySup

/-- In the Banach model the image of the linearized overlap defect is
exactly the bounded cocycles. Any finite set of point evaluations that
marks the global ambient sections bijectively also marks the kernel of
this same differential, with the same section in every visible chart. -/
def T_h_3_raw_sup_exact_v4 : Prop :=
  ∀ {ι I : Type} (s : RawCentralContactSeed ι) (U : I → Opens SkySpinPoint)
    (A : I → ι) (q : I → SkySpinPoint → Fin 5 → ℂ) (M : ℝ),
    0 ≤ M → (∀ x, ∃ i, x ∈ U i) →
    (∀ i a b z, skySpinChart a b z ∈ U i →
      AtlasInChart s.O (s.sky a b z) (A i) ∧
      q i (skySpinChart a b z) = atlasCoord s.phi (s.sky a b z) (A i)) →
    let J := fun i j x => fderiv ℂ (s.phi (A i) (A j)) (q i x)
    let V := fun ij : I × I => U ij.1 ⊓ U ij.2
    (∀ i j x, x ∈ U i → x ∈ U j → ‖J i j x‖ ≤ M) →
    ∀ (D : H3SkySup U 5 →L[ℂ] H3SkySup V 5),
      (∀ u i j x, x ∈ U i → x ∈ U j →
        ev V 5 (i,j) x (D u) = J i j x (ev U 5 i x u) - ev U 5 j x u) →
      (∀ w, (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
        ev V 5 (i,k) x w = ev V 5 (j,k) x w + J j k x (ev V 5 (i,j) x w)) ↔
        ∃ u, D u = w) ∧
      ∀ (T : Type) [Fintype T] (a b : T → Bool) (z : T → ℂ × ℂ)
        (C : T → ι) (L : T → (Fin 5 → ℂ) →L[ℂ] ℂ),
        (∀ m, AtlasInChart s.O (s.sky (a m) (b m) (z m)) (C m)) →
        (∀ t : T → ℂ, ∃! w,
          IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) s.O s.phi s.sky w ∧
          ∀ m, L m (w (a m) (b m) (z m) (C m)) = t m) →
        ∃ mark : H3SkySup U 5 →L[ℂ] (T → ℂ),
          (∀ t, ∃! u, D u = 0 ∧ mark u = t) ∧
          ∀ u, D u = 0 → ∃ w,
            IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) s.O s.phi s.sky w ∧
            (∀ i a' b' y, skySpinChart a' b' y ∈ U i →
              ev U 5 i (skySpinChart a' b' y) u = w a' b' y (A i)) ∧
            ∀ m, L m (w (a m) (b m) (z m) (C m)) = mark u m

end ProjectiveTwistorEinsteinGerms.Cards
