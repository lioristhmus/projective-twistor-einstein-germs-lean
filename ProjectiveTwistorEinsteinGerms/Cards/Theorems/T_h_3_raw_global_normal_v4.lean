module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_on
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For a single embedded polarized Legendrian quadric (no assigned
deformation family), the global contact projection of the normal
bundle is onto and has trivial kernel. Its lift realizes the actual
first derivative. All comparisons are in the given contact frames. -/
def T_h_3_raw_global_normal_v4 : Prop :=
  ∀ (ι : Type) (s : RawCentralContactSeed ι),
    let N := ∀ a b z A, (Fin 5 → ℂ) ⧸ skyTangentRange s.phi s.sky a b z A
    let normal := IsSkyNormalOn s.O s.phi s.sky (skyOpenPatchOfOpen ⊤)
    let reads := fun (n : N) (l : RawCentralContactValues ι) =>
      ∀ a b z A, AtlasInChart s.O (s.sky a b z) A → ∀ v,
        (skyTangentRange s.phi s.sky a b z A).mkQ v = n a b z A →
        s.alpha A (atlasCoord s.phi (s.sky a b z) A) v = l a b z A
    (∀ l, s.IsContactH0 l → ∃ n : N, normal n ∧ reads n l ∧
      ∀ a b z A, AtlasInChart s.O (s.sky a b z) A → ∀ v,
        (skyTangentRange s.phi s.sky a b z A).mkQ v = n a b z A → ∀ t : ℂ × ℂ,
        formDeriv (s.alpha A) (atlasCoord s.phi (s.sky a b z) A) v
          (fderiv ℂ (fun w => atlasCoord s.phi (s.sky a b w) A) z t) =
          -(fderiv ℂ (fun w => l a b w A) z t)) ∧
    (∀ n : N, normal n → ∃ l, s.IsContactH0 l ∧ reads n l) ∧
    (∀ n : N, normal n → reads n 0 → n = 0)

end ProjectiveTwistorEinsteinGerms.Cards
end
