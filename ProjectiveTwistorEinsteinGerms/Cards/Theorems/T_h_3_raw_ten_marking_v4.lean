module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_tangent_fields_on

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Ten scalar evaluations on an arbitrary central polarized sky, before
choosing a moving family. The four contact marks use the original frames.
The six extra coordinates fix only the parametrization of the quadric. -/
def T_h_3_raw_ten_marking_v4 : Prop :=
  ∀ (ι : Type) (s : RawCentralContactSeed ι),
    let M := Fin 4 ⊕ Fin 6
    let q : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
    ∃ (a b : M → Bool) (z : M → ℂ × ℂ) (i : M → ι) (L : M → (Fin 5 → ℂ) →L[ℂ] ℂ),
      (∀ m, AtlasInChart s.O (s.sky (a m) (b m) (z m)) (i m)) ∧
      (∀ t : M → ℂ, ∃! w : Bool → Bool → ℂ × ℂ → ι → Fin 5 → ℂ,
        IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) s.O s.phi s.sky w ∧
        ∀ m, L m (w (a m) (b m) (z m) (i m)) = t m) ∧
      (∀ j, let m := (Sum.inl j : M)
        a m = false ∧ b m = false ∧ z m = q j ∧
        L m = s.alpha (i m) (atlasCoord s.phi (s.sky false false (q j)) (i m))) ∧
      ∀ w, IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) s.O s.phi s.sky w →
        ((∀ j : Fin 4, let m := (Sum.inl j : M)
          L m (w (a m) (b m) (z m) (i m)) = 0) ↔
        ∀ a b x A, AtlasInChart s.O (s.sky a b x) A →
          (skyTangentRange s.phi s.sky a b x A).mkQ (w a b x A) = 0)

end ProjectiveTwistorEinsteinGerms.Cards
end
