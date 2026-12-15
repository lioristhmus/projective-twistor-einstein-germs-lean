module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_on
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_tangent_fields_on

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards


/-- Global sections of the ambient tangent along the raw central
embedding project onto all normal sections. The exact kernel and
the differential of the marking group are retained in coordinates. -/
def T_h_3_raw_global_ambient_v4 : Prop :=
  ∀ (ι : Type) (s : RawCentralContactSeed ι),
    let E := Bool → Bool → ℂ × ℂ → ι → Fin 5 → ℂ
    let P := skyOpenPatchOfOpen ⊤
    let A := IsSkyAmbientTangentOn P s.O s.phi s.sky
    let π := fun (w : E) a b z i => (skyTangentRange s.phi s.sky a b z i).mkQ (w a b z i)
    let T := fun (t : Bool → Bool → ℂ × ℂ → ℂ × ℂ) =>
      (∀ a b, Differentiable ℂ (t a b)) ∧
      ∀ a b z a' b' z', P1P1Same a b z a' b' z' →
        fderiv ℂ (skyAngularChange a b a' b') z (t a b z) = t a' b' z'
    let push := fun (t : Bool → Bool → ℂ × ℂ → ℂ × ℂ) (w : E) =>
      ∀ a b z i, AtlasInChart s.O (s.sky a b z) i →
        fderiv ℂ (fun y => atlasCoord s.phi (s.sky a b y) i) z (t a b z) = w a b z i
    (∀ w, A w → IsSkyNormalOn s.O s.phi s.sky P (π w)) ∧
    (∀ n, IsSkyNormalOn s.O s.phi s.sky P n → ∃ w, A w ∧ π w = n) ∧
    (∀ w, A w → π w = 0 → ∃ t, T t ∧ push t w) ∧
    (∀ t, T t → ∃ w, A w ∧ π w = 0 ∧ push t w)

end ProjectiveTwistorEinsteinGerms.Cards
end
