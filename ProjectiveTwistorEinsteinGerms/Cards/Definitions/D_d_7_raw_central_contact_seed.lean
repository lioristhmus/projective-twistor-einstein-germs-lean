module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- A contact atlas and its polarized embedded central Legendrian sky.
The two standard projective factors are parametrized in their fixed order. -/
structure RawCentralContactSeed (ι : Type) where
  U : ι → Set (Fin 5 → ℂ)
  O : ι → ι → Set (Fin 5 → ℂ)
  phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)
  alpha : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)
  c : ι → ι → (Fin 5 → ℂ) → ℂ
  sky : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)
  atlas : IsHoloAtlas 5 U O phi
  contact : IsHoloContact U O phi alpha c
  holomorphic : ∀ a b, IsAtlasHolOn O phi Set.univ (sky a b)
  compatible : IsSkyChartCompatible O phi sky
  embedded : IsSkyEmbedding O phi sky
  legendrian : ∀ a b z i, AtlasInChart O (sky a b z) i → ∀ w : ℂ × ℂ,
    alpha i (atlasCoord phi (sky a b z) i)
      (fderiv ℂ (fun z' => atlasCoord phi (sky a b z') i) z w) = 0
  polarized : ∃ s, IsSkyLineSection O phi c sky (-1) (-1) s ∧ SkyNowhereZero O sky s

/-- Restrict a supplied incidence to the original sky at the marked point,
using the same chart coordinates, contact form and contact line. -/
def RawCentralContactSeed.ofSkyIncidence {ι : Type}
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (alpha : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (h : IsSkyIncidence U O phi alpha c Q) : RawCentralContactSeed ι := by
  obtain ⟨hAtlas, hContact, hFamily, hSky⟩ := h
  have hCenter := hSky.self_of_nhds
  refine { U := U, O := O, phi := phi, alpha := alpha, c := c, sky := Q 0
           atlas := hAtlas, contact := hContact, holomorphic := ?_
           compatible := hCenter.1, embedded := hCenter.2.1
           legendrian := hCenter.2.2.1, polarized := hCenter.2.2.2.1 }
  intro a b z _
  obtain ⟨W, hW, hHol⟩ := hFamily
  obtain ⟨i, hNear, hDiff⟩ :=
    hHol a b ((0 : MPt), z) ⟨mem_of_mem_nhds hW, Set.mem_univ z⟩
  have hIncl : DifferentiableAt ℂ (fun v : ℂ × ℂ => ((0 : MPt),v)) z :=
    (differentiableAt_const (0 : MPt)).prodMk differentiableAt_id
  exact ⟨i, hIncl.continuousAt.tendsto.eventually hNear, hDiff.comp z hIncl⟩

/-- The central geometry underlying an admitted independent ray object. -/
def RawCentralContactSeed.ofRayObject {ι : Type} {Λ : ℂ}
    (S : RayTuple ι) (h : IsRayObjectT Λ S) : RawCentralContactSeed ι := by
  rcases S with ⟨U, O, phi, alpha, c, Q, G, H, I, Y, T⟩
  change IsRayObject Λ U O phi alpha c Q G H I Y T at h
  exact ofSkyIncidence U O phi alpha c Q h.1.1

end ProjectiveTwistorEinsteinGerms.Cards
