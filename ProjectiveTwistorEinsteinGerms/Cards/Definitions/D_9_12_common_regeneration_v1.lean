module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_selections_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Encode the whole family in one chart. The old amplitude belongs to
the passive parameter. The new source amplitude is independent of it.
The frame here is the identity in the supplied marked coordinates. -/
def thm912CommonInputV1 {k : ℕ}
    (e : GenerationParam (k + 1) ≃L[ℂ] H1PassiveParameterV1 k)
    (K U : Set (H1PassiveParameterV1 k)) (L : H1PassiveParameterV1 k → ℂ)
    (G : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (δ ρ : ℝ) : GenerationInput (k + 1) where
  base := e ⁻¹' U
  retained := e ⁻¹' K
  label := fun p => L (e p)
  input := fun p => germInput (L (e p)) (fun x => G (e p, x)) δ ρ
  spin := fun _ _ => 1
  spinInv := fun _ _ => 1

/-- A single bounded source and a single finite execution for the whole
retained set. Both series converge on the displayed common overlap.
There are admissible requests, and every such pair gives an open domain
covering the retained set. On that domain the fixed-mark comparison is
with the supplied metric, at the actual atlas of the selected output.
The last comparison is fibrewise. No analytic choice of lifts is required. -/
def Thm912RegenerationOnV1 (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} (K Ω : Set (H1PassiveParameterV1 k)) (L : H1PassiveParameterV1 k → ℂ)
    (G : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ) : Prop :=
  ∃ (e : GenerationParam (k + 1) ≃L[ℂ] H1PassiveParameterV1 k)
    (U : Set (H1PassiveParameterV1 k)) (δ ρ : ℝ),
    let a := thm912CommonInputV1 e K U L G δ ρ
    let Up := fun p => germPlusRecord (L (e p)) (fun x => G (e p, x))
    let Um := fun p => germMinusRecord (L (e p)) (fun x => G (e p, x))
    IsOpen U ∧ K ⊆ U ∧ closure U ⊆ Ω ∧ IsCompact (closure U) ∧
    a.retained = e ⁻¹' K ∧ e '' a.retained = K ∧
    IsBoundedGenerationInput a ∧
    IsResidueHoloPlusFamily (k + 1) a.base Up ∧
    IsResidueHoloMinusFamily (k + 1) a.base Um ∧
    IsCechBoundedFamily (k + 1) a.base δ ρ (fun p => (a.input p).1.2.2) ∧
    IsCechBoundedFamily (k + 1) a.base δ ρ (fun p => (a.input p).2.2.2) ∧
    (∀ p ∈ a.base, generationPlus (a.input p) = Up p ∧ generationMinus (a.input p) = Um p ∧
      ∀ z ∈ cechOverlapDomain δ ρ,
        HasSum (fun n => cechNormalTerm 2 (residuePlusArray (Up p)) n z) ((a.input p).1.2.2 z) ∧
        HasSum (fun n => cechNormalTerm (-6) (residueMinusArray (Um p)) n z) ((a.input p).2.2.2 z)) ∧
    ∃ ha : IsGenerationInput a,
      HasSameRootedOriginalUnit P pick a ha ∧
      (∃ u : SameSourceAnalyticRequest P a, Nonempty (SameSourceOverlapRequest u.Tc)) ∧
      ∀ (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
        let V := pick.domain a ha u v
        IsOpen V ∧ e ⁻¹' K ⊆ V ∧ V ⊆ a.base ∧
        ∀ p, ∀ hp : p ∈ V,
          let out := pick.operator a ha u v p hp
          let g : MetricField := fun x => G (e p, x)
          ∃ (hg : IsMarkedEinsteinGerm (L (e p)) g)
            (hInd : IsIndependentOperatorObjectV2 (L (e p)) out.tuple)
            (root : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0),
            (∃ hk : root.keep = sameSourceKeep out.tuple, hk ▸ root.atlas = out.root) ∧
            thm912AlphaAtV2 Can β (L (e p)) out hInd root g hg ∧
            ∀ root' : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0,
              (∃ hk : root'.keep = sameSourceKeep out.tuple, hk ▸ root'.atlas = out.root) →
              root' = root

/-- Regeneration works on any common product representative of a
marked Einstein family, including a recovered independent family. -/
def Thm912CommonRegenerationAtV1 (P : GenerationPresentation) (pick : SameRootedSourceSelection P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can) : Prop :=
  ∀ {k : ℕ} (K Ω : Set (H1PassiveParameterV1 k)) (r : ℝ) (L : H1PassiveParameterV1 k → ℂ)
    (G : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ),
    K.Nonempty → IsCompact K → IsOpen Ω → K ⊆ Ω → 0 < r → AnalyticOnNhd ℂ L Ω →
    (∀ i j, AnalyticOnNhd ℂ (fun q => G q i j) (Ω ×ˢ Metric.ball (0 : Point) r)) →
    (∀ q ∈ Ω ×ˢ Metric.ball (0 : Point) r, (G q).det ≠ 0) →
    (∀ p ∈ Ω, IsMarkedEinsteinGerm (L p) (fun x => G (p, x))) →
    Thm912RegenerationOnV1 P pick Can β K Ω L G

end ProjectiveTwistorEinsteinGerms.Cards
end
