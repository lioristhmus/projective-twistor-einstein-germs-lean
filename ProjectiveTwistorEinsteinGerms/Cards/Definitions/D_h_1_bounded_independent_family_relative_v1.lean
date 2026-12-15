module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

/-!
# Relative Holomorphic Family Extension for Bounded Independent Operator Families
(`D_h_1_bounded_independent_family_relative_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) extending
`H1BoundedIndependentFamilyV1` with the four holomorphic-family clauses of manuscript
Definition H.1 (L4557–4567) and Proposition H.3 (L4665, L4678–4679) that are not
implied by pointwise fibre admission alone:

1. Joint holomorphy of the five order-zero contact-coordinate operator actions
   `h1CoordSymbolActionReadV1` on the retained local module generator in each selected
   root-atlas standard frame (weak operator form; no metric, dual twistor, or pre-cooked
   sky map is input);
2. Joint holomorphy of the intrinsic degree-`-1` `𝒰₁`-torsor symbol `u1Torsor i j (-1)`
   on an open fiberwise-conic phase-space parent covering the relative contact overlaps
   over an open parameter neighborhood `param` of the retained compact parameter set;
3. Uniform open relative sky-incidence parent `skyParent ⊇ pointCore` inside
   `pointParent ∩ (param ×ˢ univ)` and joint holomorphy of the contact overlap transitions
   `O.phiY i j` on relative contact overlaps;
4. Local constancy of the discrete ruling-chart label `O.modPatch` on each root-atlas chart.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

/-- Canonical homogeneous-spinor chart index (`false` when `v 0 ≠ 0`, `true` when `v 0 = 0`). -/
def h1SpinorChartV1 (v : SpinIndex → ℂ) : Bool :=
  decide (v 0 = 0)

/-- Affine `ℙ¹` coordinate of a homogeneous spinor `v` in chart `a`. -/
def h1SpinorAffCoordV1 (a : Bool) (v : SpinIndex → ℂ) : ℂ :=
  if a then v 0 / v 1 else v 1 / v 0

/-- Canonical homogeneous presentation of the moving sky family `O.Q` read directly
from the original operator family without any external sky map input. -/
def h1CanonicalHomogeneousSkyV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (p : H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k)) : ι × P9Pt :=
  let a := h1SpinorChartV1 p.2.1
  let b := h1SpinorChartV1 p.2.2
  (O p.1.1.1 p.1.1.2).Q p.1.2 a b (h1SpinorAffCoordV1 a p.2.1, h1SpinorAffCoordV1 b p.2.2)

/-- Action of the `j`-th pure order-zero contact-coordinate symbol `f1PhaseToContact · j`
on the retained local module generator, read in the selected root-atlas standard frame at
unit momentum scale `t = 1`. -/
def h1CoordSymbolActionReadV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (A : H1BoundedIndependentFamilyV1 (α := α) (β := β) a Tin R D L O sites)
    (c : α) (j : Fin 5) (p : H1PassivePointV1 k × H3ModQ) : ℂ :=
  opModPrincipal 0
    (A.rootAtlas.standard c p.1
      ((O p.1.1.1 p.1.1.2).modAct p.1.2 (A.rootAtlas.index c)
        (f1OfDrop 0 (f1DropQ0 fun z => f1PhaseToContact z j))
        (A.localGenerator c p.1)))
    (p.2 0, p.2 1) 1

/-- Relative holomorphic-family extension of `H1BoundedIndependentFamilyV1` over an open
parameter neighborhood `param` of `a.retained ×ˢ Metric.closedBall 0 R`. No metric,
dual-twistor class, contact multiplier holomorphy, affine shift holomorphy, or lifted
sky clock holomorphy is assumed; those are derived from the operator/torsor data. -/
structure H1BoundedIndependentFamilyRelativeV1 {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    (a : GenerationInput k) (Tin R : ℝ) (D : ConditionedDiagramData k V E U C)
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (sites : Set (H1PassivePointV1 k)) where
  base : H1BoundedIndependentFamilyV1 (α := α) (β := β) a Tin R D L O sites
  param : Set (H1PassiveParameterV1 k)
  param_open : IsOpen param
  param_subset : param ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin
  param_retained : a.retained ×ˢ Metric.closedBall (0 : ℂ) R ⊆ param
  skyParent : Set (H1PassivePointV1 k)
  skyParent_open : IsOpen skyParent
  skyParent_core : base.pointCore ⊆ skyParent
  skyParent_subset : skyParent ⊆ base.pointParent ∩ (param ×ˢ univ)
  sky_at : ∀ p ∈ skyParent,
    IsSkyAt (O p.1.1 p.1.2).OY (O p.1.1 p.1.2).phiY (O p.1.1 p.1.2).alphaY
      (O p.1.1 p.1.2).cY (O p.1.1 p.1.2).Q p.2
  transition_an : ∀ i j,
    AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => (O p.1.1 p.1.2).phiY i j p.2)
      (h1RelativeContactOverlapV1 param (fun s => opToCalibratedAffine (O s.1 s.2)) i j)
  torsorParent : ι → ι → Set (H1PassiveParameterV1 k × F1PhasePt)
  torsorParent_open : ∀ i j, IsOpen (torsorParent i j)
  torsorParent_actual : ∀ i j, ∀ u ∈ torsorParent i j,
    u.1 ∈ param ∧ u.2 ∈ (O u.1.1 u.1.2).OOp i j
  torsorParent_conic : ∀ i j s, f1IsConic {q | (s, q) ∈ torsorParent i j}
  torsorParent_covers : ∀ i j,
    ∀ p ∈ h1RelativeContactOverlapV1 param (fun s => opToCalibratedAffine (O s.1 s.2)) i j,
      ∃ t : ℂ, t ≠ 0 ∧ (p.1, f1ContactToPhase p.2 t) ∈ torsorParent i j
  torsor_neg1_an : ∀ i j,
    AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt =>
      (O u.1.1 u.1.2).u1Torsor i j (-1) u.2.1 u.2.2) (torsorParent i j)
  coord_action_an : ∀ (c : α) (j : Fin 5),
    AnalyticOnNhd ℂ (h1CoordSymbolActionReadV1 base c j) (base.rootAtlas.X c ×ˢ base.rootAtlas.V c)
  modPatch_locally_constant : ∀ c, ∀ s ∈ base.rootAtlas.X c,
    ∀ᶠ s' in 𝓝 s,
      (O s'.1.1 s'.1.2).modPatch (base.rootAtlas.index c) =
        (O s.1.1 s.1.2).modPatch (base.rootAtlas.index c)

end ProjectiveTwistorEinsteinGerms.Cards

end
