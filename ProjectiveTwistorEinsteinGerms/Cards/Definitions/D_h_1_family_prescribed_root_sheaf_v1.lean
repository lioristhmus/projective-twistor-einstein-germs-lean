module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_projective_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- One local family chart of a prescribed relative-root sheaf calibration over
an open passive-site parent `P ⊆ B`. On the product parent `X ×ˢ V`, each fibre
admits an actual chosen straightening on `V`, and the prescribed relative-root
coordinate differs from that straightening's model principal symbol by a jointly
holomorphic nowhere-vanishing unit on `X ×ˢ V`. -/
structure H1FamilyRootSheafChartV1 {B ι : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : Set B) (O : B → IndependentOperatorTuple ι) (x : B → MPt)
    (symbol : B → ι → (ℂ × ℂ) → OpModSec → ℂ) (i : ι) where
  X : Set B
  V : Set H3ModQ
  X_open : IsOpen X
  V_open : IsOpen V
  X_subset : X ⊆ P
  standard : B → OpModSec → OpModSec
  inverse : B → OpModSec → OpModSec
  straightening : ∀ s ∈ X,
    ∃ (q : ℂ × ℂ) (rZ rTheta : ℝ) (phase : F1PhasePt → F1PhasePt)
      (straight : F1ZSym → F1ZSym),
      H1ChosenStraighteningV1 (O s) (x s) i q V rZ rTheta phase straight
        (standard s) (inverse s)
  unit : B × H3ModQ → ℂ
  unit_analytic : AnalyticOnNhd ℂ unit (X ×ˢ V)
  unit_ne : ∀ p ∈ X ×ˢ V, unit p ≠ 0
  symbol_reads : ∀ s ∈ X, ∀ w : ℂ × ℂ, (![w.1, w.2] : H3ModQ) ∈ V →
    ∀ (v : H1RootGermRepV1 (O s) (x s) i (w, 1)),
      symbol s i w v.rep.val =
        unit (s, ![w.1, w.2]) * opModPrincipal 0 (standard s v.rep.val) w 1

/-- Family-parameterized H.1 prescribed relative-root sheaf calibration over an
open passive-site parent `P ⊆ B` covering a compact retained labelled core `K`
(manuscript Definition H.1, L4557–4567). This generalizes
`H1PrescribedRootSheafCoordinatesV1` from one fixed sky to a common open
parameter neighborhood without supplying a pre-cooked slit atlas, metric, or
dual-twistor structure. -/
structure H1FamilyPrescribedRootSheafCoordinatesV1 {B ι : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (P : Set B) (O : B → IndependentOperatorTuple ι) (x : B → MPt)
    (K : ι → Set (B × H3ModQ)) where
  parent_open : IsOpen P
  UOp_open : ∀ s ∈ P, ∀ i, IsOpen ((O s).UOp i)
  UOp_conic : ∀ s ∈ P, ∀ i, f1IsConic ((O s).UOp i)
  UOp_sector : ∀ s ∈ P, ∀ i, (O s).UOp i ⊆ f1ConicSector
  locally_standard : ∀ s ∈ P, OpIsLocallyStandardModuleAtV2 (O s) (x s)
  root_square_id : ∀ s ∈ P, ∀ i j p, p ∈ opModDomOv (O s) (x s) i j →
    let σ := (O s).modPatch i
    ((O s).rootTrans i j (x s) σ.1 σ.2 p.1) ^ 2 =
      (O s).rootSquareId i j (x s) σ.1 σ.2 p.1 ∧
    (O s).totalCanonCocycle i j (x s) σ.1 σ.2 p.1 =
      (O s).rootSquareId i j (x s) σ.1 σ.2 p.1 * (O s).baseCanonFactor i j (x s)
  baseCanon_analytic : ∀ i j, AnalyticOnNhd ℂ (fun s => (O s).baseCanonFactor i j (x s)) P
  baseCanon_ne : ∀ i j, ∀ s ∈ P, (O s).baseCanonFactor i j (x s) ≠ 0
  baseCanon_cocycle : ∀ i j k, ∀ s ∈ P,
    (O s).baseCanonFactor i j (x s) * (O s).baseCanonFactor j k (x s) =
      (O s).baseCanonFactor i k (x s)
  flat_transition_joint : g4IsRelConeLocalSystem P (fun s => (O s).coneLocSys (x s))
  coneFrame_analytic : AnalyticOnNhd ℂ (fun s => (O s).coneFrame (x s)) P
  coneFrame_ne : ∀ s ∈ P, (O s).coneFrame (x s) ≠ 0
  core_compact : ∀ i, IsCompact (K i)
  core_in_parent : ∀ i, ∀ p ∈ K i,
    p.1 ∈ P ∧ ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1).modDom (x p.1) i
  symbol : B → ι → (ℂ × ℂ) → OpModSec → ℂ
  local_chart : ∀ i, ∀ p ∈ K i,
    ∃ C : H1FamilyRootSheafChartV1 P O x symbol i, p.1 ∈ C.X ∧ p.2 ∈ C.V
  symbol_edge : ∀ s ∈ P, ∀ i j Wsrc Wtgt, OpModOvPair (O s) (x s) i j Wsrc Wtgt →
    ∀ (q : ℂ × ℂ), (q, (1 : ℂ)) ∈ Wtgt →
      ∀ v : H1SymbolSection Wsrc,
        opModIsAnalytic 0 Wtgt ((O s).tauMod (x s) i j v.val) →
        let σ := (O s).modPatch i
        let τ := (O s).modPatch j
        symbol s i q ((O s).tauMod (x s) i j v.val) =
          (O s).rootTrans i j (x s) σ.1 σ.2 q * symbol s j (p1p1Coord σ τ q) v.val
  square : B → ι → H3ModQ → ℂˣ
  square_analytic : ∀ i (p : B × H3ModQ), p.1 ∈ P →
    ((p.2 0, p.2 1), (1 : ℂ)) ∈ (O p.1).modDom (x p.1) i →
    AnalyticAt ℂ (fun z : B × H3ModQ => (square z.1 i z.2 : ℂ)) p
  square_edge : ∀ s ∈ P, ∀ i j p, p ∈ opModDomOv (O s) (x s) i j →
    let σ := (O s).modPatch i
    let τ := (O s).modPatch j
    let q := p1p1Coord σ τ p.1
    (square s i (h1ProjectiveAngleV1 p) : ℂ) *
        ((O s).rootTrans i j (x s) σ.1 σ.2 p.1) ^ 2 =
      h1RootRelJacV1 σ τ p.1 * (square s j ![q.1, q.2] : ℂ)
  baseChart : ι
  baseCoordinate : B → ℂˣ
  baseCoordinate_analytic : AnalyticOnNhd ℂ (fun s => (baseCoordinate s : ℂ)) P

end ProjectiveTwistorEinsteinGerms.Cards

end
