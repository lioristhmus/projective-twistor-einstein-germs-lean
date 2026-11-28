module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_moser_overlap_domain

/-!
# Moser-conjugated overlaps, transitions, and pulled-back skies (Section 6.2, block AN-1)

* `launchConjugateOverlap`: physical overlaps conjugated by the stored Moser maps.
* `launchConjugateTransition`: normalized point transitions `M_j⁻¹ ∘ φ₀_ij ∘ M_i`.
* `launchPulledSky`: complete physical skies pulled back through the inverse Moser maps.
* `launchOldPoint`: physical representative of the graph clause at the stored launch direction.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1240–1242.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Normalized overlaps: the physical overlaps conjugated by the stored Moser maps, with
source gate `V i`, physical overlap and target gate `M_j(V j)`. -/
def launchConjugateOverlap (Y : StoredRayTuple ℂ) (V : K5Chart → Set P9Pt)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt) :
    K5Chart → K5Chart → Set P9Pt :=
  fun i j => moserConjugateOverlap V (O₀ i) (φ₀ i j) (storedMoser Y i false) i j
    (storedMoser Y j false)

/-- Normalized point transitions `M_j⁻¹ φ₀_ij M_i` (source-to-target order). -/
def launchConjugateTransition (Y : StoredRayTuple ℂ)
    (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt) : K5Chart → K5Chart → P9Pt → P9Pt :=
  fun i j z => storedMoser Y j true (φ₀ i j (storedMoser Y i false z))

/-- Normalized skies: the physical sky of `E⁻¹x` at the physical label `(!a, !b, -u)`,
sent through the inverse Moser map of its chart. -/
def launchPulledSky (Y : StoredRayTuple ℂ)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) :
    MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt :=
  fun x a b u =>
    let s := Q₀ (storedEval Y true x) (!a) (!b) (-u.1, -u.2)
    (s.1, storedMoser Y s.1 true s.2)

/-- The physical representative `old` of the graph clause of `IsLaunchChartNormalization`:
the physical sky of `E⁻¹x` at the stored launch direction `w_i(x,q)` in the physical
chart label of `i`. -/
def launchOldPoint (P : GenerationPresentation) (Y : StoredRayTuple ℂ)
    (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt) (i : K5Chart) (x : MPt)
    (q : K5Dir) : K5Chart × P9Pt :=
  Q₀ (storedEval Y true x) (P.physicalChart i).1 (P.physicalChart i).2
    (Y (.graphDirectionInverse i 0) (x, q), Y (.graphDirectionInverse i 1) (x, q))

end ProjectiveTwistorEinsteinGerms.Cards
