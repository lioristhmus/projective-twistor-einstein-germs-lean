module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A filtered map on actual analytic representatives which respects restriction
to the indicated cones. The first angular set is the output. -/
def h912JoinedMapV1 (X Y : Set H3ModQ) (A : OpModSec → OpModSec) : Prop :=
  (∀ d v, opModIsAnalytic d (h1SymbolCone Y) v →
    opModIsAnalytic d (h1SymbolCone X) (A v)) ∧
  ∀ d v w, opModIsAnalytic d (h1SymbolCone Y) v →
    opModIsAnalytic d (h1SymbolCone Y) w → opModEqOn (h1SymbolCone Y) v w →
    opModEqOn (h1SymbolCone X) (A v) (A w)

/-- Sheaf inverse on the matched cones. -/
def h912JoinedInverseV1 (Y : Set H3ModQ) (A R : OpModSec → OpModSec) : Prop :=
  ∀ d v, opModIsAnalytic d (h1SymbolCone Y) v → opModEqOn (h1SymbolCone Y) (R (A v)) v

/-- The part of a mixed chart needed for changing the standard module.
The old core S lies in every image of the new angular domain T. -/
structure h912JoinedChartV1 (Ω : Set E) (T S : Set H3ModQ) (χ : E → H3ModQ → H3ModQ)
    (B C : E → OpModSec → OpModSec) : Prop where
  base : IsOpen Ω
  target : IsOpen T
  source : IsOpen S
  cont : ContinuousOn (fun z : E × H3ModQ => χ z.1 z.2) (Ω ×ˢ T)
  covers : ∀ p ∈ Ω, S ⊆ χ p '' T
  fibre : ∀ p ∈ Ω, ∀ X Y : Set H3ModQ, IsOpen X → X ⊆ S → IsOpen Y → Y ⊆ T →
    χ p '' Y = X →
    h912JoinedMapV1 Y X (B p) ∧ h912JoinedMapV1 X Y (C p) ∧
    h912JoinedInverseV1 X (B p) (C p) ∧ h912JoinedInverseV1 Y (C p) (B p)
  joint : ∀ Δ X Y, IsOpen Δ → Δ ⊆ Ω → IsOpen X → X ⊆ S → IsOpen Y → Y ⊆ T →
    ((∀ p ∈ Δ, MapsTo (χ p) Y X) → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
      h4JointModuleFamilyV1 Δ Y d (fun p => B p (v p))) ∧
    ((∀ p ∈ Δ, X ⊆ χ p '' Y) → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
      h4JointModuleFamilyV1 Δ X d (fun p => C p (w p)))

/-- Pull a fixed old test domain back through the very mixed angle. -/
def h912JoinedDomainV1 (T : Set H3ModQ) (χ : E → H3ModQ → H3ModQ)
    (X : Set H3ModQ) (p : E) : Set H3ModQ := T ∩ χ p ⁻¹' X

/-- Analytic equality with the compact estimates and all mixed jets. -/
def h912JoinedEquationV1 (Δ : Set E) (Y : Set H3ModQ) (d : ℤ) (v w : E → OpModSec) : Prop :=
  (∀ p ∈ Δ, opModEqOn (h1SymbolCone Y) (v p) (w p)) ∧
  h4JointModuleFamilyV1 Δ Y d v ∧ h4JointModuleFamilyV1 Δ Y d w ∧
  ∀ (a : ℤ) (n : ℕ) (z : E × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Y →
    h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
      (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2)

/-- The given old coordinate transition between two fixed cones. -/
def h912JoinedOldV1 (Ω : Set E) (X Y : Set H3ModQ) (A : E → OpModSec → OpModSec) : Prop :=
  (∀ p ∈ Ω, h912JoinedMapV1 X Y (A p)) ∧
  ∀ Δ, IsOpen Δ → Δ ⊆ Ω → ∀ d v, h4JointModuleFamilyV1 Δ Y d v →
    h4JointModuleFamilyV1 Δ X d (fun p => A p (v p))

/-- Transport the transition, keeping both pointwise standard identifications. -/
def h912JoinedWordV1 (B A C : E → OpModSec → OpModSec) (p : E) (v : OpModSec) : OpModSec :=
  B p (A p (C p v))

/-- The moving domains are open in the total space. All products in them
can be used as output tests. -/
def h912JoinedOpenV1 (Ω : Set E) (T : Set H3ModQ) (χ : E → H3ModQ → H3ModQ)
    (X : Set H3ModQ) : Prop :=
  let Y := h912JoinedDomainV1 T χ X
  IsOpen {z : E × H3ModQ | z.1 ∈ Ω ∧ z.2 ∈ Y z.1} ∧
  ∀ p ∈ Ω, IsOpen (Y p) ∧ χ p '' Y p = X ∧
    ∀ q ∈ Y p, ∃ Δ Z, IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ Ω ∧ IsOpen Z ∧ q ∈ Z ∧ ∀ s ∈ Δ, Z ⊆ Y s

/-- Intertwining on the moving fibres and on every open product.
For new inputs the test need only contain the lift of the old input cone. -/
def h912JoinedEdgeV1 (Ω : Set E) (X Y Tj : Set H3ModQ)
    (Yi Yj : E → Set H3ModQ) (χj : E → H3ModQ → H3ModQ)
    (Bi Bj Cj A : E → OpModSec → OpModSec) : Prop :=
  let F := h912JoinedWordV1 Bi A Cj
  h912JoinedOldV1 Ω X Y A ∧
  (∀ p ∈ Ω, h912JoinedMapV1 (Yi p) (Yj p) (F p) ∧
    ∀ d v, opModIsAnalytic d (h1SymbolCone Y) v →
      opModEqOn (h1SymbolCone (Yi p)) (F p (Bj p v)) (Bi p (A p v))) ∧
  ∀ Δ Z, IsOpen Δ → Δ ⊆ Ω → IsOpen Z → (∀ p ∈ Δ, Z ⊆ Yi p) →
    (∀ d v, h4JointModuleFamilyV1 Δ Y d v →
      h912JoinedEquationV1 Δ Z d (fun p => F p (Bj p (v p))) (fun p => Bi p (A p (v p)))) ∧
    ∀ W, IsOpen W → W ⊆ Tj → (∀ p ∈ Δ, Y ⊆ χj p '' W) →
      ∀ d w, h4JointModuleFamilyV1 Δ W d w →
        h4JointModuleFamilyV1 Δ Z d (fun p => F p (w p))

/-- Equality of two words as maps of analytic sections on the moving
domains, and as jointly analytic families on all contained output tests.
The input product contains the moving input domains. -/
def h912JoinedLawV1 (Ω : Set E) (Yi Yj : E → Set H3ModQ)
    (F G : E → OpModSec → OpModSec) : Prop :=
  (∀ p ∈ Ω, ∀ d v, opModIsAnalytic d (h1SymbolCone (Yj p)) v →
    opModEqOn (h1SymbolCone (Yi p)) (F p v) (G p v)) ∧
  ∀ Δ Z W, IsOpen Δ → Δ ⊆ Ω → IsOpen Z → (∀ p ∈ Δ, Z ⊆ Yi p) →
    IsOpen W → (∀ p ∈ Δ, Yj p ⊆ W) → ∀ d v, h4JointModuleFamilyV1 Δ W d v →
      h912JoinedEquationV1 Δ Z d (fun p => F p (v p)) (fun p => G p (v p))

end ProjectiveTwistorEinsteinGerms.Cards
end
