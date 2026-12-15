module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- The original operator acts in the moving standard coordinates of a
realized H.3 chart. Only its forward algebra map is used here. -/
def h3OriginActionV6 {E : Type} (a : H3JointVertexV5 E) (p : E)
    (P : F1ZSym) : OpModSec → OpModSec :=
  h4GermStdModAct (a.up p P)

/-- Filtered module structure in the old algebra on every sub-tube of
a moving chart. The analytic tests use open products and mixed jets of
the representatives, with factorial estimates on compact products. -/
def H3OriginActionLawsV6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : H3JointVertexV5 E) : Prop :=
  ∀ (V : Set H3ModQ) (z t : ℝ) (X : Set F1PhasePt),
    let U := h3Tube V z t
    let W := h1SymbolCone V
    let act := h3OriginActionV6 a
    IsOpen V → 0 < z → 0 < t → U ⊆ h3Tube a.V a.z a.θ →
    IsOpen X → f1IsConic X → X ⊆ a.old →
    (∀ p ∈ a.W, MapsTo (a.f p) U X →
      (∀ m d P Q v w, f1ZIsAnalytic m X P → f1ZIsAnalytic m X Q →
        opModIsAnalytic d W v → opModIsAnalytic d W w → f1ZEqOn X P Q →
        opModEqOn W v w → opModEqOn W (act p P v) (act p Q w)) ∧
      (∀ m d P v, f1ZIsAnalytic m X P → opModIsAnalytic d W v →
        opModIsAnalytic (m + d) W (act p P v)) ∧
      (∀ d v, opModIsAnalytic d W v → opModEqOn W (act p f1ZOne v) v) ∧
      (∀ m n d P Q v, f1ZIsAnalytic m X P → f1ZIsAnalytic n X Q → opModIsAnalytic d W v →
        opModEqOn W (act p (f1ZProd m n P Q) v) (act p P (act p Q v))) ∧
      (∀ m d P Q v, f1ZIsAnalytic m X P → f1ZIsAnalytic m X Q → opModIsAnalytic d W v →
        opModEqOn W (act p (f1ZAdd P Q) v) (opModAdd (act p P v) (act p Q v))) ∧
      (∀ m d (c : ℂ) P v, f1ZIsAnalytic m X P → opModIsAnalytic d W v →
        opModEqOn W (act p (f1ZSmul c P) v) (opModSmul c (act p P v))) ∧
      (∀ m d P v w, f1ZIsAnalytic m X P → opModIsAnalytic d W v → opModIsAnalytic d W w →
        opModEqOn W (act p P (opModAdd v w)) (opModAdd (act p P v) (act p P w))) ∧
      (∀ m d (c : ℂ) P v, f1ZIsAnalytic m X P → opModIsAnalytic d W v →
        opModEqOn W (act p P (opModSmul c v)) (opModSmul c (act p P v))) ∧
      (∀ P v, f1ZIsAnalytic 0 X P → opModIsAnalytic 0 W v → ∀ q ∈ W,
        opModPrincipal 0 (act p P v) q.1 q.2 =
          f1Principal 0 P (a.f p (![0,q.1.1,q.1.2], ![q.2,0,0])) * opModPrincipal 0 v q.1 q.2)) ∧
    ∀ B, IsOpen B → B ⊆ a.W → (∀ p ∈ B, MapsTo (a.f p) U X) →
      ∀ (m d : ℤ) (P : E → F1ZSym) (v : E → OpModSec),
        h2FamilyIsAnalytic m B X P → h4JointModuleFamilyV1 B V d v →
        h2FamilyIsAnalytic m B U (fun p => a.up p (P p)) ∧
        h4JointModuleFamilyV1 B V (m + d) (fun p => act p (P p) (v p)) ∧
        ∀ (l : ℤ) (n : ℕ) (x : E × H3ModPt), x ∈ B ×ˢ h3ConeDom V →
          h5JetEq n x (fun y => act y.1 (P y.1) (v y.1) l (y.2.1 0,y.2.1 1) y.2.2)
            (fun y => opStdModAct m d (a.up y.1 (P y.1)) (v y.1) l (y.2.1 0,y.2.1 1) y.2.2)

/-- The physical windows are the actual images of the two tubes. In
particular the action for the transition is tested on an open source
containing the whole source axis at all nonzero heights. -/
def H3OriginSemilinearV6 {E F : Type} (a : H3JointVertexV5 E) (p : E)
    (b : H3JointVertexV5 F) (q : F) (Vi Vj : Set H3ModQ) (zi ti zj tj : ℝ)
    (Ξ : F1PhasePt → F1PhasePt) (φ : F1ZSym → F1ZSym) (T : OpModSec → OpModSec) : Prop :=
  let Ui := h3Tube Vi zi ti
  let Uj := h3Tube Vj zj tj
  let A := a.f p '' Ui
  let X := b.f q '' Uj
  IsOpen A ∧ f1IsConic A ∧ A ⊆ a.old ∧ IsOpen X ∧ f1IsConic X ∧ X ⊆ b.old ∧
    MapsTo Ξ A X ∧ f1IsLocalOpMap X A φ (fun f z => f (Ξ z)) ∧
    h4IsOpModSemiOn X (h1SymbolCone Vj) (h1SymbolCone Vi)
      (h3OriginActionV6 b q) (h3OriginActionV6 a p) φ T

end ProjectiveTwistorEinsteinGerms.Cards
end
