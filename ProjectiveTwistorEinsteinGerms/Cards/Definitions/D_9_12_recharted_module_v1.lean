module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

variable {ι : Type}

/-- H.4 and J.6. Only the symbol coordinates change. The target section,
its degree and its cone coordinates are the original ones, and the new
symbol acts by the original module action through the given quantizer. -/
def h912RechartActV1 (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (A : F1ZSym → F1ZSym) (P : F1ZSym) (v : OpModSec) : OpModSec :=
  O.modAct x i (A P) v

/-- Local action laws on the old module cone Z lifting into I, for new
symbols on N. The final clause uses the actual H.1 point germ, so it
also preserves any supplied reading of a representative in a root
frame. This is a local presentation, with no independently chosen
quantization of a second object. -/
structure h912RechartedModuleV1 (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (A : F1ZSym → F1ZSym) (I N : Set F1PhasePt) (Z : Set ((ℂ × ℂ) × ℂ)) : Prop where
  lift : OpModDomLiftsInto O x i I Z
  newOpen : IsOpen N
  newConic : f1IsConic N
  congr : ∀ m d P Q v w, f1ZIsAnalytic m N P → f1ZIsAnalytic m N Q →
    opModIsAnalytic d Z v → opModIsAnalytic d Z w → f1ZEqOn N P Q → opModEqOn Z v w →
    opModEqOn Z (h912RechartActV1 O x i A P v) (h912RechartActV1 O x i A Q w)
  filtered : ∀ m d P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z v →
    opModIsAnalytic (m + d) Z (h912RechartActV1 O x i A P v)
  one : ∀ d v, opModIsAnalytic d Z v → opModEqOn Z (h912RechartActV1 O x i A f1ZOne v) v
  mul : ∀ m n d P Q v, f1ZIsAnalytic m N P → f1ZIsAnalytic n N Q → opModIsAnalytic d Z v →
    opModEqOn Z (h912RechartActV1 O x i A (f1ZProd m n P Q) v)
      (h912RechartActV1 O x i A P (h912RechartActV1 O x i A Q v))
  addOp : ∀ m d P Q v, f1ZIsAnalytic m N P → f1ZIsAnalytic m N Q → opModIsAnalytic d Z v →
    opModEqOn Z (h912RechartActV1 O x i A (f1ZAdd P Q) v)
      (opModAdd (h912RechartActV1 O x i A P v) (h912RechartActV1 O x i A Q v))
  smulOp : ∀ m d (c : ℂ) P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z v →
    opModEqOn Z (h912RechartActV1 O x i A (f1ZSmul c P) v)
      (opModSmul c (h912RechartActV1 O x i A P v))
  addSec : ∀ m d P v w, f1ZIsAnalytic m N P → opModIsAnalytic d Z v → opModIsAnalytic d Z w →
    opModEqOn Z (h912RechartActV1 O x i A P (opModAdd v w))
      (opModAdd (h912RechartActV1 O x i A P v) (h912RechartActV1 O x i A P w))
  smulSec : ∀ m d (c : ℂ) P v, f1ZIsAnalytic m N P → opModIsAnalytic d Z v →
    opModEqOn Z (h912RechartActV1 O x i A P (opModSmul c v))
      (opModSmul c (h912RechartActV1 O x i A P v))
  principal : ∀ P v, f1ZIsAnalytic 0 N P → f1FirstUnitClass N P → opModIsAnalytic 0 Z v →
    ∀ z ∈ Z, opModPrincipal 0 (h912RechartActV1 O x i A P v) z.1 z.2 = opModPrincipal 0 v z.1 z.2
  germ : ∀ P, f1ZIsAnalytic 0 N P → f1FirstUnitClass N P → ∀ v : H1SymbolSection Z,
    ∃ hv : opModIsAnalytic 0 Z (h912RechartActV1 O x i A P v.val),
      ∀ z (hz : z ∈ Z),
        (Quot.mk _ ⟨I,Z,lift,hz,⟨h912RechartActV1 O x i A P v.val,hv⟩⟩ :
          H1RootGermV1 O x i z) = Quot.mk _ ⟨I,Z,lift,hz,v⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
