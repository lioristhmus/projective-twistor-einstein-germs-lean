module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set


/-- The same transparent canonical degree cut as the formal H.2 theorem,
spelled here so the fixed-fibre datum has a pure definition owner. -/
def h4FixedFibreQuadDegreeCutV1 (d : ℤ) (P : F1ZSym) : F1ZSym :=
  fun e y p => if d ≤ e then P e y p else 0

def h4FixedFibreQuadFormalLiftV1 (k : F1ZSym → F1ZSym) (P : F1ZSym) : F1ZSym :=
  fun d y p => k (h4FixedFibreQuadDegreeCutV1 d P) d y p

structure S3QuadTripleEulerOnOldEdges
    (Vi Vm Vj : Set F1PhasePt)
    (a b direct reverse : F1ZSym → F1ZSym)
    (A B D R : F1PhasePt → F1PhasePt) (P : F1ZSym) : Prop where
  first : f1IsLocalOpMap Vm Vi a (fun f q => f (A q))
  second : f1IsLocalOpMap Vj Vm b (fun f q => f (B q))
  short : f1IsLocalOpMap Vj Vi direct (fun f q => f (D q))
  back : f1IsLocalOpMap Vi Vj reverse (fun f q => f (R q))
  back_short : ∀ X, f1ZIsAnalytic 0 Vj X → f1ZEqOn Vj (reverse (direct X)) X
  analytic : f1ZIsAnalytic 0 Vi P
  normalized : f1FirstUnitClass Vi P
  unitary_left : f1ZEqOn Vi (f1ZProd 0 0 (f1ZAdjoint 0 P) P) f1ZOne
  formalAd : ∀ X, f1ZIsFormalAnalytic 0 Vi X →
    f1ZEqOn Vi
      (h4FixedFibreQuadFormalLiftV1 a
        (h4FixedFibreQuadFormalLiftV1 b (h4FixedFibreQuadFormalLiftV1 reverse X)))
      (f1ZProd 0 0 (f1ZProd 0 0 P X) (f1ZAdjoint 0 P))

/-- The degree-cut word refers to these exact letters, and has no
window parameter. So the fibrewise proof uses the same Euler value. -/
def s3LiteralQuadEulerAtFibre (H : Fin 4 → Fin 4 → F1ZSym → F1ZSym)
    (i j l : Fin 4) : F1ZSym :=
  f1EulerInnerUnit (fun r => f1ZSub
    (h4FixedFibreQuadFormalLiftV1 (H i j)
      (h4FixedFibreQuadFormalLiftV1 (H j l) (h4FixedFibreQuadFormalLiftV1 (H l i) (f1ZCoordY r))))
    (f1ZCoordY r))

structure S3FibreQuadOnLiteralWindows
    (N₀ N₁ N₂ N₃ : Set F1PhasePt)
    (H : Fin 4 → Fin 4 → F1ZSym → F1ZSym)
    (F : Fin 4 → Fin 4 → F1PhasePt → F1PhasePt) : Prop where
  open₀ : IsOpen N₀
  conic₀ : f1IsConic N₀
  sector₀ : N₀ ⊆ f1ConicSector
  word : f1IsSheafLocalOpMap N₀ N₀ (fun X => H 0 1 (H 1 2 (H 2 3 (H 3 0 X)))) id
  maps01 : MapsTo (F 0 1) N₀ N₁
  t012 : S3QuadTripleEulerOnOldEdges N₀ N₁ N₂
    (H 0 1) (H 1 2) (H 0 2) (H 2 0) (F 0 1) (F 1 2) (F 0 2) (F 2 0) (s3LiteralQuadEulerAtFibre H 0 1 2)
  t023 : S3QuadTripleEulerOnOldEdges N₀ N₂ N₃
    (H 0 2) (H 2 3) (H 0 3) (H 3 0) (F 0 2) (F 2 3) (F 0 3) (F 3 0) (s3LiteralQuadEulerAtFibre H 0 2 3)
  t123 : S3QuadTripleEulerOnOldEdges N₁ N₂ N₃
    (H 1 2) (H 2 3) (H 1 3) (H 3 1) (F 1 2) (F 2 3) (F 1 3) (F 3 1) (s3LiteralQuadEulerAtFibre H 1 2 3)
  t013 : S3QuadTripleEulerOnOldEdges N₀ N₁ N₃
    (H 0 1) (H 1 3) (H 0 3) (H 3 0) (F 0 1) (F 1 3) (F 0 3) (F 3 0) (s3LiteralQuadEulerAtFibre H 0 1 3)
  return03 : ∀ X, f1ZIsAnalytic 0 N₀ X → f1ZEqOn N₀ (H 0 3 (H 3 0 X)) X


end ProjectiveTwistorEinsteinGerms.Cards
end
