module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_live_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_origin_side_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


/-- A comparison on the common part of any two original moving tiles
which carry the same labels. The third edge is any return to the same
angular slot. Its existence at retained incidences follows from the
pair cover, with both endpoints equal. Both sets of gauges can vary,
as can the original tile, the open target for the test and its germ. -/
def T_h_4_origin_refinement_on_sky_v6 : Prop :=
  ∀ {D ι β E : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (R : ∀ b, H3GeometricRootV4 (O b))
    (G : Set (D × MPt)) (H : H3OriginAtlasV6 D ι β E)
    (B : Set D) (r η t : ℝ), H.valid O R G B r η t →
    H.liveTriangles O →
    ∀ (e f g : E), H.left f = H.left e → H.right f = H.right e →
      H.left g = H.right f → H.right g = H.right e →
    let i := H.left e
    let j := H.right e
    let F := fun p => f1ContactSymplect ((O p).phiY (H.lab i) (H.lab j))
        ((O p).cY (H.lab i) (H.lab j))
    let A := fun p => (O p).phiOp (H.lab i) (H.lab j)
    let M := fun p : D × MPt => h3FibreMoveV5 (O p.1) (H.lab i) (H.lab j)
    ∀ (Ω Δ : Set D) (S W S' W' : Set F1PhasePt)
      (a b : D → F1ZSym → F1ZSym) (U V : D → F1ZSym),
    H4OriginGaugeV6 Ω S W F A a U → H4OriginGaugeV6 Δ S' W' F A b V →
    ∀ (L : Set D) (X Y : Set F1PhasePt),
    IsOpen L → L ⊆ Ω ∩ Δ →
    IsOpen X → f1IsConic X → X ⊆ S ∩ S' →
    IsOpen Y → f1IsConic Y → Y ⊆ W ∩ W' → (∀ p ∈ L, MapsTo (F p) Y X) →
    let mul := f1ZProd 0 0
    let adj := f1ZAdjoint 0
    let R := fun p => mul (adj (U p)) (V p)
    H4OriginGaugeV6 L X Y F a b R ∧
    h912SymbolEquationV1 0 L Y (fun p => mul (U p) (R p)) V ∧
    (∀ H : D → F1ZSym, f4FamilyIsAnalytic 0 L Y H →
      h912SymbolEquationV1 0 L Y (fun p => mul (R p) (mul (adj (V p)) (H p)))
        (fun p => mul (adj (U p)) (H p))) ∧
    (∀ p ∈ L, ∀ Z, IsOpen Z → f1IsConic Z → Z ⊆ Y →
      (∀ Q, f1FirstUnitClass Z Q →
        f1ModFNeg2 Z (g5Ad (U p) 0 Q) Q ∧ f1ModFNeg2 Z (g5Ad (V p) 0 Q) Q ∧
        f1ModFNeg2 Z (g5Ad (R p) 0 Q) Q) ∧
      ∀ I, IsOpen I → f1IsConic I → I ⊆ X → MapsTo (F p) Z I →
      ∀ P, f1ZIsAnalytic 0 I P → f1FirstUnitClass I P →
        f1FirstUnitClass Z (A p P) ∧ f1FirstUnitClass Z (a p P) ∧
        f1FirstUnitClass Z (b p P) ∧
        ∀ q ∈ Z, f1UnitLog (A p P) q = f1UnitLog P (F p q) ∧
          f1UnitLog (a p P) q = f1UnitLog (A p P) q ∧
          f1UnitLog (b p P) q = f1UnitLog (A p P) q) ∧

    ∀ p ∈ (H.tile e).W ∩ (H.tile f).W, p ∈ (H.tile g).W →
      p.1 ∈ L → ∀ q ∈ (H.tile e).X ∩ (H.tile f).X,
      (H.N i).f p (![0,q 0,q 1],![1,0,0]) ∈ Y →
      let y := M p q
      y ∈ (H.tile g).X →
      ∀ (N₀ : Set (D × MPt)) (C₀ J₀ : Set H3ModQ),
        IsOpen N₀ → p ∈ N₀ → IsOpen C₀ → q ∈ C₀ → IsOpen J₀ → y ∈ J₀ →
      ∃ (N : Set (D × MPt)) (s : ℝ) (J : Set H3ModQ) (w : ℝ),
        let C := ball q s
        let t := (H.tile e).send
        let u := (H.tile f).send
        let twisted := h4OriginTwistV6 (H.N i)
        let act := h3OriginActionV6 (H.N i)
        IsOpen N ∧ p ∈ N ∧ N ⊆ N₀ ∧ N ⊆ (H.tile e).W ∩ (H.tile f).W ∧
        0 < s ∧ C ⊆ C₀ ∧ C ⊆ (H.tile e).X ∩ (H.tile f).X ∧
        IsOpen J ∧ y ∈ J ∧ J ⊆ J₀ ∧ J ⊆ (H.tile e).S ∩ (H.tile f).S ∧ 0 < w ∧
        (∀ m ∈ N, m.1 ∈ L ∧ MapsTo (M m) C J ∧ MapsTo ((H.N i).f m) (h3Tube C s s) Y ∧
          H3OriginSemilinearV6 (H.N i) m (H.N j) m C J s s w w (F m.1) (A m.1) (t m) ∧
          H3OriginSemilinearV6 (H.N i) m (H.N j) m C J s s w w (F m.1) (A m.1) (u m) ∧
          ∀ d v, opModIsAnalytic d (h1SymbolCone J) v →
            opModEqOn (h1SymbolCone C) (t m v) (u m v)) ∧
        ∀ (d : ℤ) (v : D × MPt → OpModSec), h4JointModuleFamilyV1 N J d v →
          H4OriginModuleEquationV6 N C d (fun m => t m (v m)) (fun m => u m (v m)) ∧
          H4OriginModuleEquationV6 N C d (fun m => twisted U t m (v m))
            (fun m => act m (R m.1) (twisted V u m (v m)))

end ProjectiveTwistorEinsteinGerms.Cards

end
