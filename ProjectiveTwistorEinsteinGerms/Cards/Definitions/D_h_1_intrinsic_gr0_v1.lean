module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- The standard zero section at the normalized momentum `t = 1`. -/
def h1SymbolAxis (q : H3ModQ) : F1PhasePt :=
  (![0, q 0, q 1], ![1, 0, 0])

/-- The lift in the retained H.1 contact chart, with the parameter of the actual sky. -/
def h1SymbolSkyLift {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (pt : (ℂ × ℂ) × ℂ) : F1PhasePt :=
  f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i) pt.2

/-- The entire punctured cone over a base open set in the retained module chart. -/
def h1SymbolCone (V : Set H3ModQ) : Set ((ℂ × ℂ) × ℂ) :=
  {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}

/-- A restriction of H.1's actual standardization to a conic pair. The two module maps
remain filtered and inverse on analytic local sections. -/
structure H1SymbolStdChart {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (pt : (ℂ × ℂ) × ℂ) where
  V : Set H3ModQ
  rZ : ℝ
  rTheta : ℝ
  phase : F1PhasePt → F1PhasePt
  straight : F1ZSym → F1ZSym
  iso : OpModSec → OpModSec
  inv : OpModSec → OpModSec
  isOpen_base : IsOpen V
  pos_rZ : 0 < rZ
  pos_rTheta : 0 < rTheta
  mem_cone : pt ∈ h1SymbolCone V
  cone_subset : h1SymbolCone V ⊆ W
  phase_mapsTo : Set.MapsTo phase (h3Tube V rZ rTheta) U
  axis_mapsTo : ∀ q ∈ V, ∃ t : ℂ, t ≠ 0 ∧
    phase (h1SymbolAxis q) = h1SymbolSkyLift O x i ((q 0, q 1), t)
  straight_local : f1IsLocalOpMap U (h3Tube V rZ rTheta) straight (fun f z => f (phase z))
  iso_congr : ∀ d v w, opModIsAnalytic d (h1SymbolCone V) v →
    opModIsAnalytic d (h1SymbolCone V) w → opModEqOn (h1SymbolCone V) v w →
    opModEqOn (h1SymbolCone V) (iso v) (iso w)
  iso_add : ∀ d v w, opModIsAnalytic d (h1SymbolCone V) v →
    opModIsAnalytic d (h1SymbolCone V) w →
    opModEqOn (h1SymbolCone V) (iso (opModAdd v w)) (opModAdd (iso v) (iso w))
  iso_smul : ∀ d (c : ℂ) v, opModIsAnalytic d (h1SymbolCone V) v →
    opModEqOn (h1SymbolCone V) (iso (opModSmul c v)) (opModSmul c (iso v))
  iso_analytic : ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
    opModIsAnalytic d (h1SymbolCone V) (iso v) ∧ opModIsAnalytic d (h1SymbolCone V) (inv v)
  iso_inverse : ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
    opModEqOn (h1SymbolCone V) (inv (iso v)) v ∧ opModEqOn (h1SymbolCone V) (iso (inv v)) v
  intertwines : ∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d (h1SymbolCone V) v →
    opModEqOn (h1SymbolCone V) (iso (O.modAct x i P v)) (opStdModAct m d (straight P) (iso v))

/-- Local analytic sections in filtration degree at most zero. -/
abbrev H1SymbolSection (W : Set ((ℂ × ℂ) × ℂ)) :=
  {v : OpModSec // opModIsAnalytic 0 W v}

/-- Relations presenting the order-zero point fibre on a compatible conic pair.
The action relations are those for tensoring the degree-zero module with the residue field
via the ambient principal symbol evaluated at the sky point. -/
inductive H1SymbolFiberRel {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ) :
    H1SymbolSection W → H1SymbolSection W → Prop
  | agree {a b : H1SymbolSection W} (h : opModEqOn W a.val b.val) :
      H1SymbolFiberRel O x i U W p a b
  | lower {a b : H1SymbolSection W} (v : H1SymbolSection W)
      (hv : opModIsAnalytic (-1) W v.val)
      (ha : opModEqOn W a.val (opModAdd b.val v.val)) :
      H1SymbolFiberRel O x i U W p a b
  | balance {a b : H1SymbolSection W} (P : F1ZSym) (hP : f1ZIsAnalytic 0 U P)
      (v w : H1SymbolSection W)
      (ha : opModEqOn W a.val (opModAdd w.val (O.modAct x i P v.val)))
      (hb : opModEqOn W b.val (opModAdd w.val (opModSmul
        (f1Principal 0 P (h1SymbolSkyLift O x i p)) v.val))) :
      H1SymbolFiberRel O x i U W p a b

/-- Classes of analytic degree-zero representatives in the point fibre, presented on a
compatible local pair. A change of representatives uses the generated relation. -/
abbrev H1SymbolFiber {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ) :=
  Quot (H1SymbolFiberRel O x i U W p)

/-- In the local standardization supplied by H.1, the degree-zero action is multiplication
by the degree-zero ambient principal symbol at the lift in the original chart. The chart
and open cone can be chosen uniformly for all operators and sections of the indicated orders. -/
def h1HasIntrinsicSymbolStdChart : Prop :=
  ∀ {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (pt : (ℂ × ℂ) × ℂ),
    OpIsLocallyStandardModuleAtV2 O x → OpModDomLiftsInto O x i U W → pt ∈ W →
    ∃ A : H1SymbolStdChart O x i U W pt,
      ∀ P v, f1ZIsAnalytic 0 U P → opModIsAnalytic 0 W v →
        ∀ p ∈ h1SymbolCone A.V,
          opModPrincipal 0 (A.iso (O.modAct x i P v)) p.1 p.2 =
            f1Principal 0 P (h1SymbolSkyLift O x i p) * opModPrincipal 0 (A.iso v) p.1 p.2

/-- A physical comparison sends order-zero fibre classes to classes of its actual `FMod`
at corresponding sky points on compatible domains. -/
def h1HasIntrinsicSymbolFiberComparison : Prop :=
  ∀ {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (c : OpPhysicalComparison ι κ),
    IsHoloAtlas 5 O1.UY O1.OY O1.phiY → IsHoloAtlas 5 O2.UY O2.OY O2.phiY →
    OpIsLocallyStandardModuleAtV2 O1 0 → IsOpPhysicalComparisonV2 O1 O2 rho E phi psi c →
    ∀ (i : ι) (j : κ) U1 U2 W1 W2,
      OpCompModPair O1 O2 c.affHom i j W1 W2 →
      OpModDomLiftsInto O1 0 i U1 W1 →
      OpModDomLiftsInto O2 (c.affHom.base 0) j U2 W2 →
      U2 ⊆ opCompDtgt O1 O2 c.affHom i j →
      Set.MapsTo (opCompPhaseMap O1 c.affHom i j) U2 U1 →
      ∀ (p₁ p₂ : (ℂ × ℂ) × ℂ), p₁ ∈ W1 → p₂ ∈ W2 →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c.affHom.Vsrc c.affHom.f
          (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 p₁.1)
          (O2.Q (c.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 p₂.1) →
        ∃ F : H1SymbolFiber O1 0 i U1 W1 p₁ → H1SymbolFiber O2 (c.affHom.base 0) j U2 W2 p₂,
          ∀ (v : H1SymbolSection W1) (hv : opModIsAnalytic 0 W2 (c.FMod i j v.val)),
            F (Quot.mk (H1SymbolFiberRel O1 0 i U1 W1 p₁) v) =
              Quot.mk (H1SymbolFiberRel O2 (c.affHom.base 0) j U2 W2 p₂) ⟨c.FMod i j v.val, hv⟩

/-- The coefficient in a genuine standardization defines a point evaluation of the
intrinsic order-zero fibre, with the standard multiplication law for every analytic operator. -/
def h1HasIntrinsicSymbolFiberEvaluation : Prop :=
  ∀ {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (p : (ℂ × ℂ) × ℂ),
    OpIsLocallyStandardModuleAtV2 O x → OpModDomLiftsInto O x i U W → p ∈ W →
    ∃ (A : H1SymbolStdChart O x i U W p) (ev : H1SymbolFiber O x i U W p → ℂ),
      (∀ v : H1SymbolSection W,
        ev (Quot.mk (H1SymbolFiberRel O x i U W p) v) = opModPrincipal 0 (A.iso v.val) p.1 p.2) ∧
      (∀ (P : F1ZSym) (v : H1SymbolSection W),
        f1ZIsAnalytic 0 U P → ∀ ha : opModIsAnalytic 0 W (O.modAct x i P v.val),
        ev (Quot.mk (H1SymbolFiberRel O x i U W p) ⟨O.modAct x i P v.val, ha⟩) =
          f1Principal 0 P (h1SymbolSkyLift O x i p) *
            ev (Quot.mk (H1SymbolFiberRel O x i U W p) v))

end ProjectiveTwistorEinsteinGerms.Cards
