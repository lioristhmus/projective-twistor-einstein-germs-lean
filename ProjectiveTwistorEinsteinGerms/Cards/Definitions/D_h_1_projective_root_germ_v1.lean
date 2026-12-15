module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_graded_root_admission_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- A representative of the degree-zero point fibre on an actual compatible
operator/module neighbourhood. -/
structure H1RootGermRepV1 {ι : Type} (O : IndependentOperatorTuple ι)
    (x : MPt) (i : ι) (p : (ℂ × ℂ) × ℂ) where
  U : Set F1PhasePt
  W : Set ((ℂ × ℂ) × ℂ)
  lift : OpModDomLiftsInto O x i U W
  at_point : p ∈ W
  rep : H1SymbolSection W

/-- Degree-zero fibre equality on a common refinement identifies the germs. -/
def H1RootGermRelV1 {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {p : (ℂ × ℂ) × ℂ}
    (a b : H1RootGermRepV1 O x i p) : Prop :=
  ∃ (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)),
    OpModDomLiftsInto O x i U W ∧ p ∈ W ∧ U ⊆ a.U ∧ U ⊆ b.U ∧ W ⊆ a.W ∧ W ⊆ b.W ∧
    ∃ (v w : H1SymbolSection W),
      opModEqOn W a.rep.val v.val ∧ opModEqOn W b.rep.val w.val ∧
      (Quot.mk (H1SymbolFiberRel O x i U W p) v : H1SymbolFiber O x i U W p) = Quot.mk _ w

abbrev H1RootGermV1 {ι : Type} (O : IndependentOperatorTuple ι)
    (x : MPt) (i : ι) (p : (ℂ × ℂ) × ℂ) :=
  Quot (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))

/-- The retained old root reading is already independent of compatible
refinement at a fixed point. It induces one map on the actual germs. -/
def h1RootGermReadV1 {ι : Type} {O : IndependentOperatorTuple ι}
    (K : H1GradedRootCalibrationV1 O) {x : MPt} (hx : x ∈ K.base)
    (i : ι) (p : (ℂ × ℂ) × ℂ) : H1RootGermV1 O x i p → ℂ :=
  Quot.lift
    (fun a => (K.chart x hx i a.U a.W p a.lift a.at_point).rootRead (Quot.mk _ a.rep))
    (by
      intro a b hab
      obtain ⟨U, W, hL, hp, hUa, hUb, hWa, hWb, v, w, ha, hb, he⟩ := hab
      have ar := K.restrict_read x hx i a.U U a.W W p a.lift hL a.at_point hp hUa hWa
        a.rep v ha
      have br := K.restrict_read x hx i b.U U b.W W p b.lift hL b.at_point hp hUb hWb
        b.rep w hb
      exact ar.trans ((congrArg (K.chart x hx i U W p hL hp).rootRead he).trans br.symm))

/-- A locally holomorphic expression for the chosen germ calibration in an
actual family of local lattice generators. This records one choice of frame
on a parent, with no prescribed numerical value for its degree-zero symbol. -/
structure H1RootGermHolomorphicChartV1 {ι : Type} {O : IndependentOperatorTuple ι}
    (K : H1GradedRootCalibrationV1 O) (i : ι) where
  X : Set MPt
  V : Set H3ModQ
  U : Set F1PhasePt
  rep : MPt → OpModSec
  value : MPt × ((ℂ × ℂ) × ℂ) → ℂ
  parameters_open : IsOpen X
  angular_open : IsOpen V
  in_base : X ⊆ K.base
  lift : ∀ x ∈ X, OpModDomLiftsInto O x i U (h1SymbolCone V)
  analytic : ∀ x ∈ X, opModIsAnalytic 0 (h1SymbolCone V) (rep x)
  jointly_analytic : ∀ r : ℕ, AnalyticOnNhd ℂ
    (fun a : MPt × ((ℂ × ℂ) × ℂ) => rep a.1 (-(r : ℤ)) a.2.1 a.2.2)
    (X ×ˢ h1SymbolCone V)
  value_analytic : AnalyticOnNhd ℂ value (X ×ˢ h1SymbolCone V)
  value_ne : ∀ a ∈ X ×ˢ h1SymbolCone V, value a ≠ 0
  reads : ∀ x (hx : x ∈ X) p (hp : p ∈ h1SymbolCone V),
    value (x,p) = h1RootGermReadV1 K (in_base hx) i p
      (Quot.mk _ ⟨U, h1SymbolCone V, lift x hx, hp, ⟨rep x, analytic x hx⟩⟩)

/-- A local holomorphic supply of nonzero root readings on one object. The
marked-section construction needs this data and does not use bijectivity on
arbitrary germs. -/
structure H1RegularGermRootDataV1 {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι) where
  old : H1GradedRootObjectV1 Lam O
  locally_standard : ∀ x ∈ old.calibration.base, OpIsLocallyStandardModuleAtV2 O x
  regular : ∀ x ∈ old.calibration.base, ∀ i p, p ∈ O.modDom x i →
    ∃ C : H1RootGermHolomorphicChartV1 old.calibration i, x ∈ C.X ∧ p ∈ h1SymbolCone C.V

/-- The H.1 projective simple-symbol calibration on the point germs of the
single admitted object. The old root read represents a bijective coordinate
of the actual degree-zero line, with holomorphic local presentations. -/
structure H1ProjectiveGermRootObjectV1 {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι)
    extends H1RegularGermRootDataV1 Lam O where
  line_iso : ∀ x (hx : x ∈ old.calibration.base) i p, p ∈ O.modDom x i →
    Function.Bijective (h1RootGermReadV1 old.calibration hx i p)

end ProjectiveTwistorEinsteinGerms.Cards

end
