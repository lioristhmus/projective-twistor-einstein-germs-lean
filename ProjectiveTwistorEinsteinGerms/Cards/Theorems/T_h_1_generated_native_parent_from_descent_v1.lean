module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_joint_analytic_op_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- On any actual open window, pull back the generated quantization along
a holomorphic parameter map (in particular the amplitude-parameter swap).
The corrected inverse is derived from the two actual triple units. No
relative operator family or quantitative inverse estimate is an input. -/
def T_h_1_generated_native_parent_from_descent_v1 : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {k : ℕ} {ι V E U C : Type}
    {Ωorig : Set (H1PassiveParameterV1 k)} {D : ConditionedDiagramData k V E U C}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    (M : Set Z) (u : H1PassiveParameterV1 k → Z)
    (Qij Qji : Z → F1ZSym → F1ZSym) (Cjij Cjjj : Z → F1ZSym)
    (Xij Xji Xjij Xjjj : Set F1PhasePt)
    (i j : ι) (Ω : Set (H1PassiveParameterV1 k))
    (Ui Uj Vi Vj : Set F1PhasePt) (p₀ : H1PassiveParameterV1 k) (qi qj : F1PhasePt),
    IsOpen Ω → Ω ⊆ Ωorig → p₀ ∈ Ω →
    IsOpen Ui → f1IsConic Ui → IsOpen Uj → f1IsConic Uj →
    IsOpen Vi → f1IsConic Vi → IsOpen Vj → f1IsConic Vj →
    qi ∈ Ui → qj ∈ Uj →
    (∀ s ∈ Ω,
      let R := O s.1 s.2
      Ui ⊆ R.OOp i j ∧ Ui ⊆ R.O3Op i j i ∧ Ui ⊆ R.O3Op i i i ∧
      Uj ⊆ R.OOp j i ∧ Uj ⊆ R.O3Op j i j ∧ Uj ⊆ R.O3Op j j j) →
    AnalyticOnNhd ℂ
      (fun z : H1PassiveParameterV1 k × F1PhasePt =>
        let Q := O z.1.1 z.1.2
        f1ContactSymplect (Q.phiY i j) (Q.cY i j) z.2) (Ω ×ˢ Ui) →
    AnalyticOnNhd ℂ
      (fun z : H1PassiveParameterV1 k × F1PhasePt =>
        let Q := O z.1.1 z.1.2
        f1ContactSymplect (Q.phiY j i) (Q.cY j i) z.2) (Ω ×ˢ Uj) →
    IsOpen M → AnalyticOnNhd ℂ u Ω → MapsTo u Ω M →
    Ui ⊆ Xij → Uj ⊆ Xji → Uj ⊆ Xjij → Uj ⊆ Xjjj →
    H4JointAnalyticOpTransportV1 M Vj Xij Qij →
    H4JointAnalyticOpTransportV1 M Vi Xji Qji →
    f4FamilyIsAnalytic 0 M Xjij Cjij → f4FamilyIsAnalytic 0 M Xjjj Cjjj →
    (∀ s ∈ Ω, let R := O s.1 s.2
      R.phiOp i j = Qij (u s) ∧ R.phiOp j i = Qji (u s) ∧
      R.COp j i j = Cjij (u s) ∧ R.COp j j j = Cjjj (u s)) →
    ∃ B : H1BufferedOriginalOverlapV1 Ωorig D O,
      B.i = i ∧ B.j = j ∧ B.param = Ω ∧ B.U_i = Ui ∧ B.U_j = Uj ∧
      B.core_i = {qi} ∧ B.core_j = {qj}

end ProjectiveTwistorEinsteinGerms.Cards

end
