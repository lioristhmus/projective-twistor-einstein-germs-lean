module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_joint_analytic_op_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- The comparison is read on Ω × U. S is an outer symbol source.
The smaller inverse source V fits in S. T contains U and the return
R starts on T. M,N are the two intermediate spaces for the transports.
The common classical map is Φ. The position images for the inverse
transition are needed on N before transport by the inverse quantizer.
This condition does not mention any implementing unit. -/
def h912ReturnWindowsV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (S U : Set F1PhasePt) (Φ : E → F1PhasePt → F1PhasePt)
    (φs φt ki kj : E → F1ZSym → F1ZSym) : Prop :=
  let L := fun p X => ki p (φs p X)
  let B := fun p X => φt p (kj p X)
  IsOpen Ω ∧ IsOpen S ∧ f1IsConic S ∧ IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector ∧
  ∃ (T V M N : Set F1PhasePt) (kjInv φtInv : E → F1ZSym → F1ZSym)
    (Ψ : E → F1PhasePt → F1PhasePt),
    let R := fun p X => kjInv p (φtInv p X)
    IsOpen V ∧ f1IsConic V ∧ V ⊆ S ∧ U ⊆ T ∧
    (∀ p ∈ Ω,
      f1IsSheafLocalOpMap V U (L p) (Φ p) ∧
      f1IsSheafLocalOpMap V U (B p) (Φ p) ∧
      f1IsSheafLocalOpMap T V (R p) (Ψ p) ∧
      MapsTo (Φ p) U V ∧ (∀ q ∈ U, Ψ p (Φ p q) = q) ∧
      ContinuousOn (Ψ p) V ∧
      ∀ q ∈ V, ∀ c : ℂ, c ≠ 0 → Ψ p (q.1, c • q.2) = ((Ψ p q).1, c • (Ψ p q).2)) ∧
    (∀ p ∈ Ω, ∀ m X, f1ZIsAnalytic m S X → f1ZEqOn V (R p (B p X)) X) ∧
    (∀ p ∈ Ω, ∀ i : Fin 3, f1ZEqOn U (B p (R p (f1ZCoordY i))) (f1ZCoordY i)) ∧
    (∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω N (fun p => φtInv p (f1ZCoordY i))) ∧
    H4JointAnalyticOpTransportV1 Ω N V kjInv ∧
    H4JointAnalyticOpTransportV1 Ω V M φs ∧
    H4JointAnalyticOpTransportV1 Ω M U ki

/-- Actual H.4 pair at fixed source/target labels. The phase uses
the second quantizer after the target transition. -/
def h912PairWindowsV1 {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (S U : Set F1PhasePt)
    (O : E → IndependentOperatorTuple ι) (I : E → IndependentOperatorTuple κ)
    (h : E → CalibratedAffineHom ι κ) (k : E → ι → κ → F1ZSym → F1ZSym)
    (i j : ι) (a b : κ) : Prop :=
  (∀ p ∈ Ω, S ⊆ (O p).UOp j ∧ U ⊆ opCompDov (O p) (I p) (h p) i j a b) ∧
  h912ReturnWindowsV1 Ω S U
    (fun p q => opCompPhaseMap (O p) (h p) j b
      (f1ContactSymplect ((I p).phiY a b) ((I p).cY a b) q))
    (fun p => (O p).phiOp i j) (fun p => (I p).phiOp a b)
    (fun p => k p i a) (fun p => k p j b)

/-- The two original transitions against the direct one, on the actual
triple domain. The direct edge supplies the reference path. -/
def h912TriangleWindowsV1 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (S U : Set F1PhasePt)
    (O : E → IndependentOperatorTuple ι) (i j l : ι) : Prop :=
  (∀ p ∈ Ω, S ⊆ (O p).UOp l ∧ U ⊆ (O p).O3Op i j l) ∧
  h912ReturnWindowsV1 Ω S U
    (fun p => f1ContactSymplect ((O p).phiY i l) ((O p).cY i l))
    (fun p => (O p).phiOp j l) (fun p => (O p).phiOp i l)
    (fun p => (O p).phiOp i j) (fun _ => id)

/-- Comparison of two quantizers for the very same affine arrow and
in the same two charts. Here the auxiliary transitions are identities. -/
def h912ChangeWindowsV1 {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (S U : Set F1PhasePt)
    (O : E → IndependentOperatorTuple ι) (I : E → IndependentOperatorTuple κ)
    (h : E → CalibratedAffineHom ι κ) (k k' : E → ι → κ → F1ZSym → F1ZSym)
    (i : ι) (a : κ) : Prop :=
  (∀ p ∈ Ω, S ⊆ (O p).UOp i ∧ U ⊆ opCompDtgt (O p) (I p) (h p) i a) ∧
  h912ReturnWindowsV1 Ω S U (fun p => opCompPhaseMap (O p) (h p) i a)
    (fun _ => id) (fun _ => id) (fun p => k' p i a) (fun p => k p i a)

/-- Literal equation, compact Gevrey estimates for both sides, and
full mixed complex jets, including the passive parameters. -/
def h912SymbolEquationV1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (Ω : Set E) (U : Set F1PhasePt) (X Y : E → F1ZSym) : Prop :=
  (∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) ∧
  f4FamilyIsAnalytic m Ω U X ∧ f4FamilyIsAnalytic m Ω U Y ∧
  ∀ (d : ℤ) (n : ℕ) (z : E × F1PhasePt), z ∈ Ω ×ˢ U →
    h5JetEq n z (fun x => X x.1 d x.2.1 x.2.2) (fun x => Y x.1 d x.2.1 x.2.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
