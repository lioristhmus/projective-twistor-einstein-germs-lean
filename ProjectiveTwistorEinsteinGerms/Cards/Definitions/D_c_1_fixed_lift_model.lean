module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_generation_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The homogeneous degree law used to type the coordinate derivative. -/
def C1HomogeneousPartial : Prop :=
  ∀ (k : ℕ) (i : FixedTangent.Index) (p : D5Poly), p ∈ d5Hom k →
    d5PD i p ∈ d5Hom (k - 1) ∧ (k = 0 → d5PD i p = 0)

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def appendixCLeastNormRepresentative (S : Submodule ℂ E) [S.HasOrthogonalProjection] :
    (E ⧸ S) →ₗ[ℂ] E :=
  S.liftQ (LinearMap.id - S.starProjection.toLinearMap) (by
    intro x hx
    change x - S.starProjection x = 0
    rw [S.starProjection_eq_self_iff.mpr hx, sub_self])

theorem appendixCLeastNormRepresentativeAt (S : Submodule ℂ E) [S.HasOrthogonalProjection] (x : E) :
    appendixCLeastNormRepresentative S (Submodule.Quotient.mk x) = x - S.starProjection x := rfl

end

section

open FixedTangent MvPolynomial

abbrev AppendixCFischerIndex (m : ℕ) := (Index × Index) × {e : Index →₀ ℕ // e.degree = m}

noncomputable instance appendixCFischerIndexFintype (m : ℕ) : Fintype (AppendixCFischerIndex m) := by
  classical
  letI : Fintype {e : Index →₀ ℕ // e.degree = m} :=
    (Finsupp.finite_of_degree_eq (σ := Index) m).fintype
  infer_instance

def appendixCFischerWeight (e : Index →₀ ℕ) : ℂ :=
  (↑(Real.sqrt (e.multinomial : ℝ)) : ℂ)⁻¹

private theorem c1FischerWeightNonzero (e : Index →₀ ℕ) : appendixCFischerWeight e ≠ 0 := by
  have pos : 0 < e.multinomial := by
    rw [Finsupp.multinomial_eq]
    exact Nat.multinomial_pos _ _
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr pos)).ne')

def appendixCFischerCoordinates (m : ℕ) :
    d5SymTF m →ₗ[ℂ] EuclideanSpace ℂ (AppendixCFischerIndex m) :=
  let read (e : Index →₀ ℕ) : D5Poly →ₗ[ℂ] ℂ :=
    (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    (LinearMap.pi fun e : AppendixCFischerIndex m => appendixCFischerWeight e.2.1 •
      (read e.2.1).comp ((d5Ev2 e.1.1 e.1.2).comp (d5SymTF m).subtype))

theorem appendixCFischerCoordinateValue (m : ℕ) (h : d5SymTF m) (e : AppendixCFischerIndex m) :
    appendixCFischerCoordinates m h e =
      appendixCFischerWeight e.2.1 * (h.1 e.1.1 e.1.2).coeff e.2.1 := rfl

theorem appendixCFischerCoordinatesInjective (m : ℕ) :
    Function.Injective (appendixCFischerCoordinates m) := by
  intro A B same
  apply Subtype.ext
  funext i j
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = m
  · let a : AppendixCFischerIndex m := ((i,j), ⟨e,he⟩)
    have eq := congrArg (fun f : EuclideanSpace ℂ (AppendixCFischerIndex m) => f a) same
    simp only [appendixCFischerCoordinateValue] at eq
    exact mul_left_cancel₀ (c1FischerWeightNonzero e) eq
  · have hA : A.1 i j ∈ d5Hom m :=
      Submodule.mem_comap.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp A.2.1.1 i) j)
    have hB : B.1 i j ∈ d5Hom m :=
      Submodule.mem_comap.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp B.2.1.1 i) j)
    rw [(show (A.1 i j).IsHomogeneous m from hA).coeff_eq_zero he,
      (show (B.1 i j).IsHomogeneous m from hB).coeff_eq_zero he]

abbrev AppendixCFischerAmbient (m : ℕ) := EuclideanSpace ℂ (AppendixCFischerIndex m)

abbrev appendixCKillingOnTensor (m : ℕ) : Submodule ℂ (d5SymTF m) :=
  (d5KillingImage (m + 1)).comap (d5SymTF m).subtype

def appendixCKillingOnFischer (m : ℕ) : Submodule ℂ (AppendixCFischerAmbient m) :=
  (appendixCKillingOnTensor m).map (appendixCFischerCoordinates m)

instance appendixCFischerKillingProjection (m : ℕ) : (appendixCKillingOnFischer m).HasOrthogonalProjection := by
  let _ : CompleteSpace (appendixCKillingOnFischer m) := FiniteDimensional.complete ℂ _
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (appendixCKillingOnFischer m)

def appendixCFischerSelection (m : ℕ) : D5C m →ₗ[ℂ] AppendixCFischerAmbient m :=
  (appendixCLeastNormRepresentative (E := AppendixCFischerAmbient m) (appendixCKillingOnFischer m)).comp
    (Submodule.mapQ (appendixCKillingOnTensor m) (appendixCKillingOnFischer m)
      (appendixCFischerCoordinates m) (by intro h hh; exact ⟨h, hh, rfl⟩))

theorem appendixCFischerSelectionAt (m : ℕ) (h : d5SymTF m) :
    appendixCFischerSelection m (Submodule.Quotient.mk h) =
      appendixCLeastNormRepresentative (appendixCKillingOnFischer m)
        (Submodule.Quotient.mk (appendixCFischerCoordinates m h)) := rfl

theorem appendixCFischerSelectionMemRange (m : ℕ) (c : D5C m) :
    appendixCFischerSelection m c ∈ (appendixCFischerCoordinates m).range := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (appendixCKillingOnTensor m) c
  rw [appendixCFischerSelectionAt, appendixCLeastNormRepresentativeAt]
  apply Submodule.sub_mem _ (LinearMap.mem_range_self _ _)
  obtain ⟨y, _, eq⟩ := Submodule.mem_map.mp ((appendixCKillingOnFischer m).starProjection_apply_mem
    (appendixCFischerCoordinates m x))
  exact ⟨y, eq⟩

def appendixCFischerClassSection (m : ℕ) : D5C m →ₗ[ℂ] d5SymTF m :=
  (LinearEquiv.ofInjective (appendixCFischerCoordinates m) (appendixCFischerCoordinatesInjective m)).symm.toLinearMap.comp
    ((appendixCFischerSelection m).codRestrict (appendixCFischerCoordinates m).range
      (appendixCFischerSelectionMemRange m))

end

section

open FixedTangent MvPolynomial
open scoped Matrix

abbrev AppendixCSpatialMonomial (m : ℕ) := {e : Index →₀ ℕ // e.degree = m}

noncomputable instance appendixCSpatialMonomialFintype (m : ℕ) : Fintype (AppendixCSpatialMonomial m) :=
  (Finsupp.finite_of_degree_eq (σ := Index) m).fintype

theorem appendixCScalarWeightNonzero (e : Index →₀ ℕ) : appendixCFischerWeight e ≠ 0 := by
  have pos : 0 < e.multinomial := by
    rw [Finsupp.multinomial_eq]
    exact Nat.multinomial_pos _ _
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr pos)).ne')

def appendixCScalarFischer (m : ℕ) : d5Hom m ≃ₗ[ℂ] EuclideanSpace ℂ (AppendixCSpatialMonomial m) := by
  let read (e : Index →₀ ℕ) : D5Poly →ₗ[ℂ] ℂ :=
    (Finsupp.lapply e).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  let f : d5Hom m →ₗ[ℂ] EuclideanSpace ℂ (AppendixCSpatialMonomial m) :=
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
      (LinearMap.pi fun e : AppendixCSpatialMonomial m =>
        appendixCFischerWeight e.1 • (read e.1).comp (d5Hom m).subtype)
  have value (p : d5Hom m) (e : AppendixCSpatialMonomial m) :
      f p e = appendixCFischerWeight e.1 * p.1.coeff e.1 := rfl
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro p q eq
    apply Subtype.ext
    apply MvPolynomial.ext
    intro e
    by_cases he : e.degree = m
    · let j : AppendixCSpatialMonomial m := ⟨e, he⟩
      exact mul_left_cancel₀ (appendixCScalarWeightNonzero e)
        ((value p j).symm.trans ((congrArg (fun v : EuclideanSpace ℂ _ => v j) eq).trans (value q j)))
    · exact ((show p.1.IsHomogeneous m from p.2).coeff_eq_zero he).trans
        ((show q.1.IsHomogeneous m from q.2).coeff_eq_zero he).symm
  · intro v
    let p : D5Poly := ∑ e : AppendixCSpatialMonomial m, monomial e.1 ((appendixCFischerWeight e.1)⁻¹ * v e)
    have hp : p ∈ d5Hom m := (d5Hom m).sum_mem fun e _ => isHomogeneous_monomial _ e.2
    refine ⟨⟨p, hp⟩, ?_⟩
    ext e
    rw [value, coeff_sum, Finset.sum_eq_single e]
    · rw [coeff_monomial, ite_eq_left rfl, ← mul_assoc, mul_inv_cancel₀ (appendixCScalarWeightNonzero e.1), one_mul]
    · intro j _ hje
      exact coeff_monomial e.1 j.1 _ |>.trans (ite_eq_right fun h => hje (Subtype.ext h))
    · simp

theorem appendixCScalarFischerValue (m : ℕ) (p : d5Hom m) (e : AppendixCSpatialMonomial m) :
    appendixCScalarFischer m p e = appendixCFischerWeight e.1 * p.1.coeff e.1 := rfl

def appendixCSpatialPartial (lower : C1HomogeneousPartial) (m : ℕ) (i : Index) :
    d5Hom (m + 1) →ₗ[ℂ] d5Hom m :=
  ((d5PD i).comp (d5Hom (m + 1)).subtype).codRestrict (d5Hom m) fun p => by
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, Nat.add_sub_cancel] using
      (lower (m + 1) i p.1 p.2).1

def appendixCNormalizedRayLinear (lower : C1HomogeneousPartial) (m : ℕ) (k : Index → ℂ) :
    d5Hom (m + 1) →ₗ[ℂ] d5Hom m :=
  ((m : ℂ) + 1)⁻¹ • ∑ i, k i • appendixCSpatialPartial lower m i

def appendixCNormalizedRayMatrix (lower : C1HomogeneousPartial) (m : ℕ) (k : Index → ℂ) :
    Matrix (AppendixCSpatialMonomial m) (AppendixCSpatialMonomial (m + 1)) ℂ :=
  Matrix.toEuclideanLin.symm (((appendixCScalarFischer (m + 1)).arrowCongr (appendixCScalarFischer m))
    (appendixCNormalizedRayLinear lower m k))

def appendixCRayMoorePenrose (lower : C1HomogeneousPartial) (m : ℕ) (k : Index → ℂ) :
    d5Hom m →ₗ[ℂ] d5Hom (m + 1) :=
  let D := appendixCNormalizedRayMatrix lower m k
  (appendixCScalarFischer (m + 1)).symm.toLinearMap.comp
    ((Dᴴ * (D * Dᴴ)⁻¹).toEuclideanLin.comp (appendixCScalarFischer m).toLinearMap)

end

section

open FixedTangent MvPolynomial Complex MeasureTheory Metric Set
open scoped NNReal

def c1ReturnToSlice (k : Index → ℂ) (L : D5Poly) : D5Poly →ₐ[ℂ] D5Poly :=
  aeval fun i => X i - k i • L

def c1FixedPrimitive (n : ℕ) (a : Index) (k : Index → ℂ) (L q : D5Poly) : D5Poly :=
  let b := wRayD k (wRayI2 a k q)
  ((n : ℂ) + 1) • (b - c1ReturnToSlice k L b)

def appendixCBoundaryCauchy (R : ℝ≥0) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral (fun z => (z - w)⁻¹ • f z) 0 R

def appendixCProductCauchy (R₁ R₂ : ℝ≥0) (f : ℂ × ℂ → ℂ) (q : ℂ × ℂ) : ℂ :=
  appendixCBoundaryCauchy R₁
    (fun z₁ => appendixCBoundaryCauchy R₂ (fun z₂ => f (z₁, z₂)) q.2) q.1

def appendixCProjectPolynomial (R₁ R₂ : ℝ≥0) (m : ℕ)
    (A : ℂ × ℂ → D5Poly) (q : ℂ × ℂ) : D5Poly :=
  ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset,
    monomial e (appendixCProductCauchy R₁ R₂ (fun z => (A z).coeff e) q)

def appendixCAngularHolomorphic (U : Set (ℂ × ℂ)) (F : ℂ × ℂ → D5Poly) : Prop :=
  ∀ e : Index →₀ ℕ, DifferentiableOn ℂ (fun q => (F q).coeff e) U

def appendixCCorrectedPrimitive (R₁ R₂ : ℝ≥0) (m : ℕ) (i : Index)
    (k : ℂ × ℂ → Index → ℂ) (L A b : ℂ × ℂ → D5Poly) (q : ℂ × ℂ) : D5Poly :=
  let PA := appendixCProjectPolynomial R₁ R₂ (m + 1) A q
  PA + c1FixedPrimitive m i (k q) (L q)
    (b q - ((m : ℂ) + 1)⁻¹ • wRayD (k q) PA)

end

section

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

def appendixCUnitChartRay (P : GenerationPresentation) (s : P1P1Chart) (q : ℂ × ℂ) : MPt :=
  nullDir (P.physicalChart s.swap) (-q.1, -q.2)

def appendixCUnitChartPivot (P : GenerationPresentation) (s : P1P1Chart) : Index :=
  let i := P.physicalChart s.swap
  (p1Hat i.1, p1Hat i.2)

def appendixCUnitChartInput (P : GenerationPresentation) (m : ℕ) (h₀ : d5SymTF m) : WChart0 :=
  fun s q => (generationHilbertFrameSign s.swap / (2 * ((m : ℂ) + 1))) •
    wTensorValue h₀.1 (appendixCUnitChartRay P s q)

def appendixCConstructedPrimitives (P : GenerationPresentation) (R : ℝ≥0) (m : ℕ)
    (h₀ : d5SymTF m) (A : WChart0) : WChart0 :=
  fun s q => appendixCCorrectedPrimitive R R m (appendixCUnitChartPivot P s)
    (appendixCUnitChartRay P s) (fun _ => X (appendixCUnitChartPivot P s))
    (A s) (appendixCUnitChartInput P m h₀ s) q

def appendixCReadFixedLift (P : GenerationPresentation) (a : WChart0)
    (i j : K5Chart) (w : P9Pt) : ℂ :=
  let z := k5Transition j i w
  let cut := hitBase (P.physicalChart i) (generationFlatToPhysical z)
  k5Multiplier i j z * eval cut (a i.swap (z 2,z 4)) - eval cut (a j.swap (w 2,w 4))

def appendixCSetConstructedLift (P : GenerationPresentation) (R : ℝ≥0)
    (h₀ : (m : ℕ) → D5C m → d5SymTF m) (A : (m : ℕ) → D5C m → WChart0) :
    GenerationPresentation :=
  { P with liftCorrection := fun m c =>
      appendixCReadFixedLift P (appendixCConstructedPrimitives P R m (h₀ m c) (A m c)) }

def appendixCClassRayInput (P : GenerationPresentation) (m : ℕ) (c : D5C m)
    (s : P1P1Chart) (q : ℂ × ℂ) : d5Hom m := by
  let h := appendixCFischerClassSection m c
  refine ⟨appendixCUnitChartInput P m h s q, (d5Hom m).smul_mem _ ?_⟩
  apply (d5Hom m).sum_mem
  intro i _
  apply (d5Hom m).sum_mem
  intro j _
  exact (d5Hom m).smul_mem _ (Submodule.mem_comap.mp
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h.2.1.1 i) j))

def appendixCClassMoorePenrose (P : GenerationPresentation) (lower : C1HomogeneousPartial)
    (m : ℕ) (c : D5C m) : WChart0 :=
  fun s q => (appendixCRayMoorePenrose lower m (appendixCUnitChartRay P s q)
    (appendixCClassRayInput P m c s q)).1

def appendixCFischerMoorePenrosePresentation (P : GenerationPresentation) (lower : C1HomogeneousPartial)
    (R : ℝ≥0) : GenerationPresentation :=
  appendixCSetConstructedLift P R (fun m c => appendixCFischerClassSection m c)
    (appendixCClassMoorePenrose P lower)

def appendixCAngularLiftOverlap (R : ℝ) (i j : K5Chart) : Set P9Pt :=
  {w | w ∈ k5Overlap j i ∧ (w 2, w 4) ∈ p1p1ChartDomain R ∧
    let z := k5Transition j i w
    (z 2, z 4) ∈ p1p1ChartDomain R}

def appendixCGuardedReadFixedLift (P : GenerationPresentation) (R : ℝ) (a : WChart0)
    (i j : K5Chart) (w : P9Pt) : ℂ := by
  classical
  exact if w ∈ appendixCAngularLiftOverlap R i j then appendixCReadFixedLift P a i j w else 0

def appendixCComputedClassPrimitives (P : GenerationPresentation) (lower : C1HomogeneousPartial)
    (R : ℝ≥0) (m : ℕ) (c : D5C m) : WChart0 :=
  appendixCConstructedPrimitives P R m (appendixCFischerClassSection m c) (appendixCClassMoorePenrose P lower m c)

def appendixCGuardedC1Presentation (P : GenerationPresentation) (lower : C1HomogeneousPartial)
    (R : ℝ≥0) : GenerationPresentation :=
  { P with
    liftCorrection := fun m c =>
      appendixCGuardedReadFixedLift P R (appendixCComputedClassPrimitives P lower R m c) }

def HasSec5HolomorphicFixedPrimitives (P : GenerationPresentation) : Prop :=
  ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
    ∀ m : ℕ, 2 ≤ m → ∀ h : d5SymTF m, ∃ u : WChart0,
      WScalar0 R (m + 1) u ∧
      (∀ i, ∀ z ∈ k5Tube δ R,
        let k := generationFlatNull P i z
        wRayD k (u i.swap (z 2,z 4)) = (1/2 : ℂ) • wTensorValue h.1 k) ∧
      ∀ i j, ∀ z ∈ k5Tube δ R, z ∈ k5Overlap i j →
        let w := k5Transition i j z
        let cut := hitBase (P.physicalChart i) (generationFlatToPhysical z)
        w ∈ k5Tube δ R →
        P.liftCorrection m (Submodule.Quotient.mk h) i j w =
          k5Multiplier i j z * eval cut (u i.swap (z 2,z 4)) - eval cut (u j.swap (w 2,w 4))

def IsC1FixedCochainOperations (P : GenerationPresentation) : Prop :=
  (∀ m, 2 ≤ m →
    (P.liftCorrection m 0 = 0) ∧
    ∀ (f g : D5C m) (c : ℂ),
      P.liftCorrection m (f + c • g) = P.liftCorrection m f + c • P.liftCorrection m g) ∧
  P.repair 0 = 0 ∧
  (∀ (r t : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (c : ℂ),
    P.repair (r + c • t) = P.repair r + c • P.repair t) ∧
  ∀ m, 2 ≤ m → ∀ h : d5SymTF m,
    ∃ (δ R : ℝ) (u : K5Chart → K5Dir → D5Poly), 0 < δ ∧ 1 < R ∧
      (∀ i j, AnalyticOnNhd ℂ (P.liftCorrection m (Submodule.Quotient.mk h) i j)
        {z | z ∈ k5Tube δ R ∧ z ∈ k5Overlap j i ∧ k5Transition j i z ∈ k5Tube δ R}) ∧
      (∀ i, ∀ z ∈ k5Tube δ R,
        let p := k5GraphQ z
        let k := generationFlatNull P i z
        u i p ∈ d5Hom (m + 1) ∧ wRayD k (u i p) = (1 / 2 : ℂ) • wTensorValue h.1 k) ∧
      ∀ i j, ∀ z ∈ k5Tube δ R, z ∈ k5Overlap i j →
        let w := k5Transition i j z
        let x := hitBase (P.physicalChart i) (generationFlatToPhysical z)
        w ∈ k5Tube δ R →
        P.liftCorrection m (Submodule.Quotient.mk h) i j w =
          k5Multiplier i j z * MvPolynomial.eval x (u i (k5GraphQ z)) -
          MvPolynomial.eval x (u j (k5GraphQ w))

end

end ProjectiveTwistorEinsteinGerms.Cards
