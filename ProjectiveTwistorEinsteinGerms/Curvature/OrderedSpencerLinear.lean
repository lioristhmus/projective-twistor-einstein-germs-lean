module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedWordExpansion
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerSpectralComponents
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerAdjoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedSpencerLinear

open FixedTangent Spinor FullTensorHermitianNorm OrderedWordExpansion
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerSpectralComponents
open ActualSpencerComplementaryInverse TwoSpinProjectionAlgebra
open scoped BigOperators

/-- Extend a finite complex linear map to ordered coefficient lists. Only
additive summands are concatenated; every input factor word is untouched. -/
def lift {ι κ σ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (P : ι → Expansion σ) (k : κ) : Expansion σ :=
  finiteSum (fun i => scale (L (Pi.single i 1) k) (P i))

theorem linear_coordinate_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (x : ι → ℂ) (k : κ) :
    L x k = ∑ i, L (Pi.single i 1) k * x i := by
  classical
  have hx : x = ∑ i, x i • Pi.single i (1 : ℂ) := by
    funext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem evaluate_lift {ι κ σ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (f : σ → ℂ)
    (P : ι → Expansion σ) (k : κ) :
    evaluate f (lift L P k) = L (fun i => evaluate f (P i)) k := by
  unfold lift
  rw [evaluate_finiteSum]
  simp only [evaluate_scale, smul_eq_mul]
  exact (linear_coordinate_sum L _ k).symm

/-- Nonzero output terms inherit an EXACT original ordered factor list.
This does not use polynomial collection or a noncancellation premise. -/
theorem lift_term {ι κ σ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (P : ι → Expansion σ) (k : κ)
    (t : ℂ × List σ) (ht : t ∈ lift L P k) (hn : t.1 ≠ 0) :
    ∃ i c, (c, t.2) ∈ P i ∧ c ≠ 0 ∧ t.1 = L (Pi.single i 1) k * c := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨c, v⟩, hc, rfl⟩ := List.mem_map.mp hi
  exact ⟨i, c, hc, (mul_ne_zero_iff.mp hn).2, rfl⟩

theorem homogeneous_lift {ι κ σ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (P : ι → Expansion σ)
    (w : σ → ℕ) (d : ℕ) (hP : ∀ i, Homogeneous w d (P i)) (k : κ) :
    Homogeneous w d (lift L P k) :=
  homogeneous_finiteSum _ (fun i => homogeneous_scale _ (hP i))

theorem property_lift {ι κ σ : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (P : ι → Expansion σ)
    (R : List σ → Prop) (hP : ∀ i t, t ∈ P i → t.1 ≠ 0 → R t.2)
    (k : κ) (t : ℂ × List σ) (ht : t ∈ lift L P k) (hn : t.1 ≠ 0) : R t.2 := by
  obtain ⟨i, c, hc, hcn, _⟩ := lift_term L P k t ht hn
  exact hP i (c, t.2) hc hcn

abbrev Coordinates (n m : ℕ) := Fin (n + 1) × Fin (m + 1)
abbrev SourceCoordinates (n m : ℕ) := Index × (Index × Coordinates n m)
abbrev OutputCoordinates (n m : ℕ) := Index × Coordinates n m

def sourceInputLinear (n m : ℕ) :
    (SourceCoordinates n m → ℂ) →ₗ[ℂ] (Index → Index → MixedInput ℂ n m) where
  toFun f a b := (mixedRecordLinearEquiv ℂ n m).symm (fun k => f (a, b, k))
  map_add' f g := by
    funext a b
    exact (mixedRecordLinearEquiv ℂ n m).symm.map_add _ _
  map_smul' c f := by
    funext a b
    exact (mixedRecordLinearEquiv ℂ n m).symm.map_smul c _

theorem sourceInput_components (n m : ℕ) (F : Index → Index → MixedInput ℂ n m) :
    sourceInputLinear n m (fun s => mixedComponent ℂ n m s.2.2.1 s.2.2.2 (F s.1 s.2.1)) = F := by
  funext a b
  apply mixedComponent_ext
  intro i j
  exact mixedComponent_inverse ℂ n m _ i j

def doubleReadoutLinear (n m : ℕ) :
    (Index → Index → MixedInput ℂ n m) →ₗ[ℂ] EuclideanSpace ℂ (DoubleIndex n m) where
  toFun F := WithLp.toLp 2 (fun s => fullTensor n m (F s.1 s.2.1) s.2.2)
  map_add' F G := by
    ext s
    exact congrArg (fun T : EuclideanSpace ℂ (FullIndex n m) => T s.2.2)
      ((fullTensor n m).map_add (F s.1 s.2.1) (G s.1 s.2.1))
  map_smul' c F := by
    ext s
    exact congrArg (fun T : EuclideanSpace ℂ (FullIndex n m) => T s.2.2)
      ((fullTensor n m).map_smul c (F s.1 s.2.1))

def adjointLinear (n m : ℕ) :
    EuclideanSpace ℂ (DoubleIndex n m) →ₗ[ℂ] (Index → MixedInput ℂ (n + 1) (m + 1)) where
  toFun := JAdjointInput n m
  map_add' := JAdjoint_add n m
  map_smul' := JAdjoint_smul n m

def componentLinear (n m : ℕ) (l r : Bool) :
    (Index → MixedInput ℂ n m) →ₗ[ℂ] (Index → MixedInput ℂ n m) where
  toFun := projectComponent n m l r
  map_add' D E := by
    apply originalArray_injective n m
    rw [originalArray_projectComponent, originalArray_add, map_add,
      originalArray_add, originalArray_projectComponent, originalArray_projectComponent]
  map_smul' c D := by
    apply originalArray_injective n m
    rw [originalArray_projectComponent, originalArray_smul, map_smul,
      originalArray_smul, originalArray_projectComponent, RingHom.id_apply]

/-- Exactly the original MInput, including all three rational coefficients. -/
def inverseLinear (n m : ℕ) :
    (Index → MixedInput ℂ (n + 1) (m + 1)) →ₗ[ℂ]
      (Index → MixedInput ℂ (n + 1) (m + 1)) :=
  (((n + 1 : ℕ) : ℂ) / (((n + 1 : ℕ) : ℂ) + 1)) •
      componentLinear (n + 1) (m + 1) false true +
    (((m + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) + 1)) •
      componentLinear (n + 1) (m + 1) true false +
    ((((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ)) /
      (((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - 1)) •
      componentLinear (n + 1) (m + 1) false false

theorem inverseLinear_actual (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    inverseLinear n m D = MInput n m D := rfl

def outputLinear (n m : ℕ) :
    (Index → MixedInput ℂ n m) →ₗ[ℂ] (OutputCoordinates n m → ℂ) where
  toFun D s := mixedComponent ℂ n m s.2.1 s.2.2 (D s.1)
  map_add' D E := by
    funext s
    exact (mixedComponent ℂ n m s.2.1 s.2.2).map_add _ _
  map_smul' c D := by
    funext s
    exact (mixedComponent ℂ n m s.2.1 s.2.2).map_smul c _

/-- Source coordinates are already tau(HQ)-K. The composed map is the
ACTUAL M J*, with original input bases and no coordinate rescaling. -/
def spencerLinear (n m : ℕ) :
    (SourceCoordinates n m → ℂ) →ₗ[ℂ] (OutputCoordinates (n + 1) (m + 1) → ℂ) :=
  (outputLinear (n + 1) (m + 1)).comp ((inverseLinear n m).comp
    ((adjointLinear n m).comp ((doubleReadoutLinear n m).comp (sourceInputLinear n m))))

theorem spencerLinear_actual (n m : ℕ) (F : Index → Index → MixedInput ℂ n m)
    (a : Index) (k : Coordinates (n + 1) (m + 1)) :
    spencerLinear n m
        (fun s => mixedComponent ℂ n m s.2.2.1 s.2.2.2 (F s.1 s.2.1)) (a, k) =
      mixedComponent ℂ (n + 1) (m + 1) k.1 k.2
        (MInput n m (JAdjointInput n m (doubleReadoutLinear n m F)) a) := by
  change outputLinear (n + 1) (m + 1)
    (inverseLinear n m (adjointLinear n m (doubleReadoutLinear n m
      (sourceInputLinear n m _)))) (a, k) = _
  rw [sourceInput_components]
  rfl

def spencerWords {σ : Type*} (n m : ℕ)
    (P : SourceCoordinates n m → Expansion σ) :
    OutputCoordinates (n + 1) (m + 1) → Expansion σ := lift (spencerLinear n m) P

theorem evaluate_spencerWords {σ : Type*} (n m : ℕ) (f : σ → ℂ)
    (P : SourceCoordinates n m → Expansion σ) (k : OutputCoordinates (n + 1) (m + 1)) :
    evaluate f (spencerWords n m P k) = spencerLinear n m (fun i => evaluate f (P i)) k :=
  evaluate_lift (spencerLinear n m) f P k

theorem spencerWords_term {σ : Type*} (n m : ℕ)
    (P : SourceCoordinates n m → Expansion σ) (k : OutputCoordinates (n + 1) (m + 1))
    (t : ℂ × List σ) (ht : t ∈ spencerWords n m P k) (hn : t.1 ≠ 0) :
    ∃ i c, (c, t.2) ∈ P i ∧ c ≠ 0 ∧
      t.1 = spencerLinear n m (Pi.single i 1) k * c :=
  lift_term (spencerLinear n m) P k t ht hn

theorem homogeneous_spencerWords {σ : Type*} (n m : ℕ)
    (P : SourceCoordinates n m → Expansion σ) (w : σ → ℕ) (d : ℕ)
    (hP : ∀ i, Homogeneous w d (P i)) (k : OutputCoordinates (n + 1) (m + 1)) :
    Homogeneous w d (spencerWords n m P k) :=
  homogeneous_lift (spencerLinear n m) P w d hP k

end ProjectiveTwistorEinsteinGerms.OrderedSpencerLinear
end
