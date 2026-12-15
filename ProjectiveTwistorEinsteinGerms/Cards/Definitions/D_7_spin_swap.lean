module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ

/-!
# Chirality (spin-factor) swap on `Index`, `Point`, metrics, and frames (Lemma 7.2, PB-3)

Defines the canonical involutive interchange `(A, A') ↦ (A', A)` of the unprimed and primed
spinor factors `S ↔ S'` on tangent coordinates, metric fields, and tangent frame fields.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Interchange of unprimed and primed spinor indices `(A, A') ↦ (A', A)`. -/
def spinSwapIdx (i : Index) : Index := (i.2, i.1)

/-- `spinSwapIdx` as an involutive equivalence on `Index`. -/
def spinSwapEquiv : Index ≃ Index where
  toFun := spinSwapIdx
  invFun := spinSwapIdx
  left_inv i := by rcases i with ⟨A, A'⟩; rfl
  right_inv i := by rcases i with ⟨A, A'⟩; rfl

/-- Chirality swap on marked tangent coordinates `x^{AA'} ↦ x^{A'A}`. -/
def spinSwapPoint (x : Point) : Point := fun i => x (spinSwapIdx i)

/-- Chirality swap on a `4 × 4` spin-indexed matrix `M_{(A,A'),(B,B')} ↦ M_{(A',A),(B',B)}`. -/
def spinSwapMatrix (M : Matrix Index Index ℂ) : Matrix Index Index ℂ :=
  fun i j => M (spinSwapIdx i) (spinSwapIdx j)

/-- Chirality-swapped metric field `(spinSwapMetric h)(x)_{(A,A')(B,B')} = h(swap x)_{(A',A)(B',B)}`. -/
def spinSwapMetric (h : MetricField) : MetricField :=
  fun x => spinSwapMatrix (h (spinSwapPoint x))

/-- Chirality-swapped tangent frame field. -/
def spinSwapFrame (E : Point → Matrix Index Index ℂ) : Point → Matrix Index Index ℂ :=
  fun x => spinSwapMatrix (E (spinSwapPoint x))

end ProjectiveTwistorEinsteinGerms.Cards
