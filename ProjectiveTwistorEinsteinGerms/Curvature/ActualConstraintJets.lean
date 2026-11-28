module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConstraintPrincipal
public import ProjectiveTwistorEinsteinGerms.Analysis.OrderedWaveJets

/-!
# Canonical ordinary spatial two-jets for the actual A.1 constraint

The finite slots are exactly the original multiindices of total degree at
most two.  Mixed derivatives occupy one slot, evaluated in increasing
coordinate order.  The normal coordinate is spatial y1 (index zero), not
Gaussian time.  All derivatives and norms are the existing ordinary ones.
This file does not assert a Cauchy solution or analytic PDE existence.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualConstraintJets

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open DirectionalDerivatives OrderedWaveJets
open scoped BigOperators Topology
open Filter

abbrev Full2 := {alpha : SpatialIndex → ℕ // ∑ i, alpha i ≤ 2}

abbrev Full2Finite :=
  {alpha : SpatialIndex → Fin 3 // ∑ i, (alpha i : ℕ) ≤ 2}

def naturalEquiv : Full2Finite ≃ Full2 where
  toFun alpha := ⟨fun i => (alpha.1 i : ℕ), alpha.2⟩
  invFun alpha := ⟨fun i => ⟨alpha.1 i, by
    have hs : alpha.1 0 + alpha.1 1 + alpha.1 2 ≤ 2 := by
      simpa only [Fin.sum_univ_three] using alpha.2
    have h0 : alpha.1 0 < 3 := by omega
    have h1 : alpha.1 1 < 3 := by omega
    have h2 : alpha.1 2 < 3 := by omega
    fin_cases i
    · exact h0
    · exact h1
    · exact h2⟩, alpha.2⟩
  left_inv alpha := by
    apply Subtype.ext
    funext i
    exact Fin.ext rfl
  right_inv alpha := by
    apply Subtype.ext
    rfl

def zeroSlot : Full2Finite := naturalEquiv.symm ⟨fun _ => 0, by simp⟩

def firstSlot (a : SpatialIndex) : Full2Finite :=
  naturalEquiv.symm ⟨fun i => if i = a then 1 else 0, by simp⟩

def secondSlot (a b : SpatialIndex) : Full2Finite :=
  naturalEquiv.symm ⟨fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0), by
    simp [Finset.sum_add_distrib]⟩

def normal2 : Full2Finite := secondSlot 0 0

abbrev NonNormal2 := {alpha : Full2Finite // (alpha.1 0 : ℕ) < 2}
abbrev FullVectorJet := Full2Finite → SpatialVector
abbrev VectorJet := NonNormal2 → SpatialVector
abbrev ScalarJet := NonNormal2 → ℂ

theorem secondSlot_comm (a b : SpatialIndex) : secondSlot a b = secondSlot b a := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  change (if i = a then 1 else 0) + (if i = b then 1 else 0) =
    (if i = b then 1 else 0) + (if i = a then 1 else 0)
  omega

def derivativeWord (alpha : Full2Finite) : List SpatialIndex :=
  List.replicate (alpha.1 0 : ℕ) 0 ++
    List.replicate (alpha.1 1 : ℕ) 1 ++
      List.replicate (alpha.1 2 : ℕ) 2

theorem derivativeWord_length (alpha : Full2Finite) :
    (derivativeWord alpha).length = ∑ i, (alpha.1 i : ℕ) := by
  simp only [derivativeWord, List.length_append, List.length_replicate, Fin.sum_univ_three]

theorem derivativeWord_zero : derivativeWord zeroSlot = [] := rfl

theorem derivativeWord_first (a : SpatialIndex) : derivativeWord (firstSlot a) = [a] := by
  fin_cases a <;> rfl

theorem derivativeWord_second (a b : SpatialIndex) :
    derivativeWord (secondSlot a b) = [min a b, max a b] := by
  fin_cases a <;> fin_cases b <;> rfl

theorem spatialPartial_eq_directional {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (i : SpatialIndex) :
    spatialPartial i f x = directional (Pi.single (chartIndex i.succ) 1) f x := by
  have he (t : ℂ) : x + t • Pi.single (chartIndex i.succ) 1 = shift x (chartIndex i.succ) t := by
    funext j
    by_cases hj : j = chartIndex i.succ
    · subst j
      simp [shift]
    · simp [shift, hj]
  simpa only [he, spatialPartial, chartPartial, coordPartial] using!
    line_deriv_eq_directional hf (Pi.single (chartIndex i.succ) 1)

theorem spatialPartial_commute {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a b : SpatialIndex) :
    spatialPartial a (spatialPartial b f) x = spatialPartial b (spatialPartial a f) x := by
  have ha : spatialPartial a f =ᶠ[𝓝 x]
      directional (Pi.single (chartIndex a.succ) 1) f :=
    hf.eventually_analyticAt.mono (fun _ hy => spatialPartial_eq_directional hy a)
  have hb : spatialPartial b f =ᶠ[𝓝 x]
      directional (Pi.single (chartIndex b.succ) 1) f :=
    hf.eventually_analyticAt.mono (fun _ hy => spatialPartial_eq_directional hy b)
  rw [spatialPartial_eq_directional (analytic_partial hf b) a,
    spatialPartial_eq_directional (analytic_partial hf a) b]
  unfold directional
  rw [hb.fderiv_eq (𝕜 := ℂ), ha.fderiv_eq (𝕜 := ℂ)]
  exact directional_commute hf _ _

def jetEval2 (X : VectorField) (x : Point) (alpha : Full2Finite) : SpatialVector := fun k =>
  orderedPartial ((derivativeWord alpha).map (fun i => chartIndex i.succ)) (fun y => X y k) x

theorem jetEval2_zero (X : VectorField) (x : Point) : jetEval2 X x zeroSlot = X x := by
  funext k
  rfl

theorem jetEval2_first (X : VectorField) (x : Point) (a : SpatialIndex) (k : SpatialIndex) :
    jetEval2 X x (firstSlot a) k = spatialPartial a (fun y => X y k) x := by
  simp only [jetEval2, derivativeWord_first, List.map_cons, List.map_nil, orderedPartial,
    spatialPartial, chartPartial]

theorem jetEval2_second (X : VectorField) (x : Point)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) (a b k : SpatialIndex) :
    jetEval2 X x (secondSlot a b) k =
      spatialPartial a (spatialPartial b (fun y => X y k)) x := by
  simp only [jetEval2, derivativeWord_second, List.map_cons, List.map_nil, orderedPartial]
  by_cases hab : a ≤ b
  · change coordPartial (chartIndex (min a b).succ)
        (coordPartial (chartIndex (max a b).succ) (fun y => X y k)) x =
      coordPartial (chartIndex a.succ) (coordPartial (chartIndex b.succ) (fun y => X y k)) x
    exact congrArg₂ (fun i j : SpatialIndex => coordPartial (chartIndex i.succ)
      (coordPartial (chartIndex j.succ) (fun y => X y k)) x)
      (min_eq_left hab) (max_eq_right hab)
  · have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    simp only [min_eq_right hba, max_eq_left hba]
    exact spatialPartial_commute (hX k) b a

end ProjectiveTwistorEinsteinGerms.ActualConstraintJets
