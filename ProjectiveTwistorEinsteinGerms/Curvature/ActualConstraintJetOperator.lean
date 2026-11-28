module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConstraintJets

/-!
# The actual A.1 vector constraint as a finite two-jet expression

All coefficients are constructed from the same spatial metric, its actual
ordinary partials and the actual Gaussian connection restricted to space.
The independent input has exactly the canonical multiindex slots of degree
at most two.  Both covariant negative connection insertions are retained.
No Cauchy solution, independent connection witness or PDE theorem is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualConstraintJets

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open scoped BigOperators Topology
open Filter

def traceCoefficient (gamma : SpatialField) (x : Point) (k : SpatialIndex) : ℂ :=
  ∑ l, connection3 gamma x l k l

def lowerCoefficient (gamma : SpatialField) (x : Point) (i j k : SpatialIndex) : ℂ :=
  spatialPartial i (fun y => gamma y j k) x -
    ∑ l, connection3 gamma x i j l * gamma x l k

def L0 (gamma : SpatialField) (x : Point) (i j k : SpatialIndex) : ℂ :=
  lowerCoefficient gamma x i j k + lowerCoefficient gamma x j i k -
    (2 / 3 : ℂ) * gamma x i j * traceCoefficient gamma x k

def L1 (gamma : SpatialField) (x : Point) (i j a k : SpatialIndex) : ℂ :=
  (if i = a then 1 else 0) * gamma x j k +
    (if j = a then 1 else 0) * gamma x i k -
      (2 / 3 : ℂ) * gamma x i j * (if k = a then 1 else 0)

def LJet (gamma : SpatialField) (x : Point) (J : FullVectorJet) (i j : SpatialIndex) : ℂ :=
  (∑ k, L0 gamma x i j k * J zeroSlot k) +
    ∑ a, ∑ k, L1 gamma x i j a k * J (firstSlot a) k

def partialLJet (gamma : SpatialField) (x : Point) (J : FullVectorJet)
    (b i j : SpatialIndex) : ℂ :=
  (∑ k : SpatialIndex, (spatialPartial b (fun y => L0 gamma y i j k) x * J zeroSlot k +
      L0 gamma x i j k * J (firstSlot b) k)) +
    (∑ a : SpatialIndex, ∑ k : SpatialIndex,
      (spatialPartial b (fun y => L1 gamma y i j a k) x * J (firstSlot a) k +
        L1 gamma x i j a k * J (secondSlot b a) k))

def OpJet (gamma : SpatialField) (x : Point) (J : FullVectorJet) : SpatialVector := fun i =>
  ∑ a, ∑ b, ∑ c, (gamma x)⁻¹ i a * (gamma x)⁻¹ b c *
    (partialLJet gamma x J b c a -
      (∑ k, connection3 gamma x b c k * LJet gamma x J k a) -
        ∑ k, connection3 gamma x b a k * LJet gamma x J c k)

theorem analyticAt_traceCoefficient (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (k : SpatialIndex) : AnalyticAt ℂ (fun y => traceCoefficient gamma y k) x := by
  unfold traceCoefficient
  apply Finset.analyticAt_fun_sum
  intro l _
  exact analytic_connection3 gamma hgamma hdet l k l

theorem analyticAt_lowerCoefficient (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (i j k : SpatialIndex) : AnalyticAt ℂ (fun y => lowerCoefficient gamma y i j k) x := by
  unfold lowerCoefficient
  apply (analytic_partial (hgamma j k) i).fun_sub
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (analytic_connection3 gamma hgamma hdet i j l).fun_mul (hgamma l k)

theorem analyticAt_L0 (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (i j k : SpatialIndex) : AnalyticAt ℂ (fun y => L0 gamma y i j k) x :=
  ((analyticAt_lowerCoefficient gamma hgamma hdet i j k).fun_add
    (analyticAt_lowerCoefficient gamma hgamma hdet j i k)).fun_sub
      ((analyticAt_const.fun_mul (hgamma i j)).fun_mul
        (analyticAt_traceCoefficient gamma hgamma hdet k))

theorem analyticAt_L1 (gamma : SpatialField) {x : Point}
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (i j a k : SpatialIndex) :
    AnalyticAt ℂ (fun y => L1 gamma y i j a k) x :=
  ((analyticAt_const.fun_mul (hgamma j k)).fun_add
    (analyticAt_const.fun_mul (hgamma i k))).fun_sub
      ((analyticAt_const.fun_mul (hgamma i j)).fun_mul analyticAt_const)

private theorem partial_lowerField (gamma : SpatialField) (X : VectorField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) (i j : SpatialIndex) :
    spatialPartial i (fun y => lowerField gamma X y j) x =
      ∑ k : SpatialIndex, (spatialPartial i (fun y => gamma y j k) x * X x k +
        gamma x j k * spatialPartial i (fun y => X y k) x) := by
  unfold lowerField
  rw [partial_sum (fun k => (hgamma j k).fun_mul (hX k)) i]
  apply Finset.sum_congr rfl
  intro k _
  exact partial_mul (hgamma j k) (hX k) i

private theorem connection_lowerField (gamma : SpatialField) (X : VectorField) (x : Point)
    (i j : SpatialIndex) :
    (∑ l, connection3 gamma x i j l * lowerField gamma X x l) =
      ∑ k, (∑ l, connection3 gamma x i j l * gamma x l k) * X x k := by
  unfold lowerField
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem covariantLower_eq_coefficients (gamma : SpatialField) (X : VectorField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) (i j : SpatialIndex) :
    covariantLower gamma (lowerField gamma X) x i j =
      (∑ k, lowerCoefficient gamma x i j k * X x k) +
        ∑ k, gamma x j k * spatialPartial i (fun y => X y k) x := by
  unfold covariantLower
  rw [partial_lowerField gamma X x hgamma hX, connection_lowerField]
  simp only [lowerCoefficient, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem divergenceUpper_eq_coefficients (gamma : SpatialField) (X : VectorField) (x : Point) :
    divergenceUpper gamma X x =
      (∑ a, spatialPartial a (fun y => X y a) x) +
        ∑ k, traceCoefficient gamma x k * X x k := by
  have hC : (∑ i : SpatialIndex, ∑ k : SpatialIndex, connection3 gamma x i k i * X x k) =
      ∑ k : SpatialIndex, traceCoefficient gamma x k * X x k := by
    unfold traceCoefficient
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  unfold divergenceUpper
  rw [Finset.sum_add_distrib]
  exact congrArg (fun z : ℂ => (∑ a : SpatialIndex, spatialPartial a (fun y => X y a) x) + z) hC

theorem L0_contraction (gamma : SpatialField) (x : Point) (V : SpatialVector) (i j : SpatialIndex) :
    (∑ k, L0 gamma x i j k * V k) =
      (∑ k, lowerCoefficient gamma x i j k * V k) +
        (∑ k, lowerCoefficient gamma x j i k * V k) -
          (2 / 3 : ℂ) * gamma x i j * ∑ k, traceCoefficient gamma x k * V k := by
  simp only [L0, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]

theorem L1_contraction (gamma : SpatialField) (x : Point) (U : SpatialIndex → SpatialVector)
    (i j : SpatialIndex) :
    (∑ a, ∑ k, L1 gamma x i j a k * U a k) =
      (∑ k, gamma x j k * U i k) + (∑ k, gamma x i k * U j k) -
        (2 / 3 : ℂ) * gamma x i j * ∑ a, U a a := by
  have hleft : (∑ a, ∑ k, ((if i = a then 1 else 0) * gamma x j k) * U a k) =
      ∑ k, gamma x j k * U i k := by
    simp [ite_mul]
  have hright : (∑ a, ∑ k, ((if j = a then 1 else 0) * gamma x i k) * U a k) =
      ∑ k, gamma x i k * U j k := by
    simp [ite_mul]
  have htrace : (∑ a, ∑ k,
      ((2 / 3 : ℂ) * gamma x i j * (if k = a then 1 else 0)) * U a k) =
      (2 / 3 : ℂ) * gamma x i j * ∑ a, U a a := by
    simp [mul_ite, ite_mul, Finset.mul_sum]
  simp only [L1, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hleft, hright, htrace]

theorem conformalKilling_eq_coefficients (gamma : SpatialField) (X : VectorField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) (i j : SpatialIndex) :
    conformalKilling gamma X x i j =
      (∑ k, L0 gamma x i j k * X x k) +
        ∑ a, ∑ k, L1 gamma x i j a k * spatialPartial a (fun y => X y k) x := by
  rw [L0_contraction, L1_contraction]
  unfold conformalKilling
  rw [covariantLower_eq_coefficients gamma X x hgamma hX,
    covariantLower_eq_coefficients gamma X x hgamma hX, divergenceUpper_eq_coefficients]
  ring

theorem conformalKilling_eq_LJet (gamma : SpatialField) (X : VectorField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) (i j : SpatialIndex) :
    conformalKilling gamma X x i j = LJet gamma x (jetEval2 X x) i j := by
  unfold LJet
  rw [jetEval2_zero]
  simp_rw [jetEval2_first]
  exact conformalKilling_eq_coefficients gamma X x hgamma hX i j

theorem partial_conformalKilling_eq_partialLJet (gamma : SpatialField) (X : VectorField) (x : Point)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) (b i j : SpatialIndex) :
    spatialPartial b (fun y => conformalKilling gamma X y i j) x =
      partialLJet gamma x (jetEval2 X x) b i j := by
  have h0 (k : SpatialIndex) : AnalyticAt ℂ (fun y => L0 gamma y i j k * X y k) x :=
    (analyticAt_L0 gamma hgamma hdet i j k).fun_mul (hX k)
  have h1 (a k : SpatialIndex) : AnalyticAt ℂ
      (fun y => L1 gamma y i j a k * spatialPartial a (fun z => X z k) y) x :=
    (analyticAt_L1 gamma hgamma i j a k).fun_mul (analytic_partial (hX k) a)
  have hs0 : AnalyticAt ℂ (fun y => ∑ k, L0 gamma y i j k * X y k) x :=
    Finset.analyticAt_fun_sum Finset.univ (fun k _ => h0 k)
  have hs1 (a : SpatialIndex) : AnalyticAt ℂ
      (fun y => ∑ k, L1 gamma y i j a k * spatialPartial a (fun z => X z k) y) x :=
    Finset.analyticAt_fun_sum Finset.univ (fun k _ => h1 a k)
  have hsall : AnalyticAt ℂ
      (fun y => ∑ a, ∑ k, L1 gamma y i j a k * spatialPartial a (fun z => X z k) y) x :=
    Finset.analyticAt_fun_sum Finset.univ (fun a _ => hs1 a)
  have he : (fun y => conformalKilling gamma X y i j) =ᶠ[𝓝 x]
      (fun y => (∑ k, L0 gamma y i j k * X y k) +
        ∑ a, ∑ k, L1 gamma y i j a k * spatialPartial a (fun z => X z k) y) := by
    have hg : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => gamma z i j) y :=
      eventually_all.2 (fun i => eventually_all.2 (fun j => (hgamma i j).eventually_analyticAt))
    have hx : ∀ᶠ y in 𝓝 x, ∀ k, AnalyticAt ℂ (fun z => X z k) y :=
      eventually_all.2 (fun k => (hX k).eventually_analyticAt)
    exact (hg.and hx).mono (fun y hy => conformalKilling_eq_coefficients gamma X y hy.1 hy.2 i j)
  unfold partialLJet
  rw [jetEval2_zero]
  simp_rw [jetEval2_first, jetEval2_second X x hX]
  rw [partial_congr he b, partial_add hs0 hsall b, partial_sum h0 b, partial_sum hs1 b]
  apply congrArg₂ (fun u v : ℂ => u + v)
  · apply Finset.sum_congr rfl
    intro k _
    exact partial_mul (analyticAt_L0 gamma hgamma hdet i j k) (hX k) b
  · apply Finset.sum_congr rfl
    intro a _
    rw [partial_sum (fun k => h1 a k) b]
    apply Finset.sum_congr rfl
    intro k _
    exact partial_mul (analyticAt_L1 gamma hgamma i j a k) (analytic_partial (hX k) a) b

theorem raisedDivL_eq_OpJet (gamma : SpatialField) (X : VectorField) (x : Point)
    (_hsym : ∀ y i j, gamma y i j = gamma y j i)
    (hgamma : ∀ i j, AnalyticAt ℂ (fun y => gamma y i j) x) (hdet : (gamma x).det ≠ 0)
    (hX : ∀ k, AnalyticAt ℂ (fun y => X y k) x) :
    raisedDivL gamma X x = OpJet gamma x (jetEval2 X x) := by
  funext i
  unfold raisedDivL OpJet covariantTwo
  simp_rw [partial_conformalKilling_eq_partialLJet gamma X x hgamma hdet hX,
    conformalKilling_eq_LJet gamma X x hgamma hX]

end ProjectiveTwistorEinsteinGerms.ActualConstraintJets
