module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualIndependentWeightedCoefficient
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordDerivativeMajorantSum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualCoefficientDifferenceSums

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualGroupedWeightedCoefficient
open ActualIndependentWeightedCoefficient ActualRecordDerivativeMajorantSum
open scoped BigOperators

/-- Original ordered telescoping profile:one X-Y slot,with X before it
and Y after it. No pointwise maximum of input masses is introduced. -/
def variationProfile {d : ℕ} (R : ℝ) (X Y : Record R) (i k : Fin d) : Record R :=
  if k < i then X else if k = i then X-Y else Y

theorem variationProfile_self {d : ℕ} (R : ℝ) (X Y : Record R) (i : Fin d) :
    variationProfile R X Y i i = X-Y := by simp [variationProfile]

theorem variationProfile_other_bound {d : ℕ} (R : ℝ) (X Y : Record R) (M : ℝ)
    (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) (i k : Fin d) (hk : k ≠ i) :
    ‖variationProfile R X Y i k‖ ≤ M := by
  by_cases hki : k < i
  · simpa only [variationProfile,ite_eq_left hki] using hX
  · simpa only [variationProfile,ite_eq_right hki,ite_eq_right hk] using hY

theorem toFamily_sub_apply (R : ℝ) (X Y : Record R) (j : ℕ) :
    toFamily R (X-Y) j = toFamily R X j - toFamily R Y j := by
  change (fiberEquiv j).symm ((weight R j : ℂ)⁻¹ • (encoded R X j - encoded R Y j)) =
    (fiberEquiv j).symm ((weight R j : ℂ)⁻¹ • encoded R X j) -
      (fiberEquiv j).symm ((weight R j : ℂ)⁻¹ • encoded R Y j)
  rw [smul_sub,map_sub]

theorem variationProfile_decode {d : ℕ} (R : ℝ) (X Y : Record R) (i k : Fin d) (j : ℕ) :
    toFamily R (variationProfile R X Y i k) j =
      if k < i then toFamily R X j else if k = i then toFamily R X j - toFamily R Y j else toFamily R Y j := by
  by_cases hki : k < i
  · simp only [variationProfile,ite_eq_left hki]
  · simp only [variationProfile,ite_eq_right hki]
    by_cases hk : k = i
    · simp only [ite_eq_left hk,toFamily_sub_apply]
    · simp only [ite_eq_right hk]

/-- Exact telescoping identity for the SAME original independent coefficient. -/
theorem coefficient_telescope {d : ℕ} (R : ℝ) (j : Fin d → ℕ) (r : ℕ)
    (a : EuclideanSpace ℂ Index) (X Y : Record R) :
    groupedCoefficient j r a (fun k => toFamily R X (j k)) -
      groupedCoefficient j r a (fun k => toFamily R Y (j k)) =
        ∑ i, groupedCoefficient j r a (fun k => toFamily R (variationProfile R X Y i k) (j k)) := by
  classical
  let U : (k : Fin d) → GroupedInput (j k) := fun k => toFamily R X (j k)
  let V : (k : Fin d) → GroupedInput (j k) := fun k => toFamily R Y (j k)
  let w (m : ℕ) (k : Fin d) : GroupedInput (j k) := if k.val < m then U k else V k
  have hstep (i : Fin d) :
      groupedCoefficient j r a (fun k => toFamily R (variationProfile R X Y i k) (j k)) =
        groupedCoefficient j r a (w (i.val+1)) - groupedCoefficient j r a (w i.val) := by
    have hafter : Function.update (w i.val) i (U i) = w (i.val+1) := by
      funext k
      by_cases hki : k = i
      · subst k
        simp [w]
      · rw [Function.update_of_ne hki]
        have hval : k.val ≠ i.val := fun h => hki (Fin.ext h)
        have hcmp : k.val < i.val+1 ↔ k.val < i.val := by omega
        simp only [w,hcmp]
    have hbefore : Function.update (w i.val) i (V i) = w i.val := by
      funext k
      by_cases hki : k = i
      · subst k
        simp [w]
      · rw [Function.update_of_ne hki]
    have hdelta : Function.update (w i.val) i (U i-V i) =
        (fun k => toFamily R (variationProfile R X Y i k) (j k)) := by
      funext k
      rw [variationProfile_decode]
      by_cases hki : k = i
      · subst k
        simp [w,U,V]
      · rw [Function.update_of_ne hki]
        simp only [w,U,V,ite_eq_right hki,Fin.lt_def]
    have hcancel : U i-V i+V i = U i := sub_add_cancel (U i) (V i)
    have hc := congrArg (fun z : GroupedInput (j i) =>
      groupedCoefficient j r a (Function.update (w i.val) i z)) hcancel
    have hadd := (groupedCoefficient j r a).map_update_add (w i.val) i (U i-V i) (V i)
    have hadd' := hc.symm.trans hadd
    rw [hafter,hdelta,hbefore] at hadd'
    exact eq_sub_of_add_eq
      (a := groupedCoefficient j r a (fun k => toFamily R (variationProfile R X Y i k) (j k)))
      (b := groupedCoefficient j r a (w (i.val+1)))
      (c := groupedCoefficient j r a (w i.val)) hadd'.symm
  have hwd : w d = U := by
    funext k
    simp only [w,ite_eq_left k.isLt]
  have hw0 : w 0 = V := by
    funext k
    simp [w]
  change groupedCoefficient j r a U - groupedCoefficient j r a V = _
  calc
    _ = groupedCoefficient j r a (w d) - groupedCoefficient j r a (w 0) := by rw [hwd,hw0]
    _ = ∑ i : Fin d, (groupedCoefficient j r a (w (i.val+1)) - groupedCoefficient j r a (w i.val)) := by
      let g : ℕ → GroupedInput r := fun m => groupedCoefficient j r a (w m)
      calc
        g d-g 0 = ∑ m ∈ Finset.range d, (g (m+1)-g m) :=
          (Finset.sum_range_sub g d).symm
        _ = ∑ i : Fin d, (g (i.val+1)-g i.val) :=
          Finset.sum_range (n := d) (fun m => g (m+1)-g m)
    _ = _ := Finset.sum_congr rfl (fun i _ => (hstep i).symm)

theorem weighted_coefficient_difference_le {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (j : Fin d → ℕ)
    (r : ℕ) (a : EuclideanSpace ℂ Index) (X Y : Record R) :
    weight s r * groupedNorm r
      (groupedCoefficient j r a (fun k => toFamily R X (j k)) -
        groupedCoefficient j r a (fun k => toFamily R Y (j k))) ≤
      ∑ i, weight s r * groupedNorm r
        (groupedCoefficient j r a (fun k => toFamily R (variationProfile R X Y i k) (j k))) := by
  classical
  rw [coefficient_telescope]
  unfold groupedNorm
  rw [map_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_nonneg s hs r)

def differenceMass {d : ℕ} (s R : ℝ) (X Y : Record R) (a : EuclideanSpace ℂ Index)
    (j : Fin d → ℕ) : ℝ :=
  weight s (independentPredecessor j+1) * groupedNorm (independentPredecessor j+1)
    (groupedCoefficient j (independentPredecessor j+1) a (fun k => toFamily R X (j k)) -
      groupedCoefficient j (independentPredecessor j+1) a (fun k => toFamily R Y (j k)))

theorem differenceMass_nonneg {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (X Y : Record R)
    (a : EuclideanSpace ℂ Index) (j : Fin d → ℕ) : 0 ≤ differenceMass s R X Y a j :=
  mul_nonneg (weight_nonneg s hs _) (groupedNorm_nonneg _ _)

theorem differenceMass_le_variations {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (X Y : Record R)
    (a : EuclideanSpace ℂ Index) (j : Fin d → ℕ) :
    differenceMass s R X Y a j ≤
      ∑ i, independentCoefficientMass s R (variationProfile R X Y i) a j := by
  exact weighted_coefficient_difference_le s R hs j (independentPredecessor j+1) a X Y

/-- Absolute sum of ACTUAL original coefficient differences at degree d,
with the original derivative-degree majorant and no changed theta domain. -/
theorem differenceMass_sum (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (d : ℕ) (hd : 2 ≤ d) (X Y : Record R) (M : ℝ) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M)
    (a : EuclideanSpace ℂ Index) :
    Summable (differenceMass (d := d) s R X Y a) ∧
      ∑' j, differenceMass (d := d) s R X Y a j ≤
        derivativeCost groupedA groupedB s R M (d-2) * ‖a‖ * ‖X-Y‖ := by
  classical
  have hp (i : Fin d) := actual_one_slot_coefficient_sum s R hs hR hsR
    (variationProfile R X Y i) hd i M
      (variationProfile_other_bound R X Y M hX hY i) a
  have hsum := hasSum_sum (fun i (_hi : i ∈ (Finset.univ : Finset (Fin d))) => (hp i).1.hasSum)
  have hn := Summable.of_nonneg_of_le (differenceMass_nonneg s R hs X Y a)
    (differenceMass_le_variations s R hs X Y a) hsum.summable
  refine ⟨hn,?_⟩
  calc
    _ ≤ ∑' j, ∑ i : Fin d, independentCoefficientMass s R (variationProfile R X Y i) a j :=
      hn.tsum_le_tsum (differenceMass_le_variations s R hs X Y a) hsum.summable
    _ = ∑ i : Fin d, ∑' j, independentCoefficientMass s R (variationProfile R X Y i) a j := hsum.tsum_eq
    _ ≤ ∑ _i : Fin d, rankConstant s d * ((d : ℝ)*(2+(s/R)/(1-s/R))*(‖X-Y‖*M^(d-1))) * ‖a‖ :=
      Finset.sum_le_sum (fun i _ => by simpa only [variationProfile_self] using (hp i).2)
    _ = derivativeCost groupedA groupedB s R M (d-2) * ‖a‖ * ‖X-Y‖ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold derivativeCost rankConstant
      rw [Nat.sub_add_cancel hd,show d-2+1=d-1 by omega]
      ring

end ProjectiveTwistorEinsteinGerms.ActualCoefficientDifferenceSums
end
