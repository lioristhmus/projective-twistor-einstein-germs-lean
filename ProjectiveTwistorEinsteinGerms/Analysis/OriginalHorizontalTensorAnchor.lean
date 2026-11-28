module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalEinstein

/-!
# ALL original evaluated tensor anchors, including every derivative slot

The original polynomial completion is only reindexed into the existing ordered
slot type. There is no averaging, factorial change, finite rank restriction or
additional next-tensor witness.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalTensorAnchor

open FixedTangent PlaneWaves FiniteCurvature HighestCurvature CoordinateFields
open ActualGroupedAnalyticRecordSpace OriginalNativeCartanChart OriginalNativeCartanForms
open OriginalHorizontalCartanSlice OriginalHorizontalCartanPullback OriginalHorizontalCurvature
open OriginalFlowPolynomialEvaluation OriginalFiniteWords OriginalFiniteWordCancellation
open OriginalRecordPointHorizontal OriginalRecordVertical OriginalActualDataJacobiR1
open OriginalHorizontalFrameEinstein FormalFiniteCovariantTensor DirectionalDerivatives
open scoped BigOperators Topology

abbrev Slots := CoordinateCovariantJets.Slots

def pack {r : ℕ} (J : PolynomialJet r) (v : Slots r → Index) : RecordPolynomial :=
  J (fun i => v (.inl i)) (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))

def polynomialTensor (r : ℕ) : (Slots r → Index) → RecordPolynomial :=
  pack (polynomialCandidate r)

def evaluateTensor (t : ℝ) (X : Record t) (r : ℕ) : (Slots r → Index) → ℂ :=
  fun v => evaluation t X (polynomialTensor r v)

theorem four_eta (q : Fin 4 → Index) : ![q 0,q 1,q 2,q 3] = q := by
  funext k
  fin_cases k <;> rfl

theorem pack_update_inl {r : ℕ} (J : PolynomialJet r) (v : Slots r → Index)
    (k : Fin r) (e : Index) :
    pack J (Function.update v (.inl k) e) =
      J (Function.update (fun i => v (.inl i)) k e)
        (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) := by
  have hd : (fun i => Function.update v (.inl k) e (.inl i)) =
      Function.update (fun i => v (.inl i)) k e := by
    funext i
    simp only [Function.update_apply, Sum.inl.injEq]
  simp only [pack, hd, Function.update_of_ne Sum.inr_ne_inl]

theorem pack_update_inr {r : ℕ} (J : PolynomialJet r) (v : Slots r → Index)
    (k : Fin 4) (e : Index) :
    pack J (Function.update v (.inr k) e) = J (fun i => v (.inl i))
      (Function.update (fun j => v (.inr j)) k e 0)
      (Function.update (fun j => v (.inr j)) k e 1)
      (Function.update (fun j => v (.inr j)) k e 2)
      (Function.update (fun j => v (.inr j)) k e 3) := by
  have hd : (fun i => Function.update v (.inr k) e (.inl i)) = fun i => v (.inl i) := by
    funext i
    exact Function.update_of_ne Sum.inl_ne_inr e v
  have hc (j : Fin 4) : Function.update v (.inr k) e (.inr j) =
      Function.update (fun j => v (.inr j)) k e j := by
    simp only [Function.update_apply, Sum.inr.injEq]
  simp only [pack, hd, hc]

theorem evaluate_positive (t : ℝ) (X : Record t) (B : Point →ₗ[ℂ] Point)
    (r : ℕ) (J : PolynomialJet r) (v : Slots r → Index) :
    evaluation t X (pack (positiveJetAction B r J) v) =
      connectionAction (fun i p => B (Pi.single i (1 : ℂ)) p)
        (fun w => evaluation t X (pack J w)) v := by
  unfold connectionAction
  rw [Fintype.sum_sum_type]
  simp_rw [pack_update_inl, pack_update_inr]
  simp only [pack, positiveJetAction, four_eta (fun j => v (.inr j)),
    map_add, map_sum, map_mul, evaluation_C]

theorem evaluate_horizontal (t : ℝ) (X : Record t) (a : Point)
    (r : ℕ) (v : Slots r → Index) :
    evaluation t X (HPoint a (polynomialTensor r v)) =
      ∑ i : Index, a i * evaluateTensor t X (r + 1) (FormalOrderedTensorSlots.cons i v) := by
  have hh := (OriginalPaperLieDerivations.horizontal_law a).2.2.2 r
    (fun i => v (.inl i)) (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  change evaluation t X (HPoint a
    (polynomialCandidate r (fun i => v (.inl i)) (v (.inr 0)) (v (.inr 1))
      (v (.inr 2)) (v (.inr 3)))) = _
  rw [hh]
  simp only [prePoint, map_sum, map_smul, smul_eq_mul]
  rfl

variable {A R M : ℝ} {X₀ : Record R}

def originalTensor (C : Chart A R M (fun i : Fin 10 => i) X₀) (r : ℕ) :
    CoordinateCovariantJets.Field r := fun x =>
  evaluateTensor (outputRadius C.plan) (sliceRecord C x) r

theorem originalTensor_analytic (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (r : ℕ) (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y => originalTensor C r y v) x :=
  evaluation_analyticAt (outputRadius C.plan) (sliceRecord C) x
    (analyticAt_sliceRecord C x hx) (polynomialTensor r v)

theorem omega_etaSkewFrame (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x u : Point) : OriginalPaperLieDerivations.EtaSkewFrame
      (Matrix.toLin' (sliceOmegaMatrix C x u)) := by
  intro i j
  simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  simpa only [mul_comm] using (sliceOmegaMatrix_etaSkew C x u i j)

/-- The actual derivative is next-rank horizontal insertion PLUS the positive
omega action on every old slot. The coframe derivative cancels that action. -/
theorem originalTensor_anchor (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (r : ℕ) (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (a : Index) (v : Slots r → Index) :
    coordPartial a (fun y => originalTensor C r y v) x =
      (∑ i : Index, thetaField C x i a *
        originalTensor C (r + 1) x (FormalOrderedTensorSlots.cons i v)) +
      connectionAction (fun i p => omegaField C a x p i) (originalTensor C r x) v := by
  let e := evaluation (outputRadius C.plan) (sliceRecord C x)
  let B := Matrix.toLin' (sliceOmegaMatrix C x (Pi.single a (1 : ℂ)))
  have hv := congrArg (fun J : PolynomialJet r => pack J v)
    ((OriginalPaperLieDerivations.vertical_law B
      (omega_etaSkewFrame C x (Pi.single a (1 : ℂ)))).2 r)
  calc
    _ = directional (Pi.single a (1 : ℂ))
        (fun y => evaluation (outputRadius C.plan) (sliceRecord C y) (polynomialTensor r v)) x :=
      ActualSpinTaylor.coordPartial_eq_fderiv _ x (originalTensor_analytic C r x hx v).differentiableAt a
    _ = e (actualrho (sliceTheta C x (Pi.single a (1 : ℂ)),
        sliceOmegaMatrix C x (Pi.single a (1 : ℂ))) (polynomialTensor r v)) :=
      slice_anchor C x hx (Pi.single a (1 : ℂ)) (polynomialTensor r v)
    _ = _ := by
      change e (HPoint (sliceTheta C x (Pi.single a (1 : ℂ))) (polynomialTensor r v) +
        VRecord B (polynomialTensor r v)) = _
      rw [map_add, evaluate_horizontal]
      apply congrArg₂ (fun z w : ℂ => z + w)
      · rfl
      · have he := (congrArg e hv).trans
          (evaluate_positive (outputRadius C.plan) (sliceRecord C x) B r (polynomialCandidate r) v)
        simpa only [B, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply] using! he

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalTensorAnchor
