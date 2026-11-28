module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQSelectedRecordABCInput
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQPositionTensorReassembly
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalLeadingFinalTypeTransfer
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedNonlinearFinalTypeTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQRankPositionWitnesses

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalPositionListCoefficient OriginalAllTypePositions
open OriginalGeneratorCoefficientSplit OriginalLeadingPositionInput OrderedSpencerLinear
open ActualABCAssembly ABCAtomicMass ActualContractionTensor NativeABCInsertionBound
open NormalizedSpencerCoefficientRecurrence NormalizedQABCInductionBase
open NormalizedQSelectedRecordABCInput

/-- The tensor reassembly uses exactly the existing leading-transfer image. -/
theorem leading_image_actual {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (D : Index → RecordVariable → Expansion RecordVariable) (n m : ℕ)
    (P : Index → Coordinates (n + 1) (m + 1) → Expansion RecordVariable)
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    NormalizedQPositionTensorReassembly.positionImage outer inner v z D (n + 1) (m + 1) P V =
      OriginalLeadingFinalTypeTransfer.positionImage outer inner v z D n m P V := rfl

/-- The two actual recursive-generator definitions have identical bodies;
the positional tensor image is the accepted normalized nonlinear image. -/
theorem recursive_image_actual {a b d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (inner : Fin b → RecordVariable) (v : Fin (a + 1)) (z : Fin d → RecordVariable)
    (r N n m : ℕ) (row : Coordinates (n + 1) (m + 1) → ProjectionRow (r - 1))
    (V : ∀ i, MixedInput ℂ (leftValence (z i)) (rightValence (z i))) :
    NormalizedQPositionTensorReassembly.positionImage outer inner v z
      (fun cd => recursiveGenerator (NormalizedSpencerCore.stage N) cd) (n + 1) (m + 1)
      (fun ab k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) V =
      NormalizedNonlinearFinalTypeTransfer.normalizedImage outer inner v z r N n m row V := rfl

theorem positive_outer_witness {d : ℕ} (z : Fin d → RecordVariable) (j : ℕ)
    (hR : Represented (j + 1)) :
    ∃ B : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 4) j,
      ∀ ab W, orderedCoefficient z (j + 5) (j + 1)
        (fun k => NormalizedSpencerCore.recursiveWord ab (j + 1) (0, k)) W = assemble B W ab := by
  obtain ⟨⟨B, he⟩, _⟩ := hR d z
  refine ⟨B, ?_⟩
  intro ab W
  convert! (congrFun (he W) ab).symm using 1

theorem negative_outer_witness {d : ℕ} (z : Fin d → RecordVariable) (j : ℕ)
    (hR : Represented (j + 1)) :
    ∃ B : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) j (j + 4),
      ∀ ab W, orderedCoefficient z (j + 1) (j + 5)
        (fun k => NormalizedSpencerCore.recursiveWord ab (j + 1) (1, (k.2, k.1))) W =
        assemble B W ab := by
  obtain ⟨_, ⟨B, he⟩⟩ := hR d z
  refine ⟨B, ?_⟩
  intro ab W
  convert! (congrFun (he W) ab).symm using 1

/-- Every actual positive-rank record has the native stripped degrees in
one physical chirality. The scalar and rank-zero cases are not assumed away. -/
theorem selected_native_degrees (x : RecordVariable) (t : ℕ) (c : Fin 2)
    (htype : recordType x = .inr (t, c)) (ht : 0 < t) :
    ∃ negative : Bool, leftValence x = innerLeft t negative + 1 ∧
      rightValence x = innerRight t negative + 1 := by
  rcases x with u | ⟨s, c', q⟩
  · cases htype
  · change Sum.inr (s, c') = Sum.inr (t, c) at htype
    have hs : s = t := congrArg Prod.fst (Sum.inr.inj htype)
    subst s
    fin_cases c'
    · refine ⟨false, ?_, ?_⟩
      · change t + 4 = (t + 3) + 1
        omega
      · change t = (t - 1) + 1
        omega
    · refine ⟨true, ?_, ?_⟩
      · change t = (t - 1) + 1
        omega
      · change t + 4 = (t + 3) + 1
        omega

/-- A leading position obtains its original ABC witness from the actual
predecessor-rank IH, uniformly before all final independent full inputs. -/
theorem exists_positive_leading {a d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (hz : outer v ≠ .inl ()) (z : Fin d → RecordVariable)
    (j : ℕ) (hR : Represented (j + 1)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 5) (j + 1),
      ∀ V, assemble E V = NormalizedQPositionTensorReassembly.positionImage outer
        (fun _ : Fin 1 => raiseRecord (outer v)) v z (fun cd => leadingGenerator cd)
        (j + 5) (j + 1) (fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (0, k)) V := by
  obtain ⟨B, hB⟩ := positive_outer_witness outer j hR
  let P : Index → Coordinates (j + 5) (j + 1) → Expansion RecordVariable :=
    fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (0, k)
  have hB' : ∀ ab W, orderedCoefficient outer (j + 4 + 1) (j + 1) (P ab) W =
      assemble B W ab := by
    intro ab W
    convert! hB ab W using 1
  obtain ⟨E, he, _⟩ := OriginalLeadingFinalTypeTransfer.exists_leading_all_types outer v hz z
    (j + 2) (j + 4) j (Or.inl ⟨by omega, rfl⟩) P B hB'
  refine ⟨E, ?_⟩
  intro V
  convert! he V using 1

theorem exists_negative_leading {a d : ℕ} (outer : Fin (a + 1) → RecordVariable)
    (v : Fin (a + 1)) (hz : outer v ≠ .inl ()) (z : Fin d → RecordVariable)
    (j : ℕ) (hR : Represented (j + 1)) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i)) (j + 1) (j + 5),
      ∀ V, assemble E V = NormalizedQPositionTensorReassembly.positionImage outer
        (fun _ : Fin 1 => raiseRecord (outer v)) v z (fun cd => leadingGenerator cd)
        (j + 1) (j + 5)
        (fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (1, (k.2, k.1))) V := by
  obtain ⟨B, hB⟩ := negative_outer_witness outer j hR
  let P : Index → Coordinates (j + 1) (j + 5) → Expansion RecordVariable :=
    fun ab k => NormalizedSpencerCore.recursiveWord ab (j + 1) (1, (k.2, k.1))
  have hB' : ∀ ab W, orderedCoefficient outer (j + 1) (j + 4 + 1) (P ab) W =
      assemble B W ab := by
    intro ab W
    convert! hB ab W using 1
  obtain ⟨E, he, _⟩ := OriginalLeadingFinalTypeTransfer.exists_leading_all_types outer v hz z
    (j + 2) j (j + 4) (Or.inr ⟨rfl, by omega⟩) P B hB'
  refine ⟨E, ?_⟩
  intro V
  convert! he V using 1

/-- Remove the inner ABC evaluation premise from the actual nonlinear
transfer. A genuinely contributing source derives t<r and t<=N, so the
ordinary strong-rank IH supplies C. The all-input zero branch is retained. -/
theorem exists_nonlinear_from_rank_IH {a b d : ℕ}
    (outer : Fin (a + 1) → RecordVariable) (inner : Fin b → RecordVariable)
    (v : Fin (a + 1)) (z : Fin d → RecordVariable) (r t N : ℕ)
    (outerNegative : Bool) (hN : r - 1 ≤ N)
    (row : Coordinates (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1) →
      ProjectionRow (r - 1))
    (c : Fin 2) (htype : recordType (outer v) = .inr (t, c))
    (IH : ∀ s < r, Represented s)
    (B : Blocks (fun i => leftValence (outer i)) (fun i => rightValence (outer i))
      (outerLeft r outerNegative) (outerRight r outerNegative))
    (hB : ∀ ab W, orderedCoefficient outer (outerLeft r outerNegative + 1)
      (outerRight r outerNegative + 1)
      (fun k => NormalizedSpencerCore.recursiveWord ab (r - 1) (row k)) W = assemble B W ab) :
    ∃ E : Blocks (fun i => leftValence (z i)) (fun i => rightValence (z i))
        (outerLeft r outerNegative + 1) (outerRight r outerNegative + 1),
      ∀ V, assemble E V = NormalizedNonlinearFinalTypeTransfer.normalizedImage outer inner v z
        r N (outerLeft r outerNegative) (outerRight r outerNegative) row V := by
  classical
  rcases NormalizedNativePositionTransfer.zero_or_native_gates outer inner v z r t N
    (outerLeft r outerNegative) (outerRight r outerNegative) hN row c htype with hz | hg
  · refine ⟨0, ?_⟩
    intro V
    have hzero : assemble (0 : Blocks (fun i => leftValence (z i))
        (fun i => rightValence (z i)) (outerLeft r outerNegative + 1)
        (outerRight r outerNegative + 1)) V = 0 := (ABCAssemblyLinear.assembleLinear V).map_zero
    exact hzero.trans (NormalizedNonlinearFinalTypeTransfer.normalizedImage_from_zero
      outer inner v z r N (outerLeft r outerNegative) (outerRight r outerNegative) row V (hz V)).symm
  · obtain ⟨innerNegative, hp, hq⟩ := selected_native_degrees (outer v) t c htype hg.1.1
    obtain ⟨C, hC⟩ := exists_selected_record_stage_ABC inner (outer v) t N
      (innerLeft t innerNegative) (innerRight t innerNegative) c htype hg.1.1 (by omega)
      (IH t (by omega)) hp hq
    obtain ⟨E, he, _, _⟩ := NormalizedNonlinearFinalTypeTransfer.exists_nonlinear_all_final_types
      outer inner v z r t N outerNegative innerNegative hN row c htype hp hq B C hB hC
    exact ⟨E, he⟩

end ProjectiveTwistorEinsteinGerms.NormalizedQRankPositionWitnesses
end
