module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_flat_reference_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_generated_central_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_stage_moving_point_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_residue_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_normalized_scalar_graph_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H0_poly_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_cech_overlap_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter
open scoped Topology

private theorem mfrc_flatScalarReferencePoint_differentiable
    (central : T_5_moser_generated_central_sky_v1) (σ : P1P1Chart) :
    Differentiable ℂ (fun s : MPt × (ℂ × ℂ) => flatScalarReferencePoint σ s.1 s.2) := by
  simp only [flatScalarReferencePoint, central.2.2.2.1]
  apply differentiable_pi.mpr
  intro d
  fin_cases d <;> dsimp <;> fun_prop

private theorem mfrc_flatScalarReferencePoint_overlap {R : ℝ} (hr : 1 < R) (σ τ : P1P1Chart)
    (x : MPt) (u : ℂ × ℂ) (hu : u ∈ p1p1Overlap R σ τ) :
    flatScalarReferencePoint σ x u ∈ k5Overlap σ.swap τ.swap := by
  have pos := inv_pos.mpr (zero_lt_one.trans hr)
  exact ⟨fun h => norm_pos_iff.mp (pos.trans (hu.2.2 h)),
    fun h => norm_pos_iff.mp (pos.trans (hu.1.2 h))⟩

private theorem mfrc_flatScalarReferencePoint_change
    (central : T_5_moser_generated_central_sky_v1) (σ τ : P1P1Chart) (x : MPt) (u : ℂ × ℂ)
    (valid : flatScalarReferencePoint σ x u ∈ k5Overlap σ.swap τ.swap) :
    k5Transition σ.swap τ.swap (flatScalarReferencePoint σ x u) =
      flatScalarReferencePoint τ x (p1p1Coord σ τ u) := by
  obtain ⟨i, j⟩ := σ
  obtain ⟨k, l⟩ := τ
  obtain ⟨h₁, h₀⟩ := valid
  unfold flatScalarReferencePoint
  rw [central.2.2.2.1, central.2.2.2.1]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp_all [flatScalarReferencePoint, k5Jet1, p1p1Coord, p1FactorCoord, k5Transition,
      k5FlipPi, k5FlipKappa, p1Hat, p1Other]
  all_goals repeat' apply And.intro
  all_goals field_simp [*]
  all_goals ring

private theorem mfrc_fourPolynomial (e : ℂ × ℂ → ℂ) (σ : P1P1Chart) (q : ℂ × ℂ) :
    p1p1PolyChart 1 1 (scalarFourCoefficients e) σ q =
      sourceFlatScalar σ.swap (scalarBaseShift e) ![q.1, q.2] := by
  obtain ⟨s, t⟩ := σ
  cases s <;> cases t <;>
    norm_num [p1p1PolyChart, Finset.sum_range_succ, scalarFourCoefficients,
      sourceFlatScalar, scalarBaseShift, generationEvaluation, p1Hat, p1Other]
  all_goals ring

private theorem mfrc_scalarPrimitiveBaseTranslation
    (uniq : T_5_normalized_scalar_graph_uniqueness) (poly : T_p1p1_cech_H0_poly_section)
    (r : ℝ) (hr : 1 < r) (f g : P1P1Chart → ℂ × ℂ → ℂ)
    (hf : IsP1P1Cochain0 r f) (hg : IsP1P1Cochain0 r g)
    (same : ∀ σ τ, ∀ q ∈ p1p1Overlap r σ τ, p1p1CechDelta0 1 1 f σ τ q = p1p1CechDelta0 1 1 g σ τ q) :
    let e := fun q => f (false, false) q - g (false, false) q
    ∀ σ q, q ∈ p1p1ChartDomain r →
      f σ q = g σ q + sourceFlatScalar σ.swap (scalarBaseShift e) ![q.1, q.2] := by
  intro e
  let L := p1p1PolyChart 1 1 (scalarFourCoefficients e)
  have law := poly 1 1 r (scalarFourCoefficients e) hr
  let G := fun σ q => g σ q + L σ q
  have hol : IsP1P1Cochain0 r G := fun σ => (hg σ).add (law.1 σ)
  have glue : ∀ σ τ, ∀ q ∈ p1p1Overlap r σ τ, p1p1CechDelta0 1 1 f σ τ q = p1p1CechDelta0 1 1 G σ τ q := by
    intro σ τ q hq
    rw [same σ τ q hq]
    have zero := law.2 σ τ q hq
    change p1p1Mult 1 1 σ τ q * L τ (p1p1Coord σ τ q) - L σ q = 0 at zero
    simp only [p1p1CechDelta0, p1p1Read, G, mul_add]
    linear_combination -zero
  have mark (a b : Bool) : let q : ℂ × ℂ := ((if a then 1 else 0), (if b then 1 else 0))
      f (false, false) q = G (false, false) q := by
    cases a <;> cases b <;> norm_num [G, L, e, p1p1PolyChart, scalarFourCoefficients, Finset.sum_range_succ]
    all_goals ring
  intro σ q hq
  exact (uniq r hr f G hf hol glue mark σ q hq).trans
    (congrArg (fun v => g σ q + v) (mfrc_fourPolynomial e σ q))

private theorem mfrc_normalizedFiniteScalarFamily_residue_flat
    (scalarRes : T_5_moser_scalar_residue_v1)
    (uniq : T_5_normalized_scalar_graph_uniqueness)
    (poly : T_p1p1_cech_H0_poly_section)
    {N : ℕ} (C : GenerationStage N) (f : FiniteScalarFamily N) (x : MPt) (R : ℝ) (hr : 1 < R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (S : IsNormalizedFiniteScalarFamilyOn C f x R) :
    ∀ i q, q ∈ finiteScalarDirectionDomain R → residue N (f i q) = sourceFlatScalar i x q := by
  let D : GenerationStage N := { C with graph := fun i _ => f i }
  let F := finiteScalarResidue D x
  let G := fun (_ : P1P1Chart) (_ : ℂ × ℂ) => (0 : ℂ)
  have hol : IsP1P1Cochain0 R F := scalarRes.2.2.2.1 D x R (fun σ => S.hol σ.swap)
  have glue := scalarRes.2.2.1 D x R hr flat S.action
  have same (σ τ : P1P1Chart) (p : ℂ × ℂ) (hp : p ∈ p1p1Overlap R σ τ) :
      p1p1CechDelta0 1 1 F σ τ p = p1p1CechDelta0 1 1 G σ τ p := by
    simpa [G, p1p1CechDelta0, p1p1Read] using glue σ τ p hp
  have mark : generationEvaluation (fun q => residue N (f (false, false) q)) = x := by
    rw [← scalarRes.2.2.2.2.2.2.1, S.four]
    exact funext fun o => (residue N).commutes (x o)
  have eta (q : K5Dir) : ![q 0, q 1] = q := by
    funext d
    fin_cases d <;> rfl
  have value : scalarBaseShift (fun p => F (false, false) p - G (false, false) p) = x := by
    simpa only [scalarBaseShift, F, G, sub_zero, finiteScalarResidue, D, Prod.swap, eta] using mark
  have paired := mfrc_scalarPrimitiveBaseTranslation uniq poly R hr F G hol
    (fun _ => differentiableOn_const (0 : ℂ)) same
  intro i q hq
  have mem : (q 0, q 1) ∈ p1p1ChartDomain R := ⟨⟨hq.1, False.elim⟩, ⟨hq.2, False.elim⟩⟩
  have eq := paired i.swap (q 0, q 1) mem
  change F i.swap (q 0, q 1) = G i.swap (q 0, q 1) +
    sourceFlatScalar i.swap.swap (scalarBaseShift (fun p => F (false, false) p - G (false, false) p))
      ![q 0, q 1] at eq
  rw [value] at eq
  simpa only [F, G, finiteScalarResidue, D, Prod.swap_swap, zero_add, eta] using eq

private theorem mfrc_normalizedNativeGraphDomain
    (central : T_5_moser_generated_central_sky_v1)
    (moving : T_5_moser_stage_moving_point_v1)
    (scalarRes : T_5_moser_scalar_residue_v1)
    (fam : T_5_moser_scalar_family_v1)
    (uniq : T_5_normalized_scalar_graph_uniqueness)
    (poly : T_p1p1_cech_H0_poly_section)
    (cover : T_5_cech_overlap_transport)
    (res : T_6_jet_trunc_residue)
    {N : ℕ} (C : GenerationStage N) (f : FiniteScalarFamily N) (x : MPt) (R : ℝ) (big : 1 < R)
    (flat : ∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z)
    (s : IsNormalizedFiniteScalarFamilyOn C f x R) (σ τ : P1P1Chart) (u : ℂ × ℂ) (hu : u ∈ p1p1Overlap R σ τ) :
    let z := finiteTrialScalarGraph (finiteTrialScalarOfLower f) σ.swap (0, trialDirection u)
    z = flatScalarReferencePoint σ x u ∧ z ∈ C.overlap σ.swap τ.swap ∧
      z ∈ k5Overlap σ.swap τ.swap ∧ k5Transition σ.swap τ.swap z ∈ C.overlap τ.swap σ.swap := by
  intro z
  have centralFlat := mfrc_normalizedFiniteScalarFamily_residue_flat scalarRes uniq poly C f x R big flat s
  have ref (a b : P1P1Chart) (p : ℂ × ℂ) (h : p ∈ p1p1Overlap R a b) :
      finiteTrialScalarGraph (finiteTrialScalarOfLower f) a.swap (0, trialDirection p) =
        flatScalarReferencePoint a x p := by
    let q := trialDirection p
    have hq : q ∈ finiteScalarDirectionDomain R := fam.2.2.1 h
    have eqg : (fun v => jetLift N (f a.swap v) 0) =ᶠ[𝓝 q] sourceFlatScalar a.swap x := by
      filter_upwards [(scalarRes.1 R).mem_nhds hq] with v hv
      exact (moving.1 N _).trans (centralFlat a.swap v hv)
    change k5Jet1 (fun v => jetLift N (f a.swap v) 0) q = k5Jet1 (sourceFlatScalar a.swap x) q
    simp only [k5Jet1, eqg.self_of_nhds, eqg.fderiv_eq (𝕜 := ℂ)]
  have kept (a b : P1P1Chart) (p : ℂ × ℂ) (h : p ∈ p1p1Overlap R a b) :
      finiteTrialScalarGraph (finiteTrialScalarOfLower f) a.swap (0, trialDirection p) ∈ C.overlap a.swap b.swap := by
    have center : stagePointJetBody N (finiteScalarFamilyGraphPoint (f a.swap) p) =
        finiteTrialScalarGraph (finiteTrialScalarOfLower f) a.swap (0, trialDirection p) := funext fun d => res N _
    exact center ▸ (s.action a b p h).1
  have diag : u ∈ p1p1Overlap R σ σ := ⟨⟨hu.1.1, fun h => (h rfl).elim⟩, ⟨hu.2.1, fun h => (h rfl).elim⟩⟩
  have back := (cover R σ τ σ u big hu diag).1
  have reg := mfrc_flatScalarReferencePoint_overlap big σ τ x u hu
  have eq : z = flatScalarReferencePoint σ x u := ref σ τ u hu
  refine ⟨eq, kept σ τ u hu, eq.symm ▸ reg, ?_⟩
  rw [show z = flatScalarReferencePoint σ x u from ref σ τ u hu,
    mfrc_flatScalarReferencePoint_change central σ τ x u reg]
  exact ref τ σ _ back ▸ kept τ σ _ back

theorem S_5_moser_flat_reference_cover_v1_v1
    (central : T_5_moser_generated_central_sky_v1)
    (moving : T_5_moser_stage_moving_point_v1)
    (scalarRes : T_5_moser_scalar_residue_v1)
    (fam : T_5_moser_scalar_family_v1)
    (uniq : T_5_normalized_scalar_graph_uniqueness)
    (poly : T_p1p1_cech_H0_poly_section)
    (cover : T_5_cech_overlap_transport)
    (res : T_6_jet_trunc_residue) :
    T_5_moser_flat_reference_cover_v1 :=
  ⟨mfrc_flatScalarReferencePoint_differentiable central,
    mfrc_flatScalarReferencePoint_overlap,
    mfrc_flatScalarReferencePoint_change central,
    mfrc_scalarPrimitiveBaseTranslation uniq poly,
    mfrc_normalizedFiniteScalarFamily_residue_flat scalarRes uniq poly,
    mfrc_normalizedNativeGraphDomain central moving scalarRes fam uniq poly cover res⟩

end ProjectiveTwistorEinsteinGerms.Cards
