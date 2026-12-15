module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_raw_frame_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_unmarked_metric_recovery_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_jet
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
Use the unit vertical tangent and its Kodaira jet as in the pointwise
part of S_9_12_unmarked_metric_recovery_v1_v1 (A9e, v001). With the
metric already recovered, the four coordinate corners and the point
(1,1) determine one common scale. The translation argument is adapted
from S_9_12_raw_parent_v1_v1 (A9f, v004). All frame equations are
transported back to the original coordinates.
-/
@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

private lemma d78_pi_sum_single {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℂ) :
    v = ∑ k : α, v k • Pi.single k (1 : ℂ) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma d78_analyticAt_pi {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype α] [DecidableEq α] {f : E → (α → ℂ)} {x : E}
    (hf : ∀ k : α, AnalyticAt ℂ (fun y => f y k) x) :
    AnalyticAt ℂ f x := by
  have hdec : f = fun y => ∑ k : α, f y k • Pi.single k (1 : ℂ) := by
    funext y j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdec]
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (hf k).smul analyticAt_const

private lemma d78_hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {f' : E} {g' : F} {t : ℂ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => (f s, g s)) (f', g') t := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  convert hf.prodMk hg using 1
  ext <;> simp

private lemma d78_atlasCoord_mem_U {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × (Fin 5 → ℂ)} {i : ι} (hi : AtlasInChart O p i) :
    atlasCoord phi p i ∈ U i :=
  (hAt.2.1 i p.1).2 (hAt.2.2.2.2.1 p.1 i hi)

private lemma d78_atlasCoord_overlap {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × (Fin 5 → ℂ)} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private lemma d78_atlasInChart_of_trans {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × (Fin 5 → ℂ)} {j i : ι} (hj : AtlasInChart O p j) (hji : atlasCoord phi p j ∈ O j i) :
    AtlasInChart O p i ∧ phi j i (atlasCoord phi p j) = atlasCoord phi p i :=
  hAt.2.2.2.2.2.2.1 p.1 j i p.2 hj hji

/-- Null vector dual to `nullDir (ab1, ab2) z` under `FixedTangent.metric`. -/
private def d78_nullDual (ab1 ab2 : Bool) (z : ℂ × ℂ) : MPt :=
  FixedTangent.metric.mulVec (nullDir (ab1, ab2) z)

private lemma d78_nullDual_jet_ker (ab1 ab2 : Bool) (z : ℂ × ℂ) (u : MPt)
    (h0 : ∑ p : Index, nullDir (ab1, ab2) z p * u p = 0)
    (h1 : ∀ t : ℂ × ℂ, fderiv ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z t = 0) :
    ∃ c0 : ℂ, u = c0 • d78_nullDual ab1 ab2 z := by
  have hfd1 : ∀ z' : ℂ × ℂ,
      (∑ p : Index, nullDir (ab1, ab2) z' p * u p) =
        u (p1Hat ab1, p1Hat ab2) +
        z'.2 * u (p1Hat ab1, p1Other ab2) +
        z'.1 * u (p1Other ab1, p1Hat ab2) +
        z'.1 * z'.2 * u (p1Other ab1, p1Other ab2) := by
    intro z'
    cases ab1 <;> cases ab2 <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two, nullDir, p1Spinor, p1Hat, p1Other] <;> ring
  have hDeriv1 : u (p1Other ab1, p1Hat ab2) + z.2 * u (p1Other ab1, p1Other ab2) = 0 := by
    have heq : (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) =
        fun z' => u (p1Hat ab1, p1Hat ab2) + z'.2 * u (p1Hat ab1, p1Other ab2) +
          z'.1 * u (p1Other ab1, p1Hat ab2) + z'.1 * z'.2 * u (p1Other ab1, p1Other ab2) :=
      funext hfd1
    have hd : HasDerivAt (fun s : ℂ => ∑ p : Index, nullDir (ab1, ab2) (z.1 + s, z.2) p * u p)
        (u (p1Other ab1, p1Hat ab2) + z.2 * u (p1Other ab1, p1Other ab2)) 0 := by
      simp_rw [hfd1]
      have hlin : (fun s : ℂ => u (p1Hat ab1, p1Hat ab2) + z.2 * u (p1Hat ab1, p1Other ab2) +
            (z.1 + s) * u (p1Other ab1, p1Hat ab2) + (z.1 + s) * z.2 * u (p1Other ab1, p1Other ab2)) =
          fun s => (u (p1Hat ab1, p1Hat ab2) + z.2 * u (p1Hat ab1, p1Other ab2) +
            z.1 * u (p1Other ab1, p1Hat ab2) + z.1 * z.2 * u (p1Other ab1, p1Other ab2)) +
            (u (p1Other ab1, p1Hat ab2) + z.2 * u (p1Other ab1, p1Other ab2)) * s := by
        funext s; ring
      rw [hlin]
      exact (((hasDerivAt_id (0 : ℂ)).const_mul _).const_add _).congr_deriv (mul_one _)
    have hcomp : HasDerivAt (fun s : ℂ => ∑ p : Index, nullDir (ab1, ab2) (z.1 + s, z.2) p * u p)
        (fderiv ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z (1, 0)) 0 := by
      have hdiff : DifferentiableAt ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z := by
        rw [heq]
        exact (((differentiableAt_const _).add (differentiableAt_snd.mul (differentiableAt_const _))).add
          (differentiableAt_fst.mul (differentiableAt_const _))).add
          ((differentiableAt_fst.mul differentiableAt_snd).mul (differentiableAt_const _))
      have hpath : HasDerivAt (fun s : ℂ => (z.1 + s, z.2)) ((1 : ℂ), (0 : ℂ)) 0 :=
        d78_hasDerivAt_prodMk ((hasDerivAt_id (0 : ℂ)).const_add z.1) (hasDerivAt_const 0 z.2)
      have h0eq : (z.1 + (0 : ℂ), z.2) = z := by ext <;> simp
      have hdiff0 : HasFDerivAt (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p)
          (fderiv ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z) (z.1 + 0, z.2) := by
        rw [h0eq]; exact hdiff.hasFDerivAt
      exact hdiff0.comp_hasDerivAt (0 : ℂ) hpath
    have heq0 := hd.unique hcomp
    rw [h1 (1, 0)] at heq0
    exact heq0
  have hDeriv2 : u (p1Hat ab1, p1Other ab2) + z.1 * u (p1Other ab1, p1Other ab2) = 0 := by
    have heq : (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) =
        fun z' => u (p1Hat ab1, p1Hat ab2) + z'.2 * u (p1Hat ab1, p1Other ab2) +
          z'.1 * u (p1Other ab1, p1Hat ab2) + z'.1 * z'.2 * u (p1Other ab1, p1Other ab2) :=
      funext hfd1
    have hd : HasDerivAt (fun s : ℂ => ∑ p : Index, nullDir (ab1, ab2) (z.1, z.2 + s) p * u p)
        (u (p1Hat ab1, p1Other ab2) + z.1 * u (p1Other ab1, p1Other ab2)) 0 := by
      simp_rw [hfd1]
      have hlin : (fun s : ℂ => u (p1Hat ab1, p1Hat ab2) + (z.2 + s) * u (p1Hat ab1, p1Other ab2) +
            z.1 * u (p1Other ab1, p1Hat ab2) + z.1 * (z.2 + s) * u (p1Other ab1, p1Other ab2)) =
          fun s => (u (p1Hat ab1, p1Hat ab2) + z.2 * u (p1Hat ab1, p1Other ab2) +
            z.1 * u (p1Other ab1, p1Hat ab2) + z.1 * z.2 * u (p1Other ab1, p1Other ab2)) +
            (u (p1Hat ab1, p1Other ab2) + z.1 * u (p1Other ab1, p1Other ab2)) * s := by
        funext s; ring
      rw [hlin]
      exact (((hasDerivAt_id (0 : ℂ)).const_mul _).const_add _).congr_deriv (mul_one _)
    have hcomp : HasDerivAt (fun s : ℂ => ∑ p : Index, nullDir (ab1, ab2) (z.1, z.2 + s) p * u p)
        (fderiv ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z (0, 1)) 0 := by
      have hdiff : DifferentiableAt ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z := by
        rw [heq]
        exact (((differentiableAt_const _).add (differentiableAt_snd.mul (differentiableAt_const _))).add
          (differentiableAt_fst.mul (differentiableAt_const _))).add
          ((differentiableAt_fst.mul differentiableAt_snd).mul (differentiableAt_const _))
      have hpath : HasDerivAt (fun s : ℂ => (z.1, z.2 + s)) ((0 : ℂ), (1 : ℂ)) 0 :=
        d78_hasDerivAt_prodMk (hasDerivAt_const 0 z.1) ((hasDerivAt_id (0 : ℂ)).const_add z.2)
      have h0eq : (z.1, z.2 + (0 : ℂ)) = z := by ext <;> simp
      have hdiff0 : HasFDerivAt (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p)
          (fderiv ℂ (fun z' : ℂ × ℂ => ∑ p : Index, nullDir (ab1, ab2) z' p * u p) z) (z.1, z.2 + 0) := by
        rw [h0eq]; exact hdiff.hasFDerivAt
      exact hdiff0.comp_hasDerivAt (0 : ℂ) hpath
    have heq0 := hd.unique hcomp
    rw [h1 (0, 1)] at heq0
    exact heq0
  rw [hfd1 z] at h0
  have hu10 : u (p1Other ab1, p1Hat ab2) = -z.2 * u (p1Other ab1, p1Other ab2) := by
    linear_combination hDeriv1
  have hu01 : u (p1Hat ab1, p1Other ab2) = -z.1 * u (p1Other ab1, p1Other ab2) := by
    linear_combination hDeriv2
  have hu00 : u (p1Hat ab1, p1Hat ab2) = z.1 * z.2 * u (p1Other ab1, p1Other ab2) := by
    linear_combination h0 - z.2 * hDeriv2 - z.1 * hDeriv1
  let sgn : ℂ := (if ab1 then -1 else 1) * (if ab2 then -1 else 1)
  refine ⟨sgn * u (p1Other ab1, p1Other ab2), ?_⟩
  funext ⟨p1, p2⟩
  cases ab1 <;> cases ab2 <;>
    simp only [p1Hat, p1Other, ite_true, ite_false, Bool.false_eq_true] at hu10 hu01 hu00 <;>
    fin_cases p1 <;> fin_cases p2 <;>
    simp only [d78_nullDual, sgn, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower,
      nullDir, p1Spinor, p1Hat, p1Other, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
      ite_true, ite_false, Bool.false_eq_true] <;>
    first
    | (rw [hu00]; ring)
    | (rw [hu01]; ring)
    | (rw [hu10]; ring)
    | ring

/-- A bilinear form whose rows at every decomposable input are multiples
of the corresponding evaluation has a single scale. Only linearity in
the first input and five such rows are used. -/
private lemma fiveRows (G : Matrix Index Index ℂ) (L : MPt ≃ₗ[ℂ] MPt)
    (h : ∀ a b z, ∃ t : ℂ, t ≠ 0 ∧ ∀ u : MPt,
      metricPair G (L (d78_nullDual a b z)) (L u) = t * (nullDir (a,b) z ⬝ᵥ u)) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ r u : MPt,
      metricPair G (L (FixedTangent.metric.mulVec r)) (L u) = t * (r ⬝ᵥ u) := by
  let R (r u : MPt) := metricPair G (L (FixedTangent.metric.mulVec r)) (L u)
  have hc (p : Index) : ∃ t : ℂ, ∀ u : MPt, R (Pi.single p 1) u = t * u p := by
    let a : Bool := p.1 == 1
    let b : Bool := p.2 == 1
    have hd : nullDir (a,b) (0,0) = Pi.single p 1 := by
      rcases p with ⟨j,k⟩
      funext ⟨l,m⟩
      fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases m <;>
        simp [a,b,nullDir,p1Spinor,p1Hat]
    obtain ⟨t, _, ht⟩ := h a b (0,0)
    refine ⟨t, fun u => ?_⟩
    have ht' : R (nullDir (a,b) (0,0)) u = t * (nullDir (a,b) (0,0) ⬝ᵥ u) := ht u
    simpa only [hd, single_dotProduct, one_mul] using ht'
  choose w hw using hc
  have expandR (r u : MPt) : R r u = ∑ p, r p * (w p * u p) := by
    calc
      R r u = R (∑ p, r p • Pi.single p (1 : ℂ)) u :=
        congrArg (fun v => R v u) (d78_pi_sum_single r)
      _ = ∑ p, r p * R (Pi.single p 1) u := by
        simp only [R, ← Matrix.mulVecLin_apply, map_sum, map_smul, metricPair,
          sum_dotProduct, smul_dotProduct, smul_eq_mul]
      _ = _ := by simp only [hw]
  obtain ⟨t, ht, hrow⟩ := h false false (1,1)
  have hall : nullDir (false,false) (1,1) = (1 : MPt) := by
    funext p
    simp [nullDir,p1Spinor]
  have heq (p : Index) : w p = t := by
    have hr : R (nullDir (false,false) (1,1)) (Pi.single p 1) =
        t * (nullDir (false,false) (1,1) ⬝ᵥ Pi.single p 1) := hrow _
    rw [hall, expandR] at hr
    simpa [Pi.single_apply,dotProduct] using hr
  refine ⟨t, ht, fun r u => ?_⟩
  change R r u = _
  rw [expandR, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [heq]; ring

/-- The vector for each ordered ruling is fixed while the other spinor
absorbs the chart-dependent coefficient. The Segre covectors pair with
the vector coordinates via the reference form. -/
private lemma readRulings {ι : Type} {C : CalibratedAffineTuple ι}
    {J : Matrix Index Index ℂ} (s : Bool → Bool → ℂ × ℂ → ι → ℂ)
    (hk : ∀ a b z i, AtlasInChart C.O (C.Q 0 a b z) i → ∀ v : MPt,
      skyKod C.phi C.alpha C.Q 0 (J.mulVec v) a b z i =
        s a b z i * (nullDir (a,b) z ⬝ᵥ FixedTangent.metric.mulVec v)) :
    Thm912RulingsAtV1 C 0 J := by
  have hn (a : Bool) (z : ℂ) : p1Spinor a z ≠ 0 := by
    intro h
    have h' := congrFun h (p1Hat a)
    simp [p1Spinor] at h'
  have code (a b : Bool) (z : ℂ × ℂ) (r t : ℂ) (v : MPt) :
      (r * t) * (nullDir (a,b) z ⬝ᵥ FixedTangent.metric.mulVec v) =
        rayKodModel (r • p1Spinor a z.1) (t • p1Spinor b z.2) v := by
    unfold rayKodModel
    simp only [dotProduct, Matrix.mulVec, nullDir, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [FixedTangent.metric_symmetric q p]
    ring
  constructor
  · intro b z₂
    refine ⟨p1Spinor b z₂, hn _ _, ?_⟩
    intro a z₁ i hi
    refine ⟨s a b (z₁,z₂) i • p1Spinor a z₁, fun v => ?_⟩
    rw [hk a b _ i hi v]
    simpa only [mul_one, one_smul] using code a b (z₁,z₂) (s a b (z₁,z₂) i) 1 v
  · intro a z₁
    refine ⟨p1Spinor a z₁, hn _ _, ?_⟩
    intro b z₂ i hi
    refine ⟨s a b (z₁,z₂) i • p1Spinor b z₂, fun v => ?_⟩
    rw [hk a b _ i hi v]
    simpa only [one_mul, one_smul] using code a b (z₁,z₂) 1 (s a b (z₁,z₂) i) v

private lemma normalizedAtZero
    (hMetric : T_9_12_unmarked_metric_recovery_v1)
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hSegre : T_4_3_sky_segre_frame) (hKodJet : T_4_3_kodaira_jet)
    {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hTor : IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a)
    (hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau) :
    ∃ e : MPt ≃L[ℂ] MPt,
      let J := LinearMap.toMatrix' (e : MPt →L[ℂ] MPt).toLinearMap
      Thm912RulingsAtV1 C 0 J ∧ Thm912PairingInFrameV1 C 0 J FixedTangent.metric := by
  let x := (0 : MPt)
  have hxSkyEv := hInc.2.2.2
  have hxSky : IsSkyAt C.O C.phi C.alpha C.c C.Q x := hxSkyEv.self_of_nhds
  have hxLoc := (hBridge.2.1 ι C hInc hLift).self_of_nhds
  obtain ⟨W_inc, hxW, hWhol⟩ := hInc.2.2.1
  obtain ⟨L, s, hsSec, hsNz, hsKod⟩ := hSegre ι C.O C.phi C.alpha C.c C.Q x hxSky
  -- Helper: at any `(ab1, ab2, z, i)` in chart, extract the unique unit-τ kernel vector `(v, w)` and its `d78_nullDual` scalar
  have hUnitKer : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
      ∃ (v : MPt) (w : ℂ × ℂ) (c0 : ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 ∧
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) = 1 ∧
        c0 ≠ 0 ∧ L.symm v = c0 • d78_nullDual ab1 ab2 z := by
    intro ab1 ab2 z i hi
    obtain ⟨hqAn, htauAn, e, hsrc, heq, hcd, hsymm_cd, _, _, _⟩ := hxLoc ab1 ab2 z i hi
    let q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i
    let tauF : MPt × (ℂ × ℂ) → ℂ := fun y => C.tau y.1 ab1 ab2 y.2 i
    let jA : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) × ℂ := fun y => (q y, tauF y)
    have heq' : ∀ y, e y = jA y := heq
    let vw : MPt × (ℂ × ℂ) := fderiv ℂ e.symm (jA (x, z)) (0, 1)
    have hcomp_id : (jA ∘ e.symm) =ᶠ[𝓝 (jA (x, z))] id := by
      have htgt : jA (x, z) ∈ e.target := by rw [← heq' (x, z)]; exact e.map_source hsrc
      filter_upwards [e.open_target.mem_nhds htgt] with u hu
      show jA (e.symm u) = u
      rw [← heq' (e.symm u)]
      exact e.right_inv hu
    have hdiff_jA : DifferentiableAt ℂ jA (x, z) := by
      have heq_f : jA = fun y => e y := funext fun y => (heq' y).symm
      rw [heq_f]; exact hcd.differentiableAt (by simp)
    have hdiff_symm : DifferentiableAt ℂ e.symm (jA (x, z)) := hsymm_cd.differentiableAt (by simp)
    have hfd_comp : fderiv ℂ jA (x, z) vw = (0, 1) := by
      have h1 : fderiv ℂ (jA ∘ e.symm) (jA (x, z)) (0, 1) = (0, 1) := by
        rw [hcomp_id.fderiv_eq, fderiv_id]; rfl
      have hleft : e.symm (jA (x, z)) = (x, z) := by rw [← heq' (x, z)]; exact e.left_inv hsrc
      have h2 : fderiv ℂ (jA ∘ e.symm) (jA (x, z)) =
          (fderiv ℂ jA (e.symm (jA (x, z)))).comp (fderiv ℂ e.symm (jA (x, z))) :=
        fderiv_comp (jA (x, z)) (by rwa [hleft]) hdiff_symm
      rw [hleft] at h2
      rw [h2] at h1
      exact h1
    have hqDiff : DifferentiableAt ℂ q (x, z) := (d78_analyticAt_pi hqAn).differentiableAt
    have htauDiff : DifferentiableAt ℂ tauF (x, z) := htauAn.differentiableAt
    have hjA_fd : fderiv ℂ jA (x, z) = (fderiv ℂ q (x, z)).prod (fderiv ℂ tauF (x, z)) :=
      (hqDiff.hasFDerivAt.prodMk htauDiff.hasFDerivAt).fderiv
    rw [hjA_fd] at hfd_comp
    have hq0 : fderiv ℂ q (x, z) vw = 0 := congrArg Prod.fst hfd_comp
    have htau1 : fderiv ℂ tauF (x, z) vw = 1 := congrArg Prod.snd hfd_comp
    -- Apply T_4_3_kodaira_jet to `(vw.1, vw.2)`
    have hqcd : ContDiffAt ℂ 2 q (x, z) := (d78_analyticAt_pi hqAn).contDiffAt
    have hmemU : q (x, z) ∈ C.U i := d78_atlasCoord_mem_U hInc.1 hi
    have halphaD : DifferentiableAt ℂ (C.alpha i) (q (x, z)) :=
      (hInc.2.1.2.1 i).differentiableAt ((hInc.1.1 i).mem_nhds hmemU)
    have hLegEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), ∀ w' : ℂ × ℂ,
        C.alpha i (q p) (fderiv ℂ q p (0, w')) = 0 := by
      have hfst : Tendsto Prod.fst (𝓝 (x, z)) (𝓝 x) := continuous_fst.continuousAt.tendsto
      have hInEv : ∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x, z), AtlasInChart C.O (C.Q p.1 ab1 ab2 p.2) i := by
        obtain ⟨j, hNearJ, hDiffJ⟩ := hWhol ab1 ab2 (x, z) ⟨mem_of_mem_nhds hxW, Set.mem_univ z⟩
        have hmemJI : atlasCoord C.phi (C.Q x ab1 ab2 z) j ∈ C.O j i :=
          (d78_atlasCoord_overlap hInc.1 hNearJ.self_of_nhds hi).1
        filter_upwards [hNearJ, hDiffJ.continuousAt.preimage_mem_nhds ((hInc.1.2.1 j i).1.mem_nhds hmemJI)]
          with p hp1 hp2
        exact (d78_atlasInChart_of_trans hInc.1 hp1 hp2).1
      filter_upwards [hfst.eventually hxSkyEv, hInEv, (hqcd.eventually (by simp))] with p hpSky hpIn hpCd
      intro w'
      have hcomp : fderiv ℂ (fun z' => q (p.1, z')) p.2 w' = fderiv ℂ q p (0, w') := by
        have h1 : HasFDerivAt (fun z' : ℂ × ℂ => (p.1, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
        have h2 := (hpCd.differentiableAt (by simp)).hasFDerivAt.comp p.2 h1
        exact congrArg (fun f => f w') h2.fderiv
      rw [← hcomp]
      exact hpSky.2.2.1 ab1 ab2 p.2 i hpIn w'
    have hKJ := hKodJet q (C.alpha i) x z vw.1 vw.2 hqcd halphaD hLegEv hq0
    have hInZ : ∀ᶠ z' : ℂ × ℂ in 𝓝 z, AtlasInChart C.O (C.Q x ab1 ab2 z') i := by
      obtain ⟨j, hNearJ, hDiffJ⟩ := hWhol ab1 ab2 (x, z) ⟨mem_of_mem_nhds hxW, Set.mem_univ z⟩
      have hmemJI : atlasCoord C.phi (C.Q x ab1 ab2 z) j ∈ C.O j i :=
        (d78_atlasCoord_overlap hInc.1 hNearJ.self_of_nhds hi).1
      have hIncl : ContinuousAt (fun z' : ℂ × ℂ => (x, z')) z :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hIncl.tendsto.eventually hNearJ,
        hIncl.tendsto.eventually (hDiffJ.continuousAt.preimage_mem_nhds ((hInc.1.2.1 j i).1.mem_nhds hmemJI))]
        with z' hz1 hz2
      exact (d78_atlasInChart_of_trans hInc.1 hz1 hz2).1
    have hEqKod : (fun z' => C.alpha i (q (x, z')) (fderiv ℂ (fun x' => q (x', z')) x vw.1)) =ᶠ[𝓝 z]
        fun z' => s ab1 ab2 z' i * ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p := by
      filter_upwards [hInZ] with z' hz'
      have hsk := hsKod (L.symm vw.1) ab1 ab2 z' i hz'
      rw [LinearEquiv.apply_symm_apply] at hsk
      exact hsk
    have hs0 : s ab1 ab2 z i ≠ 0 := hsNz ab1 ab2 z i hi
    have hval0 : ∑ p : Index, nullDir (ab1, ab2) z p * L.symm vw.1 p = 0 := by
      have h0' := hKJ.1
      have h0eq : C.alpha i (q (x, z)) (fderiv ℂ (fun x' => q (x', z)) x vw.1) =
          s ab1 ab2 z i * ∑ p : Index, nullDir (ab1, ab2) z p * L.symm vw.1 p := hEqKod.self_of_nhds
      rw [h0eq] at h0'
      exact (mul_eq_zero.mp h0').resolve_left hs0
    have hderiv0 : ∀ t : ℂ × ℂ,
        fderiv ℂ (fun z' => ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p) z t = 0 := by
      intro t
      have hdt := hKJ.2 t
      rw [hEqKod.fderiv_eq] at hdt
      have hsDiff : DifferentiableAt ℂ (fun z' => s ab1 ab2 z' i) z :=
        (hsSec.1 ab1 ab2 i).differentiableAt (by
          obtain ⟨U', hU's, hU'o, hU'm⟩ := mem_nhds_iff.mp hInZ
          exact Filter.mem_of_superset (hU'o.mem_nhds hU'm) hU's)
      have hlinDiff : DifferentiableAt ℂ (fun z' => ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p) z := by
        refine DifferentiableAt.fun_sum fun p _ => DifferentiableAt.mul ?_ (differentiableAt_const _)
        unfold nullDir p1Spinor
        refine DifferentiableAt.mul ?_ ?_
        · by_cases h1 : p.1 = p1Hat ab1
          · simp only [h1, ite_true]; exact differentiableAt_const _
          · simp only [h1, ite_false]; exact differentiableAt_fst
        · by_cases h2 : p.2 = p1Hat ab2
          · simp only [h2, ite_true]; exact differentiableAt_const _
          · simp only [h2, ite_false]; exact differentiableAt_snd
      have hmul : fderiv ℂ (fun z' => s ab1 ab2 z' i * ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p) z =
          s ab1 ab2 z i • fderiv ℂ (fun z' => ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p) z +
          (∑ p : Index, nullDir (ab1, ab2) z p * L.symm vw.1 p) • fderiv ℂ (fun z' => s ab1 ab2 z' i) z :=
        (hsDiff.hasFDerivAt.mul hlinDiff.hasFDerivAt).fderiv
      rw [hmul] at hdt
      change s ab1 ab2 z i * fderiv ℂ (fun z' => ∑ p : Index, nullDir (ab1, ab2) z' p * L.symm vw.1 p) z t +
          (∑ p : Index, nullDir (ab1, ab2) z p * L.symm vw.1 p) * fderiv ℂ (fun z' => s ab1 ab2 z' i) z t = 0 at hdt
      rw [hval0, zero_mul, add_zero] at hdt
      exact (mul_eq_zero.mp hdt).resolve_left hs0
    obtain ⟨c0, hc0eq⟩ := d78_nullDual_jet_ker ab1 ab2 z (L.symm vw.1) hval0 hderiv0
    have hc0ne : c0 ≠ 0 := by
      intro hc0z
      rw [hc0z, zero_smul] at hc0eq
      have hv0 : vw.1 = 0 := by
        have := congrArg L hc0eq
        simpa using this
      have hw0 : vw.2 = 0 := by
        have hq0' : fderiv ℂ (fun z' => q (x, z')) z vw.2 = 0 := by
          have h1 : HasFDerivAt (fun z' : ℂ × ℂ => (x, z')) (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ)) z :=
            (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
          have h2 := hqDiff.hasFDerivAt.comp z h1
          have h3 : fderiv ℂ (fun z' => q (x, z')) z vw.2 = fderiv ℂ q (x, z) (0, vw.2) :=
            congrArg (fun f => f vw.2) h2.fderiv
          have hvw_eq : ((0 : MPt), vw.2) = vw := Prod.ext hv0.symm rfl
          rw [h3, hvw_eq]
          exact hq0
        have hinj := hxSky.2.1.2 ab1 ab2 z i hi
        have h00 : fderiv ℂ (fun z' => q (x, z')) z 0 = 0 := map_zero _
        exact hinj (hq0'.trans h00.symm)
      have hvw0 : vw = 0 := Prod.ext hv0 hw0
      rw [hvw0, map_zero] at htau1
      exact zero_ne_one htau1
    exact ⟨vw.1, vw.2, c0, hq0, htau1, hc0ne, hc0eq⟩
  obtain ⟨g, hg⟩ := (hMetric ι C hInc hTor hLift).1
  have hread := hg.2.self_of_nhds.2.2
  have hrows (a b : Bool) (z : ℂ × ℂ) : ∃ t : ℂ, t ≠ 0 ∧ ∀ u : MPt,
      metricPair (g 0) (L (d78_nullDual a b z)) (L u) = t * (nullDir (a,b) z ⬝ᵥ u) := by
    obtain ⟨i, hNear, _⟩ := hWhol a b (x,z) ⟨mem_of_mem_nhds hxW, mem_univ _⟩
    have hi : AtlasInChart C.O (C.Q x a b z) i := hNear.self_of_nhds
    obtain ⟨v, w, d, hq, ht, hd, hv⟩ := hUnitKer a b z i hi
    refine ⟨s a b z i / d, div_ne_zero (hsNz a b z i hi) hd, fun u => ?_⟩
    have hv' : v = d • L (d78_nullDual a b z) := by
      rw [← map_smul, ← hv, LinearEquiv.apply_symm_apply]
    have h := hread a b z i hi v w hq (L u)
    unfold affineVerticalPairing at h
    change metricPair (g 0) v (L u) =
      fderiv ℂ (fun p : MPt × (ℂ × ℂ) => C.tau p.1 a b p.2 i) (x,z) (v,w) *
        skyKod C.phi C.alpha C.Q x (L u) a b z i at h
    rw [ht, one_mul, hsKod u a b z i hi, hv', metricPair, smul_dotProduct,
      smul_eq_mul, ← metricPair] at h
    apply mul_left_cancel₀ hd
    rw [h, dotProduct]
    field_simp [hd]
  obtain ⟨t, ht, hR⟩ := fiveRows (g 0) L hrows
  let c : ℂ := t⁻¹ ^ ((2 : ℂ)⁻¹)
  have hc : c ^ 2 * t = 1 := by
    rw [show c ^ 2 = t⁻¹ from Complex.cpow_ofNat_inv_pow t⁻¹ 2, inv_mul_cancel₀ ht]
  have hc0 : c ≠ 0 := by
    intro hz
    simp [hz] at hc
  let D : MPt ≃ₗ[ℂ] MPt :=
    { toFun := fun v => c • FixedTangent.metric.mulVec v
      invFun := fun v => c⁻¹ • FixedTangent.metric.mulVec v
      map_add' := fun v u => by rw [Matrix.mulVec_add, smul_add]
      map_smul' := fun r v => by rw [Matrix.mulVec_smul, smul_comm, RingHom.id_apply]
      left_inv := fun v => by
        change c⁻¹ • FixedTangent.metric.mulVec (c • FixedTangent.metric.mulVec v) = v
        rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul,
          Matrix.mulVec_mulVec, FixedTangent.metric_mul_self, Matrix.one_mulVec]
      right_inv := fun v => by
        change c • FixedTangent.metric.mulVec (c⁻¹ • FixedTangent.metric.mulVec v) = v
        rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc0, one_smul,
          Matrix.mulVec_mulVec, FixedTangent.metric_mul_self, Matrix.one_mulVec] }
  let e := (D.trans L).toContinuousLinearEquiv
  let J := LinearMap.toMatrix' (e : MPt →L[ℂ] MPt).toLinearMap
  have hJ (v : MPt) : J.mulVec v = L (c • FixedTangent.metric.mulVec v) :=
    LinearMap.toMatrix'_mulVec (e : MPt →L[ℂ] MPt).toLinearMap v
  refine ⟨e, ?_, ?_⟩
  · apply readRulings (fun a b z i => s a b z i * c)
    intro a b z i hi v
    rw [hJ, hsKod _ a b z i hi]
    change s a b z i * (nullDir (a,b) z ⬝ᵥ c • FixedTangent.metric.mulVec v) = _
    rw [dotProduct_smul, smul_eq_mul, mul_assoc]
  · intro a b z i hi v w hq u
    rw [← hread a b z i hi (J.mulVec v) w hq (J.mulVec u), hJ, hJ, map_smul, map_smul]
    rw [metricPair, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← metricPair, hR]
    change c * (c * (t * metricPair FixedTangent.metric v u)) = _
    rw [← mul_assoc, ← mul_assoc, ← sq, hc, one_mul]

private lemma cal_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma cal_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h12 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h12.1, by rw [← h12.2, h1.2, h2.2]⟩

private lemma cal_atlasInChart_of_same {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} {i : ι} (hSame : AtlasSame O φ p q) (hp : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have h := cal_atlasSame_trans hAt (cal_atlasSame_symm hAt hSame) (⟨hp, rfl⟩ : AtlasSame O φ p (i, atlasCoord φ p i))
  exact ⟨h.1, h.2⟩

private lemma cal_atlasHolAt_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {k i : ι}
    (hk : IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  have hki := cal_atlasInChart_of_same hAt (⟨hk.1.self_of_nhds, rfl⟩ : AtlasSame O φ (g x₀) (k, atlasCoord φ (g x₀) k)) hi
  have hCont : ContinuousAt (fun x => atlasCoord φ (g x) k) x₀ := hk.2.continuousAt
  have hEv : ∀ᶠ x in 𝓝 x₀, AtlasInChart O (g x) k ∧ atlasCoord φ (g x) k ∈ O k i :=
    hk.1.and (hCont.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1))
  refine ⟨hEv.mono fun x hx => (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 hx.1 hx.2).1, ?_⟩
  have hEq : (fun x => atlasCoord φ (g x) i) =ᶠ[𝓝 x₀] fun x => φ k i (atlasCoord φ (g x) k) :=
    hEv.mono fun x hx => (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 hx.1 hx.2).2.symm
  have hComp : DifferentiableAt ℂ (fun x => φ k i (atlasCoord φ (g x) k)) x₀ :=
    (((hAt.2.2.2.1 k i) _ hki.1).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki.1)).comp x₀ hk.2
  exact hComp.congr_of_eventuallyEq hEq

private lemma cal_atlasMap_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {i : ι}
    (hEx : ∃ k, IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  obtain ⟨k, hk⟩ := hEx
  exact cal_atlasHolAt_inChart hAt hk hi

private lemma cal_skyKod_pullback {ι : Type} {U O φ α Q}
    (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {F : MPt → MPt} {x : MPt} {a b : Bool} {z : ℂ × ℂ} {i : ι}
    (hFD : DifferentiableAt ℂ F x)
    (hHol : ∃ k, IsAtlasHolAt O φ (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2) (F x, z) k)
    (hi : AtlasInChart O (Q (F x) a b z) i) (v : MPt) :
    skyKod φ α (fun u => Q (F u)) x v a b z i =
      skyKod φ α Q (F x) (fderiv ℂ F x v) a b z i := by
  have hQAt := cal_atlasMap_inChart hAt hHol hi
  have hFixZ : DifferentiableAt ℂ (fun u : MPt => (u, z)) (F x) := (hasFDerivAt_prodMk_left (F x) z).differentiableAt
  have hQx : DifferentiableAt ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i) (F x) := by
    simpa only [Function.comp_def] using hQAt.2.comp (F x) hFixZ
  unfold skyKod
  have hComp : HasFDerivAt (fun u : MPt => atlasCoord φ (Q (F u) a b z) i)
      ((fderiv ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i) (F x)).comp (fderiv ℂ F x)) x :=
    hQx.hasFDerivAt.comp x hFD.hasFDerivAt
  rw [hComp.fderiv, ContinuousLinearMap.comp_apply]

private lemma withAngles {F : MPt → MPt} {x : MPt} (h : DifferentiableAt ℂ F x)
    (z : ℂ × ℂ) :
    DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2)) (x, z) :=
  (h.comp (x, z) differentiableAt_fst).prodMk differentiableAt_snd

private lemma baseDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : MPt → MPt} {x : MPt} {z : ℂ × ℂ} (hF : DifferentiableAt ℂ F x)
    (f : MPt × (ℂ × ℂ) → E) (hf : DifferentiableAt ℂ f (F x, z))
    (v : MPt) (w : ℂ × ℂ) :
    fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f (F p.1, p.2)) (x, z) (v, w) =
      fderiv ℂ f (F x, z) (fderiv ℂ F x v, w) := by
  have hPair : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
      (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
        (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
    (hF.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  exact congrArg (fun l : MPt × (ℂ × ℂ) →L[ℂ] E => l (v, w))
    (hf.hasFDerivAt.comp (x, z) hPair).fderiv

private lemma translatedFrame
    (hMetric : T_9_12_unmarked_metric_recovery_v1)
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hSegre : T_4_3_sky_segre_frame) (hKodJet : T_4_3_kodaira_jet)
    {κ : Type} {Λ : ℂ} {C₂ : CalibratedAffineTuple κ} {W : Set MPt}
    (hObj₂ : IsCalibratedAffineObject Λ C₂) (ho : IsOpen W)
    (hHol2 : ∀ a b, IsAtlasHolOn C₂.O C₂.phi (W ×ˢ Set.univ)
      (fun p : MPt × (ℂ × ℂ) => C₂.Q p.1 a b p.2))
    (hSky : ∀ x ∈ W, IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x)
    (hLift : ∀ x ∈ W, Thm912LiftAtV1 C₂ x)
    (y : MPt) (hy : y ∈ W) :
    ∃ E : MPt ≃L[ℂ] MPt,
      let J := LinearMap.toMatrix' (E : MPt →L[ℂ] MPt).toLinearMap
      Thm912RulingsAtV1 C₂ y J ∧ Thm912PairingInFrameV1 C₂ y J FixedTangent.metric := by
  let e := ContinuousLinearEquiv.refl ℂ MPt
  let F := fun z => y + e z
  have hFzero : F 0 = y := by simp [F]
  have hF0 : F 0 ∈ W := hFzero.symm ▸ hy
  have hFAn : AnalyticAt ℂ F 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hd : ∀ z, HasFDerivAt F (e : MPt →L[ℂ] MPt) z :=
    fun _ => e.toContinuousLinearMap.hasFDerivAt.const_add y
  have hJacEv : ∀ᶠ z in 𝓝 (0 : MPt), Function.Bijective (fderiv ℂ F z) :=
    Eventually.of_forall fun z => by rw [(hd z).fderiv]; exact e.bijective
  have hF0Sky : ∀ᶠ x in 𝓝 (F 0), IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x :=
    eventually_of_mem (ho.mem_nhds hF0) (fun x hx => hSky x hx)
  have hF0Lift : ∀ᶠ x in 𝓝 (F 0), Thm912LiftAtV1 C₂ x :=
    eventually_of_mem (ho.mem_nhds hF0) (fun x hx => hLift x hx)
  let W_F : Set MPt := {x | AnalyticAt ℂ F x} ∩ F ⁻¹' W
  have hWF_mem : W_F ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem hFAn.eventually_analyticAt
      (hFAn.continuousAt.tendsto.eventually (ho.mem_nhds hF0))
  have hT_F : Tendsto F (𝓝 (0 : MPt)) (𝓝 (F 0)) := hFAn.continuousAt.tendsto
  -- 1. `IsSkyIncidence` for `pb F C₂`
  let Cpb := calibratedAffineBasePullback F C₂
  have hIncPb : IsSkyIncidence Cpb.U Cpb.O Cpb.phi Cpb.alpha Cpb.c Cpb.Q := by
    refine ⟨hObj₂.1.1, hObj₂.1.2.1, ⟨W_F, hWF_mem, fun a b ⟨x, z⟩ ⟨⟨hxAn, hxHol⟩, _⟩ => ?_⟩, ?_⟩
    · obtain ⟨k, hk1, hk2⟩ := hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩
      have hPairD := withAngles (F := F) (x := x) hxAn.differentiableAt z
      refine ⟨k, hPairD.continuousAt.tendsto.eventually hk1, ?_⟩
      exact hk2.comp (x, z) hPairD
    · filter_upwards [hT_F.eventually hF0Sky, hFAn.eventually_analyticAt, hJacEv,
        hT_F.eventually (ho.mem_nhds hF0)] with x hSkyx hxAn hxDet hxHol
      obtain ⟨hFinj, hFsurj⟩ := hxDet
      have hKodEq : ∀ v a b z i, AtlasInChart C₂.O (C₂.Q (F x) a b z) i →
          skyKod C₂.phi C₂.alpha (fun u => C₂.Q (F u)) x v a b z i =
            skyKod C₂.phi C₂.alpha C₂.Q (F x) (fderiv ℂ F x v) a b z i :=
        fun v a b z i hi => cal_skyKod_pullback hObj₂.1.1 hxAn.differentiableAt
          (hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩) hi v
      refine ⟨hSkyx.1, hSkyx.2.1, hSkyx.2.2.1, hSkyx.2.2.2.1, ?_, ?_, ?_⟩
      · intro v hv
        have h0 : fderiv ℂ F x v = 0 := hSkyx.2.2.2.2.1 (fderiv ℂ F x v) fun a b z j hj => by
          rw [← hKodEq v a b z j hj]; exact hv a b z j hj
        exact hFinj (h0.trans (map_zero _).symm)
      · intro s hs
        obtain ⟨v', hv'⟩ := hSkyx.2.2.2.2.2.1 s hs
        obtain ⟨v, hv⟩ := hFsurj v'
        refine ⟨v, fun a b z j hj => ?_⟩
        dsimp only [Cpb, calibratedAffineBasePullback]
        rw [hKodEq v a b z j hj, hv]; exact hv' a b z j hj
      · intro a b z j hj y
        obtain ⟨⟨v', w⟩, hvw⟩ := hSkyx.2.2.2.2.2.2 a b z j hj y
        obtain ⟨v, hv⟩ := hFsurj v'
        refine ⟨(v, w), ?_⟩
        have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩) hj
        have hComp := baseDerivative (z := z) hxAn.differentiableAt _ hQAt.2 v w
        rw [hv] at hComp
        exact hComp.trans hvw
  -- 2. `IsCalibratedAffineSkyLift` for `pb F C₂`
  have hLiftPb : IsCalibratedAffineSkyLift Cpb.O Cpb.phi Cpb.c Cpb.Q Cpb.a Cpb.tau := by
    filter_upwards [hT_F.eventually hF0Lift, hFAn.eventually_analyticAt, hJacEv,
      hT_F.eventually (ho.mem_nhds hF0)] with x hLx hxAn hxDet hxHol
    obtain ⟨hFinj, _⟩ := hxDet
    have hPairD := withAngles (F := F) (x := x) hxAn.differentiableAt
    refine ⟨?_, hLx.2.1, hLx.2.2.1, hLx.2.2.2.1, ?_⟩
    · intro a b z i hi
      exact (hLx.1 a b z i hi).comp (x, z) (hPairD z)
    · intro a b z i hi v w hker hvw
      have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩) hi
      have hCompQ := baseDerivative (z := z) hxAn.differentiableAt _ hQAt.2 v w
      have hCompT := baseDerivative (z := z) hxAn.differentiableAt _ (hLx.1 a b z i hi) v w
      have hvw' : (fderiv ℂ F x v, w) ≠ 0 := fun h0 => hvw (Prod.ext
        (hFinj ((congrArg Prod.fst h0).trans (map_zero _).symm))
        (show w = 0 from congrArg Prod.snd h0))
      exact fun h0 => hLx.2.2.2.2 a b z i hi (fderiv ℂ F x v) w
        (hCompQ.symm.trans hker) hvw' (hCompT.symm.trans h0)
  obtain ⟨E, hr, hp⟩ := normalizedAtZero hMetric hBridge hSegre hKodJet Cpb
    hIncPb hObj₂.2.2.2.1 hLiftPb
  let J := LinearMap.toMatrix' (E : MPt →L[ℂ] MPt).toLinearMap
  have hF (v : MPt) : fderiv ℂ F 0 v = v := by rw [(hd 0).fderiv]; rfl
  have hk (a b : Bool) (z : ℂ × ℂ) (i : κ)
      (hi : AtlasInChart C₂.O (C₂.Q (F 0) a b z) i) (v : MPt) :
      skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v a b z i = skyKod C₂.phi C₂.alpha C₂.Q (F 0) v a b z i := by
    have h := cal_skyKod_pullback (α := C₂.alpha) hObj₂.1.1 (hd 0).differentiableAt
      (hHol2 a b (F 0,z) ⟨hF0, mem_univ _⟩) hi v
    rw [hF] at h
    exact h
  refine ⟨E, ?_⟩
  change Thm912RulingsAtV1 C₂ y J ∧ Thm912PairingInFrameV1 C₂ y J FixedTangent.metric
  rw [← hFzero]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro b z₂
    obtain ⟨pi,hpi,hl⟩ := hr.1 b z₂
    refine ⟨pi,hpi,?_⟩
    intro a z₁ i hi
    obtain ⟨lam,h⟩ := hl a z₁ i hi
    exact ⟨lam, fun v => (hk a b _ i hi (J.mulVec v)).symm.trans (h v)⟩
  · intro a z₁
    obtain ⟨lam,hlam,hp'⟩ := hr.2 a z₁
    refine ⟨lam,hlam,?_⟩
    intro b z₂ i hi
    obtain ⟨pi,h⟩ := hp' b z₂ i hi
    exact ⟨pi, fun v => (hk a b _ i hi (J.mulVec v)).symm.trans (h v)⟩
  · intro a b z i hi v w hker u
    have hq := (cal_atlasMap_inChart hObj₂.1.1
      (hHol2 a b (F 0,z) ⟨hF0, mem_univ _⟩) hi).2
    have hq' := baseDerivative (z := z) (hd 0).differentiableAt _ hq (J.mulVec v) w
    have ht := baseDerivative (z := z) (hd 0).differentiableAt _
      ((hLift _ hF0).1 a b z i hi) (J.mulVec v) w
    rw [hF] at hq' ht
    have h := hp a b z i hi v w (hq'.trans hker) u
    unfold affineVerticalPairing at h ⊢
    exact (congrArg₂ (· * ·) ht (hk a b z i hi (J.mulVec u))).symm.trans h

/-- Apply the pointwise construction away from the mark. At the mark
the original normalization and ordered rulings already use the identity. -/
theorem S_9_12_raw_frame_v1_v1
    (hMetric : T_9_12_unmarked_metric_recovery_v1)
    (hBridge : T_5_7_d78_metric_ricci_bridge_v1)
    (hSegre : T_4_3_sky_segre_frame) (hKodJet : T_4_3_kodaira_jet) :
    T_9_12_raw_frame_v1 := by
  intro ι Λ O hO Z ho hz hc hHol hSky hLift hExt x hx
  let C := opToCalibratedAffine O
  have hC : IsCalibratedAffineObject Λ C := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases h0 : x = 0
  · subst x
    refine ⟨ContinuousLinearEquiv.refl ℂ MPt,
      ⟨ho,hz,hx,hc,hHol,hSky,hLift,hExt,?_,?_⟩, fun _ => rfl⟩
    · have hj : LinearMap.toMatrix'
          ((ContinuousLinearEquiv.refl ℂ MPt : MPt →L[ℂ] MPt).toLinearMap) = 1 :=
        LinearMap.toMatrix'_id
      simp only [Thm912RulingsAtV1, hj, Matrix.one_mulVec]
      exact ⟨hC.2.1, hC.2.2.1⟩
    · have hj : LinearMap.toMatrix'
          ((ContinuousLinearEquiv.refl ℂ MPt : MPt →L[ℂ] MPt).toLinearMap) = 1 :=
        LinearMap.toMatrix'_id
      simp only [Thm912PairingInFrameV1, hj, Matrix.one_mulVec]
      exact hC.2.2.2.2.2.2.2.2.1
  obtain ⟨e, hr, hp⟩ :=
    translatedFrame hMetric hBridge hSegre hKodJet hC ho hHol hSky hLift x hx
  exact ⟨e, ⟨ho,hz,hx,hc,hHol,hSky,hLift,hExt,hr,hp⟩, fun h => (h0 h).elim⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
