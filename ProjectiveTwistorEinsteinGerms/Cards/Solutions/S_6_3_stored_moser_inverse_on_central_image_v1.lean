module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_moser_inverse_on_central_image
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_sky_analytic_inverse_2
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter

open scoped Topology

section FixedFlat

open FixedTangent PlaneWaves CoordinateFields

/-! Auxiliary results for the fixed flat presentation. -/

private theorem fixedFlat_inverseCharts (z : P9Pt) :
    generationFlatFromPhysical (generationFlatToPhysical z) = z ∧
    generationFlatToPhysical (generationFlatFromPhysical z) = z := by
  constructor <;> funext q <;> fin_cases q <;>
    simp [generationFlatFromPhysical, generationFlatToPhysical]

private theorem fixedFlat_forwardAnalytic (z : P9Pt) : AnalyticAt ℂ generationFlatToPhysical z := by
  have proj (i : Fin 5) : AnalyticAt ℂ (fun y : P9Pt => y i) z :=
    (ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (proj 3).fun_neg
  · exact proj 1
  · exact (proj 0).fun_add ((proj 4).fun_mul (proj 3))
  · exact (proj 2).fun_neg
  · exact (proj 4).fun_neg

private theorem fixedFlat_inverseAnalytic (z : P9Pt) : AnalyticAt ℂ generationFlatFromPhysical z := by
  have proj (i : Fin 5) : AnalyticAt ℂ (fun y : P9Pt => y i) z :=
    (ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (proj 2).fun_sub ((proj 4).fun_mul (proj 0))
  · exact proj 1
  · exact (proj 3).fun_neg
  · exact (proj 0).fun_neg
  · exact (proj 4).fun_neg

end FixedFlat

/-- In a fixed stored chart, the marked first jet supplies the regularity and
embeddedness needed for a single inverse branch around the compact center. -/
private theorem storedMoserCompactInverse (compactSkyAnalyticInverse : T_6_3_compact_sky_analytic_inverse_2) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S : RayTuple K5Chart) (i : K5Chart) (K : Set P9Pt)
    (geometry : IsStoredRayGeometry D Y S) (central : IsActualCentralStorage D Y S)
    (compact : IsCompact K) (model : ∀ z ∈ K, z ∈ D.chart i ∧ ModelSkyIn D z)
    (analytic : ∀ z ∈ K, AnalyticAt ℂ (storedMoser Y i false) z) :
    let M := storedMoser Y i false
    ∃ (U V : Set P9Pt) (G : P9Pt → P9Pt), IsOpen U ∧ K ⊆ U ∧
      IsOpen V ∧ M '' K ⊆ V ∧ V ⊆ M '' U ∧ MapsTo G V U ∧
      LeftInvOn G M U ∧ RightInvOn G M V ∧ AnalyticOnNhd ℂ G V := by
  let M := storedMoser Y i false
  have fixed (z : P9Pt) (hz : z ∈ K) :
      M z = generationFlatToPhysical z ∧
      fderiv ℂ M z = fderiv ℂ generationFlatToPhysical z := by
    rcases S with ⟨U,O,φ,r,c,Q,X,A,g,H,B⟩
    have hu := geometry.1
    have h := central.2.2.2.2.2.1 i z (hu ▸ (model z hz).1) (model z hz).2
    exact ⟨h.1,h.2.2.1⟩
  let f := generationFlatToPhysical
  let b := generationFlatFromPhysical
  have left (z : P9Pt) : b (f z) = z := (fixedFlat_inverseCharts z).1
  apply compactSkyAnalyticInverse M K compact _ analytic
  · intro x hx
    let L := fderiv ℂ f x
    have ff := (fixedFlat_forwardAnalytic x).differentiableAt.hasFDerivAt
    have bb := (fixedFlat_inverseAnalytic (f x)).differentiableAt.hasFDerivAt
    have c : HasFDerivAt (id : P9Pt → P9Pt) ((fderiv ℂ b (f x)).comp L) x := by
      rw [← show b ∘ f = id from funext left]
      exact bb.comp x ff
    have eq := c.unique (hasFDerivAt_id x)
    have inj : Function.Injective L := by
      intro u v h
      have g (w : P9Pt) : fderiv ℂ b (f x) (L w) = w :=
        congrArg (fun A : P9Pt →L[ℂ] P9Pt => A w) eq
      exact (g u).symm.trans ((congrArg (fderiv ℂ b (f x)) h).trans (g v))
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp inj
    let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj)
    refine ⟨iso,?_⟩
    rw [show (iso : _ →L[ℂ] _) = L from ContinuousLinearEquiv.coe_ofBijective _ _ _, ← show fderiv ℂ M x = L from (fixed x hx).2]
    exact (analytic x hx).differentiableAt.hasFDerivAt
  · intro x hx y hy eq
    exact (left x).symm.trans ((congrArg b ((fixed x hx).1.symm.trans (eq.trans (fixed y hy).1))).trans (left y))

/-- The already stored inverse has its two-sided meaning on an open neighborhood
of the whole central image when its forward chart contains the compact center. -/
private theorem storedMoserInverseOnCentralImage (compactSkyAnalyticInverse : T_6_3_compact_sky_analytic_inverse_2) (P : GenerationPresentation)
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (α : K5Chart → P9Pt → P9Pt →L[ℂ] ℂ) (i : K5Chart) (K : Set P9Pt)
    (geometry : IsStoredRayGeometry D Y S) (central : IsActualCentralStorage D Y S)
    (prescribed : IsPrescribedMoser P α D Y) (opened : IsOpen (D.chart i))
    (compact : IsCompact K) (model : ∀ z ∈ K, z ∈ D.chart i ∧ ModelSkyIn D z)
    (analytic : ∀ z ∈ K, AnalyticAt ℂ (storedMoser Y i false) z) :
    let M := storedMoser Y i false
    let H := storedMoser Y i true
    ∃ V : Set P9Pt, IsOpen V ∧ M '' K ⊆ V ∧ MapsTo H V (D.chart i) ∧
      RightInvOn H M V ∧ AnalyticOnNhd ℂ H V := by
  let M := storedMoser Y i false
  let H := storedMoser Y i true
  obtain ⟨U,V,G,_,ku,hv,image,_,_,left,right,hol⟩ :=
    (storedMoserCompactInverse compactSkyAnalyticInverse) D Y S i K geometry central compact model analytic
  obtain ⟨flow,field,h⟩ := prescribed
  let O := interior (V ∩ G ⁻¹' D.chart i)
  have hO : O ⊆ V ∩ G ⁻¹' D.chart i := interior_subset
  have eq (y : P9Pt) (hy : y ∈ O) : H y = G y := by
    have b := (h i (G y) (hO hy).2).2.2.1
    simpa only [show storedMoser Y i false (G y) = y from right (hO hy).1] using b
  refine ⟨O,isOpen_interior,?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    have cv := image (Set.mem_image_of_mem M hz)
    have cg : G (M z) ∈ D.chart i := by
      rw [show G (M z) = z from left (ku hz)]
      exact (model z hz).1
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (hv.mem_nhds cv)
      ((hol _ cv).continuousAt.preimage_mem_nhds (opened.mem_nhds cg)))
  · intro y hy
    change H y ∈ D.chart i
    rw [eq y hy]
    exact (hO hy).2
  · intro y hy
    change M (H y) = y
    rw [eq y hy]
    exact right (hO hy).1
  · intro y hy
    apply (hol _ (hO hy).1).congr
    filter_upwards [isOpen_interior.mem_nhds hy] with p hp
    exact (eq p hp).symm

/-- The card `T_6_3_stored_moser_inverse_on_central_image`. -/
theorem S_6_3_stored_moser_inverse_on_central_image_v1
    (h1 : T_6_3_compact_sky_analytic_inverse_2) :
    T_6_3_stored_moser_inverse_on_central_image := by
  unfold T_6_3_stored_moser_inverse_on_central_image
  intro P D Y S α i K geometry central prescribed opened compact model analytic
  exact @storedMoserInverseOnCentralImage h1 P D Y S α i K geometry central prescribed opened compact model analytic

end ProjectiveTwistorEinsteinGerms.Cards
