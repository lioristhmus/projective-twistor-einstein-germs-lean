module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualFiniteTaylor
public import ProjectiveTwistorEinsteinGerms.Analysis.PlaneWaves
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSpinTaylor

open FixedTangent PlaneWaves Filter
open scoped BigOperators Topology

abbrev Series := MvPowerSeries Index ℂ

def indexEquiv : Index ≃ Fin 4 := finProdFinEquiv

def coordinates : Point ≃L[ℂ] ActualFiniteTaylor.Point 4 :=
  (LinearEquiv.piCongrLeft ℂ (fun _ : Fin 4 => ℂ) indexEquiv).toContinuousLinearEquiv

theorem coordinates_symm_apply (y : ActualFiniteTaylor.Point 4) (i : Index) :
    coordinates.symm y i = y (indexEquiv i) := rfl

theorem coordinates_apply (x : Point) (k : Fin 4) :
    coordinates x k = x (indexEquiv.symm k) := by
  have h := congrArg (fun z => z (indexEquiv.symm k)) (coordinates.symm_apply_apply x)
  simpa only [coordinates_symm_apply, Equiv.apply_symm_apply] using h

theorem coordinates_symm_basis (i : Index) :
    coordinates.symm (Pi.single (indexEquiv i) (1 : ℂ)) = Pi.single i 1 := by
  ext j
  simp [coordinates_symm_apply, Pi.single_apply, indexEquiv.injective.eq_iff]

def flatten (f : Point → ℂ) : ActualFiniteTaylor.Point 4 → ℂ :=
  fun y => f (coordinates.symm y)

theorem analytic_flatten (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (flatten f) 0 :=
  hf.comp_of_eq (coordinates.symm.toContinuousLinearMap.analyticAt 0) (map_zero _)

/-- The actual analytic germ, returned to the source's two-spinor coordinate labels. -/
def taylor (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) : Series :=
  MvPowerSeries.renameEquiv ℂ indexEquiv.symm
    (ActualFiniteTaylor.taylor (flatten f) (analytic_flatten f hf))

theorem taylor_value (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) :
    MvPowerSeries.constantCoeff (taylor f hf) = f 0 := by
  change MvPowerSeries.constantCoeff (MvPowerSeries.rename indexEquiv.symm
    (ActualFiniteTaylor.taylor (flatten f) (analytic_flatten f hf))) = _
  rw [MvPowerSeries.constantCoeff_rename, ActualFiniteTaylor.taylor_value]
  change f (coordinates.symm 0) = f 0
  rw [map_zero]

theorem taylor_constant (c : ℂ) :
    taylor (fun _ : Point => c) analyticAt_const = MvPowerSeries.C c := by
  change MvPowerSeries.renameEquiv ℂ indexEquiv.symm
    (ActualFiniteTaylor.taylor (fun _ : ActualFiniteTaylor.Point 4 => c) _) = _
  rw [ActualFiniteTaylor.taylor_constant]
  exact MvPowerSeries.rename_C _ c

theorem taylor_germ_eq (f g : Point → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hfg : f =ᶠ[𝓝 0] g) :
    taylor f hf = taylor g hg := by
  have ht : Tendsto coordinates.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using coordinates.symm.continuous.continuousAt.tendsto (x := 0)
  exact congrArg (MvPowerSeries.renameEquiv ℂ indexEquiv.symm)
    (ActualFiniteTaylor.taylor_germ_eq (flatten f) (flatten g)
      (analytic_flatten f hf) (analytic_flatten g hg) (ht.eventually hfg))

theorem taylor_add (f g : Point → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f + g) (hf.add hg) = taylor f hf + taylor g hg := by
  change MvPowerSeries.renameEquiv ℂ indexEquiv.symm
    (ActualFiniteTaylor.taylor (flatten f + flatten g) _) = _
  exact (congrArg (MvPowerSeries.renameEquiv ℂ indexEquiv.symm)
    (ActualFiniteTaylor.taylor_add (flatten f) (flatten g)
      (analytic_flatten f hf) (analytic_flatten g hg))).trans (map_add _ _ _)

theorem taylor_mul (f g : Point → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f * g) (hf.mul hg) = taylor f hf * taylor g hg := by
  change MvPowerSeries.renameEquiv ℂ indexEquiv.symm
    (ActualFiniteTaylor.taylor (flatten f * flatten g) _) = _
  exact (congrArg (MvPowerSeries.renameEquiv ℂ indexEquiv.symm)
    (ActualFiniteTaylor.taylor_mul (flatten f) (flatten g)
      (analytic_flatten f hf) (analytic_flatten g hg))).trans (map_mul _ _ _)

theorem taylor_neg (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) :
    taylor (-f) hf.neg = -taylor f hf := by
  change MvPowerSeries.renameEquiv ℂ indexEquiv.symm
    (ActualFiniteTaylor.taylor (-flatten f) _) = _
  exact (congrArg (MvPowerSeries.renameEquiv ℂ indexEquiv.symm)
    (ActualFiniteTaylor.taylor_neg (flatten f) (analytic_flatten f hf))).trans (map_neg _ _)

theorem taylor_sub (f g : Point → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f - g) (hf.sub hg) = taylor f hf - taylor g hg := by
  change MvPowerSeries.renameEquiv ℂ indexEquiv.symm
    (ActualFiniteTaylor.taylor (flatten f - flatten g) _) = _
  exact (congrArg (MvPowerSeries.renameEquiv ℂ indexEquiv.symm)
    (ActualFiniteTaylor.taylor_sub (flatten f) (flatten g)
      (analytic_flatten f hf) (analytic_flatten g hg))).trans (map_sub _ _ _)

theorem taylor_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Point → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    taylor (fun x => ∑ i ∈ s, f i x) (s.analyticAt_fun_sum (fun i _ => hf i)) =
      ∑ i ∈ s, taylor (f i) (hf i) := by
  change MvPowerSeries.renameEquiv ℂ indexEquiv.symm
    (ActualFiniteTaylor.taylor (fun y => ∑ i ∈ s, flatten (f i) y) _) = _
  simpa only [map_sum, taylor] using congrArg (MvPowerSeries.renameEquiv ℂ indexEquiv.symm)
    (ActualFiniteTaylor.taylor_finset_sum s (fun i => flatten (f i))
      (fun i => analytic_flatten (f i) (hf i)))

theorem coeff_renameEquiv_domCongr {σ τ R : Type*} [CommSemiring R]
    (e : σ ≃ τ) (P : MvPowerSeries σ R) (a : σ →₀ ℕ) :
    MvPowerSeries.coeff ((Finsupp.domCongr e) a)
      (MvPowerSeries.renameEquiv R e P) = MvPowerSeries.coeff a P := by
  classical
  change MvPowerSeries.coeff (Finsupp.equivMapDomain e a) (MvPowerSeries.rename e P) = _
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  simpa only [Finsupp.embDomain_eq_mapDomain, Equiv.coe_toEmbedding] using
    (MvPowerSeries.coeff_embDomain_rename e.toEmbedding P a)

theorem pderiv_renameEquiv {σ τ R : Type*} [CommSemiring R]
    (e : σ ≃ τ) (P : MvPowerSeries σ R) (i : σ) :
    MvPowerSeries.pderiv (e i) (MvPowerSeries.renameEquiv R e P) =
      MvPowerSeries.renameEquiv R e (MvPowerSeries.pderiv i P) := by
  classical
  apply MvPowerSeries.ext
  intro d
  obtain ⟨a, rfl⟩ := (Finsupp.domCongr e).surjective d
  have hs : (Finsupp.domCongr e) (Finsupp.single i 1) = Finsupp.single (e i) 1 := by
    change Finsupp.equivMapDomain e (Finsupp.single i 1) = _
    exact Finsupp.equivMapDomain_single e i 1
  have ha : (Finsupp.domCongr e) a + Finsupp.single (e i) 1 =
      (Finsupp.domCongr e) (a + Finsupp.single i 1) := by
    rw [map_add, hs]
  have hv : ((Finsupp.domCongr e) a) (e i) = a i := by
    change Finsupp.equivMapDomain e a (e i) = a i
    simp only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  rw [MvPowerSeries.coeff_pderiv, ha,
    coeff_renameEquiv_domCongr e P (a + Finsupp.single i 1), hv,
    coeff_renameEquiv_domCongr e (MvPowerSeries.pderiv i P) a,
    MvPowerSeries.coeff_pderiv]

theorem analytic_direction (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) (v : Point) :
    AnalyticAt ℂ (fun x => fderiv ℂ f x v) 0 := by
  obtain ⟨p, r, hp⟩ := hf
  exact ((ContinuousLinearMap.apply ℂ ℂ v).comp_hasFPowerSeriesOnBall hp.fderiv).analyticAt

theorem flatten_direction_germ (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) (i : Index) :
    flatten (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) =ᶠ[𝓝 0]
      (fun y => fderiv ℂ (flatten f) y (Pi.single (indexEquiv i) (1 : ℂ))) := by
  have ht : Tendsto coordinates.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using coordinates.symm.continuous.continuousAt.tendsto (x := 0)
  filter_upwards [ht.eventually hf.eventually_analyticAt] with y hy
  have h := (hy.differentiableAt.hasFDerivAt.comp y
    coordinates.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  have hv := congrArg (fun A => A (Pi.single (indexEquiv i) (1 : ℂ))) h
  change fderiv ℂ (flatten f) y (Pi.single (indexEquiv i) (1 : ℂ)) =
    fderiv ℂ f (coordinates.symm y) (coordinates.symm (Pi.single (indexEquiv i) 1)) at hv
  rw [coordinates_symm_basis] at hv
  exact hv.symm

theorem coordPartial_eq_fderiv (f : Point → ℂ) (x : Point)
    (hf : DifferentiableAt ℂ f x) (i : Index) :
    coordPartial i f x = fderiv ℂ f x (Pi.single i (1 : ℂ)) := by
  have hs : HasDerivAt (shift x i) (Pi.single i (1 : ℂ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i (1 : ℂ))).const_add x
    convert h using 1
    · ext t j
      by_cases hji : j = i <;> simp [shift, hji]
    · simp
  have hx : x = shift x i 0 := by
    ext j
    simp [shift]
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs hx).deriv

theorem analytic_coordPartial (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) (i : Index) :
    AnalyticAt ℂ (coordPartial i f) 0 :=
  (analytic_direction f hf (Pi.single i 1)).congr
    (hf.eventually_analyticAt.mono (fun x hx => (coordPartial_eq_fderiv f x hx.differentiableAt i).symm))

theorem taylor_direction (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) (i : Index) :
    taylor (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ)))
        (analytic_direction f hf (Pi.single i 1)) = MvPowerSeries.pderiv i (taylor f hf) := by
  unfold taylor
  rw [ActualFiniteTaylor.taylor_germ_eq _ _
    (analytic_flatten _ (analytic_direction f hf (Pi.single i 1)))
    (ActualFiniteTaylor.analytic_direction (flatten f) (analytic_flatten f hf)
      (Pi.single (indexEquiv i) 1)) (flatten_direction_germ f hf i),
    ActualFiniteTaylor.taylor_pderiv (flatten f) (analytic_flatten f hf) (indexEquiv i)]
  simpa only [Equiv.symm_apply_apply] using (pderiv_renameEquiv indexEquiv.symm
    (ActualFiniteTaylor.taylor (flatten f) (analytic_flatten f hf)) (indexEquiv i)).symm

theorem taylor_coordPartial (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) (i : Index) :
    taylor (coordPartial i f) (analytic_coordPartial f hf i) =
      MvPowerSeries.pderiv i (taylor f hf) := by
  calc
    _ = taylor (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ)))
        (analytic_direction f hf (Pi.single i 1)) :=
      taylor_germ_eq _ _ (analytic_coordPartial f hf i)
        (analytic_direction f hf (Pi.single i 1))
        (hf.eventually_analyticAt.mono (fun x hx => coordPartial_eq_fderiv f x hx.differentiableAt i))
    _ = _ := taylor_direction f hf i

end ProjectiveTwistorEinsteinGerms.ActualSpinTaylor
