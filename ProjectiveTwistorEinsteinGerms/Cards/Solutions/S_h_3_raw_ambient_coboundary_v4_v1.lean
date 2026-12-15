module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_ambient_coboundary_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_atlas_derivative_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_contact_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holomorphic_tangent_lift_of_normal_kernel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_normal_visible_coboundary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_sky_tangent_coboundary_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology TopologicalSpace

variable {ι I : Type}

private abbrev H3Vec := Fin 5 → ℂ
private abbrev H3Field (ι : Type) := Bool → Bool → ℂ × ℂ → ι → H3Vec
private abbrev H3N (s : RawCentralContactSeed ι) :=
  ∀ a b z A, H3Vec ⧸ skyTangentRange s.phi s.sky a b z A

private abbrev h3vis (s : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A : ι) :=
  AtlasInChart s.O (s.sky a b z) A

private abbrev h3q (s : RawCentralContactSeed ι) (a b : Bool) (A : ι) (z : ℂ × ℂ) :=
  atlasCoord s.phi (s.sky a b z) A

private abbrev h3π (s : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A : ι) :=
  (skyTangentRange s.phi s.sky a b z A).mkQ

private def H3FieldOn (s : RawCentralContactSeed ι) (U : Opens SkySpinPoint) (w : H3Field ι) : Prop :=
  (∀ a b z A, skySpinChart a b z ∈ U → h3vis s a b z A →
    DifferentiableAt ℂ (fun y => w a b y A) z) ∧
  ∀ a b z a' b' z' A B, skySpinChart a b z ∈ U → P1P1Same a b z a' b' z' →
    h3vis s a b z A → h3vis s a' b' z' B →
    fderiv ℂ (s.phi A B) (h3q s a b A z) (w a b z A) = w a' b' z' B

private theorem h3refl (a b : Bool) (z : ℂ × ℂ) : P1P1Same a b z a b z :=
  ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩

private theorem h3swap {a b a' b' : Bool} {z z' : ℂ × ℂ} (h : P1P1Same a b z a' b' z') :
    P1P1Same a' b' z' a b z := ⟨skySpinP1Same_symm h.1, skySpinP1Same_symm h.2⟩

private theorem h3same {a b a' b' : Bool} {z z' : ℂ × ℂ} (h : P1P1Same a b z a' b' z') :
    skySpinChart a b z = skySpinChart a' b' z' := Quotient.sound (s := skySpinSetoid) h

private theorem h3center (s : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) :
    h3vis s a b z (s.sky a b z).1 := (s.compatible a b z a b z (h3refl a b z)).1

private theorem h3hol (hr : T_4_2_ray_atlas_chart) (s : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (hv : h3vis s a b z A) :
    IsAtlasHolAt s.O s.phi (s.sky a b) z A := by
  obtain ⟨j, hj⟩ := s.holomorphic a b z (Set.mem_univ z)
  exact (hr _ ι 5 s.U s.O s.phi (s.sky a b) z A j s.atlas hj hv).1

private theorem h3analytic (hr : T_4_2_ray_atlas_chart) (ho : T_holo_osgood)
    (s : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A : ι) (hv : h3vis s a b z A) :
    AnalyticAt ℂ (h3q s a b A) z := by
  let V := {y | h3vis s a b y A}
  have opV : IsOpen V := isOpen_iff_mem_nhds.mpr (fun t ht => (h3hol hr s a b t A ht).1)
  exact analyticAt_pi_iff.mpr fun j =>
    ho _ V _ opV (fun t ht => (((ContinuousLinearMap.proj j : H3Vec →L[ℂ] ℂ).differentiableAt).comp t
      (h3hol hr s a b t A ht).2).differentiableWithinAt) z hv

private theorem h3direction {a b : Bool} {z y : ℂ} (h : P1Same a z b y) :
    (if a = b then z else z⁻¹) = y ∧
    (∀ᶠ t in 𝓝 z, P1Same a t b (if a = b then t else t⁻¹)) ∧
    AnalyticAt ℂ (fun t : ℂ => if a = b then t else t⁻¹) z := by
  rcases h with ⟨eq,rfl⟩ | ⟨ne,nz,rfl⟩
  · subst b
    cases a <;> exact ⟨rfl,Eventually.of_forall (fun _ => Or.inl ⟨rfl,rfl⟩),analyticAt_id⟩
  · refine ⟨by simp [ne],?_,?_⟩
    · filter_upwards [eventually_ne_nhds nz] with t ht
      exact Or.inr ⟨ne,ht,by simp [ne]⟩
    · simp only [ite_eq_right ne]
      exact (analyticAt_id (𝕜 := ℂ)).inv nz

private theorem h3angle {a b a' b' : Bool} {z z' : ℂ × ℂ} (h : P1P1Same a b z a' b' z') :
    let g := skyAngularChange a b a' b'
    g z = z' ∧ AnalyticAt ℂ g z ∧ ∀ᶠ y in 𝓝 z, P1P1Same a b y a' b' (g y) := by
  obtain ⟨e₁,n₁,g₁⟩ := h3direction h.1
  obtain ⟨e₂,n₂,g₂⟩ := h3direction h.2
  refine ⟨Prod.ext e₁ e₂,(g₁.comp analyticAt_fst).prod (g₂.comp analyticAt_snd),?_⟩
  exact (continuousAt_fst.tendsto.eventually n₁).and (continuousAt_snd.tendsto.eventually n₂)

/-- Lift one given normal section on a neighbourhood of one physical point.
Use the local representative in one chart and transport by the actual
derivative cocycle to every visible chart on the saturated neighbourhood. -/
private theorem h3local (hr : T_4_2_ray_atlas_chart) (ha : T_4_2_actual_atlas_derivative_cocycle)
    (hn : T_d_7_raw_central_contact_normal) (ho : T_holo_osgood)
    (s : RawCentralContactSeed ι) (U : Opens SkySpinPoint) (n : H3N s)
    (h : IsSkyNormalOn s.O s.phi s.sky (skyOpenPatchOfOpen U) n)
    (x : SkySpinPoint) (hx : x ∈ U) :
    ∃ (V : Opens SkySpinPoint) (w : H3Field ι), x ∈ V ∧ V ≤ U ∧ H3FieldOn s V w ∧
      ∀ a b z A, skySpinChart a b z ∈ V → h3vis s a b z A → h3π s a b z A (w a b z A) = n a b z A := by
  obtain ⟨a,b,z,rfl⟩ : ∃ a b z, skySpinChart a b z = x := by
    obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
    exact ⟨a,b,z,rfl⟩
  let A := (s.sky a b z).1
  obtain ⟨v,hv⟩ := h.2.1 a b z A hx (h3center s a b z)
  obtain ⟨D,hD,hop,hz⟩ := _root_.eventually_nhds_iff.mp hv
  let V : Opens SkySpinPoint := ⟨skySpinChart a b '' D, by
    intro c d
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨p,hp,ep⟩ := hy
    have same : P1P1Same c d y a b p := Quotient.exact (s := skySpinSetoid) ep.symm
    obtain ⟨eg,ag,ng⟩ := h3angle same
    have near := ag.continuousAt.eventually (hop.mem_nhds (eg.symm ▸ hp))
    filter_upwards [near,ng] with t ht hsame
    exact ⟨_,ht,(h3same hsame).symm⟩⟩
  have read (c d : Bool) (y : ℂ × ℂ) (hy : skySpinChart c d y ∈ V) :
      let p := skyAngularChange c d a b y
      p ∈ D ∧ P1P1Same a b p c d y := by
    obtain ⟨p,hp,ep⟩ := hy
    have same : P1P1Same c d y a b p := Quotient.exact (s := skySpinSetoid) ep.symm
    dsimp only
    rw [(h3angle same).1]
    exact ⟨hp,h3swap same⟩
  let w (c d : Bool) (y : ℂ × ℂ) (B : ι) :=
    let p := skyAngularChange c d a b y
    fderiv ℂ (s.phi A B) (h3q s a b A p) (v p)
  refine ⟨V,w,⟨z,hz,rfl⟩,?_,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (hD p hp).1
  · intro c d y B hy hB
    let g := skyAngularChange c d a b
    obtain ⟨hp,hs⟩ := read c d y hy
    obtain ⟨_,dv,hA,_⟩ := hD _ hp
    have dg : DifferentiableAt ℂ g y := (h3angle (h3swap hs)).2.1.differentiableAt
    have mem := ((hn ι s).2 a b c d _ y A B hs hA hB).2.1
    have atr : AnalyticAt ℂ (s.phi A B) (h3q s a b A (g y)) :=
      analyticAt_pi_iff.mpr fun j =>
        ho _ (s.O A B) _ (s.atlas.2.1 A B).1 (fun t ht => ((ContinuousLinearMap.proj j :
          H3Vec →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt t
          (s.atlas.2.2.2.1 A B t ht))) _ mem
    exact ((atr.fderiv.differentiableAt.comp _ (h3hol hr s a b _ A hA).2).clm_apply dv).comp y dg
  · intro c d y c' d' y' B C hy sy hB hC
    obtain ⟨hp,hs⟩ := read c d y hy
    have eqp : skyAngularChange c' d' a b y' = skyAngularChange c d a b y := by
      have e : P1P1Same c' d' y' a b (skyAngularChange c d a b y) :=
        ⟨skySpinP1Same_trans (skySpinP1Same_symm sy.1) (skySpinP1Same_symm hs.1),
          skySpinP1Same_trans (skySpinP1Same_symm sy.2) (skySpinP1Same_symm hs.2)⟩
      exact (h3angle e).1
    have hA := (hD _ hp).2.2.1
    obtain ⟨_,hab,eab,_⟩ := (hn ι s).2 a b c d _ y A B hs hA hB
    have hbc := ((hn ι s).2 c d c' d' y y' B C sy hB hC).2.1
    have eq := (ha s.U s.O s.phi s.atlas).2 A B C _ hab (eab.symm ▸ hbc) (v (skyAngularChange c d a b y))
    rw [eab] at eq
    dsimp only [w]
    rw [eqp]
    exact eq.symm
  · intro c d y B hy hB
    obtain ⟨hp,hs⟩ := read c d y hy
    obtain ⟨hu,_,hA,he⟩ := hD _ hp
    exact h.2.2 a b _ c d y A B hu hs hA hB _ he

/-- The ambient projection is a map of sheaves along the single
embedding. No holomorphy in a deformation parameter is used. -/
private theorem h3normal (hr : T_4_2_ray_atlas_chart) (hn : T_d_7_raw_central_contact_normal)
    (s : RawCentralContactSeed ι) (U : Opens SkySpinPoint) (w : H3Field ι)
    (h : IsSkyAmbientTangentOn (skyOpenPatchOfOpen U) s.O s.phi s.sky w) :
    IsSkyNormalOn s.O s.phi s.sky (skyOpenPatchOfOpen U)
      (fun a b z A => h3π s a b z A (w a b z A)) := by
  refine ⟨?_,?_,?_⟩
  · intro a b z A he
    exact (congrArg (h3π s a b z A) (h.1 _ _ _ _ he)).trans (map_zero _)
  · intro a b z A hz hv
    refine ⟨fun y => w a b y A,?_⟩
    filter_upwards [((skyOpenPatchOfOpen U).isOpen a b).mem_nhds hz,
      (h3hol hr s a b z A hv).1] with y hy vy
    exact ⟨hy,h.2.1 a b y A hy vy,vy,rfl⟩
  · intro a b z a' b' z' A B hz same va vb v eq
    obtain ⟨e,ev⟩ := ((hn ι s).2 a b a' b' z z' A B same va vb).2.2.2.2.1
    exact (ev v).symm.trans ((congrArg e eq).trans ((ev _).trans
      (congrArg (h3π s a' b' z' B) (h.2.2 _ _ _ _ _ _ _ _ hz same va vb))))

private abbrev H3Angle := Bool → Bool → ℂ × ℂ → ℂ × ℂ

private def H3AngleOn (U : Opens SkySpinPoint) (t : H3Angle) : Prop :=
  (∀ a b z, skySpinChart a b z ∈ U → DifferentiableAt ℂ (t a b) z) ∧
  ∀ a b z a' b' z', skySpinChart a b z ∈ U → P1P1Same a b z a' b' z' →
    fderiv ℂ (skyAngularChange a b a' b') z (t a b z) = t a' b' z'

private abbrev h3push (s : RawCentralContactSeed ι) (t : H3Angle) : H3Field ι :=
  fun a b z A => fderiv ℂ (h3q s a b A) z (t a b z)

private theorem h3push_on (hr : T_4_2_ray_atlas_chart) (hn : T_d_7_raw_central_contact_normal)
    (ho : T_holo_osgood) (s : RawCentralContactSeed ι) (U : Opens SkySpinPoint)
    (t : H3Angle) (ht : H3AngleOn U t) : H3FieldOn s U (h3push s t) := by
  constructor
  · intro a b z A hz hv
    exact (h3analytic hr ho s a b z A hv).fderiv.differentiableAt.clm_apply (ht.1 a b z hz)
  · intro a b z a' b' z' A B hz same va vb
    have h := ((hn ι s).2 a b a' b' z z' A B same va vb).2.2.2.1 (t a b z)
    exact h.symm.trans (congrArg (fderiv ℂ (h3q s a' b' B) z') (ht.2 a b z a' b' z' hz same))

/-- Lift a field in the kernel by the immersion differential. The
pointwise lifts agree with holomorphic lifts by injectivity. -/
private theorem h3kernel (hr : T_4_2_ray_atlas_chart) (hn : T_d_7_raw_central_contact_normal)
    (ho : T_holo_osgood) (hk : T_4_2_holomorphic_tangent_lift_of_normal_kernel)
    (s : RawCentralContactSeed ι) (U : Opens SkySpinPoint) (w : H3Field ι)
    (hw : H3FieldOn s U w) (hz : ∀ a b z A, skySpinChart a b z ∈ U → h3vis s a b z A →
      h3π s a b z A (w a b z A) = 0) :
    ∃ t : H3Angle, H3AngleOn U t ∧
      ∀ a b z A, skySpinChart a b z ∈ U → h3vis s a b z A → h3push s t a b z A = w a b z A := by
  classical
  let k a b z := (s.sky a b z).1
  have range a b z A (hu : skySpinChart a b z ∈ U) (hv : h3vis s a b z A) :
      ∃ u : ℂ × ℂ, fderiv ℂ (h3q s a b A) z u = w a b z A :=
    (Submodule.Quotient.mk_eq_zero _).mp (hz a b z A hu hv)
  let t (a b : Bool) (z : ℂ × ℂ) :=
    if hu : skySpinChart a b z ∈ U then (range a b z _ hu (h3center s a b z)).choose else 0
  have read a b z A (hu : skySpinChart a b z ∈ U) (hv : h3vis s a b z A) :
      fderiv ℂ (h3q s a b A) z (t a b z) = w a b z A := by
    have vc := h3center s a b z
    have eq : fderiv ℂ (h3q s a b (k a b z)) z (t a b z) = w a b z (k a b z) := by
      simpa only [t,dite_eq_left hu] using (range a b z _ hu vc).choose_spec
    have ch := ((hn ι s).2 a b a b z z _ A (h3refl a b z) vc hv).2.2.2.1 (t a b z)
    have idh : (fun y : ℂ × ℂ => (if a = a then y.1 else y.1⁻¹, if b = b then y.2 else y.2⁻¹)) = id := by
      funext y
      simp
    rw [idh,fderiv_id] at ch
    exact ch.trans ((congrArg (fderiv ℂ (s.phi (k a b z) A) (h3q s a b (k a b z) z)) eq).trans
      (hw.2 a b z a b z _ A hu (h3refl a b z) vc hv))
  refine ⟨t,⟨?_,?_⟩,read⟩
  · intro a b z hu
    let A := k a b z
    have hv := h3center s a b z
    have near : ∀ᶠ y in 𝓝 z, skySpinChart a b y ∈ U ∧ h3vis s a b y A :=
      Filter.Eventually.and (((skyOpenPatchOfOpen U).isOpen a b).mem_nhds hu) (h3hol hr s a b z A hv).1
    obtain ⟨v,hv'⟩ := (hk (h3q s a b A) (fun y => w a b y A) z
      (h3analytic hr ho s a b z A hv) (s.embedded.2 a b z A hv)
      (near.mono fun y hy => hw.1 a b y A hy.1 hy.2)).mp
      (near.mono fun y hy => range a b y A hy.1 hy.2)
    apply hv'.self_of_nhds.1.congr_of_eventuallyEq
    filter_upwards [near,hv'] with y hy hvy
    exact (s.embedded.2 a b y A hy.2) ((read a b y A hy.1 hy.2).trans hvy.2.symm)
  · intro a b z a' b' z' hu same
    have va := h3center s a b z
    have vb := h3center s a' b' z'
    have hu' : skySpinChart a' b' z' ∈ U := (h3same same) ▸ hu
    apply s.embedded.2 a' b' z' _ vb
    have ch := ((hn ι s).2 a b a' b' z z' _ _ same va vb).2.2.2.1 (t a b z)
    exact ch.trans ((congrArg (fderiv ℂ (s.phi (k a b z) (k a' b' z')) (h3q s a b (k a b z) z))
      (read a b z _ hu va)).trans ((hw.2 _ _ _ _ _ _ _ _ hu same va vb).trans
        (read a' b' z' _ hu' vb).symm))

private def h3m (a b : Bool) (z : ℂ) : ℂ := if a = b then 1 else -(z^2)⁻¹

private theorem h3D {a b : Bool} {z y : ℂ} (h : P1Same a z b y) :
    HasDerivAt (fun t : ℂ => if a = b then t else t⁻¹) (h3m a b z) z := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ab,nz,rfl⟩
  · simpa only [h3m,ite_true] using (hasDerivAt_id' z)
  · simpa only [h3m,ite_eq_right ab] using (hasDerivAt_inv nz)

private theorem h3Jac {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') (v : ℂ × ℂ) :
    fderiv ℂ (skyAngularChange a b a' b') z v =
      (h3m a a' z.1 * v.1, h3m b b' z.2 * v.2) := by
  have p : HasFDerivAt (Prod.fst : ℂ × ℂ → ℂ) (ContinuousLinearMap.fst ℂ ℂ ℂ) z := hasFDerivAt_fst
  have q : HasFDerivAt (Prod.snd : ℂ × ℂ → ℂ) (ContinuousLinearMap.snd ℂ ℂ ℂ) z := hasFDerivAt_snd
  have H₁ := (h3D h.1).comp_hasFDerivAt (𝕜 := ℂ) z p
  have H₂ := (h3D h.2).comp_hasFDerivAt (𝕜 := ℂ) z q
  have eq := congrArg (fun D : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => D v) (H₁.prodMk H₂).fderiv
  exact eq

private theorem h3inversion {a b : Bool} {z y : ℂ} (h : P1Same a z b y)
    (F : Bool → ℂ → ℂ) (hf : ∀ t, t ≠ 0 → P1Same a z false t → F false t = -(t^2) * F true t⁻¹) :
    h3m a b z * F a z = F b y := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ne,nz,rfl⟩
  · simp [h3m]
  · cases a <;> cases b
    · exact (ne rfl).elim
    · rw [hf z nz (Or.inl ⟨rfl,rfl⟩)]
      simp [h3m, ← mul_assoc, nz]
    · simpa [h3m] using (hf z⁻¹ (inv_ne_zero nz) (Or.inr ⟨ne,nz,rfl⟩)).symm
    · exact (ne rfl).elim

/-- Express the two signed inversion laws in terms of the actual
differential of the product chart transition, in both directions. -/
private theorem h3tangent (ht : T_h_3_sky_tangent_coboundary_v4)
    (V : I → Opens SkySpinPoint) (hc : ∀ x, ∃ i, x ∈ V i) (t : I → I → H3Angle)
    (hts : ∀ i j, H3AngleOn (V i ⊓ V j) (t i j))
    (hδ : ∀ i j k a b z, skySpinChart a b z ∈ V i → skySpinChart a b z ∈ V j →
      skySpinChart a b z ∈ V k → t i j a b z + t j k a b z = t i k a b z) :
    ∃ d : I → H3Angle, (∀ i, H3AngleOn (V i) (d i)) ∧
      ∀ i j a b z, skySpinChart a b z ∈ V i → skySpinChart a b z ∈ V j →
        t i j a b z = d j a b z - d i a b z := by
  let W (a b : Bool) (i : I) := (skyOpenPatchOfOpen (V i)).domain a b
  have v a (t z : ℂ) (hn : z ≠ 0) : P1P1Same a false (t,z) a true (t,z⁻¹) :=
    ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hn,rfl⟩⟩
  have u b (t z : ℂ) (hn : t ≠ 0) : P1P1Same false b (t,z) true b (t⁻¹,z) :=
    ⟨Or.inr ⟨by decide,hn,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have hv a i j x y (hn : y ≠ 0) (hi : (x,y) ∈ W a false i) (hj : (x,y) ∈ W a false j) :
      t i j a false (x,y) = ((t i j a true (x,y⁻¹)).1, -(y^2) * (t i j a true (x,y⁻¹)).2) := by
    have h := v a x y hn
    have he := (hts i j).2 a true (x,y⁻¹) a false (x,y)
      (((skyOpenPatchOfOpen (V i ⊓ V j)).invariant h).mp ⟨hi,hj⟩) (h3swap h)
    rw [h3Jac (h3swap h)] at he
    simpa [h3m] using he.symm
  have hu b i j x y (hn : x ≠ 0) (hi : (x,y) ∈ W false b i) (hj : (x,y) ∈ W false b j) :
      t i j false b (x,y) = (-(x^2) * (t i j true b (x⁻¹,y)).1, (t i j true b (x⁻¹,y)).2) := by
    have h := u b x y hn
    have he := (hts i j).2 true b (x⁻¹,y) false b (x,y)
      (((skyOpenPatchOfOpen (V i ⊓ V j)).invariant h).mp ⟨hi,hj⟩) (h3swap h)
    rw [h3Jac (h3swap h)] at he
    simpa [h3m] using he.symm
  obtain ⟨d,hd,he,dv,du⟩ := ht I W (fun a b i j => t i j a b)
    (fun a b i => (skyOpenPatchOfOpen (V i)).isOpen a b) (fun a b x y => hc (skySpinChart a b (x,y)))
    (fun a i x y hn => (skyOpenPatchOfOpen (V i)).invariant (v a x y hn))
    (fun b i x y hn => (skyOpenPatchOfOpen (V i)).invariant (u b x y hn))
    (fun a b i j z hz => ((hts i j).1 a b z hz).differentiableWithinAt)
    (fun a b i j k z hz => hδ i j k a b z hz.1.1 hz.1.2 hz.2) hv hu
  refine ⟨fun i a b => d a b i,?_,fun i j a b z hi hj => he a b i j z ⟨hi,hj⟩⟩
  intro i
  refine ⟨fun a b z hz => (hd a b i).differentiableAt (((skyOpenPatchOfOpen (V i)).isOpen a b).mem_nhds hz),?_⟩
  rintro a b ⟨x,y⟩ a' b' ⟨x',y'⟩ hz same
  have h₁ : P1P1Same a b (x,y) a' b (x',y) := ⟨same.1,Or.inl ⟨rfl,rfl⟩⟩
  have hz' := ((skyOpenPatchOfOpen (V i)).invariant h₁).mp hz
  have r₁ : d a' b i (x',y) = (h3m a a' x * (d a b i (x,y)).1, (d a b i (x,y)).2) := by
    refine Prod.ext ?_ ?_
    · refine (h3inversion same.1 (fun c t => (d c b i (t,y)).1) ?_).symm
      intro t hn eq
      have hh : P1P1Same a b (x,y) false b (t,y) := ⟨eq,Or.inl ⟨rfl,rfl⟩⟩
      have e := du b i t y hn (((skyOpenPatchOfOpen (V i)).invariant hh).mp hz)
      exact congrArg Prod.fst e
    · rcases (show P1Same a x a' x' from same.1) with ⟨rfl,rfl⟩ | ⟨ne,hn,rfl⟩
      · rfl
      · cases a <;> cases a'
        · exact (ne rfl).elim
        · have e := congrArg Prod.snd (du b i x y hn hz)
          exact e.symm
        · have e := congrArg Prod.snd (du b i x⁻¹ y (inv_ne_zero hn) hz')
          simpa only [inv_inv] using e
        · exact (ne rfl).elim
  have r₂ : d a' b' i (x',y') = ((d a' b i (x',y)).1, h3m b b' y * (d a' b i (x',y)).2) := by
    refine Prod.ext ?_ ?_
    · rcases (show P1Same b y b' y' from same.2) with ⟨rfl,rfl⟩ | ⟨ne,hn,rfl⟩
      · rfl
      · cases b <;> cases b'
        · exact (ne rfl).elim
        · have e := congrArg Prod.fst (dv a' i x' y hn hz')
          exact e.symm
        · have hz'' := ((skyOpenPatchOfOpen (V i)).invariant same).mp hz
          have e := congrArg Prod.fst (dv a' i x' y⁻¹ (inv_ne_zero hn) hz'')
          simpa only [inv_inv] using e
        · exact (ne rfl).elim
    · refine (h3inversion same.2 (fun c t => (d a' c i (x',t)).2) ?_).symm
      intro t hn eq
      have hh : P1P1Same a' b (x',y) a' false (x',t) := ⟨Or.inl ⟨rfl,rfl⟩,eq⟩
      have e := dv a' i x' t hn (((skyOpenPatchOfOpen (V i)).invariant hh).mp hz')
      exact congrArg Prod.snd e
  rw [h3Jac same]
  change (h3m a a' x * (d a b i (x,y)).1,h3m b b' y * (d a b i (x,y)).2) = d a' b' i (x',y')
  rw [r₂,r₁]

/-- Once the cocycle has a solution on a pointed refinement, the
original cocycle provides the transition back to the original cover.
The patch selected by a point need not vary continuously. On a
neighbourhood the formula can always use the same fixed patch. -/
private theorem h3descend (hr : T_4_2_ray_atlas_chart) (s : RawCentralContactSeed ι)
    (U : I → Opens SkySpinPoint) (C : I → I → H3Field ι)
    (hC : ∀ i j, IsSkyAmbientTangentOn (skyOpenPatchOfOpen (U i ⊓ U j)) s.O s.phi s.sky (C i j))
    (hδ : ∀ i j k a b z A, skySpinChart a b z ∈ U i → skySpinChart a b z ∈ U j →
      skySpinChart a b z ∈ U k → h3vis s a b z A → C i j a b z A + C j k a b z A = C i k a b z A)
    (V : SkySpinPoint → Opens SkySpinPoint) (k : SkySpinPoint → I)
    (hv : ∀ x, x ∈ V x) (hu : ∀ x, V x ≤ U (k x))
    (g : SkySpinPoint → H3Field ι) (hg : ∀ x, H3FieldOn s (V x) (g x))
    (he : ∀ x y a b z A, skySpinChart a b z ∈ V x → skySpinChart a b z ∈ V y →
      h3vis s a b z A → C (k x) (k y) a b z A = g x a b z A - g y a b z A) :
    ∃ B : I → H3Field ι,
      (∀ i, IsSkyAmbientTangentOn (skyOpenPatchOfOpen (U i)) s.O s.phi s.sky (B i)) ∧
      ∀ i j a b z A, skySpinChart a b z ∈ U i → skySpinChart a b z ∈ U j →
        h3vis s a b z A → C i j a b z A = B i a b z A - B j a b z A := by
  classical
  let B (i : I) (a b : Bool) (z : ℂ × ℂ) (A : ι) :=
    if skySpinChart a b z ∈ U i ∧ h3vis s a b z A then
      C i (k (skySpinChart a b z)) a b z A + g (skySpinChart a b z) a b z A else 0
  have read i x a b z A (hi : skySpinChart a b z ∈ U i) (hx : skySpinChart a b z ∈ V x)
      (hA : h3vis s a b z A) : B i a b z A = C i (k x) a b z A + g x a b z A := by
    let y := skySpinChart a b z
    have e := hδ i (k x) (k y) a b z A hi (hu x hx) (hu y (hv y)) hA
    rw [he x y a b z A hx (hv y) hA] at e
    change (if skySpinChart a b z ∈ U i ∧ h3vis s a b z A then
      C i (k y) a b z A + g y a b z A else 0) = _
    rw [ite_eq_left ⟨hi,hA⟩,← e,add_assoc,sub_add_cancel]
  refine ⟨B,?_,?_⟩
  · intro i
    refine ⟨?_,?_,?_⟩
    · intro a b z A h
      exact ite_eq_right h
    · intro a b z A hi hA
      let x := skySpinChart a b z
      have hx := hv x
      have d₁ := (hC i (k x)).2.1 a b z A ⟨hi,hu x hx⟩ hA
      have d₂ := (hg x).1 a b z A hx hA
      apply (d₁.add d₂).congr_of_eventuallyEq
      filter_upwards [((skyOpenPatchOfOpen (U i)).isOpen a b).mem_nhds hi,
        ((skyOpenPatchOfOpen (V x)).isOpen a b).mem_nhds hx, (h3hol hr s a b z A hA).1]
        with y hy hy' vy
      exact read i x a b y A hy hy' vy
    · intro a b z a' b' z' A A' hi same va vb
      let x := skySpinChart a b z
      have hx := hv x
      have hi' := ((skyOpenPatchOfOpen (U i)).invariant same).mp hi
      have hx' := ((skyOpenPatchOfOpen (V x)).invariant same).mp hx
      rw [read i x a b z A hi hx va, read i x a' b' z' A' hi' hx' vb, map_add]
      exact congrArg₂ (· + ·) ((hC i (k x)).2.2 _ _ _ _ _ _ _ _ ⟨hi,hu x hx⟩ same va vb)
        ((hg x).2 _ _ _ _ _ _ _ _ hx same va vb)
  · intro i j a b z A hi hj va
    let x := skySpinChart a b z
    have hx := hv x
    rw [read i x a b z A hi hx va,read j x a b z A hj hx va,← hδ i j (k x) a b z A hi hj (hu x hx) va]
    abel

/-- Uniform boundedness on the same open cover. The first bound is
for some patch at each point. The cocycle identity then bounds every
patch at the point, with no change of holomorphy domain. -/
private theorem h3bounded (ha : T_4_2_actual_atlas_derivative_cocycle)
    (hc : T_4_2_spin_sky_compact_homeomorph) (s : RawCentralContactSeed ι)
    (U : I → Opens SkySpinPoint) (hU : ∀ x, ∃ i, x ∈ U i) (C : I → I → H3Field ι) (B : I → H3Field ι)
    (hB : ∀ i, IsSkyAmbientTangentOn (skyOpenPatchOfOpen (U i)) s.O s.phi s.sky (B i))
    (he : ∀ i j a b z A, skySpinChart a b z ∈ U i → skySpinChart a b z ∈ U j →
      h3vis s a b z A → C i j a b z A = B i a b z A - B j a b z A)
    (A : I → ι) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ i a b z, skySpinChart a b z ∈ U i → h3vis s a b z (A i))
    (hb : ∀ i j a b z, skySpinChart a b z ∈ U i → skySpinChart a b z ∈ U j →
      ‖C i j a b z (A i)‖ ≤ M ∧ ‖fderiv ℂ (s.phi (A j) (A i)) (h3q s a b (A j) z)‖ ≤ M) :
    ∃ R : ℝ, ∀ i a b z, skySpinChart a b z ∈ U i → ‖B i a b z (A i)‖ ≤ R := by
  let V (R : ℝ) := {x : SkySpinPoint | ∃ i a b z, x ∈ U i ∧ skySpinChart a b z = x ∧
    ‖B i a b z (A i)‖ < R}
  have read R a b z (h : skySpinChart a b z ∈ V R) :
      ∃ i, skySpinChart a b z ∈ U i ∧ ‖B i a b z (A i)‖ < R := by
    obtain ⟨i,c,d,y,hi,ey,hy⟩ := h
    have hs : P1P1Same c d y a b z := Quotient.exact (s := skySpinSetoid) ey
    have hi' : skySpinChart c d y ∈ U i := ey.symm ▸ hi
    have vc := hv i c d y hi'
    have mem : h3q s c d (A i) y ∈ s.U (A i) := (s.atlas.2.1 (A i) (s.sky c d y).1).2
      (s.atlas.2.2.2.2.1 (s.sky c d y).1 (A i) vc)
    have eq := (hB i).2.2 c d y a b z (A i) (A i) hi' hs vc (hv i a b z hi)
    rw [(ha s.U s.O s.phi s.atlas).1 (A i) _ mem] at eq
    exact ⟨i,hi,eq ▸ hy⟩
  have op (R : ℝ) : IsOpen (V R) := by
    intro a b
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨i,hi,hz'⟩ := read R a b z hz
    have cont := ((hB i).2.1 a b z (A i) hi (hv i a b z hi)).continuousAt.norm
    filter_upwards [((skyOpenPatchOfOpen (U i)).isOpen a b).mem_nhds hi,
      cont.eventually (isOpen_Iio.mem_nhds hz')] with t ht ht'
    exact ⟨i,a,b,t,ht,rfl,ht'⟩
  have cov : (Set.univ : Set SkySpinPoint) ⊆ ⋃ R, V R := by
    intro x _
    obtain ⟨i,hi⟩ := hU x
    obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
    exact Set.mem_iUnion.mpr ⟨_,i,a,b,z,hi,rfl,lt_add_one _⟩
  have mono : Monotone V := by
    rintro r R le x ⟨i,a,b,z,hi,he,h⟩
    exact ⟨i,a,b,z,hi,he,h.trans_le le⟩
  obtain ⟨R,hR⟩ := hc.1.elim_directed_cover V op cov mono.directed_le
  refine ⟨M + M * R,?_⟩
  intro i a b z hi
  obtain ⟨j,hj,hj'⟩ := read R a b z (hR (Set.mem_univ _))
  obtain ⟨h₁,h₂⟩ := hb i j a b z hi hj
  have va := hv i a b z hi
  have eq := (hB j).2.2 a b z a b z (A j) (A i) hj (h3refl a b z) (hv j a b z hj) va
  have bnd : ‖B j a b z (A i)‖ ≤ M * R := by
    rw [← eq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h₂ hj'.le (norm_nonneg _) hM)
  rw [← sub_add_cancel (B i a b z (A i)) (B j a b z (A i)), ← he i j a b z (A i) hi hj va]
  exact (norm_add_le _ _).trans (add_le_add h₁ bnd)

/-- Project the cocycle to the normal quotient and solve there. Lift
the answer on a refinement. Its remaining defect is tangent, hence
can be solved by the signed angular calculation. Finally descend. -/
theorem S_h_3_raw_ambient_coboundary_v4_v1
    (hr : T_4_2_ray_atlas_chart) (ha : T_4_2_actual_atlas_derivative_cocycle)
    (hn : T_d_7_raw_central_contact_normal) (ho : T_holo_osgood)
    (hk : T_4_2_holomorphic_tangent_lift_of_normal_kernel)
    (hnorm : T_d_7_raw_central_normal_visible_coboundary_v1)
    (ht : T_h_3_sky_tangent_coboundary_v4) (hcpt : T_4_2_spin_sky_compact_homeomorph) : T_h_3_raw_ambient_coboundary_v4 := by
  classical
  intro ι s I U hU E C hC hδ
  let c (i j : I) : H3N s := fun a b z A => h3π s a b z A (C i j a b z A)
  have hc i j : IsSkyNormalOn s.O s.phi s.sky (skyOpenPatchOfOpen (U i ⊓ U j)) (c i j) :=
    h3normal hr hn s _ _ (hC i j)
  have hcδ i j k a b z A (hi : skySpinChart a b z ∈ U i) (hj : skySpinChart a b z ∈ U j)
      (hl : skySpinChart a b z ∈ U k) (hv : h3vis s a b z A) :
      c i j a b z A + c j k a b z A = c i k a b z A := by
    unfold c
    rw [← map_add,hδ i j k a b z A hi hj hl hv]
  obtain ⟨n,hn',en⟩ := hnorm ι s I U hU c hc hcδ
  choose k hku using hU
  choose V w hv hu hw ew using fun x => h3local hr ha hn ho s (U (k x)) (n (k x)) (hn' (k x)) x (hku x)
  let r (x y : SkySpinPoint) : H3Field ι :=
    fun a b z A => C (k x) (k y) a b z A - (w x a b z A - w y a b z A)
  have hrx x y : H3FieldOn s (V x ⊓ V y) (r x y) := by
    constructor
    · intro a b z A hz va
      exact ((hC (k x) (k y)).2.1 a b z A ⟨hu x hz.1,hu y hz.2⟩ va).sub
        (((hw x).1 a b z A hz.1 va).sub ((hw y).1 a b z A hz.2 va))
    · intro a b z a' b' z' A B hz same va vb
      unfold r
      rw [map_sub,map_sub,(hC (k x) (k y)).2.2 a b z a' b' z' A B ⟨hu x hz.1,hu y hz.2⟩ same va vb,
        (hw x).2 _ _ _ _ _ _ _ _ hz.1 same va vb,(hw y).2 _ _ _ _ _ _ _ _ hz.2 same va vb]
  have zero x y a b z A (hz : skySpinChart a b z ∈ V x ⊓ V y) (va : h3vis s a b z A) :
      h3π s a b z A (r x y a b z A) = 0 := by
    unfold r
    rw [map_sub,map_sub,ew x a b z A hz.1 va,ew y a b z A hz.2 va]
    exact sub_eq_zero.mpr (en (k x) (k y) a b z A (hu x hz.1) (hu y hz.2) va)
  choose t hts et using fun x y => h3kernel hr hn ho hk s _ _ (hrx x y) (zero x y)
  have htsδ x y l a b z (hx : skySpinChart a b z ∈ V x) (hy : skySpinChart a b z ∈ V y)
      (hl : skySpinChart a b z ∈ V l) :
      t x y a b z + t y l a b z = t x l a b z := by
    let A := (s.sky a b z).1
    have va := h3center s a b z
    apply s.embedded.2 a b z A va
    rw [map_add]
    change h3push s (t x y) a b z A + h3push s (t y l) a b z A = h3push s (t x l) a b z A
    rw [et x y a b z A ⟨hx,hy⟩ va,et y l a b z A ⟨hy,hl⟩ va,et x l a b z A ⟨hx,hl⟩ va]
    unfold r
    rw [← hδ (k x) (k y) (k l) a b z A (hu x hx) (hu y hy) (hu l hl) va]
    abel
  obtain ⟨d,hd,ed⟩ := h3tangent ht V (fun x => ⟨x,hv x⟩) t hts htsδ
  let g (x : SkySpinPoint) : H3Field ι := fun a b z A => w x a b z A - h3push s (d x) a b z A
  have hg x : H3FieldOn s (V x) (g x) := by
    have dp := h3push_on hr hn ho s _ _ (hd x)
    constructor
    · intro a b z A hz va
      exact ((hw x).1 a b z A hz va).sub (dp.1 a b z A hz va)
    · intro a b z a' b' z' A B hz same va vb
      unfold g
      rw [map_sub,(hw x).2 _ _ _ _ _ _ _ _ hz same va vb,dp.2 _ _ _ _ _ _ _ _ hz same va vb]
  suffices he : ∀ x y a b z A, skySpinChart a b z ∈ V x → skySpinChart a b z ∈ V y →
      h3vis s a b z A → C (k x) (k y) a b z A = g x a b z A - g y a b z A by
    obtain ⟨B,hB,eB⟩ := h3descend hr s U C hC hδ V k hv hu g hg he
    exact ⟨B,hB,eB,h3bounded ha hcpt s U (fun x => ⟨k x,hku x⟩) C B hB eB⟩
  intro x y a b z A hx hy va
  have e := et x y a b z A ⟨hx,hy⟩ va
  unfold h3push r at e
  rw [ed x y a b z hx hy,map_sub] at e
  unfold g h3push
  rw [← sub_add_cancel (C (k x) (k y) a b z A) (w x a b z A - w y a b z A),← e]
  abel

end ProjectiveTwistorEinsteinGerms.Cards

end
