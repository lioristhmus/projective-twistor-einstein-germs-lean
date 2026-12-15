module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_global_ambient_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_atlas_derivative_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_contact_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holomorphic_tangent_lift_of_normal_kernel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_sky_tangent_coboundary_v4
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

private theorem haCut (hr : T_4_2_ray_atlas_chart) (s : RawCentralContactSeed ι)
    (u : H3Field ι) (h : H3FieldOn s ⊤ u) :
    ∃ w, IsSkyAmbientTangentOn (skyOpenPatchOfOpen ⊤) s.O s.phi s.sky w ∧
      ∀ a b z i, h3vis s a b z i → w a b z i = u a b z i := by
  classical
  let w : H3Field ι := fun a b z A => if h3vis s a b z A then u a b z A else 0
  have read a b z i (hv : h3vis s a b z i) : w a b z i = u a b z i := ite_eq_left hv
  refine ⟨w,⟨fun a b z i hh => ite_eq_right fun v => hh ⟨trivial,v⟩,?_,?_⟩,read⟩
  · intro a b z i _ hv
    apply (h.1 a b z i trivial hv).congr_of_eventuallyEq
    exact (h3hol hr s a b z i hv).1.mono fun y hy => read a b y i hy
  · intro a b z a' b' z' i j _ same hi hj
    rw [read _ _ _ _ hi,read _ _ _ _ hj]
    exact h.2 _ _ _ _ _ _ _ _ trivial same hi hj

theorem S_h_3_raw_global_ambient_v4_v1
    (hr : T_4_2_ray_atlas_chart) (ha : T_4_2_actual_atlas_derivative_cocycle)
    (hn : T_d_7_raw_central_contact_normal) (ho : T_holo_osgood)
    (hk : T_4_2_holomorphic_tangent_lift_of_normal_kernel)
    (ht : T_h_3_sky_tangent_coboundary_v4) : T_h_3_raw_global_ambient_v4 := by
  classical
  intro ι s E P A π T push
  have tangent (a b : Bool) (z : ℂ × ℂ) (i : ι) (v : ℂ × ℂ) :
      h3π s a b z i (fderiv ℂ (h3q s a b i) z v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨v,rfl⟩
  refine ⟨fun w h => h3normal hr hn s ⊤ w h,?_,?_,?_⟩
  · intro n h
    choose V w hv _hu hw ew using fun x => h3local hr ha hn ho s ⊤ n h x trivial
    let r (x y : SkySpinPoint) : H3Field ι :=
      fun a b z A => w y a b z A - w x a b z A
    have hrx x y : H3FieldOn s (V x ⊓ V y) (r x y) := by
      constructor
      · intro a b z i hz va
        exact ((hw y).1 a b z i hz.2 va).sub ((hw x).1 a b z i hz.1 va)
      · intro a b z a' b' z' i j hz same va vb
        unfold r
        rw [map_sub,(hw y).2 _ _ _ _ _ _ _ _ hz.2 same va vb,(hw x).2 _ _ _ _ _ _ _ _ hz.1 same va vb]
    have zero x y a b z i (hz : skySpinChart a b z ∈ V x ⊓ V y) (va : h3vis s a b z i) :
        h3π s a b z i (r x y a b z i) = 0 := by
      unfold r
      rw [map_sub,ew x a b z i hz.1 va,ew y a b z i hz.2 va,sub_self]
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
    have ge x y a b z i (hx : skySpinChart a b z ∈ V x) (hy : skySpinChart a b z ∈ V y)
        (va : h3vis s a b z i) : g x a b z i = g y a b z i := by
      have e := et x y a b z i ⟨hx,hy⟩ va
      unfold h3push r at e
      rw [ed x y a b z hx hy,map_sub] at e
      unfold g h3push
      rw [← sub_eq_zero]
      calc
        _ = (fderiv ℂ (h3q s a b i) z (d y a b z) - fderiv ℂ (h3q s a b i) z (d x a b z))
              - (w y a b z i - w x a b z i) := by abel
        _ = 0 := sub_eq_zero.mpr e
    let u : H3Field ι := fun a b z i => g (skySpinChart a b z) a b z i
    have hgu : H3FieldOn s ⊤ u := by
      constructor
      · intro a b z i _ hi
        let x := skySpinChart a b z
        apply ((hg x).1 a b z i (hv x) hi).congr_of_eventuallyEq
        filter_upwards [((skyOpenPatchOfOpen (V x)).isOpen a b).mem_nhds (hv x),
          (h3hol hr s a b z i hi).1] with y hy vy
        exact ge _ x a b y i (hv _) hy vy
      · intro a b z a' b' z' i j _ same hi hj
        unfold u
        rw [← h3same same]
        exact (hg _).2 _ _ _ _ _ _ _ _ (hv _) same hi hj
    obtain ⟨v,hv',read⟩ := haCut hr s u hgu
    refine ⟨v,hv',?_⟩
    funext a b z i
    change h3π s a b z i (v a b z i) = n a b z i
    by_cases hi : h3vis s a b z i
    · rw [read _ _ _ _ hi]
      unfold u g h3push
      rw [map_sub,ew _ a b z i (hv _) hi,tangent,sub_zero]
    · rw [hv'.1 a b z i (fun h => hi h.2),map_zero,h.1 a b z i (fun h => hi h.2)]
  · intro w h he
    obtain ⟨t,ht',et⟩ := h3kernel hr hn ho hk s ⊤ w h.2
      (fun a b z i _ _ => congrFun (congrFun (congrFun (congrFun he a) b) z) i)
    exact ⟨t,⟨fun a b z => ht'.1 a b z trivial,
      fun a b z c d y hh => ht'.2 a b z c d y trivial hh⟩,fun a b z i hv => et a b z i trivial hv⟩
  · intro t hh
    have ht' : H3AngleOn ⊤ t := ⟨fun a b z _ => hh.1 a b z,
      fun a b z c d y _ => hh.2 a b z c d y⟩
    obtain ⟨v,hv,read⟩ := haCut hr s _ (h3push_on hr hn ho s ⊤ t ht')
    refine ⟨v,hv,?_,fun a b z i h => (read a b z i h).symm⟩
    funext a b z i
    change h3π s a b z i (v a b z i) = 0
    by_cases hi : h3vis s a b z i
    · rw [read _ _ _ _ hi]
      exact tangent _ _ _ _ _
    · rw [hv.1 a b z i (fun h => hi h.2),map_zero]

end ProjectiveTwistorEinsteinGerms.Cards
end
