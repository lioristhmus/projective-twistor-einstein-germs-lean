module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_same_calibrated_object_moving_admissibility_thin_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compared_kodaira_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### 0. Unified Antilinear Conjugation Calculus & `conjCalibratedAffineTuple` Functoriality -/

private structure CalAntiIso (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  toFun : E → E
  inv_self : ∀ x, toFun (toFun x) = x
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_smul' : ∀ (c : ℂ) (x : E), toFun (c • x) = star c • toFun x
  norm_eq : ∀ x, ‖toFun x‖ = ‖x‖

private lemma cal_clause1a
    (hProj : T_5_7_d78_projective_jet_and_root_v1)
    (hRecog : T_4_3_ray_recognition)
    (hCalCard : T_8_1_contact_dual_calibration_v1)
    (Λ : ℂ) (ι : Type) (hFin : Fintype ι) (S : RayTuple ι) (hS : IsRayObjectT Λ S)
    (g : MetricField) (hRg : RayRecoversT S g) :
    ∃ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
      (C : CalibratedAffineTuple ι),
      IsContactDualTranslation S V Tcal ∧
      IsCalibratedAffineObject Λ C ∧
      CalibratedAffineRecovers C g ∧
      IsMarkedEinsteinGerm Λ g ∧
      normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
      match S with
      | (_, O, phi, alpha, c, Q, G, H, I, Y, T) =>
        (∀ i, C.U i ⊆ V i) ∧
        (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 ab1 ab2 z0) i →
          atlasCoord phi (Q 0 ab1 ab2 z0) i ∈ C.U i) ∧
        C.O = (fun i j => O i j ∩ C.U i ∩ (phi i j) ⁻¹' C.U j) ∧
        C.phi = phi ∧ C.alpha = alpha ∧ C.c = c ∧
        (∀ ab1 ab2 z, C.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O phi (C.Q x ab1 ab2 z) (Q x ab1 ab2 z)) ∧
        (∀ i j, ∀ y ∈ C.O i j,
          (G i j y).mulVec (Tcal i y) = (c i j y)⁻¹ • Tcal j (phi i j y) ∧
          (G i j y).mulVec (Y i y) = Y j (phi i j y) + C.a i j y • Tcal j (phi i j y)) ∧
        (∀ (i i' : ι) (Phi : P81SourceComparison),
          IsCalibratedChartTransition S V Tcal i i' Phi →
          ∀ y ∈ Phi.ray.source, y ∈ C.O i i' → C.a i i' y = Phi.shift y) ∧
        (∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
          (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
          (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
          (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
          ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
            AtlasInChart C.O (C.Q x ab1 ab2 z) i →
            let y := atlasCoord phi (C.Q x ab1 ab2 z) i
            (∑ k, xi x k • E x k ab1 ab2 z i) = Y i y + C.tau x ab1 ab2 z i • Tcal i y) ∧
        (∀ (κ : Type), Fintype κ → ∀ (S' : RayTuple κ), IsRayObjectT Λ S' → RayRecoversT S' g →
          (∃ h₁ : RayHom ι κ, IsRayComparisonT S S' h₁ ∧ (RayHom.base h₁) =ᶠ[𝓝 (0 : MPt)] id) ∧
          (∃ h₂ : RayHom κ ι, IsRayComparisonT S' S h₂ ∧ (RayHom.base h₂) =ᶠ[𝓝 (0 : MPt)] id)) := by
  obtain ⟨⟨V, Tcal, hCal, hSat⟩, _⟩ := hCalCard.2.1 Λ ι hFin S hS
  rcases S with ⟨U, O, phi, alpha, c, Q, G, H, I, Y, T⟩
  obtain ⟨V', C, hV'sub, hSat', hUeq, hOeq, hphieq, halphaeq, hceq, _, _, hQ0, hQsame, hObjC, hRecC, hG, hShift, hFr⟩ :=
    hProj.2.2.2.1 Λ ι hFin (U, O, phi, alpha, c, Q, G, H, I, Y, T) hS g hRg V Tcal hCal hSat
  have hE : IsMarkedEinsteinGerm Λ g := (hProj.2.2.1.2.2 Λ ι C hObjC).2 g hRecC
  have hLam : normalProlongationLambda g (fun _ => 1) 0 = Λ := hObjC.2.2.2.2.2.2.2.2.2.2 g hRecC
  have hIsoId : IsFixedMarkIsometryVia id g g := by
    refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, Eventually.of_forall fun x => ?_⟩
    ext p q
    unfold ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian
    have hJ : LinearMap.toMatrix' (fderiv ℂ (id : MPt → MPt) x).toLinearMap = 1 := by
      rw [fderiv_id]; ext a b; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
    rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]; rfl
  refine ⟨V, Tcal, C, hCal, hObjC, hRecC, hE, hLam, by rw [hUeq]; exact hV'sub,
    by rw [hUeq]; exact hSat', by rw [hUeq]; exact hOeq, hphieq, halphaeq, hceq, hQ0, hQsame, hG, hShift, hFr, ?_⟩
  intro κ hFinκ S' hS' hRg'
  exact ⟨((hRecog Λ ι hFin _ hS).2.2 κ hFinκ S' hS' g g hRg hRg').2.1 id hIsoId,
    ((hRecog Λ κ hFinκ S' hS').2.2 ι hFin _ hS g g hRg' hRg).2.1 id hIsoId⟩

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

private lemma cal_contact_kodaira_law
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hSky₁ : IsSkyIncidence C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q)
    (hSky₂ : IsSkyIncidence C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q)
    (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0)
    (hV : IsAtlasNbhd C₁.U C₁.O C₁.phi V {p | ∃ a b z, p = C₁.Q 0 a b z})
    (hf : IsAtlasMapOn C₁.O C₁.phi C₂.O C₂.phi V f)
    (hMap : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
      AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi V f (C₁.Q x a b z)
        (C₂.Q (ψ x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι) (j : κ) (μ : ℂ),
      AtlasInChart C₁.O (C₁.Q x a b z) i →
      let y := atlasCoord C₁.phi (C₁.Q x a b z) i
      y ∈ V i → AtlasInChart C₂.O (f (i, y)) j →
      (∀ v, C₂.alpha j (atlasCoord C₂.phi (f (i, y)) j)
        (fderiv ℂ (fun u => atlasCoord C₂.phi (f (i, u)) j) y v) = μ * C₁.alpha i y v) →
      ∀ (a' b' : Bool) (w : ℂ × ℂ),
        AtlasSame C₂.O C₂.phi (f (i, y)) (C₂.Q (ψ x) a' b' w) →
        AtlasInChart C₂.O (C₂.Q (ψ x) a' b' w) j →
        ∀ v : MPt,
          skyKod C₂.phi C₂.alpha C₂.Q (ψ x) (fderiv ℂ ψ x v) a' b' w j =
            μ * skyKod C₁.phi C₁.alpha C₁.Q x v a b z i := by
  have hΨ : Tendsto ψ (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by simpa only [hψ0] using hψ.continuousAt.tendsto
  have hT := hΨ.eventually ((hLift κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hSky₂).and
    ((hChart κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hSky₂).and hSky₂.2.2.2))
  filter_upwards [hT, hψ.eventually_analyticAt,
    hChart ι C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q hSky₁, hMap.eventually_nhds]
    with x hx hψx hChartx hMapx a b z i j μ hi y hy hj hμ a' b' w hIm hWj
  let q := fun u : MPt => atlasCoord C₁.phi (C₁.Q u a b z) i
  have hfJ := cal_atlasMap_inChart hSky₂.1 (hf.2 (i, y) hy) hj
  let F := fun u : Fin 5 → ℂ => atlasCoord C₂.phi (f (i, u)) j
  let g := fun u : MPt => F (q u)
  have hfixZ : DifferentiableAt ℂ (fun u : MPt => (u, z)) x :=
    (hasFDerivAt_prodMk_left x z).differentiableAt
  obtain ⟨hqChart, hqd⟩ := hChartx a b z i hi
  have hq : DifferentiableAt ℂ q x := (hqd.differentiableAt (by decide)).fun_comp' x hfixZ
  have hqLocal := hfixZ.continuousAt.tendsto.eventually hqChart
  have hVLocal : ∀ᶠ u in 𝓝 x, q u ∈ V i := hq.continuousAt.tendsto.eventually ((hV.1 i).1.mem_nhds hy)
  have hFLocal := hq.continuousAt.tendsto.eventually hfJ.1
  have hExist : ∀ᶠ u in 𝓝 x, ∃ a₁ b₁ w₁, AtlasSame C₂.O C₂.phi (C₂.Q (ψ u) a₁ b₁ w₁) (j, g u) := by
    filter_upwards [hMapx, hqLocal, hVLocal, hFLocal] with u hu hqi hvi hfj
    obtain ⟨r₁, r₂, hr⟩ := hu
    obtain ⟨p₀, h₀, hVp, hTarget⟩ := hr a b z
    have hp : AtlasSame C₁.O C₁.phi (C₁.Q u a b z) (i, q u) := ⟨hqi, rfl⟩
    have hsp := cal_atlasSame_trans hSky₁.1 (cal_atlasSame_symm hSky₁.1 h₀) hp
    have hff := hf.1 p₀ (i, q u) hVp hvi hsp
    have ht : AtlasSame C₂.O C₂.phi (f (i, q u)) (j, g u) := ⟨hfj, rfl⟩
    exact ⟨_, _, _, cal_atlasSame_trans hSky₂.1 (cal_atlasSame_symm hSky₂.1 hTarget)
      (cal_atlasSame_trans hSky₂.1 hff ht)⟩
  have hW : AtlasSame C₂.O C₂.phi (C₂.Q (ψ x) a' b' w) (j, g x) :=
    cal_atlasSame_trans hSky₂.1 (cal_atlasSame_symm hSky₂.1 hIm) ⟨hj, rfl⟩
  obtain ⟨L, hL0, hLd, hLocalL⟩ := hx.1 a' b' w j hWj
  have hwCoord : atlasCoord C₂.phi (C₂.Q (ψ x) a' b' w) j = g x := hW.2
  rw [hwCoord] at hL0 hLd hLocalL
  let Z := fun u : MPt => L (ψ u, g u)
  have hZ0 : Z x = w := hL0
  have hg : DifferentiableAt ℂ g x := hfJ.2.fun_comp' x hq
  have hPair := hψx.differentiableAt.prodMk hg
  have hZ : DifferentiableAt ℂ Z x := hLd.fun_comp' x hPair
  have hPairLocal := hPair.continuousAt.tendsto.eventually hLocalL
  let R := fun s : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q s.1 a' b' s.2) j
  have hEq : (fun u => R (ψ u, Z u)) =ᶠ[𝓝 x] g := by
    filter_upwards [hExist, hPairLocal] with u hu hl
    exact (hl hu).2
  have hR : DifferentiableAt ℂ R (ψ x, Z x) := by
    rw [hZ0]; exact ((hx.2.1 a' b' w j hWj).2).differentiableAt (by decide)
  have hLegendrian : ∀ v, C₂.alpha j (g x) (fderiv ℂ (fun z' => R (ψ x, z')) (Z x) v) = 0 := by
    rw [hZ0, ← hwCoord]; exact hx.2.2.2.2.1 a' b' w j hWj
  have hK := hChain q F R ψ Z x (C₁.alpha i (q x)) (C₂.alpha j (g x)) μ hq hfJ.2 hR
    hψx.differentiableAt hZ hEq hμ hLegendrian
  rw [hZ0] at hK
  intro v
  simpa only [skyKod, hwCoord, R, q] using hK v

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

private lemma cal_skyKod_chart_change {ι : Type} {U O φ α c Q}
    (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    (hCon : IsHoloContact U O φ α c)
    {x : MPt} {a b : Bool} {z : ℂ × ℂ} {i₀ i : ι}
    (hHol : ∃ k, IsAtlasHolAt O φ (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2) (x, z) k)
    (hi₀ : AtlasInChart O (Q x a b z) i₀) (hi : AtlasInChart O (Q x a b z) i) (v : MPt) :
    skyKod φ α Q x v a b z i =
      c i₀ i (atlasCoord φ (Q x a b z) i₀) * skyKod φ α Q x v a b z i₀ := by
  have hQ₀ := cal_atlasMap_inChart hAt hHol hi₀
  have hFixZ : DifferentiableAt ℂ (fun u : MPt => (u, z)) x := (hasFDerivAt_prodMk_left x z).differentiableAt
  have hq₀D : DifferentiableAt ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i₀) x := by
    simpa only [Function.comp_def] using hQ₀.2.comp x hFixZ
  have hO := cal_atlasInChart_of_same hAt (⟨hi₀, rfl⟩ : AtlasSame O φ (Q x a b z) (i₀, atlasCoord φ (Q x a b z) i₀)) hi
  have hφD : DifferentiableAt ℂ (φ i₀ i) (atlasCoord φ (Q x a b z) i₀) :=
    (hAt.2.2.2.1 i₀ i _ hO.1).differentiableAt ((hAt.2.1 i₀ i).1.mem_nhds hO.1)
  have hEvEq : (fun u : MPt => atlasCoord φ (Q u a b z) i) =ᶠ[𝓝 x]
      fun u => φ i₀ i (atlasCoord φ (Q u a b z) i₀) := by
    filter_upwards [hFixZ.continuousAt.tendsto.eventually hQ₀.1,
      hq₀D.continuousAt.tendsto.eventually ((hAt.2.1 i₀ i).1.mem_nhds hO.1)] with u h1 h2
    exact (hAt.2.2.2.2.2.2.1 (Q u a b z).1 i₀ i (Q u a b z).2 h1 h2).2.symm
  unfold skyKod
  have hComp : HasFDerivAt (fun u : MPt => φ i₀ i (atlasCoord φ (Q u a b z) i₀))
      ((fderiv ℂ (φ i₀ i) (atlasCoord φ (Q x a b z) i₀)).comp
        (fderiv ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i₀) x)) x :=
    hφD.hasFDerivAt.comp x hq₀D.hasFDerivAt
  rw [hEvEq.fderiv_eq, hComp.fderiv, ContinuousLinearMap.comp_apply, ← hO.2]
  exact hCon.2.2.2.2 i₀ i (atlasCoord φ (Q x a b z) i₀) hO.1 _

private lemma cal_rayKodModel_smul_left (μ : ℂ) (lam pi : Fin 2 → ℂ) (v : MPt) :
    rayKodModel (μ • lam) pi v = μ * rayKodModel lam pi v := by
  unfold rayKodModel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma cal_rayKodModel_smul_right (μ : ℂ) (lam pi : Fin 2 → ℂ) (v : MPt) :
    rayKodModel lam (μ • pi) v = μ * rayKodModel lam pi v := by
  unfold rayKodModel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private lemma cal_metricPair_pullback (F : MPt → MPt) (g : MetricField) (x v u : MPt) :
    metricPair (ActualNonlinearMetricPullback.pullback F g x) v u =
      metricPair (g (F x)) (fderiv ℂ F x v) (fderiv ℂ F x u) := by
  let J := ActualNonlinearMetricPullback.jacobian F x
  have hJv : J.mulVec v = fderiv ℂ F x v := by
    have h1 := LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
    simpa only [J, ActualNonlinearMetricPullback.jacobian, ContinuousLinearMap.coe_coe] using h1
  have hJu : J.mulVec u = fderiv ℂ F x u := by
    have h1 := LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap u
    simpa only [J, ActualNonlinearMetricPullback.jacobian, ContinuousLinearMap.coe_coe] using h1
  unfold metricPair ActualNonlinearMetricPullback.pullback
  change dotProduct v ((Jᵀ * g (F x) * J).mulVec u) = dotProduct (fderiv ℂ F x v) ((g (F x)).mulVec (fderiv ℂ F x u))
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hJv, hJu]

private lemma cal_pullback_id_eq (g : MetricField) :
    ActualNonlinearMetricPullback.pullback id g = g := by
  funext x; ext a b
  unfold ActualNonlinearMetricPullback.pullback ActualNonlinearMetricPullback.jacobian
  have hJ : LinearMap.toMatrix' (fderiv ℂ (id : MPt → MPt) x).toLinearMap = 1 := by
    rw [fderiv_id]; ext p q; simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  rw [hJ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]; rfl

private lemma cal_metric_det_ne_zero : FixedTangent.metric.det ≠ 0 := by
  have hM : FixedTangent.metric * FixedTangent.metric = 1 := by
    ext a b
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [Matrix.mul_apply, FixedTangent.metric, epsilonLower, Fintype.sum_prod_type, Fin.sum_univ_two]
  intro h0
  have hd := congrArg Matrix.det hM
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

private theorem dotS2CalibratedPullbackAdmissibilityRealSlice
    (h0Proj : T_5_7_d78_projective_jet_and_root_v1)
    (h0Aff : T_5_7_affine_recognition_v1)
    (h0Ray : T_4_3_ray_recognition)
    (h0Lift : T_4_3_incidence_angular_lift)
    (h0Chain : T_4_3_compared_kodaira_chain)
    (h0Sky : T_4_3_sky_coord_chart)
    (h0Cal : T_8_1_contact_dual_calibration_v1)
    (Λ : ℂ) (κ κ' : Type) (hFinκ' : Fintype κ')
    (C₂ : CalibratedAffineTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField)
    (hObj₂ : IsCalibratedAffineObject Λ C₂) (hRec₂ : CalibratedAffineRecovers C₂ g₂)
    (hS₂ : IsRayObjectT Λ S₂) (hRS₂ : RayRecoversT S₂ g₂)
    (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) :
    ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧
      ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
        AnalyticAt ℂ F 0 →
        ψ₂ (F 0) ∈ Metric.ball (0 : Point) ρ₂' →
        φ₂ (ψ₂ (F 0)) = F 0 →
        HasFDerivAt F
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (F 0)) *
            E₂ (ψ₂ (F 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
        IsCalibratedAffineObject Λ (calibratedAffineBasePullback F C₂) ∧
        CalibratedAffineRecovers (calibratedAffineBasePullback F C₂)
          (ActualNonlinearMetricPullback.pullback F g₂) := by
  classical
  let hProj : T_5_7_d78_projective_jet_and_root_v1 := h0Proj
  let hRecogAff : T_5_7_affine_recognition_v1 := h0Aff
  let hRecog : T_4_3_ray_recognition := h0Ray
  let hLift : T_4_3_incidence_angular_lift := h0Lift
  let hChain : T_4_3_compared_kodaira_chain := h0Chain
  let hChart : T_4_3_sky_coord_chart := h0Sky
  let hCalCard : T_8_1_contact_dual_calibration_v1 := h0Cal
  -- Build a calibrated affine realization `C₂'` of `S₂` and a fixed-mark comparison `h₂ : C₂ → C₂'` over `id`!
  obtain ⟨V₂, Tcal₂, C₂', _, hObj₂', hRec₂', _, _, hC2'⟩ :=
    cal_clause1a hProj hRecog hCalCard Λ κ' hFinκ' S₂ hS₂ g₂ hRS₂
  rcases S₂ with ⟨U_S, O_S, phi_S, alpha_S, c_S, Q_S, G_S, H_S, I_S, Y_S, T_S⟩
  obtain ⟨hU₂'sub, _, hO₂'eq, hφ₂'eq, hα₂'eq, _, _, hQsame₂', _, _, _⟩ := hC2'
  have hIsoId : IsFixedMarkIsometryVia id g₂ g₂ :=
    ⟨analyticAt_id, rfl, hasFDerivAt_id 0, Eventually.of_forall fun x => congrFun (cal_pullback_id_eq g₂) x⟩
  obtain ⟨h₂, hh₂, hh₂Base⟩ := (hRecogAff.2.2.1 Λ κ κ' C₂ C₂' hObj₂ hObj₂' g₂ g₂ hRec₂ hRec₂').2.1 id hIsoId
  -- Collect all open neighborhoods around `0 : MPt` needed on `C₂`, `C₂'`, and `h₂`
  obtain ⟨W_hol, hWhol, hHol2⟩ := hObj₂.1.2.2.1
  obtain ⟨W_ext, hWext, hExt2⟩ := hObj₂.2.2.2.2.2.2.2.2.2.1
  have hKod := cal_contact_kodaira_law hLift hChain hChart hObj₂.1 hObj₂'.1 h₂.base h₂.Vsrc h₂.f
    hh₂.1 hh₂.2.1 hh₂.2.2.2.1 hh₂.2.2.2.2.2.1
    (hh₂.2.2.2.2.2.2.2.2.2.2.2.2.mono fun x ⟨r₁, r₂, hr⟩ => ⟨r₁, r₂, fun a b z => (hr a b z).1⟩)
  have hW_ok : ∀ᶠ x₀ in 𝓝 (0 : MPt),
      (∀ p q : Index, AnalyticAt ℂ (fun x => g₂ x p q) x₀) ∧
      x₀ ∈ interior W_hol ∧
      (∀ᶠ x in 𝓝 x₀, IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x) ∧
      (∀ᶠ x in 𝓝 x₀,
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) i →
          DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C₂.tau y.1 ab1 ab2 y.2 i) (x, z)) ∧
        (∀ (b : Bool) (z : ℂ × ℂ) (i : κ), z.1 ≠ 0 →
          AtlasInChart C₂.O (C₂.Q x false b z) i → AtlasInChart C₂.O (C₂.Q x true b (z.1⁻¹, z.2)) i →
          C₂.tau x false b z i = C₂.tau x true b (z.1⁻¹, z.2) i) ∧
        (∀ (ab1 : Bool) (z : ℂ × ℂ) (i : κ), z.2 ≠ 0 →
          AtlasInChart C₂.O (C₂.Q x ab1 false z) i → AtlasInChart C₂.O (C₂.Q x ab1 true (z.1, z.2⁻¹)) i →
          C₂.tau x ab1 false z i = C₂.tau x ab1 true (z.1, z.2⁻¹) i) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : κ),
          AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) i → AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) j →
          let y := atlasCoord C₂.phi (C₂.Q x ab1 ab2 z) i
          C₂.tau x ab1 ab2 z j = (C₂.c i j y)⁻¹ * C₂.tau x ab1 ab2 z i + C₂.a i j y) ∧
        (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) i →
          ∀ (v : MPt) (w : ℂ × ℂ),
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
            (v, w) ≠ 0 →
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C₂.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) ≠ 0)) ∧
      x₀ ∈ interior W_ext ∧
      (∀ᶠ x in 𝓝 x₀,
        (∀ a b : Index, g₂ x a b = g₂ x b a) ∧
        (g₂ x).det ≠ 0 ∧
        ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart C₂.O (C₂.Q x ab1 ab2 z) i →
          ∀ (v : MPt) (w : ℂ × ℂ),
            fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
            ∀ u : MPt, metricPair (g₂ x) v u = affineVerticalPairing C₂ x ab1 ab2 z i v w u) ∧
      h₂.base =ᶠ[𝓝 x₀] id ∧
      (∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
        AtlasMapsTo C₂.O C₂.phi C₂'.O C₂'.phi h₂.Vsrc h₂.f (C₂.Q x₀ a b z)
          (C₂'.Q (h₂.base x₀) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ a b z, AtlasSame O_S phi_S (C₂'.Q x a b z) (Q_S x a b z)) ∧
      IsSkyAt C₂'.O C₂'.phi C₂'.alpha C₂'.c C₂'.Q x₀ ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (j : κ'), AtlasInChart C₂'.O (C₂'.Q x₀ a b z) j →
        (∀ᶠ p : MPt × (ℂ × ℂ) in 𝓝 (x₀, z), AtlasInChart C₂'.O (C₂'.Q p.1 a b p.2) j) ∧
        ContDiffAt ℂ 2 (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂'.phi (C₂'.Q p.1 a b p.2) j) (x₀, z)) ∧
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : κ) (j : κ') (μ : ℂ),
        AtlasInChart C₂.O (C₂.Q x₀ a b z) i →
        let y := atlasCoord C₂.phi (C₂.Q x₀ a b z) i
        y ∈ h₂.Vsrc i → AtlasInChart C₂'.O (h₂.f (i, y)) j →
        (∀ v, C₂'.alpha j (atlasCoord C₂'.phi (h₂.f (i, y)) j)
          (fderiv ℂ (fun u => atlasCoord C₂'.phi (h₂.f (i, u)) j) y v) = μ * C₂.alpha i y v) →
        ∀ (a' b' : Bool) (w : ℂ × ℂ),
          AtlasSame C₂'.O C₂'.phi (h₂.f (i, y)) (C₂'.Q (h₂.base x₀) a' b' w) →
          AtlasInChart C₂'.O (C₂'.Q (h₂.base x₀) a' b' w) j →
          ∀ v : MPt,
            skyKod C₂'.phi C₂'.alpha C₂'.Q (h₂.base x₀) (fderiv ℂ h₂.base x₀ v) a' b' w j =
              μ * skyKod C₂.phi C₂.alpha C₂.Q x₀ v a b z i) := by
    have hRec2Ev : ∀ᶠ x₀ in 𝓝 (0 : MPt), ∀ p q : Index, AnalyticAt ℂ (fun x => g₂ x p q) x₀ := by
      rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
      exact (hRec₂.1 p q).eventually_analyticAt
    filter_upwards [hRec2Ev, interior_mem_nhds.mpr hWhol,
      hObj₂.1.2.2.2.eventually_nhds, hObj₂.2.2.2.2.1.eventually_nhds,
      interior_mem_nhds.mpr hWext, hRec₂.2.eventually_nhds,
      hh₂Base.eventually_nhds, hh₂.2.2.2.2.2.2.2.2.2.2.2.2,
      hQsame₂'.eventually_nhds, hObj₂'.1.2.2.2,
      hChart κ' C₂'.U C₂'.O C₂'.phi C₂'.alpha C₂'.c C₂'.Q hObj₂'.1, hKod]
      with x₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10, h11, h12⟩
    obtain ⟨r₁, r₂, hr⟩ := h8
    exact ⟨r₁, r₂, fun a b z => (hr a b z).1⟩
  have hTφ : Tendsto φ₂ (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hAdm.1.2.2.2.1] using hAdm.1.2.2.1.continuousAt.tendsto
  obtain ⟨r₀, hr₀pos, hr₀sub⟩ := Metric.mem_nhds_iff.mp (hTφ.eventually hW_ok)
  let ρ₂' : ℝ := min ρ₂ r₀
  have hρ₂'pos : 0 < ρ₂' := lt_min hAdm.1.1.1 hr₀pos
  refine ⟨ρ₂', hρ₂'pos, min_le_left ρ₂ r₀, ?_⟩
  intro F A hFAn hψF hφψ hFD
  let a₀ : Point := ψ₂ (F 0)
  have ha₀Ball : a₀ ∈ Metric.ball (0 : Point) ρ₂ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hψF) (min_le_left ρ₂ r₀))
  have ha₀r₀ : a₀ ∈ Metric.ball (0 : Point) r₀ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hψF) (min_le_right ρ₂ r₀))
  have hOK := hr₀sub ha₀r₀
  dsimp only [Set.mem_ofPred_eq, a₀] at hOK
  rw [hφψ] at hOK
  obtain ⟨hg₂An, hF0Hol, hF0Sky, hF0Lift, hF0Ext, hF0Rec, hh₂Id, ⟨r₁0, r₂0, hr0⟩, hQsame0, hSky2'0, hChart2'0, hKod0⟩ := hOK
  have hAdmF := hAdm.2 F A hFAn ha₀Ball hφψ hFD
  have hS₂pb : IsRayObjectT Λ (rayBasePullback F (U_S, O_S, phi_S, alpha_S, c_S, Q_S, G_S, H_S, I_S, Y_S, T_S)) := hAdmF.1
  have hRS₂pb : RayRecoversT (rayBasePullback F (U_S, O_S, phi_S, alpha_S, c_S, Q_S, G_S, H_S, I_S, Y_S, T_S))
      (ActualNonlinearMetricPullback.pullback F g₂) := hAdmF.2
  -- Show `(jacobian F 0).det ≠ 0` and hence `∀ᶠ x in 𝓝 0, (jacobian F x).det ≠ 0`!
  have hJacF0 : ActualNonlinearMetricPullback.jacobian F 0 =
      (ActualNonlinearMetricPullback.jacobian φ₂ a₀ * E₂ a₀) * FullSpinGroup.vectorMatrix A := by
    unfold ActualNonlinearMetricPullback.jacobian
    rw [hFD.fderiv]
    exact LinearMap.toMatrix'_toLin' _
  have hφ₂Inv : (ActualNonlinearMetricPullback.jacobian φ₂ a₀).det ≠ 0 := by
    have hSpec := hAdm.1.2.2.2.2.2.2.2.2.2.2 a₀ ha₀Ball
    have hComp : (fun x => ψ₂ (φ₂ x)) =ᶠ[𝓝 a₀] id :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ha₀Ball) fun x hx =>
        (hAdm.1.2.2.2.2.2.2.2.2.2.2 x hx).2.2.1
    have hFDComp : HasFDerivAt (fun x => ψ₂ (φ₂ x))
        ((fderiv ℂ ψ₂ (φ₂ a₀)).comp (fderiv ℂ φ₂ a₀)) a₀ :=
      hSpec.2.1.differentiableAt.hasFDerivAt.comp a₀ hSpec.1.differentiableAt.hasFDerivAt
    have hEqId : (fderiv ℂ ψ₂ (φ₂ a₀)).comp (fderiv ℂ φ₂ a₀) = ContinuousLinearMap.id ℂ Point := by
      rw [← hFDComp.fderiv, hComp.fderiv_eq, fderiv_id]
    have hMat : ActualNonlinearMetricPullback.jacobian ψ₂ (φ₂ a₀) *
        ActualNonlinearMetricPullback.jacobian φ₂ a₀ = 1 := by
      unfold ActualNonlinearMetricPullback.jacobian
      rw [← LinearMap.toMatrix'_comp]
      have h1 : (fderiv ℂ ψ₂ (φ₂ a₀)).toLinearMap.comp (fderiv ℂ φ₂ a₀).toLinearMap = LinearMap.id := by
        apply LinearMap.ext; intro v; exact congrArg (fun L : Point →L[ℂ] Point => L v) hEqId
      rw [h1, LinearMap.toMatrix'_id]
    intro h0
    have hd := congrArg Matrix.det hMat
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hE₂Inv : (E₂ a₀).det ≠ 0 := by
    have hOrth := (hAdm.1.2.1.2 a₀ ha₀Ball).2.1
    intro h0
    have hd := congrArg Matrix.det hOrth
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, mul_zero] at hd
    exact cal_metric_det_ne_zero hd.symm
  have hAInv : (FullSpinGroup.vectorMatrix A).det ≠ 0 := by
    have hMul : FullSpinGroup.vectorMatrix A * FullSpinGroup.vectorMatrix A⁻¹ = 1 := by
      rw [← FullSpinGroup.vectorMatrix_mul, mul_inv_cancel, FullSpinGroup.vectorMatrix_one]
    intro h0
    have hd := congrArg Matrix.det hMul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hJacF0Det : (ActualNonlinearMetricPullback.jacobian F 0).det ≠ 0 := by
    rw [hJacF0, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hφ₂Inv hE₂Inv) hAInv
  have hJacFCont : ContinuousAt (fun x => (ActualNonlinearMetricPullback.jacobian F x).det) 0 := by
    let M : MPt → Matrix Index Index ℂ := fun x => ActualNonlinearMetricPullback.jacobian F x
    have hEntryCont : ∀ p q : Index, ContinuousAt (fun x => M x p q) 0 := by
      intro p q
      have h1 : (fun x => M x p q) =
          fun x => fderiv ℂ F x (Pi.single (M := fun _ : Index => ℂ) q (1 : ℂ)) p := by
        funext x; simp [M, ActualNonlinearMetricPullback.jacobian, LinearMap.toMatrix'_apply]
      rw [h1]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).continuous.continuousAt.comp
        (((ContinuousLinearMap.apply ℂ Point (Pi.single (M := fun _ : Index => ℂ) q (1 : ℂ))).continuous.continuousAt).comp
          hFAn.fderiv.continuousAt)
    have hSum : ∀ (s : Finset (Equiv.Perm Index)) (f : Equiv.Perm Index → MPt → ℂ),
        (∀ σ ∈ s, ContinuousAt (f σ) 0) → ContinuousAt (fun x => ∑ σ ∈ s, f σ x) 0 := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuousAt_const
      | @insert a s ha ih =>
        have hE : (fun x => ∑ σ ∈ insert a s, f σ x) = fun x => f a x + ∑ σ ∈ s, f σ x := by
          ext x; exact Finset.sum_insert ha
        rw [hE]
        exact (hf a (Finset.mem_insert_self a s)).add (ih fun σ hσ => hf σ (Finset.mem_insert_of_mem hσ))
    have hProd : ∀ (σ : Equiv.Perm Index) (t : Finset Index),
        ContinuousAt (fun x => ∏ i ∈ t, M x (σ i) i) 0 := by
      intro σ t
      induction t using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using continuousAt_const
      | @insert i t hi ih =>
        have hE : (fun x => ∏ j ∈ insert i t, M x (σ j) j) = fun x => M x (σ i) i * ∏ j ∈ t, M x (σ j) j := by
          ext x; exact Finset.prod_insert hi
        rw [hE]; exact (hEntryCont (σ i) i).mul ih
    have hEq : (fun x => (M x).det) =
        fun x => ∑ σ : Equiv.Perm Index, (Equiv.Perm.sign σ : ℂ) * ∏ i : Index, M x (σ i) i := by
      ext x; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
    change ContinuousAt (fun x => (M x).det) 0
    rw [hEq]
    exact hSum Finset.univ _ fun σ _ => continuousAt_const.mul (hProd σ Finset.univ)
  have hJacEv : ∀ᶠ x in 𝓝 (0 : MPt), (ActualNonlinearMetricPullback.jacobian F x).det ≠ 0 :=
    hJacFCont.eventually_ne hJacF0Det
  have hF_inj_surj : ∀ {x : MPt}, (ActualNonlinearMetricPullback.jacobian F x).det ≠ 0 →
      Function.Injective (fderiv ℂ F x) ∧ Function.Surjective (fderiv ℂ F x) := by
    intro x hdet
    let J := ActualNonlinearMetricPullback.jacobian F x
    have hApp : ∀ v, J.mulVec v = fderiv ℂ F x v := fun v => by
      simpa only [J, ActualNonlinearMetricPullback.jacobian, ContinuousLinearMap.coe_coe] using
        LinearMap.toMatrix'_mulVec (fderiv ℂ F x).toLinearMap v
    refine ⟨fun v₁ v₂ hv => ?_, fun w => ⟨J⁻¹.mulVec w, ?_⟩⟩
    · rw [← hApp v₁, ← hApp v₂] at hv
      have h1 := congrArg J⁻¹.mulVec hv
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec, Matrix.one_mulVec] at h1
    · rw [← hApp, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  -- Check `pullback F g₂ 0 = FixedTangent.metric`!
  have hPb0 : ActualNonlinearMetricPullback.pullback F g₂ 0 = FixedTangent.metric := by
    have hSpec := hAdm.1.2.2.2.2.2.2.2.2.2.2 a₀ ha₀Ball
    have hφPb : ActualNonlinearMetricPullback.pullback φ₂ g₂ a₀ = hN₂ a₀ := hSpec.2.2.2.1.self_of_nhds
    have hOrth := (hAdm.1.2.1.2 a₀ ha₀Ball).2.1
    unfold ActualNonlinearMetricPullback.pullback at hφPb ⊢
    rw [hJacF0]
    calc ((ActualNonlinearMetricPullback.jacobian φ₂ a₀ * E₂ a₀) * FullSpinGroup.vectorMatrix A)ᵀ *
          g₂ (F 0) * ((ActualNonlinearMetricPullback.jacobian φ₂ a₀ * E₂ a₀) * FullSpinGroup.vectorMatrix A)
      _ = (FullSpinGroup.vectorMatrix A)ᵀ * ((E₂ a₀)ᵀ * ((ActualNonlinearMetricPullback.jacobian φ₂ a₀)ᵀ *
            g₂ (φ₂ a₀) * ActualNonlinearMetricPullback.jacobian φ₂ a₀) * E₂ a₀) *
            FullSpinGroup.vectorMatrix A := by
          rw [hφψ, Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (FullSpinGroup.vectorMatrix A)ᵀ * FixedTangent.metric * FullSpinGroup.vectorMatrix A := by
          rw [hφPb, hOrth]
      _ = FixedTangent.metric := by
          ext p q
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          have h1 : ∀ a b : Index,
              (∑ x : Index, ∑ y : Index, FullSpinGroup.vectorMatrix A y a * FixedTangent.metric y x *
                FullSpinGroup.vectorMatrix A x b) =
              ∑ i : Index, ∑ j : Index, FullSpinGroup.vectorMatrix A i a * FullSpinGroup.vectorMatrix A j b *
                FixedTangent.metric i j := fun a b => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1 p q]
          exact FullSpinGroup.metric_columns_preserved A p q
  -- Build `W_F` open around `0` where `F` is analytic and maps into `interior W_hol`!
  let W_F : Set MPt := {x | AnalyticAt ℂ F x} ∩ F ⁻¹' interior W_hol
  have hWF_mem : W_F ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem hFAn.eventually_analyticAt
      (hFAn.continuousAt.tendsto.eventually (isOpen_interior.mem_nhds hF0Hol))
  have hT_F : Tendsto F (𝓝 (0 : MPt)) (𝓝 (F 0)) := hFAn.continuousAt.tendsto
  -- 1. `IsSkyIncidence` for `pb F C₂`
  let Cpb := calibratedAffineBasePullback F C₂
  have hIncPb : IsSkyIncidence Cpb.U Cpb.O Cpb.phi Cpb.alpha Cpb.c Cpb.Q := by
    refine ⟨hObj₂.1.1, hObj₂.1.2.1, ⟨W_F, hWF_mem, fun a b ⟨x, z⟩ ⟨⟨hxAn, hxHol⟩, _⟩ => ?_⟩, ?_⟩
    · obtain ⟨k, hk1, hk2⟩ := hHol2 a b (F x, z) ⟨interior_subset hxHol, mem_univ _⟩
      have hPairD : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2)) (x, z) :=
        (hxAn.differentiableAt.comp (x, z) differentiableAt_fst).prodMk differentiableAt_snd
      refine ⟨k, hPairD.continuousAt.tendsto.eventually hk1, ?_⟩
      exact hk2.comp (x, z) hPairD
    · filter_upwards [hT_F.eventually hF0Sky, hFAn.eventually_analyticAt, hJacEv,
        hT_F.eventually (isOpen_interior.mem_nhds hF0Hol)] with x hSkyx hxAn hxDet hxHol
      obtain ⟨hFinj, hFsurj⟩ := hF_inj_surj hxDet
      have hKodEq : ∀ v a b z i, AtlasInChart C₂.O (C₂.Q (F x) a b z) i →
          skyKod C₂.phi C₂.alpha (fun u => C₂.Q (F u)) x v a b z i =
            skyKod C₂.phi C₂.alpha C₂.Q (F x) (fderiv ℂ F x v) a b z i :=
        fun v a b z i hi => cal_skyKod_pullback hObj₂.1.1 hxAn.differentiableAt
          (hHol2 a b (F x, z) ⟨interior_subset hxHol, mem_univ _⟩) hi v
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
        have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 a b (F x, z) ⟨interior_subset hxHol, mem_univ _⟩) hj
        have hPairD : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
          (hxAn.differentiableAt.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
        have hComp : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q (F p.1) a b p.2) j)
            ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) j) (F x, z)).comp
              (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
                (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
          simpa only [Function.comp_def] using hQAt.2.hasFDerivAt.comp (x, z) hPairD
        dsimp only [Cpb, calibratedAffineBasePullback]
        rw [hComp.fderiv]
        change fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) j) (F x, z)
          (fderiv ℂ F x v, w) = y
        rw [hv]; exact hvw
  -- 2. `IsCalibratedAffineSkyLift` for `pb F C₂`
  have hLiftPb : IsCalibratedAffineSkyLift Cpb.O Cpb.phi Cpb.c Cpb.Q Cpb.a Cpb.tau := by
    filter_upwards [hT_F.eventually hF0Lift, hFAn.eventually_analyticAt, hJacEv,
      hT_F.eventually (isOpen_interior.mem_nhds hF0Hol)] with x hLx hxAn hxDet hxHol
    obtain ⟨hFinj, _⟩ := hF_inj_surj hxDet
    have hPairD : ∀ z, HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
        (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
          (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) := fun z =>
      (hxAn.differentiableAt.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
    refine ⟨?_, hLx.2.1, hLx.2.2.1, hLx.2.2.2.1, ?_⟩
    · intro a b z i hi
      exact (hLx.1 a b z i hi).comp (x, z) (hPairD z).differentiableAt
    · intro a b z i hi v w hker hvw
      have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 a b (F x, z) ⟨interior_subset hxHol, mem_univ _⟩) hi
      have hCompQ : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q (F p.1) a b p.2) i)
          ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) i) (F x, z)).comp
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
        simpa only [Function.comp_def] using hQAt.2.hasFDerivAt.comp (x, z) (hPairD z)
      have hCompT : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => C₂.tau (F p.1) a b p.2 i)
          ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => C₂.tau p.1 a b p.2 i) (F x, z)).comp
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
        simpa only [Function.comp_def] using (hLx.1 a b z i hi).hasFDerivAt.comp (x, z) (hPairD z)
      dsimp only [Cpb, calibratedAffineBasePullback] at hker ⊢
      rw [hCompQ.fderiv] at hker
      change fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 a b p.2) i) (F x, z)
        (fderiv ℂ F x v, w) = 0 at hker
      have hvw' : (fderiv ℂ F x v, w) ≠ 0 := fun h0 => hvw (Prod.ext
        (hFinj ((congrArg Prod.fst h0).trans (map_zero _).symm))
        (show w = 0 from congrArg Prod.snd h0))
      rw [hCompT.fderiv]
      exact hLx.2.2.2.2 a b z i hi (fderiv ℂ F x v) w hker hvw'
  -- 3. `CalibratedAffineRecovers Cpb (pullback F g₂)` AND central isometric marking `hMark0Pb`!
  have hRecPb : CalibratedAffineRecovers Cpb (ActualNonlinearMetricPullback.pullback F g₂) := by
    refine ⟨?_, ?_⟩
    · -- Analyticity of `pullback F g₂` at `0`
      have hJEntry : ∀ p q : Index, AnalyticAt ℂ (fun x => ActualNonlinearMetricPullback.jacobian F x p q) 0 := by
        intro p q
        have h1 : (fun x => ActualNonlinearMetricPullback.jacobian F x p q) =
            fun x => fderiv ℂ F x (Pi.single (M := fun _ : Index => ℂ) q (1 : ℂ)) p := by
          funext x; simp [ActualNonlinearMetricPullback.jacobian, LinearMap.toMatrix'_apply]
        rw [h1]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).analyticAt _).comp
          (((ContinuousLinearMap.apply ℂ Point (Pi.single (M := fun _ : Index => ℂ) q (1 : ℂ))).analyticAt _).comp hFAn.fderiv)
      have hgEntry : ∀ l k : Index, AnalyticAt ℂ (fun x => g₂ (F x) l k) 0 := fun l k => (hg₂An l k).comp hFAn
      intro p q
      unfold ActualNonlinearMetricPullback.pullback
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.analyticAt_fun_sum Finset.univ fun k _ => ?_
      refine AnalyticAt.mul ?_ (hJEntry k q)
      refine Finset.analyticAt_fun_sum Finset.univ fun l _ => ?_
      exact (hJEntry l p).mul (hgEntry l k)
    · filter_upwards [hT_F.eventually hF0Rec, hT_F.eventually hF0Lift, hFAn.eventually_analyticAt, hJacEv,
        hT_F.eventually (isOpen_interior.mem_nhds hF0Hol)] with x hRx hLx hxAn hxDet hxHol
      refine ⟨fun p q => ?_, ?_, fun ab1 ab2 z i hi v w hker u => ?_⟩
      · unfold ActualNonlinearMetricPullback.pullback
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hRx.1 l k]; ring
      · unfold ActualNonlinearMetricPullback.pullback
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        exact mul_ne_zero (mul_ne_zero hxDet hRx.2.1) hxDet
      · have hPairD : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
            (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
              (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
          (hxAn.differentiableAt.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
        have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 ab1 ab2 (F x, z) ⟨interior_subset hxHol, mem_univ _⟩) hi
        have hCompQ : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q (F p.1) ab1 ab2 p.2) i)
            ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 ab1 ab2 p.2) i) (F x, z)).comp
              (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
                (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
          simpa only [Function.comp_def] using hQAt.2.hasFDerivAt.comp (x, z) hPairD
        have hCompT : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => C₂.tau (F p.1) ab1 ab2 p.2 i)
            ((fderiv ℂ (fun p : MPt × (ℂ × ℂ) => C₂.tau p.1 ab1 ab2 p.2 i) (F x, z)).comp
              (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
                (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ)))) (x, z) := by
          simpa only [Function.comp_def] using (hLx.1 ab1 ab2 z i hi).hasFDerivAt.comp (x, z) hPairD
        dsimp only [Cpb, calibratedAffineBasePullback] at hker ⊢
        rw [hCompQ.fderiv] at hker
        change fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q p.1 ab1 ab2 p.2) i) (F x, z)
          (fderiv ℂ F x v, w) = 0 at hker
        rw [cal_metricPair_pullback]
        unfold affineVerticalPairing
        dsimp only [Cpb, calibratedAffineBasePullback]
        rw [hCompT.fderiv, cal_skyKod_pullback hObj₂.1.1 hxAn.differentiableAt
          (hHol2 ab1 ab2 (F x, z) ⟨interior_subset hxHol, mem_univ _⟩) hi u]
        exact hRx.2.2 ab1 ab2 z i hi (fderiv ℂ F x v) w hker (fderiv ℂ F x u)
  have hMark0Pb : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord Cpb.phi (Cpb.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
        ∀ u : MPt, affineVerticalPairing Cpb 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u := by
    intro ab1 ab2 z i hi v w hker u
    rw [← hPb0]
    exact (hRecPb.2.self_of_nhds.2.2 ab1 ab2 z i hi v w hker u).symm
  -- 4. Ordered rulings `hRul1Pb`, `hRul2Pb` transferred from `S₂_pb` via `h₂`!
  have hKodTransfer : ∀ (a b : Bool) (z : ℂ × ℂ) (i : κ), AtlasInChart C₂.O (C₂.Q (F 0) a b z) i →
      let a' := (r₁0 a z.1).1; let b' := (r₂0 b z.2).1; let z' := ((r₁0 a z.1).2, (r₂0 b z.2).2)
      ∃ (j : κ') (μ : ℂ), μ ≠ 0 ∧ AtlasInChart O_S (Q_S (F 0) a' b' z') j ∧
        ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v a b z i =
          μ * skyKod phi_S alpha_S (fun u => Q_S (F u)) 0 v a' b' z' j := by
    intro a b z i hi a' b' z'
    have hh₂0 : h₂.base (F 0) = F 0 := hh₂Id.self_of_nhds
    have hh₂d : fderiv ℂ h₂.base (F 0) = ContinuousLinearMap.id ℂ MPt := by rw [hh₂Id.fderiv_eq, fderiv_id]
    obtain ⟨⟨i₀, y₀⟩, hp₀S, hy₀V, hfp₀⟩ := hr0 a b z
    rw [hh₂0] at hfp₀
    let j : κ' := (C₂'.Q (F 0) a' b' z').1
    have hjC2' : AtlasInChart C₂'.O (C₂'.Q (F 0) a' b' z') j := by
      have hSelf := hSky2'0.1 a' b' z' a' b' z' ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      exact hSelf.1
    have hjf : AtlasInChart C₂'.O (h₂.f (i₀, y₀)) j := (cal_atlasInChart_of_same hObj₂'.1.1 (cal_atlasSame_symm hObj₂'.1.1 hfp₀) hjC2').1
    have hi₀ : AtlasInChart C₂.O (C₂.Q (F 0) a b z) i₀ := hp₀S.1
    have hy₀Eq : atlasCoord C₂.phi (C₂.Q (F 0) a b z) i₀ = y₀ := hp₀S.2
    have hUnit := hh₂.2.2.2.2.2.2.2.2.2.2.1 i₀ y₀ j hy₀V hjf
    have hK := hKod0 a b z i₀ j (h₂.unit i₀ j y₀) hi₀ (by rw [hy₀Eq]; exact hy₀V) (by rw [hy₀Eq]; exact hjf)
      (by rw [hy₀Eq]; exact hUnit.2) a' b' z' (by rw [hy₀Eq, hh₂0]; exact hfp₀) (by rw [hh₂0]; exact hjC2')
    rw [hh₂0, hh₂d] at hK
    have hjO_S : AtlasInChart O_S (C₂'.Q (F 0) a' b' z') j := by rw [hO₂'eq] at hjC2'; exact hjC2'.1.1
    have hjQS : AtlasInChart O_S (Q_S (F 0) a' b' z') j :=
      (cal_atlasInChart_of_same hS₂.1.1.1 (hQsame0.self_of_nhds a' b' z') hjO_S).1
    have hci₀i : C₂.c i₀ i y₀ ≠ 0 := by
      have hO := (cal_atlasInChart_of_same hObj₂.1.1 hp₀S hi).1
      have hji := hObj₂.1.1.2.2.2.2.1 i₀ i hO
      have hcoc := hObj₂.1.2.1.1.2.2 i₀ i i₀ y₀ hO hji
      rw [hObj₂.1.2.1.1.2.1 i₀ y₀ ((hObj₂.1.1.2.1 i₀ i).2 hO)] at hcoc
      exact right_ne_zero_of_mul (by rw [hcoc]; exact one_ne_zero)
    refine ⟨j, C₂.c i₀ i y₀ * (h₂.unit i₀ j y₀)⁻¹, mul_ne_zero hci₀i (inv_ne_zero hUnit.1), hjQS, fun v => ?_⟩
    have h1 := cal_skyKod_pullback (α := C₂.alpha) hObj₂.1.1 hFAn.differentiableAt
      (hHol2 a b (F 0, z) ⟨interior_subset hF0Hol, mem_univ _⟩) hi v
    have h2 := cal_skyKod_chart_change hObj₂.1.1 hObj₂.1.2.1
      (hHol2 a b (F 0, z) ⟨interior_subset hF0Hol, mem_univ _⟩) hi₀ hi (fderiv ℂ F 0 v)
    rw [hy₀Eq] at h2
    have h3 := hK (fderiv ℂ F 0 v)
    rw [ContinuousLinearMap.id_apply] at h3
    have h5 : skyKod phi_S alpha_S (fun u => Q_S (F u)) 0 v a' b' z' j =
        skyKod C₂'.phi C₂'.alpha C₂'.Q (F 0) (fderiv ℂ F 0 v) a' b' z' j := by
      have hCh := (hChart2'0 a' b' z' j hjC2').1
      have hFixZ' : DifferentiableAt ℂ (fun u : MPt => (u, z')) (F 0) :=
        (hasFDerivAt_prodMk_left (F 0) z').differentiableAt
      have hEv2 : (fun u => atlasCoord phi_S (Q_S (F u) a' b' z') j) =ᶠ[𝓝 (0 : MPt)]
          fun u => atlasCoord C₂'.phi (C₂'.Q (F u) a' b' z') j := by
        filter_upwards [hT_F.eventually (hFixZ'.continuousAt.tendsto.eventually hCh),
          hT_F.eventually hQsame0] with u hu1 hu2
        have hInO : AtlasInChart O_S (C₂'.Q (F u) a' b' z') j := by rw [hO₂'eq] at hu1; exact hu1.1.1
        rw [hφ₂'eq]
        exact (cal_atlasInChart_of_same hS₂.1.1.1 (hu2 a' b' z') hInO).2
      have hQ2'D : DifferentiableAt ℂ (fun u => atlasCoord C₂'.phi (C₂'.Q u a' b' z') j) (F 0) := by
        simpa only [Function.comp_def] using
          ((hChart2'0 a' b' z' j hjC2').2.differentiableAt (by decide)).comp (F 0) hFixZ'
      have hComp : HasFDerivAt (fun u => atlasCoord C₂'.phi (C₂'.Q (F u) a' b' z') j)
          ((fderiv ℂ (fun u => atlasCoord C₂'.phi (C₂'.Q u a' b' z') j) (F 0)).comp (fderiv ℂ F 0)) 0 :=
        hQ2'D.hasFDerivAt.comp 0 hFAn.differentiableAt.hasFDerivAt
      unfold skyKod
      rw [hEv2.fderiv_eq, hComp.fderiv, ContinuousLinearMap.comp_apply, ← hα₂'eq]
      dsimp only
      have h0 : atlasCoord phi_S (Q_S (F 0) a' b' z') j = atlasCoord C₂'.phi (C₂'.Q (F 0) a' b' z') j :=
        hEv2.self_of_nhds
      rw [h0]
    dsimp only [Cpb, calibratedAffineBasePullback]
    rw [h1, h2, h5]
    have hInv : skyKod C₂.phi C₂.alpha C₂.Q (F 0) (fderiv ℂ F 0 v) a b z i₀ =
        (h₂.unit i₀ j y₀)⁻¹ * skyKod C₂'.phi C₂'.alpha C₂'.Q (F 0) (fderiv ℂ F 0 v) a' b' z' j := by
      rw [h3, ← mul_assoc, inv_mul_cancel₀ hUnit.1, one_mul]
    rw [hInv, mul_assoc]
  have hRul1Pb : ∀ (b : Bool) (z2 : ℂ), ∃ pi : Fin 2 → ℂ, pi ≠ 0 ∧
      ∀ (ab1 : Bool) (z1 : ℂ) (j : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 b (z1, z2)) j →
        ∃ lam : Fin 2 → ℂ, ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v ab1 b (z1, z2) j = rayKodModel lam pi v := by
    intro b z2
    obtain ⟨pi, hpiNz, hpi⟩ := hS₂pb.2.2.1 (r₂0 b z2).1 (r₂0 b z2).2
    refine ⟨pi, hpiNz, fun ab1 z1 i hi => ?_⟩
    obtain ⟨j, μ, _, hjS, hEq⟩ := hKodTransfer ab1 b (z1, z2) i hi
    obtain ⟨lam, hlam⟩ := hpi (r₁0 ab1 z1).1 (r₁0 ab1 z1).2 j hjS
    exact ⟨μ • lam, fun v => by rw [hEq v, hlam v, cal_rayKodModel_smul_left]⟩
  have hRul2Pb : ∀ (ab1 : Bool) (z1 : ℂ), ∃ lam : Fin 2 → ℂ, lam ≠ 0 ∧
      ∀ (b : Bool) (z2 : ℂ) (j : κ), AtlasInChart Cpb.O (Cpb.Q 0 ab1 b (z1, z2)) j →
        ∃ pi : Fin 2 → ℂ, ∀ v : MPt, skyKod Cpb.phi Cpb.alpha Cpb.Q 0 v ab1 b (z1, z2) j = rayKodModel lam pi v := by
    intro ab1 z1
    obtain ⟨lam, hlamNz, hlam⟩ := hS₂pb.2.2.2 (r₁0 ab1 z1).1 (r₁0 ab1 z1).2
    refine ⟨lam, hlamNz, fun b z2 i hi => ?_⟩
    obtain ⟨j, μ, _, hjS, hEq⟩ := hKodTransfer ab1 b (z1, z2) i hi
    obtain ⟨pi, hpi⟩ := hlam (r₂0 b z2).1 (r₂0 b z2).2 j hjS
    exact ⟨μ • pi, fun v => by rw [hEq v, hpi v, cal_rayKodModel_smul_right]⟩
  -- 5. `IsCalibratedAffineProjectiveExt` for `pb F C₂`
  have hExtPb : IsCalibratedAffineProjectiveExt Cpb := by
    obtain ⟨W_F', hWF'sub, hWF'open, h0WF'⟩ := _root_.mem_nhds_iff.mp hFAn.eventually_analyticAt
    let W_pb : Set MPt := W_F' ∩ F ⁻¹' interior W_ext
    have hContOn : ContinuousOn F W_F' := fun x hx => (hWF'sub hx).continuousAt.continuousWithinAt
    have hDiffOn : DifferentiableOn ℂ F W_F' := fun x hx => (hWF'sub hx).differentiableAt.differentiableWithinAt
    have hWpbOpen' : IsOpen W_pb := hContOn.isOpen_inter_preimage hWF'open isOpen_interior
    have h0Wpb : (0 : MPt) ∈ W_pb := ⟨h0WF', hF0Ext⟩
    refine ⟨W_pb, hWpbOpen'.mem_nhds h0Wpb, ?_⟩
    intro i zc ab1 ab2 gamma z e f D Sgr hTSG tauRay kappa u0 hu0D hgamW
    let D' : Set ℂ := D ∩ gamma ⁻¹' W_F'
    have hD'open : IsOpen D' := hTSG.2.2.2.1.continuousOn.isOpen_inter_preimage hTSG.2.2.1 hWF'open
    have hu0D' : u0 ∈ D' := ⟨hu0D, hgamW.1⟩
    have hTSG' : IsTangentSkyGraph C₂.O C₂.phi C₂.alpha C₂.Q i zc ab1 ab2 (fun u => F (gamma u)) z e f D' Sgr :=
      ⟨hTSG.1, hTSG.2.1, hD'open,
       fun u hu => (hDiffOn _ hu.2).comp u ((hTSG.2.2.2.1 u hu.1).mono Set.inter_subset_left) (fun _ hy => hy.2),
       hTSG.2.2.2.2.1.mono Set.inter_subset_left,
       hTSG.2.2.2.2.2.1.mono Set.inter_subset_left,
       fun u hu => hTSG.2.2.2.2.2.2 u hu.1⟩
    have hRes := hExt2 i zc ab1 ab2 (fun u => F (gamma u)) z e f D' Sgr hTSG' u0 hu0D' (interior_subset hgamW.2)
    refine ⟨hRes.1, hRes.2.1, hRes.2.2.1, fun y1 y2 hy1 hy2 hy1Nz hWNz => ?_⟩
    exact hRes.2.2.2 y1 y2 ⟨hD'open, hy1.2.1.mono Set.inter_subset_left, fun u hu => hy1.2.2 u hu.1⟩
      ⟨hD'open, hy2.2.1.mono Set.inter_subset_left, fun u hu => hy2.2.2 u hu.1⟩ hy1Nz hWNz
  -- 6. Numerical invariant `hLamPb` via auxiliary calibrated affine realization `C_aux` of `S₂_pb`!
  obtain ⟨_, _, C_aux, _, hObjAux, hRecAux, _, _, _⟩ :=
    cal_clause1a hProj hRecog hCalCard Λ κ' hFinκ' _ hS₂pb _ hRS₂pb
  have hLamPb : ∀ g' : MetricField, CalibratedAffineRecovers Cpb g' →
      normalProlongationLambda g' (fun _ => 1) 0 = Λ := by
    intro g' hRec'
    have hgEq : g' =ᶠ[𝓝 (0 : MPt)] ActualNonlinearMetricPullback.pullback F g₂ :=
      (hProj.2.2.1.2.1 κ Cpb hIncPb hObj₂.2.2.2.1 hLiftPb hMark0Pb).2.1 g' _ hRec' hRecPb
    have hRecAux' : CalibratedAffineRecovers C_aux g' := by
      refine ⟨hRec'.1, ?_⟩
      filter_upwards [hgEq, hRecAux.2] with x hx hA; rw [hx]; exact hA
    exact hObjAux.2.2.2.2.2.2.2.2.2.2 g' hRecAux'
  exact ⟨⟨hIncPb, hRul1Pb, hRul2Pb, hObj₂.2.2.2.1, hLiftPb, hObj₂.2.2.2.2.2.1, hObj₂.2.2.2.2.2.2.1,
    hObj₂.2.2.2.2.2.2.2.1, hMark0Pb, hExtPb, hLamPb⟩, hRecPb⟩


/-- §8.3 (2a) on the same ray and recovered metric, without the aggregate Hom proof. -/
private theorem dotS2RayAdmissibleNormalChartWithoutHomAggregate
    (h0Ray : T_4_3_ray_recognition)
    (h0Mark : T_4_3_marked_einstein_germ_congr)
    (h0Hom : T_8_3_general_germ_physical_hom_v1)
    (h0RayPB : T_8_3_ray_affine_pullback_v1)
    (Λ : ℂ) (κ : Type) (hκ : Fintype κ)
    (S₂ : RayTuple κ) (hS₂ : IsRayObjectT Λ S₂)
    (g₂ : MetricField) (hg₂ : RayRecoversT S₂ g₂) :
      (∃ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
        IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) ∧
      (∀ (hN₂ : MetricField) (ρ₀ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
        IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₀ E₂ φ₂ ψ₂ →
        ∃ ρ₂ > 0, ρ₂ ≤ ρ₀ ∧ IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) := by
  have hRecogn := (h0Ray Λ κ hκ S₂ hS₂).1
  obtain ⟨gAnchor, hRecAnchor, hMarkAnchor⟩ := hRecogn.1
  have hMark₂ := h0Mark Λ g₂ gAnchor (hRecogn.2 g₂ gAnchor hg₂ hRecAnchor) hMarkAnchor
  constructor
  · obtain ⟨hN₂, ρ₀, E₂, φ₂, ψ₂, hNorm, hRad, hφ_ana, hφ_0, hφ_d,
      hψ_ana, hψ_0, hψ_d, hψφ, hφψ, hball, _, _⟩ := (h0Hom.1 Λ g₂ hMark₂).1
    obtain ⟨ρ₂, _, _, hAdm⟩ := h0RayPB.1 Λ κ hκ S₂ hS₂ g₂ hg₂ hN₂ ρ₀ E₂ φ₂ ψ₂
      ⟨hNorm, hRad, hφ_ana, hφ_0, hφ_d, hψ_ana, hψ_0, hψ_d, hψφ, hφψ, hball⟩
    exact ⟨hN₂, ρ₂, E₂, φ₂, ψ₂, hAdm⟩
  · intro hN₂ ρ₀ E₂ φ₂ ψ₂ hNC
    exact h0RayPB.1 Λ κ hκ S₂ hS₂ g₂ hg₂ hN₂ ρ₀ E₂ φ₂ ψ₂ hNC

private lemma h1_opCal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1


private lemma h1_normalChart_shrink {Λ : ℂ} {g hN : MetricField} {ρ₁ ρ₀ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hNC : IsCanonicalNormalChartOf Λ g hN ρ₁ E φ ψ) (h0 : 0 < ρ₀) (hle : ρ₀ ≤ ρ₁) :
    IsCanonicalNormalChartOf Λ g hN ρ₀ E φ ψ := by
  rcases hNC with ⟨hhN, hE, hφ0, hφz, hDφ, hψ0, hψz, hDψ, hψφ, hφψ, hBall⟩
  have hsub : Metric.ball (0 : Point) ρ₀ ⊆ Metric.ball (0 : Point) ρ₁ := Metric.ball_subset_ball hle
  refine ⟨⟨h0, hhN.2.1, fun x hx => hhN.2.2 x (hsub hx)⟩,
    ⟨hE.1, fun x hx => hE.2 x (hsub hx)⟩,
    hφ0, hφz, hDφ, hψ0, hψz, hDψ, hψφ, hφψ, fun x hx => hBall x (hsub hx)⟩


private lemma h1_rayRecovers_congr {ι : Type} {S : RayTuple ι} {g g' : MetricField}
    (hR : RayRecoversT S g) (heq : g' =ᶠ[𝓝 (0 : MPt)] g) : RayRecoversT S g' := by
  rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  rcases hR with ⟨E, A, ιI, ξ, Hm, hFr, hEq⟩
  exact ⟨E, A, ιI, ξ, Hm, hFr, heq.trans hEq⟩



theorem S_h_4c2c_same_calibrated_object_moving_admissibility_thin_v1_v1
    (h0Proj : T_5_7_d78_projective_jet_and_root_v1)
    (h0Aff : T_5_7_affine_recognition_v1)
    (h0Ray : T_4_3_ray_recognition)
    (h0Lift : T_4_3_incidence_angular_lift)
    (h0Chain : T_4_3_compared_kodaira_chain)
    (h0Sky : T_4_3_sky_coord_chart)
    (h0Cal : T_8_1_contact_dual_calibration_v1)
    (h0Mark : T_4_3_marked_einstein_germ_congr)
    (h0Hom : T_8_3_general_germ_physical_hom_v1)
    (h0RayPB : T_8_3_ray_affine_pullback_v1)
    (h0RayExists : T_4_2_b_ray_object_exists)
    : T_h_4c2c_same_calibrated_object_moving_admissibility_thin_v1 := by
  intro Lam ι _ O hO _C
  have hC : IsCalibratedAffineObject Lam (opToCalibratedAffine O) := h1_opCal hO
  let hProj := h0Proj
  obtain ⟨g, hRecg, hEg⟩ := (hProj.2.2.1.2.2 Lam ι (opToCalibratedAffine O) hC).1
  have hUniqG : ∀ g' : MetricField, CalibratedAffineRecovers (opToCalibratedAffine O) g' →
      g' =ᶠ[𝓝 (0 : MPt)] g :=
    fun g' hRec' => (hProj.2.2.1.2.1 ι (opToCalibratedAffine O) hC.1 hC.2.2.2.1
      hC.2.2.2.2.1 hC.2.2.2.2.2.2.2.2.1).2.1 g' g hRec' hRecg
  obtain ⟨κ, hFinκ, S, hS, hRS, _hCan⟩ := h0RayExists Lam g hEg
  constructor
  · obtain ⟨hN, ρ₀, E, φ, ψ, hRayAdm⟩ := (dotS2RayAdmissibleNormalChartWithoutHomAggregate h0Ray h0Mark h0Hom h0RayPB Lam κ hFinκ S hS g hRS).1
    obtain ⟨ρ, hρpos, hρle, hPB⟩ :=
      dotS2CalibratedPullbackAdmissibilityRealSlice h0Proj h0Aff h0Ray h0Lift h0Chain h0Sky h0Cal Lam ι κ hFinκ
        (opToCalibratedAffine O) S g hC hRecg hS hRS hN ρ₀ E φ ψ hRayAdm
    exact ⟨g,hN,ρ,E,φ,ψ,hRecg,hUniqG,h1_normalChart_shrink hRayAdm.1 hρpos hρle,hPB⟩
  · intro g' hN ρ₀ E φ ψ hg' hNC
    have hRS' : RayRecoversT S g' := h1_rayRecovers_congr hRS (hUniqG g' hg')
    obtain ⟨ρ₁,_hρ₁pos,hρ₁le,hRayAdm⟩ :=
      (dotS2RayAdmissibleNormalChartWithoutHomAggregate h0Ray h0Mark h0Hom h0RayPB Lam κ hFinκ S hS g' hRS').2 hN ρ₀ E φ ψ hNC
    obtain ⟨ρ,hρpos,hρle,hPB⟩ :=
      dotS2CalibratedPullbackAdmissibilityRealSlice h0Proj h0Aff h0Ray h0Lift h0Chain h0Sky h0Cal Lam ι κ hFinκ
        (opToCalibratedAffine O) S g' hC hg' hS hRS' hN ρ₁ E φ ψ hRayAdm
    exact ⟨ρ,hρpos,hρle.trans hρ₁le,h1_normalChart_shrink hRayAdm.1 hρpos hρle,hPB⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
