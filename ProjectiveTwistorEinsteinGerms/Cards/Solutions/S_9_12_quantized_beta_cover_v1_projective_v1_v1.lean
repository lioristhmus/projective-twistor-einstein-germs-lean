module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_beta_cover_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_rooted_relative_transversal_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_levi_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_affine_slice_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_darboux_inverse_edge_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_varying_beta_window_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- The moving slice and the actual J.6 entry. Each affine comparison
is read on the source H.1 window using the original ray coordinates,
the actual clock and the original tangent frame. The section, multiplier
and charts are jointly analytic even if the individually chosen models
and comparisons vary without any regularity in the passive parameter or the mark. -/
private def T_9_12_varying_beta_window_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    (∀ Λ g hg, IsValidJ6eCanonicalModelData Λ g (Can Λ g hg)) →
    (∀ Λ {ι α : Type} [Fintype α] (O : IndependentOperatorTuple ι)
      (root : H4OriginalRootAtEndpointV1 (α := α) O 0) (hO : IsIndependentOperatorObjectV2 Λ O),
      IsValidJ6eObjectBetaEntry Λ O root Can (β Λ O root hO)) →
    Thm912VaryingBetaWindowAtV1Projective Can β
end

-- Proof adapted from S_9_12_varying_beta_window_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology BigOperators

private abbrev projD (i : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i

private abbrev projX (i : Index) : MPt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) i

private def formD (y : P9Pt) : P9Pt →L[ℂ] ℂ :=
  projD 0 + y 2 • projD 1 + y 3 • projD 4

/-- A contact pullback with invertible multiplier has injective
differential, by the Levi pairing on the original contact plane. -/
private theorem regD (chain : T_4_2_sky_levi_chain)
    (α : P9Pt → (P9Pt →L[ℂ] ℂ)) (f : P9Pt → P9Pt) (m : P9Pt → ℂ) (y : P9Pt)
    (ha : DifferentiableAt ℂ α y)
    (hn : ∀ v, α y v = 0 → (∀ w, α y w = 0 → formDeriv α y v w = 0) → v = 0)
    (hf : AnalyticAt ℂ f y) (hm : AnalyticAt ℂ m y) (hu : m y ≠ 0)
    (h : ∀ᶠ z in 𝓝 y, ∀ v, p81ContactForm (f z) (fderiv ℂ f z v) = m z * α z v) :
    ∃ e : P9Pt ≃L[ℂ] P9Pt, HasFDerivAt f (e : P9Pt →L[ℂ] P9Pt) y := by
  have hd : DifferentiableAt ℂ formD (f y) :=
    ((differentiableAt_const _).add ((projD 2).differentiableAt.smul
      (differentiableAt_const _))).add ((projD 3).differentiableAt.smul (differentiableAt_const _))
  have ev (v w : P9Pt) (hv : α y v = 0) :
      fderiv ℂ (fun t => formD (f t) (fderiv ℂ f t v)) y w =
        m y * fderiv ℂ α y w v := by
    have eq : (fun t => formD (f t) (fderiv ℂ f t v)) =ᶠ[𝓝 y] (fun t => m t * α t v) :=
      h.mono fun _ ht => ht v
    have d := hm.differentiableAt.hasFDerivAt.fun_mul
      (ha.hasFDerivAt.clm_apply (hasFDerivAt_const v y))
    rw [eq.fderiv_eq,d.fderiv]
    simp [hv]
  have ker (v : P9Pt) (hv : fderiv ℂ f y v = 0) : v = 0 := by
    have hz := (h.self_of_nhds v).symm
    rw [hv] at hz
    have hzero : α y v = 0 :=
      (mul_eq_zero.mp (hz.trans (map_zero (formD (f y))))).resolve_left hu
    apply hn v hzero
    intro w hw
    have hc := chain _ f formD y hf.contDiffAt hd v w
    rw [ev w v hw,ev v w hzero,← mul_sub,hv] at hc
    have hz' : formDeriv formD (f y) 0 (fderiv ℂ f y w) = 0 := by simp [formDeriv]
    exact (mul_eq_zero.mp (hc.symm.trans hz')).resolve_left hu
  have inj : Function.Injective (fderiv ℂ f y) := by
    intro u v huv
    exact sub_eq_zero.mp (ker (u-v) (by rw [map_sub,huv,sub_self]))
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℂ f y).toLinearMap) rfl).mp inj
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ f y)
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  refine ⟨e,?_⟩
  rw [show (e : P9Pt →L[ℂ] P9Pt) = fderiv ℂ f y from ContinuousLinearEquiv.coe_ofBijective _ _ _]
  exact hf.differentiableAt.hasFDerivAt

private theorem orderD (j l : Index) (hne : l ≠ j) :
    ∃ e : Fin 4 ≃ Index, e 3 = j ∧ e 0 = l := by
  let a := (Fintype.equivFinOfCardEq (α := Index) (show Fintype.card Index = 4 by decide)).symm
  let b := a.trans (Equiv.swap (a 3) j)
  have hb : b 3 = j := Equiv.swap_apply_left _ _
  have hbj : j ≠ b 0 := fun h => (by decide : (3 : Fin 4) ≠ 0) (b.injective (hb.trans h))
  exact ⟨b.trans (Equiv.swap (b 0) l), by
    change Equiv.swap (b 0) l (b 3) = j
    rw [hb,Equiv.swap_apply_of_ne_of_ne hbj hne.symm], Equiv.swap_apply_left _ _⟩

private abbrev SpaceD := MPt × (ℂ × ℂ)

private theorem kodD {ι : Type} (Z : IndependentOperatorTuple ι) (a b : Bool)
    (i : ι) (n : SpaceD)
    (hsky : IsSkyAt Z.OY Z.phiY Z.alphaY Z.cY Z.Q n.1)
    (hvis : AtlasInChart Z.OY (Z.Q n.1 a b n.2) i)
    (hD : ∀ i, ∀ y ∈ Z.UY i, ∀ w, Z.alphaY i y w = p81ContactForm y w)
    (hat : IsHoloAtlas 5 Z.UY Z.OY Z.phiY)
    (Y : SpaceD → P9Pt) (defY : Y = fun n => atlasCoord Z.phiY (Z.Q n.1 a b n.2) i)
    (hy : AnalyticAt ℂ Y n) (z : P9Pt) (S : P9Pt → SpaceD) (hS : AnalyticAt ℂ S z)
    (hSn : S z = n) (hys : (Y ∘ S) =ᶠ[𝓝 z] id) (v : P9Pt) :
    p81ContactForm z v = ∑ l, skyKod Z.phiY Z.alphaY Z.Q n.1 (Pi.single l 1) a b n.2 i *
      (fderiv ℂ (fun t => (S t).1) z v) l := by
  subst Y
  let y := fun t : SpaceD => atlasCoord Z.phiY (Z.Q t.1 a b t.2) i
  have hzy : y n = z := by rw [← hSn]; exact hys.self_of_nhds
  have hmem : y n ∈ Z.UY i := (hat.2.1 i _).2 (hat.2.2.2.2.1 _ i hvis)
  let D := fderiv ℂ y n
  let u := fderiv ℂ S z v
  have hc : D u = v := by
    have dd : HasFDerivAt y D (S z) := by rw [hSn]; exact hy.differentiableAt.hasFDerivAt
    have hd := dd.comp z hS.differentiableAt.hasFDerivAt
    have he := congrArg (fun T : P9Pt →L[ℂ] P9Pt => T v)
      (hd.fderiv.symm.trans (hys.fderiv_eq.trans (fderiv_id (𝕜 := ℂ))))
    exact he
  have hd := hy.differentiableAt.hasFDerivAt.comp n.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) n.1 n.2)
  have hzero : Z.alphaY i (y n) (D (0,u.2)) = 0 := by
    have h := hsky.2.2.1 a b n.2 i hvis u.2
    change Z.alphaY i (y n) (fderiv ℂ (y ∘ (fun z => (n.1,z))) n.2 u.2) = 0 at h
    rw [hd.fderiv] at h
    exact h
  let A := (Z.alphaY i (y n)).comp (D.comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ)))
  have hrow (l : Index) : skyKod Z.phiY Z.alphaY Z.Q n.1 (Pi.single l 1) a b n.2 i =
      A (Pi.single l 1) := by
    have h := hy.differentiableAt.hasFDerivAt.comp n.1
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) n.1 n.2)
    change Z.alphaY i (y n) (fderiv ℂ (y ∘ (fun x => (x,n.2))) n.1 (Pi.single l 1)) = _
    rw [h.fderiv]
    rfl
  have hfst : fderiv ℂ (fun t => (S t).1) z v = u.1 := by
    have h := (hasFDerivAt_fst (𝕜 := ℂ) (p := S z)).comp z hS.differentiableAt.hasFDerivAt
    change fderiv ℂ (Prod.fst ∘ S) z v = _
    rw [h.fderiv]
    rfl
  have hv : u.1 = ∑ l : Index, u.1 l • (Pi.single l (1 : ℂ) : MPt) := by
    ext l
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    p81ContactForm z v = Z.alphaY i (y n) (D u) := by rw [hD i (y n) hmem,hzy,hc]
    _ = A u.1 := by
      have e : D u = D (u.1,0) + D (0,u.2) := by rw [← map_add]; simp
      rw [e,map_add,hzero,add_zero]
      rfl
    _ = _ := by
      conv_lhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hrow l,hfst,map_smul,smul_eq_mul,mul_comm]

private theorem sliceD (X : P9Pt → MPt) (K : P9Pt → Index → ℂ)
    (z : P9Pt) (e : Fin 4 ≃ Index)
    (hx : AnalyticAt ℂ X z) (hk : ∀ l, AnalyticAt ℂ (fun t => K t l) z)
    (hu : K z (e 0) ≠ 0) (hzero : ∀ v, fderiv ℂ X z v (e 3) = 0)
    (hp : ∀ v, p81ContactForm z v = ∑ l, K z l * fderiv ℂ X z v l) :
    let f := fun t =>
      (![X t (e 0),X t (e 1),K t (e 1) / K t (e 0),
        K t (e 2) / K t (e 0),X t (e 2)] : P9Pt)
    ∀ v, p81ContactForm (f z) (fderiv ℂ f z v) = (K z (e 0))⁻¹ * p81ContactForm z v := by
  intro f v
  have hf : AnalyticAt ℂ f z := by
    refine AnalyticAt.pi fun l => ?_
    fin_cases l
    · exact ((projX (e 0)).analyticAt _).comp hx
    · exact ((projX (e 1)).analyticAt _).comp hx
    · exact (hk (e 1)).div (hk (e 0)) hu
    · exact (hk (e 2)).div (hk (e 0)) hu
    · exact ((projX (e 2)).analyticAt _).comp hx
  have pr (i : Fin 5) (j : Fin 4) (h : (projD i ∘ f) = (projX (e j) ∘ X)) :
      fderiv ℂ f z v i = fderiv ℂ X z v (e j) := by
    have h₁ := (projD i).hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt
    rw [h] at h₁
    have h₂ := (projX (e j)).hasFDerivAt.comp z hx.differentiableAt.hasFDerivAt
    exact congrArg (fun T : P9Pt →L[ℂ] ℂ => T v) (h₁.unique h₂)
  rw [hp v,← Equiv.sum_comp e (fun l => K z l * fderiv ℂ X z v l),Fin.sum_univ_four,hzero]
  change fderiv ℂ f z v 0 + K z (e 1) / K z (e 0) * fderiv ℂ f z v 1 +
    K z (e 2) / K z (e 0) * fderiv ℂ f z v 4 = _
  rw [pr 0 0 rfl,pr 1 1 rfl,pr 4 2 rfl]
  field_simp
  ring

private theorem constD (X : P9Pt → MPt) (z : P9Pt) (j : Index) (t : ℂ)
    (hx : AnalyticAt ℂ X z) (he : ∀ᶠ w in 𝓝 z, X w j = t) :
    ∀ v, fderiv ℂ X z v j = 0 := by
  have h : (projX j ∘ X) =ᶠ[𝓝 z] fun _ => t := he
  have d := (projX j).hasFDerivAt.comp z hx.differentiableAt.hasFDerivAt
  intro v
  exact congrArg (fun T : P9Pt →L[ℂ] ℂ => T v) (d.fderiv.symm.trans
    (h.fderiv_eq.trans (hasFDerivAt_const t z).fderiv))

private theorem atRightD {B W : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (u : B × P9Pt) {g : B × P9Pt → W} (h : AnalyticAt ℂ g u) :
    AnalyticAt ℂ (fun w => g (u.1,w)) u.2 :=
  h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

private theorem evRightD {B : Type} [TopologicalSpace B]
    (u : B × P9Pt) {P : B × P9Pt → Prop} (h : ∀ᶠ u' in 𝓝 u, P u') :
    ∀ᶠ w in 𝓝 u.2, P (u.1,w) :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually h

private theorem boxD {B : Type} [NormedAddCommGroup B]
    (z : B × P9Pt) {P : B × P9Pt → Prop} (h : ∀ᶠ t in 𝓝 z, P t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Metric.ball z.1 r ×ˢ Metric.ball z.2 r, P t := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r,hr,fun t ht => hb ?_⟩
  exact (show dist t z < r by
    rw [Prod.dist_eq]
    exact max_lt ht.1 ht.2)

private theorem windowVisible {ι : Type} (C : CalibratedAffineTuple ι)
    (h : IsHoloAtlas 5 C.U C.O C.phi) {p q : ι × (Fin 5 → ℂ)}
    (same : AtlasSame C.O C.phi p q) (i : ι) :
    AtlasInChart C.O p i → AtlasInChart C.O q i := by
  intro hp
  have back : q.2 ∈ C.O q.1 p.1 := by
    rw [← same.2]
    exact h.2.2.2.2.1 p.1 q.1 same.1
  have backEq : C.phi q.1 p.1 q.2 = p.2 := by
    rw [← same.2]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 same.1
  exact (h.2.2.2.2.2.2.1 q.1 p.1 i q.2 back (by rwa [backEq])).1

private theorem windowLiftGerm {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau) :
    ∀ᶠ x in 𝓝 (0 : MPt), H1ActualAffineSkyLiftAtV1 C x (C.tau x) := by
  filter_upwards [hInc.2.2.2, hLift] with x hAt hτ
  refine ⟨?_, ?_, ?_, hτ.2.2.2.1⟩
  · intro a b i z hz
    exact ((hτ.1 a b z i hz).comp z
      ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
  · intro b z i hr hi
    have hSame := hAt.1 false b z true b (z.1⁻¹,z.2)
      ⟨Or.inr ⟨by decide,hr,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    exact hτ.2.1 b z i hr hi (windowVisible C hInc.1 hSame i hi)
  · intro a z i hz hi
    have hSame := hAt.1 a false z a true (z.1,z.2⁻¹)
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hz,rfl⟩⟩
    exact hτ.2.2.1 a z i hz hi (windowVisible C hInc.1 hSame i hi)

private def windowData {ι : Type} (O : IndependentOperatorTuple ι)
    (σ : Bool × Bool) (i : ι) (e : Fin 4 ≃ Index) (S : P9Pt → MPt × (ℂ × ℂ))
    (Φ : P9Pt → P9Pt) (m T : P9Pt → ℂ) (y₀ : P9Pt) : Prop :=
  ∀ᶠ y in 𝓝 y₀,
    let x := (S y).1
    let z := (S y).2
    let k := fun t => skyKod O.phiY O.alphaY O.Q x (Pi.single t 1) σ.1 σ.2 z i
    AtlasInChart O.OY (O.Q x σ.1 σ.2 z) i ∧
    atlasCoord O.phiY (O.Q x σ.1 σ.2 z) i = y ∧
    (H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine O) x (O.tau x) →
      T y = O.tau x σ.1 σ.2 z i) ∧
    thm912SliceCodeV1 e x k = Φ y ∧ (k (e 0))⁻¹ = m y

/-- Differentiate in the old coordinates after undoing the mark.
Only the inverse on the original germ is needed. -/
private theorem windowKod {ι : Type} (O : IndependentOperatorTuple ι)
    (P R : MPt → MPt) (x : MPt) (σ : Bool × Bool) (i : ι) (z : ℂ × ℂ)
    (hr : DifferentiableAt ℂ R x) (hp : ∀ᶠ u in 𝓝 x, P (R u) = u)
    (hq : DifferentiableAt ℂ
      (fun u => atlasCoord O.phiY (O.Q (P u) σ.1 σ.2 z) i) (R x)) (v : MPt) :
    skyKod O.phiY O.alphaY (O.Q ∘ P) (R x) (fderiv ℂ R x v) σ.1 σ.2 z i =
    skyKod O.phiY O.alphaY O.Q x v σ.1 σ.2 z i := by
  let F := fun u => atlasCoord O.phiY (O.Q u σ.1 σ.2 z) i
  have he : F =ᶠ[𝓝 x] (F ∘ P) ∘ R := hp.mono fun u hu => congrArg F hu.symm
  have hd : fderiv ℂ F x = (fderiv ℂ (F ∘ P) (R x)).comp (fderiv ℂ R x) :=
    he.fderiv_eq.trans (fderiv_comp x (show DifferentiableAt ℂ (F ∘ P) (R x) from hq) hr)
  change O.alphaY i (F (P (R x))) (fderiv ℂ (F ∘ P) (R x) (fderiv ℂ R x v)) =
    O.alphaY i (F x) (fderiv ℂ F x v)
  rw [hp.self_of_nhds,hd]
  rfl

private theorem windowCode (k k' : MPt → ℂ) (x : MPt) (μ : ℂ)
    (hne : μ ≠ 0) (h : ∀ v, k' v = μ * k v) (e : Fin 4 ≃ Index) :
    thm912SliceCodeV1 e x (fun t => k' (Pi.single t 1)) =
      thm912SliceCodeV1 e x (fun t => k (Pi.single t 1)) ∧
    (k' (Pi.single (e 0) 1))⁻¹ * μ = (k (Pi.single (e 0) 1))⁻¹ := by
  constructor
  · simp only [thm912SliceCodeV1, h, mul_div_mul_left _ _ hne]
  · rw [h, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Put the fixed-mark comparison on the analytic section of the
original family. The target sky point obtained from incidence serves
all tangent directions, the affine equation, and both graph relations. -/
private theorem windowLeg (chart : T_4_3_sky_coord_chart)
    {ι κ : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    {P R : MPt → MPt} {σ : Bool × Bool} {i : ι} {e : Fin 4 ≃ Index}
    {S : P9Pt → MPt × (ℂ × ℂ)} {Φ : P9Pt → P9Pt} {m T : P9Pt → ℂ} {y₀ : P9Pt}
    {D : CalibratedAffineTuple κ} {h : CalibratedAffineHom ι κ}
    (data : windowData O σ i e S Φ m T y₀) (hs : ContinuousAt S y₀)
    (hp₀ : P 0 = (S y₀).1) (hr₀ : R (S y₀).1 = 0)
    (hr : AnalyticAt ℂ R (S y₀).1) (hp : ∀ᶠ x in 𝓝 (S y₀).1, P (R x) = x)
    (ho : IsCalibratedAffineObject Λ (opToCalibratedAffine (h4ReindexPointV1 O P)))
    (hb : h.base = id)
    (hcomp : Thm912SliceTransportV1 (opToCalibratedAffine (h4ReindexPointV1 O P)) D h) :
    Thm912LegInWindowV1 O D h R σ i e S Φ m T y₀ := by
  let C := opToCalibratedAffine (h4ReindexPointV1 O P)
  have hi₀ : AtlasInChart C.O (C.Q 0 σ.1 σ.2 (S y₀).2) i := by
    change AtlasInChart O.OY (O.Q (P 0) σ.1 σ.2 (S y₀).2) i
    rw [hp₀]
    exact data.self_of_nhds.1
  obtain ⟨l,j,hj⟩ := hcomp σ.1 σ.2 (S y₀).2 i hi₀
  refine ⟨hb,l,j,?_⟩
  have hx : Tendsto (fun y => (S y).1) (𝓝 y₀) (𝓝 (S y₀).1) := hs.fst
  have hR : Tendsto (fun y => R (S y).1) (𝓝 y₀) (𝓝 0) := by
    rw [← hr₀]
    exact hr.continuousAt.tendsto.comp hx
  have ht : Tendsto (fun y => (R (S y).1,(S y).2)) (𝓝 y₀) (𝓝 (0,(S y₀).2)) :=
    hR.prodMk_nhds hs.snd
  have hL := windowLiftGerm C ho.1 ho.2.2.2.2.1
  have hC := chart ι C.U C.O C.phi C.alpha C.c C.Q ho.1
  filter_upwards [ht.eventually hj,hR.eventually hL,hR.eventually hC,
    hx.eventually hr.eventually_analyticAt,hx.eventually hp.eventually_nhds,data]
    with y hm hlift hchart hrx hpx hd
  let x := (S y).1
  let z := (S y).2
  have hp' : P (R x) = x := hpx.self_of_nhds
  have hold : H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine O) (P (R x)) (O.tau (P (R x))) :=
    ⟨hlift.holo,hlift.first,hlift.second,hlift.overlap⟩
  rw [hp'] at hold
  have htau : T y = O.tau x σ.1 σ.2 z i := hd.2.2.1 hold
  have hi : AtlasInChart O.OY (O.Q x σ.1 σ.2 z) i := hd.1
  have hy : atlasCoord O.phiY (O.Q x σ.1 σ.2 z) i = y := hd.2.1
  have hv : AtlasInChart C.O (C.Q (R x) σ.1 σ.2 z) i := hm.1
  have hcd := (hchart σ.1 σ.2 z i hv).2
  have hpair : DifferentiableAt ℂ (fun u : MPt => (u,z)) (R x) :=
    (hasFDerivAt_prodMk_left (R x) z).differentiableAt
  have hd' : DifferentiableAt ℂ
      (fun n : MPt × (ℂ × ℂ) => atlasCoord O.phiY (O.Q (P n.1) σ.1 σ.2 n.2) i)
      (R x,z) := hcd.differentiableAt (by decide)
  have hq : DifferentiableAt ℂ (fun u => atlasCoord O.phiY (O.Q (P u) σ.1 σ.2 z) i) (R x) :=
    hd'.fun_comp' (R x) hpair
  have hmk : Thm912SliceMatchV1 (opToCalibratedAffine (h4ReindexPointV1 O P)) D h
      σ.1 σ.2 i l j (R x) z := hm
  simp only [Thm912SliceMatchV1,opToCalibratedAffine,h4ReindexPointV1,
    Function.comp_apply,hb,id_eq,fderiv_id,ContinuousLinearMap.id_apply,hp',hy] at hmk
  obtain ⟨_,_,hsame,hvsrc,hj',hne,a',b',z',hgraph,hvis,hmap,hback,hclock,hk,_⟩ := hmk
  let μ := h.unit l j (atlasCoord O.phiY (O.Q x σ.1 σ.2 z) l) * O.cY i l y
  let k := fun v => skyKod O.phiY O.alphaY O.Q x v σ.1 σ.2 z i
  let k' := fun v => skyKod D.phi D.alpha D.Q (R x) (fderiv ℂ R x v) a' b' z' j
  have hscale : ∀ v, k' v = μ * k v := fun v =>
    (hk (fderiv ℂ R x v)).trans (congrArg (μ * ·)
      (windowKod O P R x σ i z hrx.differentiableAt hpx hq v))
  have hnorm := windowCode k k' x μ hne hscale e
  exact ⟨hi,hy,htau,hsame,hvsrc,hj',hne,a',b',z',hgraph,hvis,hmap,hback,
    by rw [htau]; exact hclock,hscale,hnorm.1.trans hd.2.2.2.1,hnorm.2.trans hd.2.2.2.2⟩

private theorem windowBeta (chart : T_4_3_sky_coord_chart)
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    (hβ : Thm912SharedSliceTransportAtV1 Can β)
    {ι α : Type} [Fintype α] {Λ : ℂ} {O : IndependentOperatorTuple ι}
    {P R : MPt → MPt} {σ : Bool × Bool} {i : ι} {e : Fin 4 ≃ Index}
    {S : P9Pt → MPt × (ℂ × ℂ)} {Φ : P9Pt → P9Pt} {m T : P9Pt → ℂ} {y₀ : P9Pt}
    (data : windowData O σ i e S Φ m T y₀) (hs : ContinuousAt S y₀)
    (hp₀ : P 0 = (S y₀).1) (hr₀ : R (S y₀).1 = 0)
    (hr : AnalyticAt ℂ R (S y₀).1) (hp : ∀ᶠ x in 𝓝 (S y₀).1, P (R x) = x)
    (root : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O P) 0)
    (hO : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 O P)) :
    Thm912BetaInWindowV1 Can β Λ O P R root hO σ i e S Φ m T y₀ := by
  have ht := hβ Λ (h4ReindexPointV1 O P) root hO
  have ho : IsCalibratedAffineObject Λ (opToCalibratedAffine (h4ReindexPointV1 O P)) :=
    hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrho := ht.1.2.2.2.2.2.2.2.2.2.2
  have htheta := hrho.2.2.2.2.2.2
  have hbeta := htheta.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨ht.1,
    windowLeg chart data hs hp₀ hr₀ hr hp ho hrho.2.1 ht.2.1,
    windowLeg chart data hs hp₀ hr₀ hr hp ho htheta.2.1 ht.2.2.2.1,
    windowLeg chart data hs hp₀ hr₀ hr hp ho hbeta.2.1 ht.2.2.2.2.2.2.2.2.2.1⟩

/-- Invert the augmented incidence map keeping the level as a parameter.
All contact derivatives are in the ray variables with the level fixed.
In the joint germ of incidences, specializing the level to the selected
component of the moving point then puts the actual marked comparison
on that very section. -/
private theorem S_9_12_varying_beta_window_v1_projective_v1_v1
    (htr : T_9_12_rooted_relative_transversal_v1_projective_v1)
    (chain : T_4_2_sky_levi_chain)
    (inv : T_6_2_compact_parameter_inverse)
    (hcomp : T_9_12_affine_slice_transport_v1)
    (hchart : T_4_3_sky_coord_chart) :
    T_9_12_varying_beta_window_v1_projective_v1 := by
  intro Can β hCan hβ
  have hshared := hcomp.2 Can β hCan hβ
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F c s q hq B M d N i σ Z Y n₀ y₀
  obtain ⟨j,J,T,hy,hJ,hJ₀,hleft,hright,hdata⟩ := (htr F).2 c s q hq
  let y := fun r : B × N => Y r.1 r.2
  let r₀ := (s.1,n₀)
  let μ₀ := d.symm (s.1,s.2 j)
  have hd₀ : d μ₀ = (s.1,s.2 j) := d.apply_symm_apply _
  let u₀ := (μ₀,y₀)
  let E₁ := fun u : M × P9Pt => ((d u.1).1,u.2,(d u.1).2)
  have hdπ : AnalyticAt ℂ (fun u : M × P9Pt => d u.1) u₀ :=
    ((d : M →L[ℂ] B × ℂ).analyticAt μ₀).comp_of_eq
      (show AnalyticAt ℂ (@Prod.fst M P9Pt) u₀ from analyticAt_fst) rfl
  have hE : AnalyticAt ℂ E₁ u₀ :=
    (analyticAt_fst.comp hdπ).prod (analyticAt_snd.prod (analyticAt_snd.comp hdπ))
  have hE₀ : E₁ u₀ = (s.1,y₀,s.2 j) := by
    change ((d μ₀).1,y₀,(d μ₀).2) = _
    rw [hd₀]
  let S := fun u => J (E₁ u)
  let X := fun u => (S u).1
  let K := fun (u : M × P9Pt) (l : Index) =>
    let A := Z (d u.1).1
    skyKod A.phiY A.alphaY A.Q (X u) (Pi.single l 1) σ.1 σ.2 (S u).2 i
  let R₁ := fun u : M × P9Pt => ((d u.1).1,S u)
  let R₂ := fun u : M × P9Pt => (((d u.1).1,X u),(S u).2)
  have hs : AnalyticAt ℂ S u₀ := hJ.comp_of_eq hE hE₀
  have hs₀ : S u₀ = n₀ := (congrArg J hE₀).trans hJ₀
  have hP : AnalyticAt ℂ (fun u : M × P9Pt => (d u.1).1) u₀ := analyticAt_fst.comp hdπ
  have hR : AnalyticAt ℂ R₁ u₀ := hP.prod hs
  have hR₀ : R₁ u₀ = r₀ := by
    have he : (d μ₀).1 = s.1 := by rw [hd₀]
    exact Prod.ext he hs₀
  have hR₂ : AnalyticAt ℂ R₂ u₀ :=
    (hP.prod (analyticAt_fst.comp hs)).prod (analyticAt_snd.comp hs)
  have tend : Tendsto R₁ (𝓝 u₀) (𝓝 r₀) := by rw [← hR₀]; exact hR.continuousAt
  have hes := tend.eventually hdata
  have hef : ∀ᶠ u in 𝓝 u₀, Y (d u.1).1 (S u) = u.2 ∧ X u j = (d u.1).2 := by
    have ht : Tendsto E₁ (𝓝 u₀) (𝓝 (s.1,y₀,s.2 j)) := by
      rw [← hE₀]
      exact hE.continuousAt
    exact ht.eventually hright
  have hK (l : Index) : AnalyticAt ℂ (fun u => K u l) u₀ := by
    have hc := (hes.self_of_nhds.2.2.2.2.2.2.2.2.1 l).comp (f := R₂) hR₂
    exact hc
  have hτ : AnalyticAt ℂ (fun u => T σ.1 σ.2 i (R₂ u)) u₀ :=
    hes.self_of_nhds.2.2.2.2.2.2.2.2.2.1.comp (f := R₂) hR₂
  have hx : AnalyticAt ℂ X u₀ := analyticAt_fst.comp hs
  have heY := hR.continuousAt.eventually (show ∀ᶠ r in 𝓝 (R₁ u₀), AnalyticAt ℂ y r by
    rw [hR₀]; exact hy.eventually_analyticAt)
  have hO (p : B) (hp : p ∈ F.param) := F.base.fibre p (F.param_subset hp)
  have hpar : s.1 ∈ F.param :=
    (F.skyParent_subset (F.skyParent_core
      (F.base.labelledCore_actual i _ (F.base.rootCore_actual c hq).1).1)).2.1
  have hp : ∀ᶠ u : M × P9Pt in 𝓝 u₀, (d u.1).1 ∈ F.param :=
    hP.continuousAt.preimage_mem_nhds
      (F.param_open.mem_nhds (show (d μ₀).1 ∈ F.param by rw [hd₀]; exact hpar))
  have hpair : ∀ᶠ u in 𝓝 u₀, ∀ v, p81ContactForm u.2 v =
      ∑ l, K u l * (fderiv ℂ (fun w => X (u.1,w)) u.2 v) l := by
    filter_upwards [hes,hef.eventually_nhds,hp,heY,hs.eventually_analyticAt] with u hd he hu ha hs'
    have ho := hO (d u.1).1 hu
    have hat := ho.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hY : AnalyticAt ℂ (Y (d u.1).1) (S u) :=
      ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    exact kodD (Z (d u.1).1) σ.1 σ.2 i (S u) (F.sky_at _ hd.1) hd.2.2.2.2.1
      ho.2.2.2.1 hat (Y (d u.1).1) rfl hY u.2 (fun w => S (u.1,w))
      (atRightD u hs') rfl ((evRightD u he).mono fun _ h => h.1)
  have hz : ∀ᶠ u in 𝓝 u₀, ∀ v, fderiv ℂ (fun w => X (u.1,w)) u.2 v j = 0 := by
    filter_upwards [hef.eventually_nhds,hx.eventually_analyticAt] with u he ha
    exact constD _ _ j (d u.1).2 (atRightD u ha) ((evRightD u he).mono fun _ h => h.2)
  obtain ⟨l,hl,hne⟩ : ∃ l, l ≠ j ∧ K u₀ l ≠ 0 := by
    by_contra! h
    let v : P9Pt := Pi.single 0 1
    have he := hpair.self_of_nhds v
    have h0 : p81ContactForm u₀.2 v = 0 := he.trans (Finset.sum_eq_zero fun l _ => by
      by_cases hlj : l = j
      · rw [hlj,hz.self_of_nhds v,mul_zero]
      · rw [h l hlj,zero_mul])
    simp [p81ContactForm,v] at h0
  obtain ⟨e,he3,he0⟩ := orderD j l hl
  have hk0 : K u₀ (e 0) ≠ 0 := he0.symm ▸ hne
  let m := fun u => (K u (e 0))⁻¹
  let Φ := fun (p : M) (y : P9Pt) =>
    (![X (p,y) (e 0),X (p,y) (e 1),K (p,y) (e 1) / K (p,y) (e 0),
      K (p,y) (e 2) / K (p,y) (e 0),X (p,y) (e 2)] : P9Pt)
  let f := fun u : M × P9Pt => Φ u.1 u.2
  have hm : AnalyticAt ℂ m u₀ := (hK (e 0)).inv hk0
  have hf : AnalyticAt ℂ f u₀ := by
    refine AnalyticAt.pi fun l => ?_
    fin_cases l
    · exact ((projX (e 0)).analyticAt _).comp hx
    · exact ((projX (e 1)).analyticAt _).comp hx
    · exact (hK (e 1)).div (hK (e 0)) hk0
    · exact (hK (e 2)).div (hK (e 0)) hk0
    · exact ((projX (e 2)).analyticAt _).comp hx
  have hkc : ∀ᶠ u in 𝓝 u₀, ∀ l, AnalyticAt ℂ (fun t => K t l) u :=
    Filter.eventually_all.mpr fun l => (hK l).eventually_analyticAt
  have hcontact : ∀ᶠ u in 𝓝 u₀, m u ≠ 0 ∧ ∀ v,
      p81ContactForm (Φ u.1 u.2) (fderiv ℂ (Φ u.1) u.2 v) = m u * p81ContactForm u.2 v := by
    filter_upwards [hz,hpair,hx.eventually_analyticAt,hkc,
      (hK (e 0)).continuousAt.eventually_ne hk0] with u hzero hrow hX hK' hn
    refine ⟨inv_ne_zero hn,?_⟩
    exact sliceD _ (fun t => K (u.1,t)) u.2 e (atRightD u hX) (fun l => atRightD u (hK' l))
      hn (by rw [he3]; exact hzero) hrow
  have ho := hO s.1 hpar
  have hc := ho.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hvi := hdata.self_of_nhds.2.2.2.2.1
  have hmem : y₀ ∈ (Z s.1).UY i :=
    (hc.1.2.1 i _).2 (hc.1.2.2.2.2.1 _ i hvi)
  have hv : ∀ᶠ z in 𝓝 y₀, z ∈ (Z s.1).UY i := (hc.1.1 i).mem_nhds hmem
  have hreg : ∃ g : P9Pt ≃L[ℂ] P9Pt, HasFDerivAt (Φ μ₀) (g : P9Pt →L[ℂ] P9Pt) y₀ := by
    refine regD chain ((Z s.1).alphaY i) (Φ μ₀) (fun z => m (μ₀,z)) y₀
      ((hc.2.1.2.1 i).differentiableAt hv) (hc.2.1.2.2.2.1 i y₀ hmem)
      (atRightD u₀ hf) (atRightD u₀ hm) (inv_ne_zero hk0) ?_
    filter_upwards [hv,evRightD u₀ hcontact] with z h hz v
    rw [ho.2.2.2.1 i z h v]
    exact hz.2 v
  obtain ⟨A,D',G,ha,hu,hb,hv',_,hl',hr',hg⟩ :=
    inv f {u₀} isCompact_singleton (Set.injOn_singleton _ _)
      (fun t h => by rw [Set.mem_singleton_iff.mp h]; exact hf)
      (fun t h => by rw [Set.mem_singleton_iff.mp h]; exact hreg)
  let v₀ := (μ₀,Φ μ₀ y₀)
  have hA := hu (Set.mem_singleton u₀)
  have hD : v₀ ∈ D' := hv' (Set.mem_image_of_mem _ (Set.mem_singleton u₀))
  have hwin := (hs.eventually_analyticAt.and hf.eventually_analyticAt).and
    ((hm.eventually_analyticAt.and hτ.eventually_analyticAt).and (hcontact.and (hef.and hes)))
  obtain ⟨r₁,hr₁,h₁⟩ := boxD u₀ hwin
  obtain ⟨r₂,hr₂,h₂⟩ := boxD v₀ (hb.mem_nhds hD : ∀ᶠ t in 𝓝 v₀, t ∈ D')
  let r := min r₁ r₂
  let Ω := Metric.ball μ₀ r ∩ (fun p => (d p).1) ⁻¹' F.param
  let W := Ω ×ˢ Metric.ball y₀ r
  let W' := Ω ×ˢ Metric.ball (Φ μ₀ y₀) r
  have hr : 0 < r := lt_min hr₁ hr₂
  have hΩ : IsOpen Ω := Metric.isOpen_ball.inter (F.param_open.preimage d.continuous.fst)
  have hμ : μ₀ ∈ Ω := ⟨Metric.mem_ball_self hr,
    show (d μ₀).1 ∈ F.param by rw [hd₀]; exact hpar⟩
  have hW := fun (u : M × P9Pt) (h : u ∈ W) =>
    h₁ u ⟨Metric.ball_subset_ball (min_le_left _ _) h.1.1,Metric.ball_subset_ball (min_le_left _ _) h.2⟩
  have hL : ∀ᶠ u in 𝓝 u₀, G (u.1,Φ u.1 u.2) = u.2 := by
    filter_upwards [ha.mem_nhds hA] with u h
    exact hl' u h
  have hR' : ∀ᶠ u in 𝓝 v₀, Φ u.1 (G u) = u.2 := by
    filter_upwards [hb.mem_nhds hD] with u h
    exact hr' u h
  refine ⟨e,S,T,fun p w => G (p,w),Ω,r,?_⟩
  rw [he3]
  refine ⟨hΩ,hμ,fun _ h => h.2,hr,hy,hs₀,fun u h => (hW u h).1.1,
    fun u h => (hW u h).1.2,?_,fun u h => (hW u h).2.1.1,fun u h => (hW u h).2.1.2,
    fun u h => (hW u h).2.2.1,hL,hR',?_,?_⟩
  · intro u h
    exact hg u (h₂ u ⟨Metric.ball_subset_ball (min_le_right _ _) h.1.1,
      Metric.ball_subset_ball (min_le_right _ _) h.2⟩)
  · intro u hu'
    obtain ⟨⟨he,hj⟩,hp₁,hx₁,hv₁,hp₂,hvi',hden,hact,hmod,_,_,hlift,htau⟩ :=
      (hW u hu').2.2.2
    refine ⟨hj,he,hp₁,hx₁,hv₁,hp₂,hvi',hden,?_,?_,hlift,htau⟩
    · exact fun l => (hact l).trans (congrFun he l)
    · intro b hb'
      obtain ⟨hm₁,hm₂⟩ := hmod b hb'
      exact ⟨hm₁,by rw [← he]; exact hm₂⟩
  · let level := fun t : B × N => d.symm (t.1,t.2.1 j)
    let source := fun t => (level t,y t)
    let target := fun t => (level t,Φ (level t) (y t))
    have hl : Continuous level :=
      d.symm.continuous.comp (continuous_fst.prodMk
        ((projX j).continuous.comp continuous_snd.fst))
    have hu' : ContinuousAt source r₀ := hl.continuousAt.prodMk hy.continuousAt
    have hfs : ContinuousAt (f ∘ source) r₀ :=
      ContinuousAt.comp (g := f) (f := source) (x := r₀) hf.continuousAt hu'
    have hv'' : ContinuousAt target r₀ := hl.continuousAt.prodMk hfs
    have hw : IsOpen W := hΩ.prod Metric.isOpen_ball
    have hw' : IsOpen W' := hΩ.prod Metric.isOpen_ball
    have hsource : source r₀ ∈ W := ⟨hμ,Metric.mem_ball_self hr⟩
    have htarget : target r₀ ∈ W' := ⟨hμ,Metric.mem_ball_self hr⟩
    filter_upwards [hu'.eventually (hw.mem_nhds hsource),hv''.eventually (hw'.mem_nhds htarget),
      hleft,hu'.eventually hL.eventually_nhds,hv''.eventually hR'.eventually_nhds]
      with t hw₁ hw₂ ht hl₁ hr₁'
    intro p n μ y' A' Λ J' τ
    have he : d μ = (p,n.1 j) := d.apply_symm_apply _
    have hj : J' y' = n := by
      change J ((d μ).1,y',(d μ).2) = n
      rw [he]
      exact ht
    have sj : ContinuousAt J' y' := (atRightD (source t) (hW _ hw₁).1.1).continuousAt
    have hjx : (J' y').1 = n.1 := congrArg Prod.fst hj
    have hnear : ∀ᶠ u in 𝓝 (source t), u ∈ W := hw.mem_nhds hw₁
    have data : windowData (Z (d μ).1) σ i e J' (Φ μ) (fun w => m (μ,w))
        (fun w => T σ.1 σ.2 i (((d μ).1,(J' w).1),(J' w).2)) y' := by
      filter_upwards [evRightD (source t) hnear] with w hwv
      obtain ⟨⟨hy',_⟩,_,_,_,_,hi,_,_,_,_,_,_,hτ'⟩ := (hW (μ,w) hwv).2.2.2
      exact ⟨hi,hy',hτ',rfl,rfl⟩
    rw [he] at data
    refine ⟨hw₁,hw₂,hj,evRightD (source t) hl₁,evRightD (target t) hr₁',?_⟩
    intro P R' hp₀ hr₀ ha' hinv δ _ root hA'
    exact windowBeta (P := P) (R := R') hchart hshared data sj
      (hp₀.trans hjx.symm) ((congrArg R' hjx).trans hr₀)
      (hjx.symm ▸ ha') (hjx.symm ▸ hinv) root hA'


end ProjectiveStep0
end

-- Proof adapted from S_9_12_quantized_beta_cover_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem coverScales {U : Set F1PhasePt} (hu : f1IsConic U) {y : P9Pt}
    (h : f1ContactToPhase y 1 ∈ U) {b : ℂ} (hb : b ≠ 0) : f1ContactToPhase y b ∈ U := by
  have he : ((f1ContactToPhase y 1).1, b • (f1ContactToPhase y 1).2) = f1ContactToPhase y b := by
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul]
  exact he ▸ hu _ h b hb

private theorem coverPhase {y : P9Pt} {b : ℂ} (hb : b ≠ 0)
    (f : P9Pt → P9Pt) (m : P9Pt → ℂ) :
    f1ContactSymplect f m (f1ContactToPhase y b) =
      f1ContactToPhase (f y) ((m y)⁻¹ * b) := by
  have he : f1PhaseToContact (f1ContactToPhase y b) = y := by
    funext j
    fin_cases j <;> simp [f1PhaseToContact,f1ContactToPhase,mul_div_cancel_left₀ _ hb]
  unfold f1ContactSymplect
  rw [he]
  rfl

/-- Use the whole point as a parameter before applying H.2. The map
to the slice parameter depends on the transversal but the domain of
this map is common to all old roots and choices of transversal. -/
private theorem coverWindow
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    (hvary : Thm912VaryingBetaWindowAtV1Projective Can β)
    (hquant : T_9_12_darboux_inverse_edge_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (c : α) (s : H1PassivePointV1 k) (q : H3ModQ) (hq : (s,q) ∈ F.base.rootCore c) :
    ∃ w, Thm912ValidQuantizedWindowV1Projective Can β F c w ∧ (s,q) ∈ thm912WindowDomainV1 w := by
  let B := H1PassiveParameterV1 k
  let M := H1PassiveParameterV1 (k+1)
  let H := H1PassiveParameterV1 (k+4)
  let N := MPt × (ℂ × ℂ)
  let d := thm912UnpackV1 k
  let g := thm912UnpackPointV1 k
  let i := F.base.rootAtlas.index c
  let σ := (O s.1.1 s.1.2).modPatch i
  let Z := fun p : B => O p.1 p.2
  let Y := fun p : B => fun n : N =>
    atlasCoord (Z p).phiY ((Z p).Q n.1 σ.1 σ.2 n.2) i
  let n₀ : N := (s.2,q 0,q 1)
  let y₀ := Y s.1 n₀
  obtain ⟨e,S,T,Ψ,Ω,r,ho,hmem,hsub,hr,hy,_,hS,hΦ,hΨ,hm,hτ,hcontact,hf,hg,hdata,hmarks⟩ :=
    hvary F c s q hq
  let K := fun (u : M × P9Pt) (l : Index) =>
    let A := Z (d u.1).1
    skyKod A.phiY A.alphaY A.Q (S u).1 (Pi.single l 1) σ.1 σ.2 (S u).2 i
  let m := fun u => (K u (e 0))⁻¹
  let Φ := fun (p : M) (y : P9Pt) =>
    (![(S (p,y)).1 (e 0), (S (p,y)).1 (e 1), K (p,y) (e 1) / K (p,y) (e 0),
       K (p,y) (e 2) / K (p,y) (e 0), (S (p,y)).1 (e 2)] : P9Pt)
  let μ₀ := d.symm (s.1,s.2 (e 3))
  let ν₀ := thm912PackPointV1 s
  let ρ := fun p : H => d.symm ((g p).1,(g p).2 (e 3))
  let J := fun u : H × P9Pt => (ρ u.1,u.2)
  have hd (p : H) : thm912UnpackV1 k (ρ p) = ((g p).1,(g p).2 (e 3)) := d.apply_symm_apply _
  have hpack (t : H1PassivePointV1 k) : ρ (thm912PackPointV1 t) = d.symm (t.1,t.2 (e 3)) := by
    change d.symm ((g (g.symm t)).1,(g (g.symm t)).2 (e 3)) = _
    rw [g.apply_symm_apply]
  have h₀ : ρ ν₀ = μ₀ := hpack s
  have hρ (p : H) : AnalyticAt ℂ ρ p := by
    let pr := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (e 3)
    have h := (g : H →L[ℂ] H1PassivePointV1 k).analyticAt p
    exact ((d.symm : B × ℂ →L[ℂ] M).analyticAt _).comp
      ((analyticAt_fst.comp h).prod ((pr.analyticAt _).comp (analyticAt_snd.comp h)))
  have hJ (u : H × P9Pt) : AnalyticAt ℂ J u :=
    ((hρ u.1).comp (show AnalyticAt ℂ (@Prod.fst H P9Pt) u from analyticAt_fst)).prod analyticAt_snd
  let Ω₄ := ρ ⁻¹' Ω
  let Φ₄ := fun p : H => Φ (ρ p)
  let Ψ₄ := fun p : H => Ψ (ρ p)
  let m₄ := fun u : H × P9Pt => m (J u)
  let W := Ω₄ ×ˢ Metric.ball y₀ r
  let W' := Ω₄ ×ˢ Metric.ball (Φ₄ ν₀ y₀) r
  have ho₄ : IsOpen Ω₄ := ho.preimage (continuous_iff_continuousAt.mpr fun p => (hρ p).continuousAt)
  have hmem₄ : ν₀ ∈ Ω₄ := by
    change ρ ν₀ ∈ Ω
    rw [h₀]
    exact hmem
  have hΦ₄ : AnalyticOnNhd ℂ (fun u : H × P9Pt => Φ₄ u.1 u.2) W :=
    fun u hu => (hΦ (J u) ⟨hu.1,hu.2⟩).comp_of_eq (hJ u) rfl
  have hΨ₄ : AnalyticOnNhd ℂ (fun u : H × P9Pt => Ψ₄ u.1 u.2) W' := by
    intro u hu
    have hh : u.2 ∈ Metric.ball (Φ μ₀ y₀) r := by rw [← h₀]; exact hu.2
    exact (hΨ (J u) ⟨hu.1,hh⟩).comp_of_eq (hJ u) rfl
  have hm₄ : AnalyticOnNhd ℂ m₄ W :=
    fun u hu => (hm (J u) ⟨hu.1,hu.2⟩).comp_of_eq (hJ u) rfl
  have hf₄ : ∀ᶠ u : H × P9Pt in 𝓝 (ν₀,y₀), Ψ₄ u.1 (Φ₄ u.1 u.2) = u.2 := by
    have ht : Tendsto J (𝓝 (ν₀,y₀)) (𝓝 (μ₀,y₀)) := by
      rw [← h₀]; exact (hJ (ν₀,y₀)).continuousAt
    exact ht.eventually hf
  have hg₄ : ∀ᶠ u : H × P9Pt in 𝓝 (ν₀,Φ₄ ν₀ y₀), Φ₄ u.1 (Ψ₄ u.1 u.2) = u.2 := by
    have ht : Tendsto J (𝓝 (ν₀,Φ₄ ν₀ y₀)) (𝓝 (μ₀,Φ μ₀ y₀)) := by
      rw [← h₀]; exact (hJ (ν₀,Φ₄ ν₀ y₀)).continuousAt
    exact ht.eventually hg
  obtain ⟨Ω',a₁,a₂,Us,Ut,Ur,Ui,kQ,kInv,ho',hmem',hsub',ha₁,ha₁r,ha₂,ha₂r,
    hs,ht,hrv,hi,hedge,hback,hfA,hgA,hproj,hscales⟩ :=
    hquant Ω₄ ν₀ y₀ r Φ₄ Ψ₄ (fun p y => m₄ (p,y)) ho₄ hmem₄ hr hΦ₄ hΨ₄ hm₄
      (hcontact (ρ ν₀,y₀) ⟨hmem₄,Metric.mem_ball_self hr⟩).1
      (fun p hp y hy' => (hcontact (ρ p,y) ⟨hp,hy'⟩).2) hf₄ hg₄
  -- The product neighborhood is chosen only after both edges are available.
  let Inc := H1PassivePointV1 k × H3ModQ
  let read := fun t : Inc => (t.1.1,t.1.2,t.2 0,t.2 1)
  have hread : Continuous read := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk (((continuous_apply 0).comp continuous_snd).prodMk
      ((continuous_apply 1).comp continuous_snd)))
  have hinc : Tendsto read (𝓝 (s,q)) (𝓝 (s.1,n₀)) := hread.tendsto _
  have hpar : Tendsto (fun t : Inc => thm912PackPointV1 t.1) (𝓝 (s,q)) (𝓝 ν₀) :=
    (g.symm.continuous.comp continuous_fst).tendsto _
  have hlift : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
    Continuous.prodMk (continuous_pi fun j => by fin_cases j <;> fun_prop)
      (continuous_pi fun j => by fin_cases j <;> fun_prop)
  have hphase : Tendsto (fun t : Inc => f1ContactToPhase (Y (read t).1 (read t).2) 1)
      (𝓝 (s,q)) (𝓝 (f1ContactToPhase y₀ 1)) :=
    (hlift.tendsto y₀).comp (hy.continuousAt.tendsto.comp hinc)
  have hnear := (hinc.eventually (hmarks.and hy.eventually_analyticAt)).and
    ((hpar.eventually (ho'.mem_nhds hmem')).and
      (hphase.eventually (hedge.innerOpen.mem_nhds (hscales 1 one_ne_zero).1)))
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp hnear
  let w : Thm912QuantizedWindowV1 k ι := ⟨s,q,δ,i,σ,e,Y,S ∘ J,T,Φ₄,Ψ₄,m₄,Ω₄,r,
    Ω',a₁,a₂,Us,Ut,Ur,Ui,kQ,kInv⟩
  have hctr : (s,q) ∈ thm912WindowDomainV1 w :=
    ⟨⟨Metric.mem_ball_self hδ,Metric.mem_ball_self hδ⟩,Metric.mem_ball_self hδ⟩
  refine ⟨w,?_,hctr⟩
  refine ⟨hq,hδ,(Metric.isOpen_ball.prod Metric.isOpen_ball).prod Metric.isOpen_ball,hctr,rfl,
    fun _ _ => rfl,?_,ho₄,?_,hr,?_,hΦ₄,hΨ₄,hm₄,?_,?_,hf₄,hg₄,?_,hmem',hsub',
    ⟨ha₁,ha₁r,ha₂,ha₂r,hs,ht,hrv,hi⟩,hedge,hback,hfA,hgA,?_,hscales,?_⟩
  · intro u
    simp only [w,m₄,J,m,Φ₄,Φ,K,d,hd,Function.comp_apply]
    exact ⟨rfl,rfl⟩
  · intro p hp
    have hh := hsub (show ρ p ∈ Ω from hp)
    simpa only [hd] using hh
  · intro u hu
    exact (hS (J u) ⟨hu.1,hu.2⟩).comp_of_eq (hJ u) rfl
  · intro u hu
    have hh := (hτ (J u) ⟨hu.1,hu.2⟩).comp (f := J) (hJ u)
    simp only [Function.comp_def,J,hd] at hh
    exact hh
  · intro u hu
    exact hcontact (J u) ⟨hu.1,hu.2⟩
  · intro u hu
    have hh := hdata (J u) ⟨hu.1,hu.2⟩
    simp only [J,hd] at hh
    exact hh
  · intro p hp u hu y n b
    obtain ⟨hne,hy',hrep⟩ := hproj u hu
    have hw : (p,y) ∈ W := ⟨hsub' hp,hy'⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,hdom,_⟩ := hdata (ρ p,y) ⟨hw.1,hw.2⟩
    obtain ⟨hmod,hop⟩ := hdom (u.2 0) hne
    rw [hd] at hmod hop
    exact ⟨hw,hne,by rw [← hrep]; exact hop,hmod⟩
  · intro t v htv
    change (t,v) ∈ (Metric.ball s.1 δ ×ˢ Metric.ball s.2 δ) ×ˢ Metric.ball q δ at htv
    rw [ball_prod_same,ball_prod_same] at htv
    obtain ⟨⟨hentry,hya⟩,hp,hinside⟩ := hsmall htv
    obtain ⟨hy₁,hy₂,hsec,hl,hright,hbeta⟩ := hentry
    let ν := thm912PackPointV1 t
    let y := Y t.1 (t.2,v 0,v 1)
    have hμ : ρ ν = d.symm (t.1,t.2 (e 3)) := hpack t
    have hw₁ : (ν,y) ∈ W := ⟨hsub' hp,hy₁.2⟩
    have hw₂ : (ν,Φ₄ ν y) ∈ W' := by
      refine ⟨hsub' hp,?_⟩
      change Φ (ρ ν) y ∈ Metric.ball (Φ (ρ ν₀) y₀) r
      rw [hμ,h₀]
      exact hy₂.2
    have hsn : S (ρ ν,y) = (t.2,v 0,v 1) := by rw [hμ]; exact hsec
    have hdν : thm912UnpackV1 k (ρ ν) = (t.1,t.2 (e 3)) := by
      rw [hμ]; exact d.apply_symm_apply _
    obtain ⟨_,_,_,_,_,hpatch,_,_,_,hdom,_⟩ := hdata (ρ ν,y) ⟨hw₁.1,hw₁.2⟩
    rw [hdν] at hpatch hdom
    rw [hsn] at hdom
    refine ⟨hpatch,hya,hp,hw₁,hw₂,hsn,?_,?_,?_,?_⟩
    · change ∀ᶠ z in 𝓝 y, Ψ (ρ ν) (Φ (ρ ν) z) = z
      rw [hμ]; exact hl
    · change ∀ᶠ z in 𝓝 (Φ (ρ ν) y), Φ (ρ ν) (Ψ (ρ ν) z) = z
      rw [hμ]; exact hright
    · intro b hb p y' u b' z
      have hu : u ∈ Ui := coverScales hedge.innerConic hinside hb
      have he : thm912WindowPhaseV1 w p u = z :=
        coverPhase (y := y) hb (Φ₄ ν) (fun a => m₄ (ν,a))
      have hne := (hcontact (ρ ν,y) ⟨hw₁.1,hw₁.2⟩).1
      obtain ⟨hmod,hop⟩ := hdom b hb
      refine ⟨mul_ne_zero (inv_ne_zero hne) hb,hu,hop,hmod,he,?_,?_⟩
      · rw [← he]
        exact hedge.innerMaps ν hp hu
      · rw [← he]
        exact hedge.left ν hp u (hedge.innerSub hu)
    · intro P R' hP hR hA hinv A Λ J' τ Δ _ root hO
      have hh := hbeta P R' hP hR hA hinv root hO
      change Thm912BetaInWindowV1 Can β Λ A P R' root hO σ i e
        (fun u => S (ρ ν,u)) (Φ (ρ ν)) (fun u => m (ρ ν,u))
        (fun u => T σ.1 σ.2 i ((t.1,(S (ρ ν,u)).1),(S (ρ ν,u)).2)) y
      rw [hμ]
      exact hh

/-- Use compactness separately on each old root, then fix the finite
families simultaneously. Select a label for an arbitrary direction using
the given whole sky and the cover of that very labelled incidence. -/
private theorem S_9_12_quantized_beta_cover_v1_projective_v1_v1
    (hvary : T_9_12_varying_beta_window_v1_projective_v1)
    (hquant : T_9_12_darboux_inverse_edge_v1) :
    T_9_12_quantized_beta_cover_v1_projective_v1 := by
  classical
  intro Can β hCan hβ k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F
  have hwin := coverWindow Can β (hvary Can β hCan hβ) hquant F
  have rows (c : α) : ∃ (n : ℕ) (W : Fin n → Thm912QuantizedWindowV1 k ι),
      (∀ j, Thm912ValidQuantizedWindowV1Projective Can β F c (W j)) ∧
      ∀ s q, (s,q) ∈ F.base.rootCore c → ∃ j, (s,q) ∈ thm912WindowDomainV1 (W j) := by
    let I := ↥(F.base.rootCore c)
    choose w hw using (fun x : I => hwin c x.val.1 x.val.2 x.property)
    obtain ⟨f,hf⟩ := (F.base.rootCore_compact c).elim_finite_subcover
      (fun x : I => thm912WindowDomainV1 (w x)) (fun x => (hw x).1.isOpen)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(hw ⟨x,hx⟩).2⟩)
    let r := Fintype.equivFin ↥f
    refine ⟨Fintype.card ↥f,fun j => w (r.symm j).val,fun j => (hw _).1,?_⟩
    intro s q hq
    obtain ⟨x,hx,hmem⟩ := mem_iUnion₂.mp (hf hq)
    refine ⟨r ⟨x,hx⟩,?_⟩
    change (s,q) ∈ thm912WindowDomainV1 (w (r.symm (r ⟨x,hx⟩)).val)
    rw [r.symm_apply_apply]
    exact hmem
  choose n W hW using rows
  refine ⟨n,W,fun c => (hW c).1,fun c => (hW c).2,?_⟩
  intro s hs a b z
  obtain ⟨i,q,hsame,hlabel⟩ := F.base.whole_sky s hs a b z
  obtain ⟨c,hc,hcore⟩ := F.base.rootCore_covers i (s,q) hlabel
  obtain ⟨j,hdom⟩ := (hW c).2 s q hcore
  have hv := (hW c).1 j
  have hp := hv.atPoint s q hdom
  have hi := hv.label.trans hc
  have hpatch : (O s.1.1 s.1.2).modPatch i = (W c j).patch := by
    rw [← hi]
    exact hp.patch
  refine ⟨i,c,q,j,hc,hlabel,hcore,hdom,hi,hpatch,?_,hp⟩
  rw [← hpatch]
  exact hsame


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_quantized_beta_cover_v1_projective_v1_v1
    (arg0 : T_9_12_rooted_relative_transversal_v1_projective_v1)
    (arg1 : T_4_2_sky_levi_chain)
    (arg2 : T_6_2_compact_parameter_inverse)
    (arg3 : T_9_12_affine_slice_transport_v1)
    (arg4 : T_4_3_sky_coord_chart)
    (arg5 : T_9_12_darboux_inverse_edge_v1) :
    T_9_12_quantized_beta_cover_v1_projective_v1 := by
  have aux0 : T_9_12_varying_beta_window_v1_projective_v1 := @ProjectiveStep0.S_9_12_varying_beta_window_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3) (@arg4)
  exact @ProjectiveStep1.S_9_12_quantized_beta_cover_v1_projective_v1_v1 (@aux0) (@arg5)

end ProjectiveTwistorEinsteinGerms.Cards
end
