module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_incident_density_transport_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_comparison_frame_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_calibrated_projective_pencil_v5
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

variable {ι κ : Type} {l : ℂ}

private def rdRoot (C : CalibratedAffineTuple ι) (g : MetricField) (s : MPt → ℂ) : Prop :=
    ContinuousAt s 0 ∧ s 0 = C.e0 ∧
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, AtlasInChart C.O (C.Q x a b z) i →
      ∀ v w, fderiv ℂ (fun y : MPt × R4Z => atlasCoord C.phi (C.Q y.1 a b y.2) i)
        (x,z) (v,w) = 0 →
      ∀ u, C.beta0 * s x ^ 2 * affineVerticalPairing C x a b z i v w u = metricPair (g x) v u
private def rdLift (S : RayTuple ι) (C : CalibratedAffineTuple ι) (g : MetricField) : Prop :=
    RayRecoversT S g ∧ CalibratedAffineRecovers C g ∧ C.e0 = 1 ∧ C.beta0 = 1 ∧
    C.phi = r4Phi S ∧ C.alpha = r4Alpha S ∧ C.c = r4C S ∧
    (∀ a b z, C.Q 0 a b z = r4Q S 0 a b z) ∧
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, AtlasSame (r4O S) (r4Phi S) (C.Q x a b z) (r4Q S x a b z)) ∧
    rdRoot C g (fun _ => 1) ∧ ∀ s, rdRoot C g s → s =ᶠ[𝓝 0] (fun _ => 1)

private theorem rdUniq {C : CalibratedAffineTuple ι} {g : MetricField}
    (hc : IsCalibratedAffineObject l C) (hg : CalibratedAffineRecovers C g)
    (he : C.e0 = 1) (hb : C.beta0 = 1) :
    rdRoot C g (fun _ => 1) ∧ ∀ s, rdRoot C g s → s =ᶠ[𝓝 0] (fun _ => 1) := by
  constructor
  · refine ⟨continuousAt_const, he.symm, ?_⟩
    filter_upwards [hg.2] with x hx
    intro a b z i hi v w hv u
    rw [hb,one_pow,one_mul,one_mul]
    exact (hx.2.2 a b z i hi v w hv u).symm
  rintro s ⟨hs,h0,hsq⟩
  have hn : s 0 + 1 ≠ 0 := by rw [h0,he,one_add_one_eq_two]; exact two_ne_zero
  filter_upwards [hg.2,hc.1.2.2.2,hc.2.2.2.2.1,hsq,
    (hs.add continuousAt_const).eventually_ne hn] with x hx sky hl hsqx hnx
  obtain ⟨a,b,z,i,hi,hk⟩ : ∃ a b z i, AtlasInChart C.O (C.Q x a b z) i ∧
      skyKod C.phi C.alpha C.Q x (1 : MPt) a b z i ≠ 0 := by
    by_contra! hh
    exact one_ne_zero (sky.2.2.2.2.1 1 hh)
  let L := (fderiv ℂ (fun y : MPt × R4Z => atlasCoord C.phi (C.Q y.1 a b y.2) i)
    (x,z)).toLinearMap
  have hdim : Module.finrank ℂ R4Y < Module.finrank ℂ (MPt × R4Z) := by
    rw [Module.finrank_fin_fun,Module.finrank_prod,Module.finrank_prod,Module.finrank_pi,
      Module.finrank_self,Fintype.card_prod,Fintype.card_fin]
    decide
  obtain ⟨⟨v,w⟩,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  have hpair : affineVerticalPairing C x a b z i v w 1 ≠ 0 :=
    mul_ne_zero (hl.2.2.2.2 a b z i hi v w hv hne) hk
  have h := hsqx a b z i hi v w hv 1
  rw [hb,one_mul,hx.2.2 a b z i hi v w hv 1] at h
  have h2 : s x ^ 2 = (1 : ℂ) ^ 2 := mul_right_cancel₀ hpair (by rw [one_pow,one_mul]; exact h)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h2).resolve_right fun heq =>
    hnx (show s x + 1 = 0 by rw [heq,neg_add_cancel])

private theorem rdSymm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]; exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private theorem rdTrans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2

private def rdReading (S : RayTuple ι) (C : CalibratedAffineTuple ι)
    (E : MPt → Fin 6 → Bool → Bool → R4Z → ι → R4V) (ξ : MPt → R4V) :=
  ∀ V R, IsContactDualTranslation S V R →
  ∀ a b z i, r4Sees S 0 a b z i →
    let y := r4Coord S 0 a b z i
    y ∈ V i →
    ∃ O ∈ 𝓝 y, ∀ᶠ x in 𝓝 (0 : MPt), ∀ c d t,
      (AtlasInChart C.O (C.Q x c d t) i →
        r4Sees S x c d t i ∧ r4Coord S x c d t i = atlasCoord C.phi (C.Q x c d t) i) ∧
      (r4Sees S x c d t i → r4Coord S x c d t i ∈ O →
        let z' := r4Coord S x c d t i
        AtlasInChart C.O (C.Q x c d t) i ∧
        ∑ k, ξ x k • E x k c d t i = r4Y S i z' + C.tau x c d t i • R i z')

set_option maxHeartbeats 1400000 in
private theorem rdRealize (recog : T_4_3_ray_recognition)
    (cal : T_8_1_contact_dual_calibration_v1) (jet : T_5_7_d78_projective_jet_and_root_v1)
    [ii : Fintype ι] (S : RayTuple ι) (hs : IsRayObjectT l S) :
    ∃ (C : CalibratedAffineTuple ι) (g : MetricField), IsCalibratedAffineObject l C ∧
      rdLift S C g ∧ ∃ E A ιI ξ Hm,
        (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt (r4O S) (r4Phi S) (r4Q S)
          (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S) E A ιI ξ Hm x) ∧ rdReading S C E ξ := by
  obtain ⟨g,hg,_⟩ := (recog l ι ii S hs).1.1
  obtain ⟨⟨V,R,hV,sat⟩,uniq⟩ := cal.2.1 l ι ii S hs
  have hc := jet.2.2.2.1 l ι ii S hs g hg V R hV
  rcases S with ⟨U,O,φ,α,m,Q,G,H,I,Y,T⟩
  obtain ⟨V',C,_,full,hU,ho,hφ,hα,hm,he,hb,h0,hq,had,hcg,_,_,hx⟩ := hc sat
  subst V'
  have ha := hs.1.1.1
  refine ⟨C,g,had,⟨hg,hcg,he,hb,hφ,hα,hm,h0,hq,rdUniq had hcg he hb⟩,?_⟩
  obtain ⟨E,A,u,v,M,hE,_⟩ := hg
  refine ⟨E,A,u,v,M,hE,?_⟩
  have hh := hx E A u v M hE
  intro W B hw a b z i hi y hy
  have hu := uniq V W R B hV hw a b z i hi (sat a b z i hi) hy
  have mem : y ∈ C.U i := full a b z i hi
  refine ⟨{w | w ∈ C.U i ∧ R i w = B i w},
    inter_mem ((had.1.1.1 i).mem_nhds mem) hu,?_⟩
  filter_upwards [hq,hh,had.1.2.2.2] with x hqx htx hsky
  intro c d t
  have same := hqx c d t
  have hself := hsky.1 c d t c d t ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have hm' : (C.Q x c d t).2 ∈ C.U (C.Q x c d t).1 :=
    (had.1.1.2.1 _ _).2 hself.1
  change (AtlasInChart C.O (C.Q x c d t) i → AtlasInChart O (Q x c d t) i ∧
      atlasCoord φ (Q x c d t) i = atlasCoord C.phi (C.Q x c d t) i) ∧
    (AtlasInChart O (Q x c d t) i →
      atlasCoord φ (Q x c d t) i ∈ {w | w ∈ C.U i ∧ R i w = B i w} → _)
  constructor
  · intro hj
    rw [ho] at hj
    rw [hφ]
    have heq := rdTrans ha (rdSymm ha same)
      (r := (i,atlasCoord φ (C.Q x c d t) i)) ⟨hj.1.1,rfl⟩
    exact ⟨heq.1,heq.2⟩
  · intro hj hy'
    have heq := rdTrans ha same (r := (i,atlasCoord φ (Q x c d t) i)) ⟨hj,rfl⟩
    have hc' : AtlasInChart C.O (C.Q x c d t) i := by
      rw [ho]
      refine ⟨⟨heq.1,hm'⟩,?_⟩
      change φ (C.Q x c d t).1 i (C.Q x c d t).2 ∈ C.U i
      have hj' : φ (C.Q x c d t).1 i (C.Q x c d t).2 = atlasCoord φ (Q x c d t) i := heq.2
      rw [hj']
      exact hy'.1
    refine ⟨hc',?_⟩
    have h := htx c d t i hc'
    change ∑ k, v x k • E x k c d t i = Y i (atlasCoord φ (C.Q x c d t) i) +
      C.tau x c d t i • R i (atlasCoord φ (C.Q x c d t) i) at h
    have hcoord : atlasCoord φ (C.Q x c d t) i = atlasCoord φ (Q x c d t) i := heq.2
    rw [hcoord,hy'.2] at h
    exact h

set_option maxHeartbeats 1600000 in
private theorem rdPosition (pull : T_8_1_comparison_frame_pullback_v1)
    {S : RayTuple ι} {T : RayTuple κ} {h : RayHom ι κ}
    (hs : IsRayObjectT l S) (ht : IsRayObjectT l T) (hh : IsRayComparisonT S T h)
    {V W R U i j i' j' P B Q}
    (hp : IsCalibratedChartTransition S V R i i' P)
    (hb : IsProp81ChartComparison S T V R W U h i' j' B)
    (hq : IsCalibratedChartTransition T W U j j' Q)
    {E D u v M E' D' u' v' M'}
    (he : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt (r4O S) (r4Phi S) (r4Q S)
      (r4G S) (r4H S) (r4I S) (r4Y S) (r4T S) E D u v M x)
    (he' : ∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt (r4O T) (r4Phi T) (r4Q T)
      (r4G T) (r4H T) (r4I T) (r4Y T) (r4T T) E' D' u' v' M' x) :
    let A := (P.comp B).comp Q.inverse
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b t, r4Sees S x a b t i →
      let z := r4Coord S x a b t i
      z ∈ A.ray.source →
      let w := A.ray z
      let J := (r4G T j j' w)⁻¹ * (h.2.2.2.2.2 i' j' (P.ray z) * r4G S i i' z)
      ∃ c d s, r4Sees T (h.1 x) c d s j ∧ r4Coord T (h.1 x) c d s j = w ∧
        J.mulVec (∑ k, v x k • E x k a b t i) = ∑ k, v' (h.1 x) k • E' (h.1 x) k c d s j := by
  have comp := pull.2 l ι κ S T h hs ht hh
  rcases S with ⟨X,O,φ,α,m,F,G,H,I,Y,Z⟩
  rcases T with ⟨X',O',φ',α',m',F',G',H',I',Y',Z'⟩
  rcases h with ⟨ψ,L,L',f,g,K⟩
  have h1 := hs.1.1.1
  have h2 := ht.1.1.1
  have ct : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hh.2.1] using hh.1.continuousAt.tendsto
  have hmu := fun z => hh.2.2.2.2.2.2.2.2.2.1 i' z j'
  choose! μ hμ using hmu
  have hcomp := comp E D u v M E' D' u' v' M' he he' i' j' μ hμ
  intro A
  filter_upwards [he,ct.eventually he',hcomp] with x ex ex' hx
  intro a b t hi z hz w J
  change (z ∈ P.ray.source ∧ P.ray z ∈ B.ray.source) ∧ B.ray (P.ray z) ∈ Q.ray.target at hz
  have hw : w ∈ Q.ray.source := Q.ray.map_target hz.2
  have qw : Q.ray w = B.ray (P.ray z) := Q.ray.right_inv hz.2
  have xp := hp.2.2 z hz.1.1
  have xb := hb.2.2.1 (P.ray z) hz.1.2
  have xq := hq.2.2 w hw
  have si := rdTrans h1 (p := F x a b t) (q := (i,z)) (r := (i',P.ray z))
    ⟨hi,rfl⟩ ⟨xp.1,xp.2.2.2.1.symm⟩
  have ez : atlasCoord φ (F x a b t) i' = P.ray z := si.2
  have hsx := hx a b t si.1
  rw [ez] at hsx
  obtain ⟨c,d,s,same,hj,hm,_⟩ := hsx xb.1 xb.2.2.1
  have tj := rdTrans h2 (rdSymm h2 same)
    (r := (j',B.ray (P.ray z))) ⟨xb.2.2.1,xb.2.2.2.1.symm⟩
  have tj' := rdTrans h2 tj (rdSymm h2 (p := (j,w))
    ⟨xq.1,xq.2.2.2.1.symm.trans qw⟩)
  refine ⟨c,d,s,tj'.1,tj'.2,?_⟩
  have mv : (G i i' z).mulVec (∑ k, v x k • E x k a b t i) =
      ∑ k, v x k • E x k a b t i' := by
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.mulVec_smul,(ex.1 k).2.1 a b t i i' hi si.1]
  have ew : atlasCoord φ' (F' (ψ x) c d s) j = w := tj'.2
  have mv' : (G' j j' w).mulVec (∑ k, v' (ψ x) k • E' (ψ x) k c d s j) =
      ∑ k, v' (ψ x) k • E' (ψ x) k c d s j' := by
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.mulVec_smul,(ex'.1 k).2.1 c d s j j' tj'.1 hj,ew]
  have hid := ht.1.2.1.2.2 j j' j w xq.1 (h2.2.2.2.2.1 j j' xq.1)
  rw [ht.1.2.1.2.1 j w ((h2.2.1 j j').2 xq.1)] at hid
  have hn : (G' j j' w).det ≠ 0 := by
    intro hzero
    have hh' := congrArg Matrix.det hid
    rw [Matrix.det_mul,hzero,mul_zero,Matrix.det_one] at hh'
    exact zero_ne_one hh'
  change ((G' j j' w)⁻¹ * (K i' j' (P.ray z) * G i i' z)).mulVec
    (∑ k, v x k • E x k a b t i) = ∑ k, v' (ψ x) k • E' (ψ x) k c d s j
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,mv,hm,← mv',Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]

private theorem rdOptical {τ k : ℂ → ℂ} {p : ℂ} (ha : AnalyticAt ℂ τ p)
    (hn : deriv τ p ≠ 0) (hs : ∀ᶠ t in 𝓝 p, scalarSchwarzian τ t = 2 * k t) :
    AnalyticAt ℂ k p := by
  have h2 : AnalyticAt ℂ (iteratedDeriv 2 τ) p := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using ha.deriv.deriv
  have h3 : AnalyticAt ℂ (iteratedDeriv 3 τ) p := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using ha.deriv.deriv.deriv
  have h : AnalyticAt ℂ (fun t => scalarSchwarzian τ t / 2) p :=
    ((h3.div ha.deriv hn).sub (analyticAt_const.mul ((h2.div ha.deriv hn).pow 2))).div
      analyticAt_const two_ne_zero
  apply h.congr
  filter_upwards [hs] with t ht
  rw [ht,mul_div_cancel_left₀ _ two_ne_zero]

private theorem rdJet (jet : T_5_7_d78_projective_jet_and_root_v1)
    {τ r : ℂ → ℂ} {d : ℂ} (hd : d ≠ 0) (u p : ℂ)
    (h : IsProjectiveAffineExtension τ r p) :
    IsProjectiveAffineExtension (fun t => d⁻¹ * τ t + u) r p ∧
    ∃ t₀ v₀ b₀ : ℂ, v₀ ≠ 0 ∧
      (∀ᶠ t in 𝓝 p, 1 - b₀ * (r t - r p) ≠ 0 ∧
        τ t = p57ProjectiveJet t₀ v₀ b₀ (r t - r p)) ∧
      let M := p57ProjectiveJetMatrix t₀ v₀ b₀
      let M' := p57ProjectiveJetMatrix (d⁻¹ * t₀ + u) (d⁻¹ * v₀) b₀
      M.det ≠ 0 ∧ M'.det ≠ 0 ∧ M' = !![d⁻¹,u;0,1] * M := by
  obtain ⟨a,b,c,hb,he⟩ := h
  have hn := mul_ne_zero (inv_ne_zero hd) hb
  refine ⟨⟨d⁻¹ * a + u,d⁻¹ * b,c,hn,?_⟩,a,b,c,hb,he,?_,?_,?_⟩
  · filter_upwards [he] with t ht
    refine ⟨ht.1,?_⟩
    rw [ht.2]
    unfold p57ProjectiveJet
    ring
  · rw [(jet.1.1 ℂ a b c 0).1]
    exact hb
  · rw [(jet.1.1 ℂ _ _ c 0).1]
    exact hn
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p57ProjectiveJetMatrix,Matrix.mul_apply,Fin.sum_univ_two]
    ring

set_option maxHeartbeats 2800000 in
/-- Choose both actual lifts in their metric scales, compare their position
sections through the two rechartings, then use the optical equation of the
source clock to construct and transport its initialized solution. -/
theorem S_8_1_incident_density_transport_v5_v1 (recog : T_4_3_ray_recognition)
    (cal : T_8_1_contact_dual_calibration_v1) (jet : T_5_7_d78_projective_jet_and_root_v1)
    (pull : T_8_1_comparison_frame_pullback_v1) (pencil : T_8_1_calibrated_projective_pencil_v5) :
    T_8_1_incident_density_transport_v5 := by
  intro l ι ii S hs
  obtain ⟨C,g,hc,hg,E₁,D₁,u₁,v₁,M₁,he₁,read₁⟩ := rdRealize recog cal jet S hs
  refine ⟨C,g,hc,hg,?_⟩
  intro κ ik T ht
  obtain ⟨D,g',hd',hg',E₂,D₂,u₂,v₂,M₂,he₂,read₂⟩ := rdRealize recog cal jet T ht
  refine ⟨D,g',hd',hg',?_⟩
  intro h hh
  have hi := ((recog l ι ii S hs).2.2 κ ik T ht g g' hg.1 hg'.1).1 h hh
  have ct : Tendsto h.1 (𝓝 0) (𝓝 0) := by
    have hct := hi.1.continuousAt.tendsto
    rw [hi.2.1] at hct
    exact hct
  refine ⟨hi,?_,?_⟩
  · intro s t rs rt
    have es := hg.2.2.2.2.2.2.2.2.2.2 s rs
    have et := hg'.2.2.2.2.2.2.2.2.2.2 t rt
    exact (et.comp_tendsto ct).trans es.symm
  intro V W R U hv hw i j i' j' P B Q hp hb hq A a₀ b₀ z₀ hy y hya
  have pos := rdPosition pull hs ht hh hp hb hq he₁ he₂
  have step := pencil S T h V W R U hs ht hh hv hw i j i' j' P B Q hp hb hq
  obtain ⟨a₁,b₁,z₁,hs₁,eq₁,_⟩ := pos.self_of_nhds a₀ b₀ z₀ hy hya
  have eqzero : h.1 0 = 0 := hi.2.1
  rw [eqzero] at hs₁ eq₁
  have vy : y ∈ V i := by
    rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
    exact (hp.2.2 y hya.1.1).2.1
  have wy : A.ray y ∈ W j := by
    rcases T with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
    exact (hq.2.2 (A.ray y) (Q.ray.map_target hya.2)).2.1
  obtain ⟨O₁,ho₁,ro₁⟩ := read₁ V R hv a₀ b₀ z₀ i hy vy
  obtain ⟨O₂,ho₂,ro₂⟩ := read₂ W U hw a₁ b₁ z₁ j hs₁ (eq₁.symm ▸ wy)
  have eqy : r4Coord T 0 a₁ b₁ z₁ j = A.ray y := eq₁
  rw [eqy] at ho₂
  obtain ⟨N,hN,pr⟩ := hc.2.2.2.2.2.2.2.2.2.1
  obtain ⟨N',sub,op,mem⟩ := mem_nhds_iff.mp
    (inter_mem hN (pos.and (ro₁.and (ct.eventually ro₂))))
  refine ⟨N',op.mem_nhds mem,?_⟩
  filter_upwards [A.ray.open_source.mem_nhds hya,ho₁,
    (A.ray.continuousAt hya).preimage_mem_nhds ho₂] with z hz hz₁ hz₂
  refine ⟨hz,?_⟩
  intro w d u J X Y L
  obtain ⟨hd,_,_,hj,_,_,_,H,_⟩ := step z hz
  have hor (v : R4Z) : J.mulVec (X v) = Y (L v) ∧
      bundleForm (r4H S i z) (r4I S i z) (X v) = v.2 ∧
      bundleForm (r4H T j w) (r4I T j w) (Y (L v)) = v.2 :=
    ⟨(H v).2.2.2.2.1,(H v).2.2.2.2.2.2⟩
  refine ⟨hd,hj,hor,?_⟩
  intro a b γ ζ E F O G hG τ τ' p hpO hpN
  have hO := hG.2.2.1
  have near : ∀ᶠ t in 𝓝 p, t ∈ O ∧ γ t ∈ N' :=
    (hO.eventually_mem hpO).and
      ((hG.2.2.2.1.continuousOn.continuousAt (hO.mem_nhds hpO)).eventually (op.eventually_mem hpN))
  have pr' := pr i z a b γ ζ E F O G hG
  obtain ⟨ha,hn,_,hext⟩ := pr' p hpO (sub hpN).1
  refine ⟨?_,ha,hn,?_,?_⟩
  · filter_upwards [near] with t ht'
    obtain ⟨_,pos',r₁,r₂⟩ := sub ht'.2
    obtain ⟨hx,eqx,_⟩ := hG.2.2.2.2.2.2 t ht'.1
    obtain ⟨ix,ex⟩ := (r₁ a b (ζ t)).1 hx
    have ez : r4Coord S (γ t) a b (ζ t) i = z := ex.trans eqx
    have hpos := pos' a b (ζ t) ix
    rw [ez] at hpos
    obtain ⟨c,b',Z,ij,ej,ej'⟩ := hpos hz
    have ew : r4Coord T (h.1 (γ t)) c b' Z j = w := ej
    have hsrc := (r₁ a b (ζ t)).2 ix (ez.symm ▸ hz₁)
    have htgt := (r₂ c b' Z).2 ij (ew.symm ▸ (show w ∈ O₂ from hz₂))
    rw [ez] at hsrc
    rw [ew] at htgt
    refine ⟨ix,ez,c,b',Z,ij,ew,htgt.1,?_⟩
    have ec : J.mulVec (X (τ t,1)) = Y (τ' t,1) := by
      have hh' := (hor (τ t,1)).1
      simpa only [L,mul_one] using hh'
    change J.mulVec ((1 : ℂ) • r4Y S i z + τ t • R i z) =
      (1 : ℂ) • r4Y T j w + τ' t • U j w at ec
    rw [one_smul,one_smul] at ec
    have ee := ej'
    change J.mulVec (∑ k, v₁ (γ t) k • E₁ (γ t) k a b (ζ t) i) =
      ∑ k, v₂ (h.1 (γ t)) k • E₂ (h.1 (γ t)) k c b' Z j at ee
    rw [hsrc.2,htgt.2,ec] at ee
    have hnU : U j w ≠ 0 := by
      have hv' := ((H (1,0)).2.2.2.1 (by simp)).2.2.2
      simpa only [one_smul,zero_smul,zero_add] using hv'
    exact smul_left_injective ℂ hnU (add_left_cancel ee.symm)
  · intro f g hf hg hf0 hw0 r
    have he := hext f g hf hg hf0 hw0
    exact ⟨he,rdJet jet hd u p he⟩
  · intro e he
    have hswa : ∀ᶠ t in 𝓝 p, scalarSchwarzian τ t = 2 * opticalPotential G t :=
      near.mono fun t ht => (pr' t ht.1 (sub ht.2).1).2.2.1
    have he' : e ≠ 0 := by
      intro h0
      simp [h0] at he
    obtain ⟨σ,hσ,hσ0,hσ',uniq⟩ :=
      jet.2.1.1 τ (opticalPotential G) p e ha (rdOptical ha hn hswa) hn he' he hswa
    have derivs : ∀ᶠ t in 𝓝 p, d * deriv τ' t = deriv τ t := by
      filter_upwards [ha.eventually_analyticAt] with t ht
      have hder : deriv τ' t = d⁻¹ * deriv τ t :=
        ((ht.differentiableAt.hasDerivAt.const_mul d⁻¹).add_const u).deriv
      rw [hder,mul_inv_cancel_left₀ hd]
    refine ⟨σ,hσ,hσ0,?_,?_⟩
    · filter_upwards [hσ',derivs] with t ht hdt
      obtain ⟨ns,et,_,os,ot,wr⟩ := ht
      have sq : σ t ^ 2 * deriv τ t = 1 := by rw [et,inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 ns)]
      have eqL : L (σ t * τ t,σ t) = (σ t * τ' t,σ t) := by
        refine Prod.ext ?_ rfl
        change d⁻¹ * (σ t * τ t) + u * σ t = σ t * (d⁻¹ * τ t + u)
        ring
      have hvt := hor (σ t * τ t,σ t)
      rw [eqL] at hvt
      exact ⟨ns,sq,hdt.symm ▸ sq,os,ot,wr,hvt.1,hvt.2.2⟩
    · intro s hs hs0 has
      apply uniq s hs hs0
      filter_upwards [has,derivs] with t ht hdt
      rwa [hdt] at ht

end ProjectiveTwistorEinsteinGerms.Cards
end
