module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_represented_comparison_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_source_comparison_coherence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix



variable {ι κ : Type}

private theorem atlasSame_symm_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]; exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private theorem atlasSame_trans_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2

private theorem atlasCoord_overlap_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ (i, atlasCoord φ p i) p := atlasSame_symm_o3 hA ⟨hi, rfl⟩
  have h2 : AtlasSame O φ p (j, atlasCoord φ p j) := ⟨hj, rfl⟩
  exact atlasSame_trans_o3 hA h1 h2

private theorem atlasInChart_of_atlasSame_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (hpq : AtlasSame O φ p q) (hq : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have hq' : AtlasSame O φ q (j, atlasCoord φ q j) := ⟨hq, rfl⟩
  have h := atlasSame_trans_o3 hA hpq hq'
  exact ⟨h.1, h.2⟩

private theorem skyVecSection_eq_of_p1p1Same_o3 {ι : Type}
    {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    {G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)}
    {s : Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) (hCompat : IsSkyChartCompatible O φ σ)
    (hSec : IsSkyVecSection O φ G σ 0 0 s)
    {a b a' b' : Bool} {z z' : ℂ × ℂ} {i : ι}
    (hSame : P1P1Same a b z a' b' z')
    (hIn1 : AtlasInChart O (σ a b z) i) (hIn2 : AtlasInChart O (σ a' b' z') i) :
    s a b z i = s a' b' z' i := by
  have hMidSame : P1P1Same a b z a' b (z'.1, z.2) :=
    ⟨hSame.1, Or.inl ⟨rfl, rfl⟩⟩
  have hMidIn : AtlasInChart O (σ a' b (z'.1, z.2)) i :=
    (atlasInChart_of_atlasSame_o3 hA (atlasSame_symm_o3 hA (hCompat _ _ _ _ _ _ hMidSame)) hIn1).1
  have hStep1 : s a b z i = s a' b (z'.1, z.2) i := by
    rcases hSame.1 with ⟨rfl, h1⟩ | ⟨hne, hz1, hz1'⟩
    · rcases z with ⟨z1, z2⟩; dsimp only at h1; rw [h1]
    · cases a <;> cases a'
      · exact absurd rfl hne
      · have h := hSec.2.2.1 b z i hz1 hIn1 (by rwa [← hz1'])
        simpa only [zpow_zero, one_smul, hz1'] using h
      · have hz1'ne : z'.1 ≠ 0 := by rw [hz1']; exact inv_ne_zero hz1
        have hz1inv : z'.1⁻¹ = z.1 := by rw [hz1', inv_inv]
        have h := hSec.2.2.1 b (z'.1, z.2) i hz1'ne hMidIn (by simpa only [hz1inv] using hIn1)
        simpa only [zpow_zero, one_smul, hz1inv] using h.symm
      · exact absurd rfl hne
  have hStep2 : s a' b (z'.1, z.2) i = s a' b' z' i := by
    rcases hSame.2 with ⟨rfl, h2⟩ | ⟨hne, hz2, hz2'⟩
    · rcases z' with ⟨z1', z2'⟩; dsimp only at h2; rw [h2]
    · cases b <;> cases b'
      · exact absurd rfl hne
      · have hEq : (z'.1, z.2⁻¹) = z' := by rw [← hz2']
        have h := hSec.2.2.2 a' (z'.1, z.2) i hz2 hMidIn (by rwa [hEq])
        simpa only [zpow_zero, one_smul, hEq] using h
      · have hz2'ne : z'.2 ≠ 0 := by rw [hz2']; exact inv_ne_zero hz2
        have hz2inv : z'.2⁻¹ = z.2 := by rw [hz2', inv_inv]
        have h := hSec.2.2.2 a' z' i hz2'ne hIn2 (by simpa only [hz2inv] using hMidIn)
        simpa only [zpow_zero, one_smul, hz2inv] using h.symm
      · exact absurd rfl hne
  exact hStep1.trans hStep2


private theorem transition {S : RayTuple ι} {V R} {i i' : ι} {P : P81SourceComparison}
    {x : MPt} {a b : Bool} {z : R4Z}
    (h : IsHoloAtlas 5 (r4U S) (r4O S) (r4Phi S))
    (ht : IsCalibratedChartTransition S V R i i' P)
    {E : Fin 6 → Bool → Bool → R4Z → ι → R4V} {v : Fin 6 → ℂ}
    (he : ∀ k, IsSkyVecSection (r4O S) (r4Phi S) (r4G S) (r4Q S x) 0 0 (E k))
    (hi : r4Sees S x a b z i) (hp : r4Coord S x a b z i ∈ P.ray.source) :
    let r := r4Coord S x a b z i
    r4Sees S x a b z i' ∧ r4Coord S x a b z i' = P.ray r ∧
    ∀ τ : ℂ, ∑ k, v k • E k a b z i = r4Y S i r + τ • R i r →
      ∑ k, v k • E k a b z i' = r4Y S i' (P.ray r) + (P.affine (r,τ)).2 • R i' (P.ray r) := by
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  let r := atlasCoord φ (Q x a b z) i
  obtain ⟨ho,_,_,hf,_,hm,hn⟩ := ht.2.2 r hp
  have hj : AtlasSame O φ (Q x a b z) (i',P.ray r) :=
    atlasSame_trans_o3 h (q := (i,r)) ⟨hi,rfl⟩ ⟨ho,hf.symm⟩
  refine ⟨hj.1,hj.2,?_⟩
  intro τ hv
  have calc' : (∑ k, v k • E k a b z i') = (G i i' r).mulVec (∑ k, v k • E k a b z i) := by
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mulVec_smul,(he k).2.1 a b z i i' hi hj.1]
  change ∑ k, v k • E k a b z i = Y i r + τ • R i r at hv
  change (∑ k, v k • E k a b z i') = Y i' (P.ray r) + ((P.unit r)⁻¹ * τ + P.shift r) • R i' (P.ray r)
  rw [calc',hv,Matrix.mulVec_add,Matrix.mulVec_smul,hm,hn,smul_smul,mul_comm τ,add_smul]
  abel

theorem S_8_1_represented_comparison_v4_v1 (co : T_8_1_source_comparison_coherence)
    (ca : T_8_1_contact_dual_calibration_v1) : T_8_1_represented_comparison_v4 := by
  intro ι κ ii ik l S T h hs ht hh V W R U hV hW sat sat' a b z i c d w j hi hj y y' hmap
  have tr := ca.2.2.1 l ι ii S hs V R hV
  have tr' := ca.2.2.1 l κ ik T ht W U hW
  have chart := ca.2.2.2 l ι κ ii ik S T h hs ht hh V R W U hV hW
  rcases S with ⟨X,O,φ,α,m,Q,G,H,I,Y,Z⟩
  rcases T with ⟨X',O',φ',α',m',Q',G',H',I',Y',Z'⟩
  rcases h with ⟨ψ,D,D',f,g,B⟩
  have h1 := hs.1.1.1
  have h2 := ht.1.1.1
  obtain ⟨⟨u,r⟩,hu,huD,hm⟩ := hmap
  have src : AtlasSame O φ (Q 0 a b z) (u,r) :=
    atlasSame_trans_o3 h1 (q := (i,y)) ⟨hi,rfl⟩ hu
  obtain ⟨⟨v,s⟩,hv,hvD⟩ := hh.2.2.2.2.1.2 (Q' 0 c d w) ⟨c,d,w,rfl⟩
  have av : AtlasSame O' φ' (Q' 0 c d w) (j,y') := ⟨hj,rfl⟩
  have trg : AtlasSame O' φ' (f (u,r)) (v,s) :=
    atlasSame_trans_o3 h2 hm (atlasSame_trans_o3 h2 (atlasSame_symm_o3 h2 av) hv)
  have su : AtlasInChart O (Q 0 a b z) u := src.1
  have sv : AtlasInChart O' (Q' 0 c d w) v := hv.1
  obtain ⟨P,hP,tP⟩ := tr a b z i u hi su (sat _ _ _ _ hi) (sat _ _ _ _ su)
  obtain ⟨L,hL,tL⟩ := tr' c d w j v hj sv (sat' _ _ _ _ hj) (sat' _ _ _ _ sv)
  have es : atlasCoord φ (Q 0 a b z) u = r := src.2
  have et : atlasCoord φ' (Q' 0 c d w) v = s := hv.2
  have em : atlasCoord φ' (f (u,r)) v = s := trg.2
  have eP : P.ray y = r := ((tP.2.2 y hP).2.2.2.1).trans hu.2
  have eL : L.ray y' = s := ((tL.2.2 y' hL).2.2.2.1).trans
    (atlasSame_trans_o3 h2 (atlasSame_symm_o3 h2 av) hv).2
  obtain ⟨A,hA,tA⟩ := chart a b z u v su (by rw [es]; exact huD) (sat _ _ _ _ su)
    (by rw [es]; exact trg.1) (by rw [es,em]; exact hvD)
    (by rw [es,em,← et]; exact sat' _ _ _ _ sv)
  have hAr : r ∈ A.ray.source := es ▸ hA
  have eA : A.ray r = s := (tA.2.2.1 r hAr).2.2.2.1.trans em
  have ePA : A.ray (P.ray y) = L.ray y' := by rw [eP,eA,eL]
  have co1 := co.1 P A _ _ _ tP.1 tA.1
  have inv := co.2.1 L _ _ tL.1
  have co2 := co.1 (P.comp A) L.inverse _ _ _ co1.2.2.1 inv.1
  let F := (P.comp A).comp L.inverse
  have src0 : y ∈ F.ray.source :=
    ⟨⟨hP,show P.ray y ∈ A.ray.source from eP.symm ▸ hAr⟩,
      show A.ray (P.ray y) ∈ L.ray.target from ePA.symm ▸ L.ray.map_source hL⟩
  refine ⟨F,co2.2.2.1,src0,?_,⟨u,v,P,A,L,tP,tA,tL,rfl⟩,?_,?_⟩
  · change L.ray.symm (A.ray (P.ray y)) = y'
    rw [ePA,L.ray.left_inv hL]
  · intro x hx
    have xp := tP.2.2 x hx.1.1
    have xa := tA.2.2.1 (P.ray x) hx.1.2
    have ym : A.ray (P.ray x) ∈ L.ray.target := hx.2
    have xl := tL.2.2 (F.ray x) (L.ray.map_target ym)
    refine ⟨(u,P.ray x),⟨xp.1,xp.2.2.2.1.symm⟩,xa.1,?_⟩
    apply atlasSame_trans_o3 h2 (q := (v,A.ray (P.ray x))) ⟨xa.2.2.1,xa.2.2.2.1.symm⟩
    exact atlasSame_symm_o3 h2 ⟨xl.1,xl.2.2.2.1.symm.trans (L.ray.right_inv ym)⟩
  · intro E D₁ u₁ v₁ H₁ E' D₂ u₂ v₂ H₂ he he'
    have ct : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hh.2.1] using hh.1.continuousAt.tendsto
    have aeq := tA.2.2.2 E D₁ u₁ v₁ H₁ E' D₂ u₂ v₂ H₂ he he'
    filter_upwards [he,ct.eventually he',ct.eventually ht.1.1.2.2.2,aeq] with x fx gx sk lift
    intro a₁ b₁ z₁ c₁ d₁ w₁ ix jx xx yy hx eF τ σ hτ hσ
    have xp : xx ∈ P.ray.source := hx.1.1
    have xa : P.ray xx ∈ A.ray.source := hx.1.2
    have yl : A.ray (P.ray xx) ∈ L.ray.target := hx.2
    have eb : L.ray.symm (A.ray (P.ray xx)) = yy := eF
    have yl' : yy ∈ L.ray.source := eb ▸ L.ray.map_target yl
    have eb' : L.ray yy = A.ray (P.ray xx) := by rw [← eb,L.ray.right_inv yl]
    obtain ⟨iu,eu,ru⟩ := transition h1 tP (v := v₁ x) fx.1 ix xp
    obtain ⟨jv,ev,rv⟩ := transition h2 tL (v := v₂ (ψ x)) gx.1 jx yl'
    have eu' : atlasCoord φ (Q x a₁ b₁ z₁) u = P.ray xx := eu
    have ev' : atlasCoord φ' (Q' (ψ x) c₁ d₁ w₁) v = L.ray yy := ev
    obtain ⟨a₂,b₂,z₂,same,iv,lift'⟩ := lift a₁ b₁ z₁ iu (by rw [eu']; exact xa)
    rw [eu'] at same lift'
    have im := tA.2.2.1 (P.ray xx) xa
    have same' : AtlasSame O' φ' (f (u,P.ray xx)) (Q' (ψ x) c₁ d₁ w₁) := by
      apply atlasSame_trans_o3 h2 (q := (v,L.ray yy))
      · exact ⟨im.2.2.1,im.2.2.2.1.symm.trans eb'.symm⟩
      · exact atlasSame_symm_o3 h2 ⟨jv,ev'⟩
    have po := sk.2.1.1 _ _ _ _ _ _ (atlasSame_trans_o3 h2 (atlasSame_symm_o3 h2 same) same')
    have eq₂ : (∑ k, v₂ (ψ x) k • E' (ψ x) k a₂ b₂ z₂ v) =
        Y' v (A.ray (P.ray xx)) + (L.affine (yy,σ)).2 • U v (A.ray (P.ray xx)) := by
      rw [← eb']
      refine Eq.trans ?_ (rv σ hσ)
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg (v₂ (ψ x) k • ·) (skyVecSection_eq_of_p1p1Same_o3 h2 sk.1 (gx.1 k) po iv jv)
    have ee := lift' (P.affine (xx,τ)).2 (L.affine (yy,σ)).2 (ru τ hτ) eq₂
    have e1 : A.affine (P.affine (xx,τ)) = L.affine (yy,σ) :=
      ee.trans (Prod.ext eb'.symm rfl)
    have ec1 : (P.comp A).affine (xx,τ) = A.affine (P.affine (xx,τ)) :=
      co1.2.2.2.2 (show (xx,τ) ∈ (P.comp A).affineSource from ⟨⟨xp,xa⟩,trivial⟩)
    have ec2 : F.affine (xx,τ) = L.inverse.affine ((P.comp A).affine (xx,τ)) :=
      co2.2.2.2.2 (show (xx,τ) ∈ F.affineSource from ⟨hx,trivial⟩)
    rw [ec2,ec1,e1]
    exact inv.2.2.2.2.1 (show (yy,σ) ∈ L.affineSource from ⟨yl',trivial⟩)

end ProjectiveTwistorEinsteinGerms.Cards
