module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_vertical_ray_rigidity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_frame_const
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_coeff_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_qfiber_span
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_frame_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_pointwise_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_screen_decomposition
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

private abbrev VerticalVec := Fin 6 → ℂ

private def vertical_eval (e : Fin 6 → VerticalVec) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun r k => e k r

private theorem vertical_eval_vec (e : Fin 6 → VerticalVec) (v : VerticalVec) :
    (vertical_eval e).mulVec v = ∑ k, v k • e k := by
  funext r
  simp only [vertical_eval, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem vertical_eval_inj (e : Fin 6 → VerticalVec) (h : LinearIndependent ℂ e) :
    Function.Injective (vertical_eval e).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.2 (Matrix.linearIndependent_col_iff_isUnit.1 h)

private theorem vertical_same_coord {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} {i : ι} (hs : AtlasSame O φ p q) (hi : AtlasInChart O q i) :
    atlasCoord φ p i = atlasCoord φ q i := by
  have hc := (ha.2.2.2.2.2.2.1 p.1 q.1 i p.2 hs.1 (by rw [hs.2]; exact hi)).2
  rw [hs.2] at hc
  exact hc.symm

private theorem vertical_bundle_coord {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have hback := ha.2.2.2.2.2.1 p.1 i p.2 hi
  obtain ⟨hm,he⟩ := ha.2.2.2.2.2.2.1 i p.1 j _ (ha.2.2.2.2.1 p.1 i hi)
    (by rwa [hback])
  rw [hback] at he
  exact ⟨hm,he.symm⟩

private theorem vertical_sky_action {ι : Type} {U O φ α c Q G}
    {V : ι → Set (Fin 5 → ℂ)} {K : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    (hInc : IsSkyIncidence (ι := ι) U O φ α c Q) (x : MPt)
    (hSky : IsSkyAt O φ α c Q x)
    (hChart : ∀ a b z i, AtlasInChart O (Q x a b z) i →
      DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) i) (x,z))
    (hIn : ∀ a b z i, AtlasInChart O (Q x a b z) i → atlasCoord φ (Q x a b z) i ∈ V i)
    (ho : ∀ i, IsOpen (V i))
    (hd : ∀ i (a b : Fin 6), DifferentiableOn ℂ (fun y => K i y a b) (V i))
    (htr : ∀ i j y, y ∈ O i j → y ∈ V i → φ i j y ∈ V j →
      K j (φ i j y) * G i j y = G i j y * K i y)
    (e : Bool → Bool → ℂ × ℂ → ι → VerticalVec)
    (hE : IsSkyVecSection O φ G (Q x) 0 0 e) :
    IsSkyVecSection O φ G (Q x) 0 0 (fun a b z i =>
      (K i (atlasCoord φ (Q x a b z) i)).mulVec (e a b z i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i z hz
    have hdz : DifferentiableAt ℂ (fun w => atlasCoord φ (Q x a b w) i) z :=
      (hChart a b z i hz).comp z (hasFDerivAt_prodMk_right x z).differentiableAt
    refine differentiableWithinAt_pi.2 fun l => ?_
    simp only [Matrix.mulVec, dotProduct]
    apply DifferentiableWithinAt.fun_sum
    intro m _
    have hK := (hd i l m _ (hIn a b z i hz)).differentiableAt ((ho i).mem_nhds (hIn a b z i hz))
    exact (hK.comp z hdz).differentiableWithinAt.fun_mul
      (differentiableWithinAt_pi.1 (hE.1 a b i z hz) m)
  · intro a b z i j hi hj
    dsimp only
    obtain ⟨hm,he⟩ := vertical_bundle_coord hInc.1 hi hj
    have hVj : φ i j (atlasCoord φ (Q x a b z) i) ∈ V j := by
      rw [he]
      exact hIn a b z j hj
    have ht := htr i j _ hm (hIn a b z i hi) hVj
    rw [he] at ht
    rw [hE.2.1 a b z i j hi hj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ht]
  · intro b z i hz hi hj
    dsimp only
    have hs := hSky.1 false b z true b (z.1⁻¹,z.2)
      ⟨Or.inr ⟨Bool.false_ne_true,hz,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    rw [vertical_same_coord hInc.1 hs hj]
    have he := hE.2.2.1 b z i hz hi hj
    simp only [zpow_zero, one_smul] at he ⊢
    rw [he]
  · intro a z i hz hi hj
    dsimp only
    have hs := hSky.1 a false z a true (z.1,z.2⁻¹)
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨Bool.false_ne_true,hz,rfl⟩⟩
    rw [vertical_same_coord hInc.1 hs hj]
    have he := hE.2.2.2 a z i hz hi hj
    simp only [zpow_zero, one_smul] at he ⊢
    rw [he]

private theorem vertical_eval_derivative (hVel : T_4_3_fiber_frame_velocity)
    {ι : Type} {O φ Q G H I Y T E A iI ξ Hm}
    {x : MPt} {a b : Bool} {z : ℂ × ℂ} {i : ι} {v : MPt} {w : ℂ × ℂ}
    (hf : IsRayFrameAt O φ Q G H I Y T E A iI ξ Hm x)
    (hm : AtlasInChart O (Q x a b z) i)
    (hker : fderiv ℂ (fun s : MPt × (ℂ × ℂ) => atlasCoord φ (Q s.1 a b s.2) i)
      (x,z) (v,w) = 0)
    {γ : ℂ → MPt} {δ : ℂ → ℂ × ℂ} (hγ0 : γ 0 = x) (hδ0 : δ 0 = z)
    (hγ : HasDerivAt γ v 0) (hδ : HasDerivAt δ w 0) :
    HasDerivAt (fun t => ∑ k, ξ (γ t) k • E (γ t) k a b (δ t) i)
      (∑ k, rayTheta A ξ x v k • E x k a b z i) 0 := by
  have hΞ : HasDerivAt (fun t => ξ (γ t)) (fderiv ℂ ξ x v) 0 := by
    have hξd : HasFDerivAt ξ (fderiv ℂ ξ x) (γ 0) := by rw [hγ0]; exact hf.2.1.hasFDerivAt
    exact hξd.comp_hasDerivAt 0 hγ
  let e := fun k (s : MPt × (ℂ × ℂ)) => E s.1 k a b s.2 i
  have hframe := hf.2.2.2 a b z i hm
  have he (k) : HasDerivAt (fun t => E (γ t) k a b (δ t) i)
      (∑ l, A x l k v • E (γ 0) l a b (δ 0) i) 0 := by
    rw [hγ0,hδ0,← hframe.2.2.2.2.2 v w hker k]
    have hderiv : HasFDerivAt (e k) (fderiv ℂ (e k) (x,z)) (γ 0,δ 0) := by
      rw [hγ0,hδ0]
      exact (hframe.2.1 k).hasFDerivAt
    have hpath : HasDerivAt (fun t => (γ t,δ t)) (v,w) 0 := HasFDerivAt.prodMk hγ hδ
    exact hderiv.comp_hasDerivAt 0 hpath
  simpa only [hγ0,hδ0,rayTheta] using
    hVel (fun k t => E (γ t) k a b (δ t) i) (fun t => ξ (γ t)) _ _ 0 hΞ he

private theorem vertical_derivative_fixed
    (X : ℂ → VerticalVec) (D : ℂ → Matrix (Fin 6) (Fin 6) ℂ) (v : VerticalVec)
    (hX : HasDerivAt X v 0) (hD : ∀ a b, HasDerivAt (fun t => D t a b) 0 0)
    (hfix : ∀ᶠ t in 𝓝 (0 : ℂ), (D t).mulVec (X t) = X t) :
    (D 0).mulVec v = v := by
  funext a
  have hV (k) : HasDerivAt (fun t => X t k) (v k) 0 :=
    (ContinuousLinearMap.proj k : VerticalVec →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hX
  have hS : HasDerivAt (fun t => (D t).mulVec (X t) a) ((D 0).mulVec v a) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    simpa only [zero_mul, zero_add] using
      (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hD a k).fun_mul (hV k)))
  have hEq := hfix.mono fun t ht => congrFun ht a
  exact hS.unique ((hV a).congr_of_eventuallyEq hEq)

theorem S_4_3_vertical_ray_rigidity_v1 (hChart : T_4_3_sky_coord_chart)
    (hConst : T_4_3_sky_frame_const) (hAff : T_4_3_affine_coeff_unique)
    (hSpan : T_4_3_qfiber_span) (hVel : T_4_3_fiber_frame_velocity)
    (hTheta : T_4_3_ray_theta_linear) (hGram : T_4_3_frame_pointwise_data)
    (hScreen : T_4_3_screen_decomposition) :
    T_4_3_vertical_ray_rigidity := by
  classical
  intro Λ ι U O φ α c Q G H I Y T hObj V K ho hIn hd htr hfix
  have hInc := hObj.1.1
  obtain ⟨E,A,iI,ξ,Hm,hFrameReg,_⟩ := hObj.2.1
  have hFrame := hFrameReg.mono fun _ h => h.1
  have hC := hChart ι U O φ α c Q hInc
  have hNonempty : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, ∃ i, AtlasInChart O (Q x a b z) i := by
    obtain ⟨W,hW,hHol⟩ := hInc.2.2.1
    exact (show ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W from hW).mono fun x hx a b z => by
      obtain ⟨i,hi,_⟩ := hHol a b (x,z) ⟨hx,mem_univ z⟩
      exact ⟨i,hi.self_of_nhds⟩
  have hAction : ∀ᶠ x in 𝓝 (0 : MPt), ∃ M : Matrix (Fin 6) (Fin 6) ℂ,
      M.mulVec (ξ x) = ξ x ∧
      ∀ a b z i, AtlasInChart O (Q x a b z) i → ∀ u : VerticalVec,
        (K i (atlasCoord φ (Q x a b z) i)).mulVec (∑ k, u k • E x k a b z i) =
          ∑ k, M.mulVec u k • E x k a b z i := by
    filter_upwards [hNonempty,hInc.2.2.2,hC,hIn,hFrame,
      hAff Λ ι U O φ α c Q G H I Y T hObj.1] with x hNon hSky hCx hV hF hAx
    have hLocal a b z : ∃ i, ∀ᶠ z' in 𝓝 z, AtlasInChart O (Q x a b z') i := by
      obtain ⟨i,hi⟩ := hNon a b z
      have he := (hCx a b z i hi).1
      have ht : ContinuousAt (fun z' : ℂ × ℂ => (x,z')) z :=
        continuousAt_const.prodMk continuousAt_id
      exact ⟨i,ht.tendsto.eventually he⟩
    have hLI a b z i hi := (hF.2.2.2 a b z i hi).1
    let F := fun k a b z i => (K i (atlasCoord φ (Q x a b z) i)).mulVec (E x k a b z i)
    obtain ⟨M,hM⟩ := hConst ι U O φ G (Q x) (E x) F hInc.1 hSky.1 hLocal hF.1
      (fun k => vertical_sky_action hInc x hSky
        (fun a b z i h => ((hCx a b z i h).2).differentiableAt (by decide))
        hV ho hd htr _ (hF.1 k)) hLI
    have hMeq (a b : Bool) (z : ℂ × ℂ) (i : ι)
        (hi : AtlasInChart O (Q x a b z) i) (u : VerticalVec) :
        (K i (atlasCoord φ (Q x a b z) i)).mulVec (∑ k, u k • E x k a b z i) =
          ∑ k, M.mulVec u k • E x k a b z i := by
      let e := fun k => E x k a b z i
      have hMat : K i (atlasCoord φ (Q x a b z) i) * vertical_eval e = vertical_eval e * M := by
        apply Matrix.ext
        intro r k
        have h := congrFun (hM a b z i hi k) r
        simpa only [F,e,vertical_eval, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec,
          dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h
      change (K i (atlasCoord φ (Q x a b z) i)).mulVec (∑ k, u k • e k) =
        ∑ k, M.mulVec u k • e k
      rw [← vertical_eval_vec e u,← vertical_eval_vec e (M.mulVec u),
        Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hMat]
    refine ⟨M,?_,hMeq⟩
    apply hAx (E x) hF.1 hLI (M.mulVec (ξ x)) (ξ x) _ (fun a b z i hi =>
      (hF.2.2.2 a b z i hi).2.2.2.1)
    intro a b z i hi
    let y := atlasCoord φ (Q x a b z) i
    obtain ⟨t,ht⟩ := (hF.2.2.2 a b z i hi).2.2.2.1
    obtain ⟨_,⟨s,hs⟩,⟨r,hr⟩⟩ := hfix i y (hV a b z i hi)
    refine ⟨r + t * s,?_⟩
    rw [← hMeq a b z i hi,ht,Matrix.mulVec_add,Matrix.mulVec_smul,hs,hr,
      smul_smul,add_assoc,add_smul]
  have hXfix : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z i, AtlasInChart O (Q x a b z) i →
      (K i (atlasCoord φ (Q x a b z) i)).mulVec (∑ k, ξ x k • E x k a b z i) =
        ∑ k, ξ x k • E x k a b z i :=
    hAction.mono fun x ⟨M,hξ,hM⟩ a b z i hi => by rw [hM a b z i hi,hξ]
  filter_upwards [hAction,hXfix.eventually_nhds,hFrameReg,hIn,hSpan ι U O φ α c Q hInc,
    hGram Λ ι U O φ α c Q G H I Y T hObj.1 E A iI ξ Hm hFrame]
    with x hM hX hf hV hSp hG
  obtain ⟨M,hMξ,hMeq⟩ := hM
  have hMθ : ∀ v, M.mulVec (rayTheta A ξ x v) = rayTheta A ξ x v := by
    intro v
    have hv : v ∈ Submodule.span ℂ {u : MPt | ∃ (a b : Bool) (z : ℂ × ℂ) (i : ι) (w : ℂ × ℂ),
        (∀ᶠ p in 𝓝 (x,z), AtlasInChart O (Q p.1 a b p.2) i) ∧
        DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) i) (x,z) ∧
        fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) i) (x,z) (u,w) = 0} := by
      rw [hSp]
      trivial
    induction hv using Submodule.span_induction with
    | zero =>
      change M.mulVec (rayTheta A ξ x 0) = rayTheta A ξ x 0
      have hθ0 : rayTheta A ξ x 0 = 0 := by
        funext l
        simp [rayTheta]
      rw [hθ0,Matrix.mulVec_zero]
    | add u v _ _ hu hv =>
      rw [(hTheta A ξ x u v 0).1,Matrix.mulVec_add,hu,hv]
    | smul r v _ hv =>
      rw [(hTheta A ξ x v 0 r).2.1,Matrix.mulVec_smul,hv]
    | mem v hv =>
      obtain ⟨a,b,z,i,w,hmem,hqd,hker⟩ := hv
      let q := fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) i
      let γ := fun t : ℂ => x + t • v
      let δ := fun t : ℂ => z + t • w
      have hγ0 : γ 0 = x := by simp [γ]
      have hδ0 : δ 0 = z := by simp [δ]
      have hγ : HasDerivAt γ v 0 := by
        simpa only [γ,id_eq,one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
      have hδ : HasDerivAt δ w 0 := by
        simpa only [δ,id_eq,one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add z
      have hPath : HasDerivAt (fun t => (γ t,δ t)) (v,w) 0 := HasFDerivAt.prodMk hγ hδ
      have hPath0 : (γ 0,δ 0) = (x,z) := Prod.ext hγ0 hδ0
      have hQ : HasDerivAt (fun t => q (γ t,δ t)) 0 0 := by
        have hq' : HasFDerivAt q (fderiv ℂ q (x,z)) (γ 0,δ 0) := by
          rw [hPath0]; exact hqd.hasFDerivAt
        simpa only [Function.comp_def,show fderiv ℂ q (x,z) (v,w) = 0 from hker] using
          hq'.comp_hasDerivAt 0 hPath
      have hD (l k) : HasDerivAt (fun t => K i (q (γ t,δ t)) l k) 0 0 := by
        have hV0 := hV a b z i hmem.self_of_nhds
        have hKB := (hd i l k _ hV0).differentiableAt ((ho i).mem_nhds hV0)
        change DifferentiableAt ℂ (fun y => K i y l k) (q (x,z)) at hKB
        rw [← hPath0] at hKB
        simpa only [map_zero,Function.comp_def] using hKB.hasFDerivAt.comp_hasDerivAt 0 hQ
      have hX' := vertical_eval_derivative hVel hf.1 hmem.self_of_nhds hker hγ0 hδ0 hγ hδ
      have hXm := hγ.continuousAt.tendsto.eventually (show _ from hγ0.symm ▸ hX)
      have hOpen := hPath.continuousAt.tendsto.eventually (show _ from hPath0.symm ▸ hmem)
      have hFx : ∀ᶠ t in 𝓝 (0 : ℂ), (K i (q (γ t,δ t))).mulVec
          (∑ k, ξ (γ t) k • E (γ t) k a b (δ t) i) =
            ∑ k, ξ (γ t) k • E (γ t) k a b (δ t) i := by
        filter_upwards [hXm,hOpen] with t ht hm
        exact ht a b (δ t) i hm
      have hFixθ := vertical_derivative_fixed _ _ _ hX' hD hFx
      rw [hPath0,hMeq a b z i hmem.self_of_nhds] at hFixθ
      have hi := vertical_eval_inj _ (hf.1.2.2.2 a b z i hmem.self_of_nhds).1
      apply hi
      simpa only [vertical_eval_vec] using hFixθ
  intro a b z i hi
  have hLI := vertical_eval_inj _ (hf.1.2.2.2 a b z i hi).1
  have hIeval := (hf.1.2.2.2 a b z i hi).2.2.1
  have hMI : M.mulVec (iI x) = iI x := by
    apply hLI
    simp only [vertical_eval_vec]
    rw [← hMeq a b z i hi,← hIeval,(hfix i _ (hV a b z i hi)).1]
  have hMID (u : VerticalVec) : M.mulVec u = u := by
    let r := rayProj Λ (Hm x) (iI x) (ξ x) u
    let bI := bundleForm (Hm x) (ξ x) u
    let bX := bundleForm (Hm x) (iI x) u + (Λ / 3) * bI
    obtain ⟨v,hv⟩ := (hScreen Λ A iI ξ Hm x hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2.1
      hG.2.2.2.2.2.1 hf.2.1 hf.2.2.1 u).2.2
    have hdec : u = r + bI • iI x + bX • ξ x := by
      dsimp [r,rayProj,bI,bX]; abel
    calc
      M.mulVec u = M.mulVec (r + bI • iI x + bX • ξ x) := congrArg _ hdec
      _ = u := by
        rw [Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hMI,hMξ]
        have hMr : M.mulVec r = r := by simpa only [r,hv] using hMθ v
        rw [hMr]
        exact hdec.symm
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  let e := fun k => E x k a b z i
  have he : LinearIndependent ℂ (vertical_eval e).col := (hf.1.2.2.2 a b z i hi).1
  obtain ⟨s,hs⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    (Matrix.linearIndependent_col_iff_isUnit.1 he) u
  rw [Matrix.one_mulVec,← hs,vertical_eval_vec,hMeq a b z i hi,hMID]

end ProjectiveTwistorEinsteinGerms.Cards
