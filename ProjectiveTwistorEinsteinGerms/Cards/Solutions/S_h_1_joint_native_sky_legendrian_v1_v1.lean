module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_joint_native_sky_legendrian_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_stored_joint_launch_sky_v1
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology Matrix

private theorem njComponent {k : ℕ} {B : AnalyticGenerationNormalization k}
    (hBuf : HasCommonSkyBuffer B.D) (i : K5Chart)
    (f : GenerationParam k → ℂ → MPt × K5Dir → ℂ)
    (hAn : componentAnalyticOn (E := MPt × K5Dir) B.nearby B.Tc (B.D.parent (.graph i)) f ∨
      ∃ j : Fin 2, componentAnalyticOn (E := MPt × K5Dir) B.nearby B.Tc (B.D.parent (.graphDirectionInverse i j)) f)
    (s : H1StoredSkyBaseV1 k × K5Dir)
    (hp : s.1.1.1 ∈ B.nearby) (hε : s.1.1.2 ∈ closedBall 0 B.Tc)
    (hx : s.1.2 ∈ ball 0 B.D.pointRadius) (hq : s.2 ∈ ball 0 B.D.directionRadius) :
    AnalyticAt ℂ (fun z : H1StoredSkyBaseV1 k × K5Dir => f z.1.1.1 z.1.1.2 (z.1.2,z.2)) s := by
  let lift (z : H1StoredSkyBaseV1 k × K5Dir) :
      GenerationParam k × ℂ × (MPt × K5Dir) := (z.1.1.1,z.1.1.2,(z.1.2,z.2))
  have hLift : AnalyticAt ℂ lift s :=
    (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).prod
      ((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)).prod
        ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
  obtain ⟨_,_,_,_,_,_,_,hCore,margin,_,hPar⟩ := hBuf
  have hb := (hCore s.1.2 hx).2.2 i s.2 (by simpa only [mem_ball, dist_zero_right] using hq)
  rcases hAn with ha | ⟨j,ha⟩
  · exact (ha (lift s) ⟨hp,hε,(hPar (.graph i)).2.2.1 hb.1⟩).comp hLift
  · exact (ha (lift s) ⟨hp,hε,(hPar (.graphDirectionInverse i j)).2.2.1 (hb.2.2 j)⟩).comp hLift

private abbrev njProj (j : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 5) (φ := fun _ => ℂ) j
private def njPol : P9Pt →L[ℂ] H2ContactPt :=
  (njProj 0).prod
    ((ContinuousLinearMap.pi fun j : Fin 2 => match j with | 0 => njProj 1 | 1 => njProj 4).prod
      (ContinuousLinearMap.pi fun j : Fin 2 => match j with | 0 => njProj 2 | 1 => njProj 3))

private lemma njJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : E × K5Dir → ℂ} {J : E × K5Dir → K5Dir}
    (x : E × K5Dir) (hG : AnalyticAt ℂ G (x.1,J x)) (hJ : AnalyticAt ℂ J x) :
    AnalyticAt ℂ (fun s : E × K5Dir => k5Jet1 (fun u => G (s.1,u)) (J s)) x := by
  let L (s : E × K5Dir) := (s.1,J s)
  have hL : AnalyticAt ℂ L x := analyticAt_fst.prod hJ
  have hd := (hG.fderiv.comp (f := L) hL)
  have ha (j : Fin 2) : AnalyticAt ℂ
      (fun s : E × K5Dir => fderiv ℂ (fun u => G (s.1,u)) (J s) (Pi.single j 1)) x := by
    refine (((ContinuousLinearMap.apply ℂ ℂ ((0 : E), (Pi.single j 1 : K5Dir))).analyticAt _).comp hd).congr ?_
    filter_upwards [hL.continuousAt.eventually hG.eventually_analyticAt] with s hs
    have ha : HasFDerivAt (fun u : K5Dir => (s.1,u))
        ((0 : K5Dir →L[ℂ] E).prod (ContinuousLinearMap.id ℂ K5Dir)) (J s) :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have he : fderiv ℂ (fun u => G (s.1,u)) (J s) = _ :=
      (hs.differentiableAt.hasFDerivAt.comp (J s) ha).fderiv
    rw [he]
    rfl
  have hj (j : Fin 2) := ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2)
      (φ := fun _ => ℂ) j).analyticAt (J x)).comp hJ
  apply AnalyticAt.pi
  intro j
  fin_cases j
  · exact (hG.comp (f := L) hL).sub ((hj 0).mul (ha 0))
  · exact ha 0
  · exact hj 0
  · exact (ha 1).neg
  · exact hj 1

/-- K3 with a moving angle: `α(D[x ↦ j¹fₓ(ψ x)] v) = ∂ₓ f(x₀, ψ x₀) v`. -/
private theorem njContactDerivative {f : K5Dir × K5Dir → ℂ} {x₀ : K5Dir} {ψ : K5Dir → K5Dir}
    (hf : AnalyticAt ℂ f (x₀, ψ x₀)) (hψ : DifferentiableAt ℂ ψ x₀) (v : K5Dir) :
    k5AlphaCLM (k5Jet1 (fun q' => f (x₀, q')) (ψ x₀))
        (fderiv ℂ (fun x => k5Jet1 (fun q' => f (x, q')) (ψ x)) x₀ v) =
      fderiv ℂ (fun x => f (x, ψ x₀)) x₀ v := by
  have hpsi : HasFDerivAt (fun x : K5Dir => (x, ψ x))
      ((ContinuousLinearMap.id ℂ K5Dir).prod (fderiv ℂ ψ x₀)) x₀ :=
    (hasFDerivAt_id x₀).prodMk hψ.hasFDerivAt
  have tx : Tendsto (fun x : K5Dir => (x, ψ x)) (𝓝 x₀) (𝓝 (x₀, ψ x₀)) :=
    hpsi.continuousAt.tendsto
  -- the partial derivatives in the angle, read from the total derivative
  have hpart : ∀ᶠ x in 𝓝 x₀, ∀ k : Fin 2,
      fderiv ℂ (fun q' => f (x, q')) (ψ x) (Pi.single k 1) =
        fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single k 1 : K5Dir)) := by
    filter_upwards [tx.eventually hf.eventually_analyticAt] with x hx
    intro k
    have hg : HasFDerivAt (fun q' : K5Dir => (x, q'))
        ((0 : K5Dir →L[ℂ] K5Dir).prod (ContinuousLinearMap.id ℂ K5Dir)) (ψ x) :=
      (hasFDerivAt_const x (ψ x)).prodMk (hasFDerivAt_id (ψ x))
    have hc := (hx.differentiableAt.hasFDerivAt.comp (ψ x) hg).fderiv
    have hfun : (fun q' : K5Dir => f (x, q')) = f ∘ (fun q' : K5Dir => (x, q')) := rfl
    rw [hfun, hc]
    rfl
  have hfd : DifferentiableAt ℂ (fun x : K5Dir => fderiv ℂ f (x, ψ x)) x₀ :=
    hf.fderiv.differentiableAt.comp x₀ hpsi.differentiableAt
  have hD : ∀ k : Fin 2, DifferentiableAt ℂ
      (fun x : K5Dir => fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single k 1 : K5Dir))) x₀ :=
    fun k => (ContinuousLinearMap.apply ℂ ℂ ((0 : K5Dir), (Pi.single k 1 : K5Dir))).differentiableAt.comp
      x₀ hfd
  have hH : HasFDerivAt (fun x : K5Dir => f (x, ψ x))
      ((fderiv ℂ f (x₀, ψ x₀)).comp ((ContinuousLinearMap.id ℂ K5Dir).prod (fderiv ℂ ψ x₀))) x₀ :=
    hf.differentiableAt.hasFDerivAt.comp x₀ hpsi
  have hψk : ∀ k : Fin 2, HasFDerivAt (fun x : K5Dir => ψ x k)
      ((ContinuousLinearMap.proj k : K5Dir →L[ℂ] ℂ).comp (fderiv ℂ ψ x₀)) x₀ :=
    fun k => hasFDerivAt_pi'.1 hψ.hasFDerivAt k
  let φ : Fin 5 → K5Dir → ℂ :=
    ![fun x => f (x, ψ x) - ψ x 0 * fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 0 1 : K5Dir)), fun x => fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 0 1 : K5Dir)),
      fun x => ψ x 0, fun x => -fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 1 1 : K5Dir)), fun x => ψ x 1]
  let φ' : Fin 5 → (K5Dir →L[ℂ] ℂ) :=
    ![(fderiv ℂ f (x₀, ψ x₀)).comp ((ContinuousLinearMap.id ℂ K5Dir).prod (fderiv ℂ ψ x₀)) -
        (ψ x₀ 0 • fderiv ℂ (fun x : K5Dir => fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 0 1 : K5Dir))) x₀ +
          fderiv ℂ f (x₀, ψ x₀) ((0 : K5Dir), (Pi.single 0 1 : K5Dir)) • (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ).comp (fderiv ℂ ψ x₀)),
      fderiv ℂ (fun x : K5Dir => fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 0 1 : K5Dir))) x₀, (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ).comp (fderiv ℂ ψ x₀),
      -fderiv ℂ (fun x : K5Dir => fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 1 1 : K5Dir))) x₀,
      (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ).comp (fderiv ℂ ψ x₀)]
  have hφ : ∀ i, HasFDerivAt (φ i) (φ' i) x₀ := by
    intro i
    fin_cases i
    · exact hH.sub ((hψk 0).mul (hD 0).hasFDerivAt)
    · exact (hD 0).hasFDerivAt
    · exact hψk 0
    · exact (hD 1).hasFDerivAt.neg
    · exact hψk 1
  have hJ' : HasFDerivAt (fun x i => φ i x) (ContinuousLinearMap.pi φ') x₀ :=
    hasFDerivAt_pi.2 hφ
  have hEq : (fun x => k5Jet1 (fun q' => f (x, q')) (ψ x)) =ᶠ[𝓝 x₀] fun x i => φ i x := by
    filter_upwards [hpart] with x hx
    funext i
    have h0 := hx 0
    have h1 := hx 1
    fin_cases i
    · show f (x, ψ x) - ψ x 0 * fderiv ℂ (fun q' => f (x, q')) (ψ x) (Pi.single 0 1) =
        f (x, ψ x) - ψ x 0 * fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 0 1 : K5Dir))
      rw [h0]
    · show fderiv ℂ (fun q' => f (x, q')) (ψ x) (Pi.single 0 1) =
        fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 0 1 : K5Dir))
      rw [h0]
    · rfl
    · show -fderiv ℂ (fun q' => f (x, q')) (ψ x) (Pi.single 1 1) =
        -fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 1 1 : K5Dir))
      rw [h1]
    · rfl
  -- the target is the derivative of `f` in the direction `(v, 0)`
  have htarget : fderiv ℂ (fun x => f (x, ψ x₀)) x₀ v = fderiv ℂ f (x₀, ψ x₀) (v, 0) := by
    have hg : HasFDerivAt (fun x : K5Dir => (x, ψ x₀))
        ((ContinuousLinearMap.id ℂ K5Dir).prod (0 : K5Dir →L[ℂ] K5Dir)) x₀ :=
      (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (ψ x₀) x₀)
    have hc := (hf.differentiableAt.hasFDerivAt.comp x₀ hg).fderiv
    have hfun : (fun x : K5Dir => f (x, ψ x₀)) = f ∘ (fun x : K5Dir => (x, ψ x₀)) := rfl
    rw [hfun, hc]
    rfl
  -- splitting the angle part of a direction
  have hsplit : ∀ w : K5Dir, ((v, w) : K5Dir × K5Dir) = (v, 0) +
      w 0 • ((0 : K5Dir), (Pi.single 0 1 : K5Dir)) + w 1 • ((0 : K5Dir), (Pi.single 1 1 : K5Dir)) := by
    intro w
    refine Prod.ext ?_ ?_
    · simp
    · funext k
      fin_cases k <;> simp
  have hlin : fderiv ℂ f (x₀, ψ x₀) (v, fderiv ℂ ψ x₀ v) =
      fderiv ℂ f (x₀, ψ x₀) (v, 0) + fderiv ℂ ψ x₀ v 0 * fderiv ℂ f (x₀, ψ x₀) ((0 : K5Dir), (Pi.single 0 1 : K5Dir)) +
        fderiv ℂ ψ x₀ v 1 * fderiv ℂ f (x₀, ψ x₀) ((0 : K5Dir), (Pi.single 1 1 : K5Dir)) := by
    rw [hsplit (fderiv ℂ ψ x₀ v), map_add, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
  rw [hEq.fderiv_eq, hJ'.fderiv, htarget]
  have hα : ∀ y w : P9Pt, k5AlphaCLM y w = w 0 + y 2 * w 1 + y 3 * w 4 := fun _ _ => rfl
  have e0 : ContinuousLinearMap.pi φ' v 0 =
      fderiv ℂ f (x₀, ψ x₀) (v, fderiv ℂ ψ x₀ v) -
        (ψ x₀ 0 * fderiv ℂ (fun x : K5Dir => fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 0 1 : K5Dir))) x₀ v +
          fderiv ℂ f (x₀, ψ x₀) ((0 : K5Dir), (Pi.single 0 1 : K5Dir)) * fderiv ℂ ψ x₀ v 0) := rfl
  have e1 : ContinuousLinearMap.pi φ' v 1 = fderiv ℂ (fun x : K5Dir => fderiv ℂ f (x, ψ x) ((0 : K5Dir), (Pi.single 0 1 : K5Dir))) x₀ v := rfl
  have e4 : ContinuousLinearMap.pi φ' v 4 = fderiv ℂ ψ x₀ v 1 := rfl
  have e2 : k5Jet1 (fun q' => f (x₀, q')) (ψ x₀) 2 = ψ x₀ 0 := rfl
  have e3 : k5Jet1 (fun q' => f (x₀, q')) (ψ x₀) 3 = -fderiv ℂ f (x₀, ψ x₀) ((0 : K5Dir), (Pi.single 1 1 : K5Dir)) := by
    show -fderiv ℂ (fun q' => f (x₀, q')) (ψ x₀) (Pi.single 1 1) = -fderiv ℂ f (x₀, ψ x₀) ((0 : K5Dir), (Pi.single 1 1 : K5Dir))
    rw [hpart.self_of_nhds 1]
  rw [hα, e0, e1, e4, e2, e3, hlin]
  ring

theorem S_h_1_joint_native_sky_legendrian_v1_v1
    (hSky : T_h_1_stored_joint_launch_sky_v1) :
    T_h_1_joint_native_sky_legendrian_v1 := by
  intro k P a W B ha hB i S Core Dom
  obtain ⟨_, U,V,J,_,ho,_,hc,hU,hV,_,hMap,_,_,hJ,hY,_⟩ := hSky P a W B ha hB i
  let G := h1StoredSkyGraphV1 B i
  let Y (s : S) := k5Jet1 (fun q => G (s.1,q)) (J s)
  have hg (s : S) (hs : s ∈ V) : AnalyticAt ℂ G (s.1,J s) := by
    have h := hU (hMap hs)
    exact njComponent hB.2.1 i (fun p ε => B.Y p ε (.graph i))
      (Or.inl (hB.2.2.2.2.2.1 (.graph i))) (s.1,J s) h.1.1.1
      (ball_subset_closedBall h.1.1.2) h.1.2 h.2
  have han : AnalyticOnNhd ℂ Y V := fun s hs => njJet (J := J) (G := G) s (hg s hs) (hJ s hs)
  refine ⟨V,Y,ho,hc,hV,han,?_,?_,?_⟩
  · intro s hs
    have h := hY s hs
    generalize B.ray s.1.1.1 s.1.1.2 = R at h ⊢
    rcases R with ⟨U',O,φ,α,c,Q,Rg,Rh,Ri,Ry,Rt⟩
    exact ⟨h.1,h.2.1⟩
  · intro t q hq
    have hf := hB.2.2.2.2.2.2.2.2 t.1 (hV hq).1.1.1 t.2 (ball_subset_closedBall (hV hq).1.1.2)
    obtain ⟨_,_,_,_,_,_,hC,_⟩ := hf
    have he : atlasCoord (B.ray t.1 t.2).2.2.1
        ((B.ray t.1 t.2).2.2.2.2.2.1 0 i.2 i.1 (q 0,q 1)) i = Y ((t,0),q) := by
      suffices hh : ∀ s ∈ V, atlasCoord (B.ray s.1.1.1 s.1.1.2).2.2.1
          ((B.ray s.1.1.1 s.1.1.2).2.2.2.2.2.1 s.1.2 i.2 i.1 (s.2 0,s.2 1)) i = Y s from hh _ hq
      intro s hs
      have h := hY s hs
      generalize B.ray s.1.1.1 s.1.1.2 = R at h ⊢
      rcases R with ⟨U',O,φ,α,c,Q,Rg,Rh,Ri,Ry,Rt⟩
      exact h.2.1
    generalize B.ray t.1 t.2 = R at he hC
    rcases R with ⟨U',O,φ,α,c,Q,Rg,Rh,Ri,Ry,Rt⟩
    exact he.symm.trans ((hC.2.2.2.2.1 i q (by
      simpa only [mem_ball, dist_zero_right] using (hV hq).2)).2)
  · intro s hs w
    let f : K5Dir × K5Dir → ℂ := fun x => G (s.1,x.2)
    let ψ : K5Dir → K5Dir := fun x => J (s.1,x)
    have hf : AnalyticAt ℂ f (s.2,ψ s.2) := (hg s hs).comp_of_eq
      (analyticAt_const.prod analyticAt_snd) rfl
    have hψ : AnalyticAt ℂ ψ s.2 := (hJ s hs).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
    have hder := njContactDerivative (f := f) (ψ := ψ) (x₀ := s.2) hf hψ.differentiableAt w
    have h0 : fderiv ℂ (fun x => f (x,ψ s.2)) s.2 w = 0 := by
      change fderiv ℂ (fun _ : K5Dir => G (s.1,ψ s.2)) s.2 w = 0
      exact DFunLike.congr_fun (hasFDerivAt_const (𝕜 := ℂ) (G (s.1,ψ s.2)) s.2).fderiv w
    have hyy : AnalyticAt ℂ (fun u => Y (s.1,u)) s.2 := (han s hs).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
    have hpol : p9ToH2Pt = njPol := by
      funext z
      exact Prod.ext rfl (Prod.ext (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl))
    have he : (fun u => p9ToH2Pt (Y (s.1,u))) = njPol ∘ (fun u => Y (s.1,u)) := by rw [hpol];rfl
    rw [he, (njPol.hasFDerivAt.comp s.2 hyy.differentiableAt.hasFDerivAt).fderiv]
    exact hder.trans h0

end ProjectiveTwistorEinsteinGerms.Cards

end
