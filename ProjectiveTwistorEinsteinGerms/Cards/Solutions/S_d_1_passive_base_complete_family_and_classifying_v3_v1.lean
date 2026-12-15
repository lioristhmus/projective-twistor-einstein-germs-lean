module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_passive_base_complete_family_and_classifying_v3
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_point_objects_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_contact_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_density
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology BigOperators Matrix

private lemma d1_pb_joint_grid_biholo
    (hDet : ∀ rho0 rho1 zeta0 zeta1 : ℂ,
      (h3GridEvalMatrix rho0 rho1 zeta0 zeta1).det =
        -((rho1 - rho0) ^ 2 * (zeta1 - zeta0) ^ 2) ∧
      (IsUnit (h3GridEvalMatrix rho0 rho1 zeta0 zeta1).det ↔ rho0 ≠ rho1 ∧ zeta0 ≠ zeta1))
    (d : ℕ) (rho0 rho1 zeta0 zeta1 : ℂ)
    (G : ((Fin 4 → ℂ) × (Fin d → ℂ)) → (ℂ × ℂ) → ℂ)
    (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hρ : rho0 ≠ rho1) (hζ : zeta0 ≠ zeta1) (hM : IsUnit M.det)
    (hAn : AnalyticAt ℂ (fun xb : (Fin 4 → ℂ) × (Fin d → ℂ) =>
      h3GridEval4 (fun x => G (x, xb.2)) rho0 rho1 zeta0 zeta1 xb.1) (0, 0))
    (hFd : HasFDerivAt (fun x : Fin 4 → ℂ =>
      h3GridEval4 (fun x' => G (x', 0)) rho0 rho1 zeta0 zeta1 x)
      (Matrix.toLin' (h3GridEvalMatrix rho0 rho1 zeta0 zeta1 * M)).toContinuousLinearMap 0) :
    let evalGrid : ((Fin 4 → ℂ) × (Fin d → ℂ)) → (Fin 4 → ℂ) :=
      fun xb => h3GridEval4 (fun x => G (x, xb.2)) rho0 rho1 zeta0 zeta1 xb.1
    let jointMap : ((Fin 4 → ℂ) × (Fin d → ℂ)) → ((Fin 4 → ℂ) × (Fin d → ℂ)) :=
      fun xb => (evalGrid xb, xb.2)
    ∃ (W : Set ((Fin 4 → ℂ) × (Fin d → ℂ))) (Wtgt : Set ((Fin 4 → ℂ) × (Fin d → ℂ)))
      (jointInv : ((Fin 4 → ℂ) × (Fin d → ℂ)) → ((Fin 4 → ℂ) × (Fin d → ℂ))),
      IsOpen W ∧ ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ W ∧
      IsOpen Wtgt ∧ jointMap (0, 0) ∈ Wtgt ∧
      AnalyticOnNhd ℂ jointMap W ∧ AnalyticOnNhd ℂ jointInv Wtgt ∧
      Set.InjOn jointMap W ∧
      (∀ xb ∈ W, jointMap xb ∈ Wtgt ∧ jointInv (jointMap xb) = xb) ∧
      (∀ y ∈ Wtgt, jointInv y ∈ W ∧ jointMap (jointInv y) = y) ∧
      ∀ (k : ℕ) (c₁ c₂ : (Fin k → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)),
        c₁ 0 = (0, 0) → c₂ 0 = (0, 0) → ContinuousAt c₁ 0 → ContinuousAt c₂ 0 →
        (∀ᶠ t in 𝓝 (0 : Fin k → ℂ), (c₁ t).2 = (c₂ t).2 ∧ evalGrid (c₁ t) = evalGrid (c₂ t)) →
        c₁ =ᶠ[𝓝 (0 : Fin k → ℂ)] c₂ := by
  let P := (Fin 4 → ℂ) × (Fin d → ℂ)
  let evalGrid : P → (Fin 4 → ℂ) :=
    fun xb => h3GridEval4 (fun x => G (x, xb.2)) rho0 rho1 zeta0 zeta1 xb.1
  let jointMap : P → P := fun xb => (evalGrid xb, xb.2)
  let A : Matrix (Fin 4) (Fin 4) ℂ := h3GridEvalMatrix rho0 rho1 zeta0 zeta1 * M
  have hAdet : IsUnit A.det := by
    rw [Matrix.det_mul]
    exact ((hDet rho0 rho1 zeta0 zeta1).2.mpr ⟨hρ, hζ⟩).mul hM
  let eLin : (Fin 4 → ℂ) ≃L[ℂ] (Fin 4 → ℂ) :=
    (LinearEquiv.ofLinearMap (Matrix.toLin' A) (Matrix.toLin' A⁻¹)
      (by
        ext v i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
          Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec])
      (by
        ext v i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
          Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec])).toContinuousLinearEquiv
  let L : P →L[ℂ] (Fin 4 → ℂ) := fderiv ℂ evalGrid (0, 0)
  have hLx (x : Fin 4 → ℂ) : L (x, 0) = eLin x := by
    let incl : (Fin 4 → ℂ) → P := fun u => (u, 0)
    let dincl : (Fin 4 → ℂ) →L[ℂ] P :=
      (ContinuousLinearMap.id ℂ (Fin 4 → ℂ)).prod (0 : (Fin 4 → ℂ) →L[ℂ] (Fin d → ℂ))
    have hincl : HasFDerivAt incl dincl 0 :=
      (hasFDerivAt_id (0 : Fin 4 → ℂ)).prodMk (hasFDerivAt_const (0 : Fin d → ℂ) (0 : Fin 4 → ℂ))
    have hAn0 : HasFDerivAt evalGrid L (incl 0) := hAn.differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt (evalGrid ∘ incl) (L.comp dincl) 0 := hAn0.comp 0 hincl
    have heq := hcomp.unique hFd
    exact congrArg (fun f : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) => f x) heq
  have hJAn : AnalyticAt ℂ jointMap (0, 0) := hAn.prod analyticAt_snd
  let Djoint : P →L[ℂ] P := L.prod (ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) (Fin d → ℂ))
  have hJFd : HasFDerivAt jointMap Djoint (0, 0) :=
    hAn.differentiableAt.hasFDerivAt.prodMk hasFDerivAt_snd
  let DInvLin : P →ₗ[ℂ] P :=
    { toFun := fun ub => (eLin.symm (ub.1 - L (0, ub.2)), ub.2)
      map_add' := fun u v => by
        refine Prod.ext ?_ rfl
        have hzero : ((0 : Fin 4 → ℂ), (u + v).2) = (0, u.2) + (0, v.2) :=
          Prod.ext (add_zero (0 : Fin 4 → ℂ)).symm rfl
        change eLin.symm ((u.1 + v.1) - L (0, (u + v).2)) =
          eLin.symm (u.1 - L (0, u.2)) + eLin.symm (v.1 - L (0, v.2))
        rw [hzero, map_add (f := L), ← map_add (f := eLin.symm)]
        congr 1
        abel
      map_smul' := fun c u => by
        refine Prod.ext ?_ rfl
        have hzero : ((0 : Fin 4 → ℂ), (c • u).2) = c • ((0 : Fin 4 → ℂ), u.2) :=
          Prod.ext (smul_zero c).symm rfl
        change eLin.symm (c • u.1 - L (0, (c • u).2)) =
          c • eLin.symm (u.1 - L (0, u.2))
        rw [hzero, map_smul, ← smul_sub, map_smul] }
  have hLeft : ∀ v : P, DInvLin (Djoint v) = v := by
    intro v
    refine Prod.ext ?_ rfl
    change eLin.symm (L v - L (0, v.2)) = v.1
    have hL : L v = eLin v.1 + L (0, v.2) := by
      have hsplit : v = (v.1, (0 : Fin d → ℂ)) + (0, v.2) :=
        Prod.ext (add_zero v.1).symm (zero_add v.2).symm
      conv_lhs => rw [hsplit]
      rw [map_add, hLx]
    rw [hL, add_sub_cancel_right]
    exact eLin.symm_apply_apply v.1
  have hRight : ∀ v : P, Djoint (DInvLin v) = v := by
    intro v
    refine Prod.ext ?_ rfl
    change L (eLin.symm (v.1 - L (0, v.2)), v.2) = v.1
    have hsplit : (eLin.symm (v.1 - L (0, v.2)), v.2) =
        (eLin.symm (v.1 - L (0, v.2)), (0 : Fin d → ℂ)) + (0, v.2) :=
      Prod.ext (add_zero _).symm (zero_add v.2).symm
    rw [hsplit, map_add, hLx, eLin.apply_symm_apply, sub_add_cancel]
  let DEquiv : P ≃L[ℂ] P :=
    (LinearEquiv.ofLinearMap Djoint.toLinearMap DInvLin
      (LinearMap.ext hRight) (LinearMap.ext hLeft)).toContinuousLinearEquiv
  have hDEq : DEquiv.toContinuousLinearMap = Djoint := rfl
  have hStrict : HasStrictFDerivAt jointMap DEquiv.toContinuousLinearMap (0, 0) := by
    rw [hDEq]
    exact hJFd.fderiv ▸ hJAn.hasStrictFDerivAt
  let e0 := hStrict.toOpenPartialHomeomorph jointMap
  have hNear : ∀ᶠ w in 𝓝 ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)),
      AnalyticAt ℂ jointMap w ∧
      fderiv ℂ jointMap w ∈ Set.range (fun u : P ≃L[ℂ] P => u.toContinuousLinearMap) :=
    hJAn.eventually_analyticAt.and
      (hJAn.fderiv.continuousAt.eventually (by rw [hJFd.fderiv, ← hDEq]; exact DEquiv.nhds))
  obtain ⟨V, hV, hVopen, h0V⟩ := mem_nhds_iff.mp hNear
  let e' := e0.restrOpen V hVopen
  have h0Src : ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ e'.source :=
    ⟨hStrict.mem_toOpenPartialHomeomorph_source, h0V⟩
  have hRead (xb : P) : e' xb = jointMap xb := rfl
  have h0Tgt : jointMap (0, 0) ∈ e'.target := by
    rw [← hRead (0, 0)]
    exact e'.map_source h0Src
  refine ⟨e'.source, e'.target, e'.symm,
    e'.open_source, h0Src, e'.open_target, h0Tgt,
    fun xb hxb => (hV hxb.2).1,
    fun y hy => by
      have hloc := hV (e'.map_target hy).2
      obtain ⟨u, hu⟩ := hloc.2
      exact e'.analyticAt_symm hy hloc.1 hu.symm,
    e'.injOn,
    fun xb hxb => ⟨e'.map_source hxb, e'.left_inv hxb⟩,
    fun y hy => ⟨e'.map_target hy, e'.right_inv hy⟩, ?_⟩
  intro k c₁ c₂ hc₁0 hc₂0 hc₁Cont hc₂Cont hEq
  have hMem₁ : ∀ᶠ t in 𝓝 (0 : Fin k → ℂ), c₁ t ∈ e'.source :=
    hc₁Cont.preimage_mem_nhds (e'.open_source.mem_nhds (hc₁0.symm ▸ h0Src))
  have hMem₂ : ∀ᶠ t in 𝓝 (0 : Fin k → ℂ), c₂ t ∈ e'.source :=
    hc₂Cont.preimage_mem_nhds (e'.open_source.mem_nhds (hc₂0.symm ▸ h0Src))
  filter_upwards [hMem₁, hMem₂, hEq] with t h1 h2 ⟨hb, hg⟩
  exact e'.injOn h1 h2 (Prod.ext hg hb)

theorem S_d_1_passive_base_complete_family_and_classifying_v3_v1
    (hH3 : T_h_3_complete_point_objects_v1)
    (hNormal : T_d_7_raw_central_contact_normal)
    (hDensity : T_d_7_raw_central_density) :
    T_d_1_passive_base_complete_family_and_classifying_v3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- (1) Holomorphic fiberwise constancy & passive descent on compact quadric skies `ℙ¹ × ℙ¹`
  · intro d R S₀ f hR hS₀o hHol
    have hConst : ∀ z ∈ S₀, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R,
        f z σ p = f z (false, false) (0, 0) := by
      intro z hz σ p hp
      ext k
      obtain ⟨c, hc, _⟩ :=
        hH3.2.2.2.1.1 R (fun τ q => f z τ q k) hR (hHol z hz k).1 (hHol z hz k).2
      have h0mem : ((0 : ℂ), (0 : ℂ)) ∈ p1p1ChartDomain R := by
        have hRpos : 0 < R := zero_lt_one.trans hR
        exact ⟨⟨by rw [norm_zero]; exact hRpos, False.elim⟩,
          ⟨by rw [norm_zero]; exact hRpos, False.elim⟩⟩
      have h0 := hc (false, false) (0, 0) h0mem
      have hσ := hc σ p hp
      exact hσ.trans h0.symm
    refine ⟨hConst, ?_⟩
    intro σ₀ p₀ hp₀ hAn z hz
    exact (hAn z hz).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨S₀, hS₀o.mem_nhds hz, fun w hw => hConst w hw σ₀ p₀ hp₀⟩)
  -- (2) Total-to-relative 4D smooth family straightening over a passive base
  · intro F Y_tot d S₀ p e b s hS₀o h0S₀ hpSec hFib h0val hAn hSurj
    let π : (Fin (4 + d) → ℂ) → (Fin d → ℂ) := fun z => b (e (s z))
    have hDesc (w : F) (hw : p w ∈ S₀) : b (e w) = π (p w) :=
      hFib w (s (p w)) hw (hpSec (p w) hw).symm
    have hIndep (s' : (Fin (4 + d) → ℂ) → F) (hs' : ∀ z ∈ S₀, p (s' z) = z)
        (z : Fin (4 + d) → ℂ) (hz : z ∈ S₀) : b (e (s' z)) = π z := by
      have hpw : p (s' z) ∈ S₀ := by rw [hs' z hz]; exact hz
      rw [hDesc (s' z) hpw, hs' z hz]
    obtain ⟨U_S, U_tot, Ψ, ΨInv, hUSo, h0US, hUtoto, h0Utot,
      hΨAn, hΨInvAn, hΨ0, hΨInv0, hFwd, hBwd, hKer1, hKer2⟩ :=
      hH3.2.2.2.1.2 d π (hAn 0 h0S₀) h0val hSurj
    -- Shrink `(U_S, U_tot)` symmetrically inside `S₀` and the analyticity domains
    obtain ⟨NΨ, hNΨ, hNΨo, h0NΨ⟩ := mem_nhds_iff.mp hΨAn.eventually_analyticAt
    have hΨContN : ContinuousOn Ψ NΨ := fun xb hxb => (hNΨ hxb).continuousAt.continuousWithinAt
    let V₁ : Set ((Fin 4 → ℂ) × (Fin d → ℂ)) :=
      U_S ∩ (NΨ ∩ Ψ ⁻¹' (U_tot ∩ S₀))
    have hV₁o : IsOpen V₁ :=
      hUSo.inter (hΨContN.isOpen_inter_preimage hNΨo (hUtoto.inter hS₀o))
    have h0V₁ : ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ V₁ :=
      ⟨h0US, h0NΨ, by change Ψ (0, 0) ∈ U_tot ∩ S₀; rw [hΨ0]; exact ⟨h0Utot, h0S₀⟩⟩
    obtain ⟨NInv, hNInv, hNInvo, h0NInv⟩ := mem_nhds_iff.mp hΨInvAn.eventually_analyticAt
    have hInvContN : ContinuousOn ΨInv NInv := fun z hz => (hNInv hz).continuousAt.continuousWithinAt
    let U_tot' : Set (Fin (4 + d) → ℂ) :=
      (U_tot ∩ S₀) ∩ (NInv ∩ ΨInv ⁻¹' V₁)
    have hUtot'o : IsOpen U_tot' :=
      (hUtoto.inter hS₀o).inter (hInvContN.isOpen_inter_preimage hNInvo hV₁o)
    have h0Utot' : (0 : Fin (4 + d) → ℂ) ∈ U_tot' :=
      ⟨⟨h0Utot, h0S₀⟩, h0NInv, by change ΨInv 0 ∈ V₁; rw [hΨInv0]; exact h0V₁⟩
    let U_S' : Set ((Fin 4 → ℂ) × (Fin d → ℂ)) :=
      V₁ ∩ (NΨ ∩ Ψ ⁻¹' U_tot')
    have hUS'o : IsOpen U_S' :=
      hV₁o.inter (hΨContN.isOpen_inter_preimage hNΨo hUtot'o)
    have h0US' : ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ U_S' :=
      ⟨h0V₁, h0NΨ, by change Ψ (0, 0) ∈ U_tot'; rw [hΨ0]; exact h0Utot'⟩
    refine ⟨π, U_S', U_tot', Ψ, ΨInv, hAn, h0val, hDesc, hIndep,
      hUS'o, h0US', hUtot'o, h0Utot', fun z hz => hz.1.2,
      fun xb hxb => hNΨ hxb.2.1, fun z hz => hNInv hz.2.1,
      hΨ0, hΨInv0, ?_, ?_, ?_, hKer1, hKer2⟩
    · intro xb hxb
      obtain ⟨_, hInvΨ, hπΨ⟩ := hFwd xb hxb.1.1
      exact ⟨hxb.2.2, hInvΨ, hπΨ⟩
    · intro z hz
      obtain ⟨_, hΨInv⟩ := hBwd z hz.1.1
      have hInvV₁ : ΨInv z ∈ V₁ := hz.2.2
      exact ⟨⟨hInvV₁, hInvV₁.2.1, by change Ψ (ΨInv z) ∈ U_tot'; rw [hΨInv]; exact hz⟩, hΨInv⟩
    · intro w hw
      obtain ⟨_, hΨInv⟩ := hBwd (p w) hw.1.1
      have hInvUS : ΨInv (p w) ∈ U_S := hw.2.2.1
      calc b (e w) = π (p w) := hDesc w hw.1.2
        _ = π (Ψ (ΨInv (p w))) := congrArg π hΨInv.symm
        _ = (ΨInv (p w)).2 := (hFwd (ΨInv (p w)) hInvUS).2.2
  -- (3) Central Legendrian sky contact normal sequence and polarized first-jet characterization
  · intro ι seed pol
    have hD := hDensity ι seed pol
    have hN := hNormal ι seed
    obtain ⟨eL, _, heL, _, hAt⟩ := hD.2.2.2.2.2.2
    refine ⟨hD.1, ⟨eL, heL⟩, ?_⟩
    intro a b z A hVis
    obtain ⟨hSurjJet, hKerNe, hKerChar, hJetVan, _, _⟩ := hAt a b z A hVis
    exact ⟨hSurjJet, hKerNe, hKerChar,
      fun v => by simpa only [heL v] using hJetVan v,
      (hN.1 a b z A hVis).2.2⟩
  -- (4) Abstract Čech total normal cohomology (`h⁰ = 4 + d`, `H¹ = 0`) and Segre incidence ranks
  · refine ⟨?_, ?_⟩
    · intro d R R' ET hR' hR'R hET
      obtain ⟨h1, h2, h3, h4, h5⟩ := hH3.2.2.1 d R R' ET hR' hR'R hET
      refine ⟨h1, h2, h3, ?_, h5⟩
      intro v1 v2 v3 v1' v2' v3' w w' hs hs' hw
      refine ⟨h4 v1 v2 v3 v1' v2' v3' w w' hs hs' hw, ?_⟩
      intro hv3
      have hR : 1 < R := hR'.trans hR'R
      have hRpos : 0 < R := zero_lt_one.trans hR
      have hCoordMem : ∀ (σ τ : P1P1Chart) (p : ℂ × ℂ),
          p ∈ p1p1Overlap R σ τ → p1p1Coord σ τ p ∈ p1p1ChartDomain R := by
        intro σ τ p hp
        refine ⟨⟨?_, False.elim⟩, ⟨?_, False.elim⟩⟩
        · change ‖p1FactorCoord σ.1 τ.1 p.1‖ < R
          unfold p1FactorCoord
          split_ifs with h
          · exact hp.1.1
          · rw [norm_inv]
            have hinv : R⁻¹ < ‖p.1‖ := hp.1.2 h
            have hppos : 0 < ‖p.1‖ := (inv_pos.mpr hRpos).trans hinv
            exact (inv_lt_comm₀ hppos hRpos).mpr hinv
        · change ‖p1FactorCoord σ.2 τ.2 p.2‖ < R
          unfold p1FactorCoord
          split_ifs with h
          · exact hp.2.1
          · rw [norm_inv]
            have hinv : R⁻¹ < ‖p.2‖ := hp.2.2 h
            have hppos : 0 < ‖p.2‖ := (inv_pos.mpr hRpos).trans hinv
            exact (inv_lt_comm₀ hppos hRpos).mpr hinv
      let d1 : P1P1Chart → ℂ × ℂ → ℂ := fun σ p => v1 σ p - v1' σ p
      let d2 : P1P1Chart → ℂ × ℂ → ℂ := fun σ p => v2 σ p - v2' σ p
      have hd1Coh : IsP1P1Cochain0 R d1 := fun σ => (hs.1 σ).sub (hs'.1 σ)
      have hd2Coh : IsP1P1Cochain0 R d2 := fun σ => (hs.2.1 σ).sub (hs'.2.1 σ)
      have hd1Cyc : IsP1P1Cocycle0 (-1) 1 R d1 := by
        intro σ τ p hp
        have hq : p1p1Coord σ τ p ∈ p1p1ChartDomain R := hCoordMem σ τ p hp
        have h1s := (hs.2.2.2.2 σ τ p hp).1
        have h1s' := (hs'.2.2.2.2 σ τ p hp).1
        have hsum : (∑ k : Fin d, ET.paramExt1 k σ τ p * w k τ (p1p1Coord σ τ p)) =
            ∑ k : Fin d, ET.paramExt1 k σ τ p * w' k τ (p1p1Coord σ τ p) :=
          Finset.sum_congr rfl fun k _ => by rw [hw k τ _ hq]
        have hv3q : v3 τ (p1p1Coord σ τ p) = v3' τ (p1p1Coord σ τ p) := hv3 τ _ hq
        change p1p1Mult (-1) 1 σ τ p * (v1 τ (p1p1Coord σ τ p) - v1' τ (p1p1Coord σ τ p)) -
          (v1 σ p - v1' σ p) = 0
        rw [h1s, h1s', hsum, hv3q]
        unfold p1p1Read
        ring
      have hd2Cyc : IsP1P1Cocycle0 1 (-1) R d2 := by
        intro σ τ p hp
        have hq : p1p1Coord σ τ p ∈ p1p1ChartDomain R := hCoordMem σ τ p hp
        have h2s := (hs.2.2.2.2 σ τ p hp).2.1
        have h2s' := (hs'.2.2.2.2 σ τ p hp).2.1
        have hsum : (∑ k : Fin d, ET.paramExt2 k σ τ p * w k τ (p1p1Coord σ τ p)) =
            ∑ k : Fin d, ET.paramExt2 k σ τ p * w' k τ (p1p1Coord σ τ p) :=
          Finset.sum_congr rfl fun k _ => by rw [hw k τ _ hq]
        have hv3q : v3 τ (p1p1Coord σ τ p) = v3' τ (p1p1Coord σ τ p) := hv3 τ _ hq
        change p1p1Mult 1 (-1) σ τ p * (v2 τ (p1p1Coord σ τ p) - v2' τ (p1p1Coord σ τ p)) -
          (v2 σ p - v2' σ p) = 0
        rw [h2s, h2s', hsum, hv3q]
        unfold p1p1Read
        ring
      intro σ p hp
      obtain ⟨h01, h02⟩ := hH3.1.1 R d1 d2 hR hd1Coh hd1Cyc hd2Coh hd2Cyc σ p hp
      exact ⟨sub_eq_zero.mp h01, sub_eq_zero.mp h02⟩
    · intro d rho zeta
      have hSeg := hH3.2.2.2.2.1.1 rho zeta
      exact ⟨hSeg.2.2.2.2.1, hSeg.2.2.2.2.2.1, (hSeg.2.2.2.2.2.2 d).1, (hSeg.2.2.2.2.2.2 d).2⟩
  -- (5) Joint passive-base 4-grid local biholomorphism & local classifying-map uniqueness
  · intro d rho0 rho1 zeta0 zeta1 G M hρ hζ hM
    dsimp only
    intro hAn hFd
    exact d1_pb_joint_grid_biholo hH3.2.2.2.2.2.1.1 d rho0 rho1 zeta0 zeta1 G M hρ hζ hM hAn hFd

end ProjectiveTwistorEinsteinGerms.Cards
end
