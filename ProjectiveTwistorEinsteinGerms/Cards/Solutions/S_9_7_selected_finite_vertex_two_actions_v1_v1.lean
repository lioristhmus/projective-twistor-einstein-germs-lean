module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_finite_vertex_two_actions_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_selected_finite_vertex_unitary_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_adjoint_principal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_finite_vertex_moving_principal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_jet_bch_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

private theorem selectedVertexAnalytic_mono {U W : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (ho : IsOpen U) (hc : f1IsConic U) (hsub : U ⊆ W) (hP : f1ZIsAnalytic m W P) :
    f1ZIsAnalytic m U P :=
  ⟨fun d hd w hw => hP.1 d hd w (hsub hw),ho,hc,
    fun b => ⟨(hP.2.2.2.1 b).1.mono hsub,fun w hw t ht => (hP.2.2.2.1 b).2 w (hsub hw) t ht⟩,
    fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hsub)⟩

set_option maxHeartbeats 900000 in
theorem S_9_7_selected_finite_vertex_two_actions_v1_v1
    (hSelect : T_9_7_selected_finite_vertex_unitary_pullback_v1)
    (hAdjoint : T_9_7_finite_vertex_adjoint_principal_v1)
    (hMotion : T_9_7_finite_vertex_moving_principal_v1)
    (hBCH : T_f_1_jet_bch_v1) :
    T_9_7_selected_finite_vertex_two_actions_v1 := by
  intro k P a E F N p L A S Y C D Z c hFR hNF hp hWit hRehit i z hz
  obtain ⟨I,hI⟩ := hSelect P a E F N p L A S Y hFR hNF hp hWit hRehit i z hz
  refine ⟨I,?_⟩
  intro Φ Ψ Φjoint H b V q hq hqz
  obtain ⟨hLq,hRq,hWin⟩ := hI q hq hqz
  refine ⟨hLq,hRq,?_⟩
  intro W hW hWc hWgood hqW
  obtain ⟨r₁,hr₁,O,hO,hOc,hqO,hOW,_,_,_,_,_,_,_,hV,hVU,hMagnus,hFwd⟩ :=
    hWin W hW hWc hWgood hqW
  have hOgood : O ⊆ f1ConicSector := hOW.trans hWgood
  obtain ⟨r,hr,O',hO',hOc',hqO',hO'O,hMap,hΦ,hΨ,hInv,hId,_,_,_,_,_,hFwd'⟩ :=
    hWin O hO hOc hOgood hqO
  obtain ⟨K,hK,hKI,hKS,hKV⟩ := hMagnus
  have hAdj := hAdjoint N O O' r Φ Ψ V K hr hO hOc hO' hOc' hO'O hΦ hΨ hId
    (fun a ha w hw => (hInv a ha w hw).1) hV hVU hK hKI hKS hKV hFwd'
  have hVAdj (n : ℕ) (hn : n ≤ N) :
      f1ZIsAnalytic N O (f1JetCoeff N n (f1JetAdjoint N N V)) :=
    hBCH.1.2.2.2.2.2.2.2.2.1 N N O V hV n hn
  let fwdW : ∀ (P : F1ZSym), f1ZIsAnalytic 0 W P → ∀ w ∈ O',
      f1JetPrincipal N 0
        (f1JetAd N N 0 V (f1JetAdjoint N N V) (f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero)) w =
      jetTrunc N (fun ε => f1Principal 0 P (Ψ ε w)) :=
    fun P hP w hw => hFwd P hP w (hO'O hw)
  let revW : ∀ (P : F1ZSym), f1ZIsAnalytic 0 W P → ∀ w ∈ O',
      f1JetPrincipal N 0
        (f1JetAd N N 0 (f1JetAdjoint N N V) V (f1JetOfCoeffs N fun k => if k = 0 then P else f1ZZero)) w =
      jetTrunc N (fun ε => f1Principal 0 P (Φ ε w)) :=
    fun P hP w hw => (hAdj P (selectedVertexAnalytic_mono hO hOc hOW hP)).2 w hw
  refine ⟨r,hr,O,O',hO,hOc,hqO,hOW,hO',hOc',hqO',hO'O,hMap,hΦ,hΨ,hInv,hId,
    hV,hVU,⟨K,hK,hKI,hKS,hKV⟩,?_,?_,?_⟩
  · intro P hP k hk
    exact (hAdj P (selectedVertexAnalytic_mono hO hOc hOW hP)).1 k hk
  · exact hMotion N O' W Ψ V (f1JetAdjoint N N V) hO' hOc' (hO'O.trans hOW)
      (fun k hk => selectedVertexAnalytic_mono hO' hOc' hO'O (hV k hk)) fwdW
  · exact hMotion N O' W Φ (f1JetAdjoint N N V) V hO' hOc' (hO'O.trans hOW)
      (fun k hk => selectedVertexAnalytic_mono hO' hOc' hO'O (hVAdj k hk)) revW

end ProjectiveTwistorEinsteinGerms.Cards

end
