module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_root_chart_selected_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_original_local_root_chart_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_original_sliced_physical_counit_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem root_slice_standard {ι κ α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {x : MPt → MPt}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) x rs)
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R) (fun _ => (0 : MPt)) rt)
    (old : β → α) (hx : ∀ a, 0 ∈ C.X (old a) ∧ A.V a ⊆ C.V (old a))
    (hMap : ∀ a s, A.standard a s = C.standard (old a) 0)
    (hStd : ∀ a, 0 ∈ C.X a → ∀ W, IsOpen W → W ⊆ C.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (C.standard a 0 v)) ∧
      (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (C.standard a 0 (opModSmul b v))
          (opModSmul b (C.standard a 0 v)))) :
    h4RootSliceStandardAtV1 A := by
  intro a _ W hWo hW
  rw [hMap a 0]
  exact hStd (old a) (hx a).1 W hWo (hW.trans (hx a).2)

private theorem slit_read_on_gluing
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {TOp : ι → ι → κ → κ → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (hM : h4HasSliceGluedModuleMapsV1 O1 O2 h k TOp Cs Ct)
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct) :
    h4GluedSliceWindowSlitMarkComparisonV1 R (Classical.choose (Classical.choose_spec hM)) := by
  have hMaps := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
  rcases hMaps with ⟨_,_,_,_,_,_,hMark,_,_,hRealizes,_,hGlue⟩
  constructor
  · intro q hq
    have hSame : P1P1Same (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0,q 1)
        (O2.modPatch R.P.j).1 (O2.modPatch R.P.j).2 (q 0,q 1) :=
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨_,Bs,_,Bt,_,Us,_,Ut,_,hSo,_,hTo,_,hLs,_,hLt,_,hps,_,hpt,
      _,hSs,_,hTs,hN,_,_,_,_,_,hM,hI,_,_⟩ := hGlue R R q hq q hq hSame
        (Cs.V R.s) R.window (Cs.open_angle _) Metric.isOpen_ball (R.in_source hq) hq
    have hEta (w : H3ModQ) : (![w 0,w 1] : H3ModQ) = w := by
      funext k
      fin_cases k <;> rfl
    have hSc : R.P.angle q ∈ Bs := by
      have hIn := hps.1
      change (![R.P.angle q 0,R.P.angle q 1] : H3ModQ) ∈ Bs at hIn
      simpa only [hEta] using hIn
    have hTc : q ∈ Bt := by
      have hIn := hpt.1
      change (![q 0,q 1] : H3ModQ) ∈ Bt at hIn
      simpa only [hEta] using hIn
    exact ⟨Bs,Bt,Us,Ut,hSo,hTo,hSc,hTc,fun _ hz => ⟨hSs hz,hN hz⟩,hTs,hM,hI,hLs,hLt⟩
  intro q hq Vs Vt hSo hVs hTo hVt hMap hInv Us Ut Ls Lt Is It zs zt
    hzs hzt ps pt hps hpt hs ht v f hs' ht' source νs νt ks kt y
  have hVt' : Vt ⊆ R.P.target ∩ Ct.V R.t :=
    fun _ hq' => ⟨R.in_parent (hVt hq'),R.in_target (hVt hq')⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hForw,_,_,_,_,_⟩ := R.P.spec
  have hFP := (hForw Vs Vt hSo (hVs.trans Set.inter_subset_left) hTo
    (hVt'.trans Set.inter_subset_left) hMap).2.2.2.1 0 v.val v.property
  obtain ⟨hLoc,hMarkApply⟩ := hMark R q hq Vs Vt hSo hVs hTo hVt' hMap Us Ut Ls Lt
    Is It zs zt hzs hzt hps hpt hs ht v hFP
  obtain ⟨hEq,hAn,_⟩ := (hRealizes R Vs Vt hSo (hVs.trans Set.inter_subset_left) hTo hVt
    hMap hInv).1 0 v.val v.property
  refine ⟨hAn,?_⟩
  intro target
  let f₀ := opModSmul ((O2.coneFrame (h.base 0) / O1.coneFrame 0) / R.eta R.center)
    (R.P.forward v.val)
  let a : H1SymbolSection (h1SymbolCone Vt) := ⟨f v.val,hAn⟩
  let b : H1SymbolSection (h1SymbolCone Vt) := ⟨f₀,hLoc⟩
  have hGerm : (Quot.mk _ ⟨Ut,_,Lt,ht,a⟩ : H1RootGermV1 O2 (h.base 0) R.P.j pt) =
      Quot.mk _ ⟨Ut,_,Lt,ht,b⟩ :=
    Quot.sound ⟨Ut,_,Lt,ht,Subset.rfl,Subset.rfl,Subset.rfl,Subset.rfl,b,b,hEq,fun _ _ _ => rfl,rfl⟩
  dsimp only [target]
  rw [hGerm]
  exact hMarkApply

theorem S_h_4c2c_fixed_mark_root_chart_selected_counit_v1_v1
    (hChoose : T_h_4c2c_original_local_root_chart_refinement_v1)
    (hCompose : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hRound : T_h_4c2c_fixed_mark_original_sliced_physical_counit_v2) :
    T_h_4c2c_fixed_mark_root_chart_selected_counit_v1 := by
  intro Lam ι κ α β _ _ O1 O2 rho E phi psi h g hO1 hO2 hrho hpsi hphi hE hdphi
    C D hAff gAff hInv gInv x_s x_t rs rt Cs Ct hxs hxt hStdS hStdT hCovS hCovT hFlatS hFlatT
  obtain ⟨m,ref₁,U₁,R₁,γ,fγ,A₁,s₁,hC₁,_hX₁,hLine₁,hBase₁,hFlat₁,_hSky₁,hCone₁,hGerm₁⟩ :=
    hChoose Lam O1 x_s rs Cs hO1 hxs hCovS
  let _ : Fintype γ := fγ
  obtain ⟨n,ref₂,U₂,R₂,δ,fδ,A₂,s₂,hC₂,_hX₂,hLine₂,hBase₂,hFlat₂,_hSky₂,hCone₂,hGerm₂⟩ :=
    hChoose Lam O2 x_t rt Ct hO2 hxt hCovT
  let _ : Fintype δ := fδ
  let CO₁ := opToCalibratedAffine R₁.object
  let CO₂ := opToCalibratedAffine R₂.object
  let h₀ := h4CompAffHom D (h4CompAffHom C R₁.fromHom h) R₂.toHom
  let g₀ := h4CompAffHom C (h4CompAffHom D R₂.fromHom g) R₁.toHom
  have hD₁ : IsCalibratedAffineObject Lam C := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD₂ : IsCalibratedAffineObject Lam D := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDR₁ : IsCalibratedAffineObject Lam CO₁ := R₁.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDR₂ : IsCalibratedAffineObject Lam CO₂ := R₂.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh : IsCalibratedAffineComparison CO₁ CO₂ h₀ :=
    hCompose Lam (Fin m) κ (Fin n) CO₁ D CO₂ _ _ hDR₁ hD₂ hDR₂
      (hCompose Lam (Fin m) ι κ CO₁ C D _ _ hDR₁ hD₁ hD₂ R₁.backward hAff) R₂.forward
  have hg : IsCalibratedAffineComparison CO₂ CO₁ g₀ :=
    hCompose Lam (Fin n) ι (Fin m) CO₂ C CO₁ _ _ hDR₂ hD₁ hDR₁
      (hCompose Lam (Fin n) κ ι CO₂ D C _ _ hDR₂ hD₂ hD₁ R₂.backward gAff) R₁.forward
  have hhBase : h₀.base = h.base := by
    change R₂.toHom.base ∘ (h.base ∘ R₁.fromHom.base) = h.base
    rw [R₂.toBase,R₁.fromBase,Function.id_comp,Function.comp_id]
  have hgBase : g₀.base = g.base := by
    change R₁.toHom.base ∘ (g.base ∘ R₂.fromHom.base) = g.base
    rw [R₁.toBase,R₂.fromBase,Function.id_comp,Function.comp_id]
  have hN1 := root_slice_standard Cs A₁ s₁ (fun a => (hC₁ a).2) (fun a s => (hBase₁ a s).1) hStdS
  have hN2 := root_slice_standard Ct A₂ s₂ (fun a => (hC₂ a).2) (fun a s => (hBase₂ a s).1) hStdT
  have hM1 : A₁.flat 0 ((false,false),false) f1CalibratedConePt = R₁.object.coneFrame 0 := by
    rw [hFlat₁,hCone₁]
    exact hFlatS
  have hM2 : A₂.flat 0 ((false,false),false) f1CalibratedConePt = R₂.object.coneFrame 0 := by
    rw [hFlat₂,hCone₂]
    exact hFlatT
  have hEta (q : ℂ × ℂ) : (( (![q.1,q.2] : H3ModQ) 0, (![q.1,q.2] : H3ModQ) 1)) = q := by
    cases q
    simp
  unfold h4FixedRootChartSelectedPhysicalCounitV1
  refine ⟨m,n,ref₁,ref₂,U₁,U₂,R₁,R₂,hh,hg,hhBase,hgBase,
    γ,δ,fγ,fδ,A₁,A₂,s₁,s₂,fun a => ⟨(hC₁ a).1,(hC₁ a).2.2⟩,
    fun a => ⟨(hC₂ a).1,(hC₂ a).2.2⟩,hLine₁,hLine₂,fun a s => (hBase₁ a s).2,
    fun a s => (hBase₂ a s).2,hFlat₁,hFlat₂,hGerm₁,hGerm₂,?_⟩
  have hDiagrams := hRound Lam (Fin m) (Fin n) γ δ R₁.object R₂.object rho E phi psi h₀ g₀ R₁.independent R₂.independent
    hrho hpsi hphi hE hdphi hh hg (by rwa [hhBase,hgBase]) (by rwa [hhBase,hgBase])
    (fun _ => 0) (fun _ => 0) A₁ A₂ rfl rfl hN1 hN2
    (fun a q hq => by simpa only [hEta] using hq) (fun a q hq => by simpa only [hEta] using hq) hM1 hM2
  obtain ⟨m',n',ref1,ref2,U1,U2,R1,R2,hTo,hFrom,kTo,kFrom,TTo,TFrom,
    hR1,hR2,hQT,hQF,hTT,hTF,hBT,hBF,hGT,hGF,hC1,hC2,hTo0,hFrom0,γ',δ',fa,fb,
    N1,N2,old1,old2,hI1,hI2,hL1,hL2,hF1,hF2,hOrig1,hOrig2,hS1,hS2,hCT,hCF,hMTo,hMFrom,hRest⟩ := hDiagrams
  let _ : Fintype γ' := fa
  let _ : Fintype δ' := fb
  exact ⟨m',n',ref1,ref2,U1,U2,R1,R2,hTo,hFrom,kTo,kFrom,TTo,TFrom,
    hR1,hR2,hQT,hQF,hTT,hTF,hBT,hBF,hGT,hGF,hC1,hC2,hTo0,hFrom0,γ',δ',fa,fb,
    N1,N2,old1,old2,hI1,hI2,hL1,hL2,hF1,hF2,hOrig1,hOrig2,hS1,hS2,hCT,hCF,hMTo,hMFrom,
    slit_read_on_gluing hMTo,slit_read_on_gluing hMFrom,hRest⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
