module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compose_fixed_joint_window_transports_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_family_local_product_gluing_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

private theorem s3JointFamilyRestrictParam {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω) :
    h2FamilyIsAnalytic m Ω' U P :=
  ⟨⟨hΩ', hP.1.2.1, hP.1.2.2.1, fun x hx => hP.1.2.2.2.1 x (hΩsub hx),
    fun r => ⟨fun x hx => (hP.1.2.2.2.2 r).1 x ⟨hΩsub hx.1,hx.2⟩,
      fun x hx => (hP.1.2.2.2.2 r).2 x (hΩsub hx)⟩⟩,
   fun S K hS hSsub hK hKsub => hP.2 S K hS (hSsub.trans hΩsub) hK hKsub⟩

theorem S_h_4c2d_compose_fixed_joint_window_transports_v1_v1
    (hRect : T_h_4c2d_joint_conic_rectangle_v1)
    (hGlue : T_h_4c2d_joint_family_local_product_gluing_v1) :
    T_h_4c2d_compose_fixed_joint_window_transports_v1 := by
  intro E _ _ Ω Us Um Ut a b A B _hΩ hUm hUmC haCont hbCont haScale hbScale hbMap
  dsimp only
  intro hA hB Ω' Vs Vt m P hΩ' hΩ's hVs hVsC hVss hVt hVtC hVts hMap hP
  refine hGlue m Ω' Vt _ hΩ' hVt hVtC ?_
  intro p hp q hq
  have hbq := hbMap p (hΩ's hp) (hVts hq)
  obtain ⟨Ω₁,W₁,hΩ₁,hp₁,hΩ₁',hW₁,hW₁C,hbq₁,hW₁m,hMapA⟩ :=
    hRect Ω' Um Vs a hΩ' hUm hUmC hVs hVsC (haCont.mono (Set.prod_mono hΩ's (by intro z hz; exact hz)))
      (fun x hx => haScale x (hΩ's hx)) p hp (b p q) hbq (hMap p hp hq)
  have hΩ₁s := hΩ₁'.trans hΩ's
  obtain ⟨Ω₂,W₂,hΩ₂,hp₂,hΩ₂₁,hW₂,hW₂C,hq₂,hW₂t,hMapB⟩ :=
    hRect Ω₁ Vt W₁ b hΩ₁ hVt hVtC hW₁ hW₁C
      (hbCont.mono (Set.prod_mono hΩ₁s hVts))
      (fun x hx z hz => hbScale x (hΩ₁s hx) z (hVts hz))
      p hp₁ q hq hbq₁
  have hΩ₂' := hΩ₂₁.trans hΩ₁'
  have hΩ₂s := hΩ₂'.trans hΩ's
  have hPA := hA Ω₂ Vs W₁ m P hΩ₂ hΩ₂s hVs hVsC hVss hW₁ hW₁C hW₁m
    (fun x hx => hMapA x (hΩ₂₁ hx)) (s3JointFamilyRestrictParam hP hΩ₂ hΩ₂')
  exact ⟨Ω₂,W₂,hp₂,hq₂,hΩ₂',hW₂t,
    hB Ω₂ W₁ W₂ m _ hΩ₂ hΩ₂s hW₁ hW₁C hW₁m hW₂ hW₂C (hW₂t.trans hVts) hMapB hPA⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
