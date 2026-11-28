module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_plaque_homeomorphism


@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter WithLp


theorem S_4_2_short_plaque_homeomorphism_v1 : T_4_2_short_plaque_homeomorphism := by
  classical
  intro g r δ f θ p base vel reg U
  let G (u : U) : ShortNullCone g r :=
    ⟨(f (θ u.val),deriv f (θ u.val)),u.property.2,(reg u u.property.1).2⟩
  let A := shortGraphPlaque g r δ f θ
  let F (u : U) : A := ⟨Quotient.mk _ (G u),u.val,u.property.1,G u,rfl,rfl,rfl⟩
  let proj : ShortDirection g r → ℂ := Quotient.lift (fun v : ShortNullCone g r => v.val.1 p)
    (fun _ _ h => congrFun h.1 p)
  have repbase {S : ShortDirection g r} {x v : Point} (h : shortRep S x v) : proj S = x p := by
    obtain ⟨a,ha,hx,_⟩ := h
    rw [←ha]
    exact congrFun hx p
  have projF (u : U) : proj (F u).val = u.val := (reg u u.property.1).1
  have onto (S : A) : ∃ u : U, F u = S := by
    obtain ⟨u,hu,a,ha,hx,hv⟩ := S.property
    have bound := a.property.1
    rw [hx] at bound
    let v : U := ⟨u,hu,bound⟩
    have aq : a = G v := Subtype.ext (Prod.ext hx hv)
    exact ⟨v,Subtype.ext ((congrArg (Quotient.mk _) aq.symm).trans ha)⟩
  let e := Equiv.ofBijective F ⟨fun a b h => Subtype.ext ((projF a).symm.trans
    ((congrArg (fun s : A => proj s.val) h).trans (projF b))),onto⟩
  have hsrc : Continuous (fun u : U => (⟨u.val,u.property.1⟩ : Metric.ball (0 : ℂ) δ)) :=
    continuous_subtype_val.subtype_mk _
  have cg : Continuous G := ((base.domRestrict.comp hsrc).prodMk
    (vel.domRestrict.comp hsrc)).subtype_mk _
  have cf : Continuous F := (continuous_quotient_mk'.comp cg).subtype_mk _
  have cp : Continuous proj := continuous_quot_lift _ ((continuous_apply p).comp
    (continuous_fst.comp continuous_subtype_val))
  have inv (S : A) : (e.symm S).val = proj S.val := by
    rw [←projF (e.symm S)]
    exact congrArg (fun s : A => proj s.val) (e.apply_symm_apply S)
  let H : U ≃ₜ A := { toEquiv := e, continuous_toFun := cf,
                       continuous_invFun := continuous_induced_rng.mpr ((cp.comp continuous_subtype_val).congr (fun S => (inv S).symm)) }
  exact ⟨H,fun u => ⟨G u,rfl,rfl,rfl⟩,fun S _ _ h => (inv S).trans (repbase h)⟩
end ProjectiveTwistorEinsteinGerms.Cards
