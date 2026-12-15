module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_moving_point_pullback_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

theorem S_h_1_slit_moving_point_pullback_v1_v1 : T_h_1_slit_moving_point_pullback_v1 := by
  intro B E ι α _ _ _ _ _ O x kept A S f hS hf
  let X' := fun a => S ∩ f ⁻¹' A.X a
  let line' (a : α) : H1SlitProjectiveGermLineV1 (O ∘ f) (x ∘ f) (A.index a)
      (X' a) (A.V a) (fun s => A.standard a (f s)) := by
    let C := A.line a
    let g : E × H3ModQ → B × H3ModQ := fun z => (f z.1,z.2)
    have hg : AnalyticOnNhd ℂ g (X' a ×ˢ A.V a) := by
      intro z hz
      exact ((hf z.1 hz.1.1).comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
    have hm : Set.MapsTo g (X' a ×ˢ A.V a) (A.X a ×ˢ A.V a) :=
      fun _ hz => ⟨hz.1.2,hz.2⟩
    let frame' : H1RelativeProjectiveFrameV1 (X' a) (A.V a) :=
      ⟨fun z => C.frame.line (g z),
        C.frame.line_analytic.comp hg hm,
        fun z => C.frame.relativeSquare (g z),
        C.frame.relativeSquare_analytic.comp hg hm,
        fun z hz => C.frame.relativeSquare_ne (g z) (hm hz),
        fun s => C.frame.baseFrame (f s),
        C.frame.baseFrame_analytic.comp (hf.mono (fun _ hs => hs.1)) (fun _ hs => hs.2),
        fun s hs => C.frame.baseFrame_ne (f s) hs.2⟩
    exact ⟨frame',fun s hs => C.model (f s) hs.2,
      fun s hs => C.model_reads (f s) hs.2⟩
  let D : H1SlitProjectiveCalibrationAtlasV1 (α := α) (O ∘ f) (x ∘ f)
      (fun s i q => s ∈ S ∧ kept (f s) i q) := {
    index := A.index
    X := X'
    V := A.V
    open_base := fun a => hf.continuousOn.isOpen_inter_preimage hS (A.open_base a)
    open_angle := A.open_angle
    standard := fun a s => A.standard a (f s)
    line := line'
    lift := fun a s hs => A.lift a (f s) hs.2
    cover := fun s i q hs => by
      obtain ⟨a,hi,hx,hq⟩ := A.cover (f s) i q hs.2
      exact ⟨a,hi,⟨hs.1,hx⟩,hq⟩
    flat := A.flat ∘ f
    flat_iso := fun s hs => by
      obtain ⟨a,ha⟩ := hs
      exact A.flat_iso (f s) ⟨a,ha.2⟩
    square := fun a b s hs p hp => A.square a b (f s) ⟨hs.1.2,hs.2.2⟩ p hp
    angular := fun a b s hs ht => A.angular a b (f s) hs.2 ht.2
  }
  refine ⟨D,fun _ => rfl,fun _ => rfl,fun _ => rfl,rfl,rfl,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,?_⟩
  intro a s hs p hp
  rfl

end ProjectiveTwistorEinsteinGerms.Cards

end
