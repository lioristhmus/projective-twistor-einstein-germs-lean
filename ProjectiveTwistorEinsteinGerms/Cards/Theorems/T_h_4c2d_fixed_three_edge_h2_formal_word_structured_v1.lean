module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- Keep exactly the homogeneous degrees at least d, on the original domain. -/
def h4StructuredH2WordDegreeCutV1 (d : ℤ) (P : F1ZSym) : F1ZSym :=
  fun e y p => if d ≤ e then P e y p else 0

/-- The canonical formal representative of the SAME analytic action.
This is not equality with the old totalization on non-Gevrey inputs. -/
def h4StructuredH2WordLiftV1 (k : F1ZSym → F1ZSym) (P : F1ZSym) : F1ZSym :=
  fun d y p => k (h4StructuredH2WordDegreeCutV1 d P) d y p

/-- Structured fiber predicate for the same three fixed analytic local maps
and the given classical loop. This does not execute F.8 normalization. -/
def T_h_4c2d_fixed_three_edge_h2_formal_word_structured_v1 : Prop :=
  ∀
    (U V W : Set F1PhasePt) (a b c : F1ZSym → F1ZSym)
    (A B C : F1PhasePt → F1PhasePt)
    (_hUo : IsOpen U) (_hUc : f1IsConic U)
    (_hVo : IsOpen V) (_hVc : f1IsConic V)
    (_hWo : IsOpen W) (_hWc : f1IsConic W)
    (_ha : f1IsLocalOpMap U V a (fun f q => f (A q)))
    (_hb : f1IsLocalOpMap V W b (fun f q => f (B q)))
    (_hc : f1IsLocalOpMap W U c (fun f q => f (C q)))
    (_hC : MapsTo C U W) (_hB : MapsTo B W V)
    (_hLoop : ∀ q ∈ U, A (B (C q)) = q),
    f1IsStructuredLocalAuto U (fun P =>
      h4StructuredH2WordLiftV1 c (h4StructuredH2WordLiftV1 b (h4StructuredH2WordLiftV1 a P)))

end ProjectiveTwistorEinsteinGerms.Cards
end
