module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology BigOperators

/-- The old quantum map between the two prescribed vertices has the principal
action of the specified normalized phase. The moving tests travel through
both vertices and the original raw phase before the finite phase square is used. -/
def T_9_7_old_frame_vertex_principal_composition_v1 : Prop :=
  ∀ (N : ℕ) (U W : Set F1PhasePt) (q w : F1PhasePt)
    (Zi ZiInv Zj raw normalized : ℂ → F1PhasePt → F1PhasePt)
    (Vi Vj B : F1JetSym N) (r : F1ZSym → F1ZSym) (Q : F1JetSym N),
    let bare := fun P => f1JetExtend N r
      (f1JetAd N N 0 (f1JetExp N (f1JetNeg N B)) (f1JetExp N B) P)
    let Qj := f1JetAd N N 0 (f1JetAdjoint N N Vj) Vj Q
    let Qi := bare Qj
    let Pout := f1JetAd N N 0 Vi (f1JetAdjoint N N Vi) Qi
    let series := fun (P : F1JetSym N) (a : ℂ) (v : F1PhasePt) =>
      ∑ k ∈ Finset.range (N+1), a ^ k * f1Principal 0 (f1JetCoeff N k P) v
    IsOpen U → IsOpen W → q ∈ U → w ∈ W →
    Zi 0 q = q → ZiInv 0 q = q → raw 0 q = w → Zj 0 w = w → normalized 0 q = w →
    AnalyticAt ℂ (fun x : ℂ × F1PhasePt => Zi x.1 x.2) (0,q) →
    AnalyticAt ℂ (fun x : ℂ × F1PhasePt => ZiInv x.1 x.2) (0,q) →
    AnalyticAt ℂ (fun x : ℂ × F1PhasePt => raw x.1 x.2) (0,q) →
    AnalyticAt ℂ (fun x : ℂ × F1PhasePt => Zj x.1 x.2) (0,w) →
    AnalyticAt ℂ (fun x : ℂ × F1PhasePt => normalized x.1 x.2) (0,q) →
    (∀ᶠ a in 𝓝 (0 : ℂ), Zi a (ZiInv a q) = q) →
    (∀ k ≤ N, f1ZIsAnalytic 0 W (f1JetCoeff N k Q)) →
    (∀ k ≤ N, f1ZIsAnalytic 0 W (f1JetCoeff N k Qj)) →
    (∀ k ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N k Qi)) →
    (∀ v ∈ W,
      f1JetPrincipal N 0 Qj v = jetTrunc N (fun a => series Q a (Zj a v))) →
    (∀ v ∈ U,
      f1JetPrincipal N 0 Qi v = jetTrunc N (fun a => series Qj a (raw a v))) →
    f1JetPrincipal N 0 Pout q = jetTrunc N (fun a => series Qi a (ZiInv a q)) →
    (∀ᶠ v in 𝓝 q, ∀ l : Fin 3,
      jetTrunc N (fun a => (Zj a (raw a v)).1 l) =
        jetTrunc N (fun a => (normalized a (Zi a v)).1 l) ∧
      jetTrunc N (fun a => (Zj a (raw a v)).2 l) =
        jetTrunc N (fun a => (normalized a (Zi a v)).2 l)) →
    f1JetPrincipal N 0 Pout q = jetTrunc N (fun a => series Q a (normalized a q))

end ProjectiveTwistorEinsteinGerms.Cards

end
