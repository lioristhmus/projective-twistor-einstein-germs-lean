module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open scoped Topology BigOperators

/-- Keep exactly the homogeneous degrees at least d, on the original domain. -/
def h4CanonicalH2DegreeCutV1 (d : ℤ) (P : F1ZSym) : F1ZSym :=
  fun e y p => if d ≤ e then P e y p else 0

/-- The canonical formal representative of the SAME analytic action.
This is not equality with the old totalization on non-Gevrey inputs. -/
def h4CanonicalH2FormalLiftV1 (k : F1ZSym → F1ZSym) (P : F1ZSym) : F1ZSym :=
  fun d y p => k (h4CanonicalH2DegreeCutV1 d P) d y p

/-- Finite dependence and the coefficientwise extension of one fixed
analytic H.2 action. Nothing here identifies different quantizers. -/
def T_h_4c2d_canonical_h2_formal_lift_v1 : Prop :=
  (∀ {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
      {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
      (_hk : f1IsLocalOpMap U V k E) {m d : ℤ} {P R : F1ZSym}
      (_hP : f1ZIsAnalytic m U P) (_hR : f1ZIsAnalytic m U R)
      (_hEq : ∀ e : ℤ, d ≤ e → ∀ q ∈ U, P e q.1 q.2 = R e q.1 q.2),
    ∀ q ∈ V, k P d q.1 q.2 = k R d q.1 q.2) ∧
  (∀ {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
      (_hP : f1ZIsFormalAnalytic m U P) (d : ℤ),
    f1ZIsAnalytic m U (h4CanonicalH2DegreeCutV1 d P)) ∧
  (∀ {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
      {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
      (_hk : f1IsLocalOpMap U V k E) {m : ℤ} {P : F1ZSym}
      (_hP : f1ZIsAnalytic m U P),
    f1ZEqOn V (h4CanonicalH2FormalLiftV1 k P) (k P)) ∧
  (∀ {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
      {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
      (_hk : f1IsLocalOpMap U V k E)
      (_hVopen : IsOpen V) (_hVconic : f1IsConic V)
      {m : ℤ} {P : F1ZSym} (_hP : f1ZIsFormalAnalytic m U P),
    f1ZIsFormalAnalytic m V (h4CanonicalH2FormalLiftV1 k P) ∧
      ∀ q ∈ V, f1Principal m (h4CanonicalH2FormalLiftV1 k P) q =
        E (f1Principal m (h4CanonicalH2DegreeCutV1 m P)) q) ∧
  (∀ {U V : Set F1PhasePt} {k : F1ZSym → F1ZSym}
      {E : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
      (_hk : f1IsLocalOpMap U V k E) {P R : F1ZSym}
      (_hEq : f1ZEqOn U P R),
    f1ZEqOn V (h4CanonicalH2FormalLiftV1 k P) (h4CanonicalH2FormalLiftV1 k R))

end ProjectiveTwistorEinsteinGerms.Cards
end
