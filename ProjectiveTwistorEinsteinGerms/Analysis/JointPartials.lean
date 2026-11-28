module

public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import ProjectiveTwistorEinsteinGerms.Analysis.OrderedWaveJets

/-!
# Actual parameter-coordinate interchange on the original product domain

The coordinate operator is the original `coordPartial`, and the ordered
operator retains its original List order. The parameter is an independent
complex coordinate. Analyticity is local in the inherited product/Pi norm.
These are calculus bridges, not an Einstein-family or native-jet witness.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.JointPartials

open FixedTangent PlaneWaves OrderedWaveJets DirectionalDerivatives
open scoped Topology

abbrev Joint := ℂ × Point

def parameterDirection : Joint := (1, 0)

def coordinateDirection (i : Index) : Joint := (0, Pi.single i 1)

def parameterPartial (F : Joint → ℂ) (u : Joint) : ℂ :=
  deriv (fun t : ℂ => F (t, u.2)) u.1

def coordinatePartial (i : Index) (F : Joint → ℂ) (u : Joint) : ℂ :=
  coordPartial i (fun x => F (u.1, x)) u.2

def orderedCoordinate (w : List Index) (F : Joint → ℂ) (u : Joint) : ℂ :=
  orderedPartial w (fun x => F (u.1, x)) u.2

theorem coordinateLine (u : Joint) (i : Index) (t : ℂ) :
    u + t • coordinateDirection i = (u.1, shift u.2 i t) := by
  apply Prod.ext
  · simp [coordinateDirection]
  · funext j
    by_cases h : j = i
    · subst j
      simp [coordinateDirection, shift]
    · simp [coordinateDirection, shift, h]

theorem parameterPartial_eq_directional {F : Joint → ℂ} {u : Joint}
    (h : AnalyticAt ℂ F u) :
    parameterPartial F u = directional parameterDirection F u := by
  have hl : HasDerivAt (fun t : ℂ => (t, u.2)) parameterDirection u.1 := by
    simpa [parameterDirection] using
      ((hasDerivAt_id u.1).hasFDerivAt.prodMk
        (hasDerivAt_const u.1 u.2).hasFDerivAt).hasDerivAt
  have hd := h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq u.1
    hl (by simp)
  exact hd.deriv

theorem coordinatePartial_eq_directional {F : Joint → ℂ} {u : Joint}
    (h : AnalyticAt ℂ F u) (i : Index) :
    coordinatePartial i F u = directional (coordinateDirection i) F u := by
  have hd := line_deriv_eq_directional h (coordinateDirection i)
  simpa only [coordinateLine, coordinatePartial, coordPartial] using hd

theorem analyticAt_coordinatePartial {F : Joint → ℂ} {u : Joint}
    (h : AnalyticAt ℂ F u) (i : Index) : AnalyticAt ℂ (coordinatePartial i F) u :=
  (analyticAt_directional h (coordinateDirection i)).congr
    (h.eventually_analyticAt.mono (fun _ hy => (coordinatePartial_eq_directional hy i).symm))

theorem analyticAt_parameterPartial {F : Joint → ℂ} {u : Joint}
    (h : AnalyticAt ℂ F u) : AnalyticAt ℂ (parameterPartial F) u :=
  (analyticAt_directional h parameterDirection).congr
    (h.eventually_analyticAt.mono (fun _ hy => (parameterPartial_eq_directional hy).symm))

theorem orderedCoordinate_cons (i : Index) (w : List Index) (F : Joint → ℂ) :
    orderedCoordinate (i :: w) F = coordinatePartial i (orderedCoordinate w F) := rfl

theorem analyticAt_orderedCoordinate (w : List Index) {F : Joint → ℂ} {u : Joint}
    (h : AnalyticAt ℂ F u) : AnalyticAt ℂ (orderedCoordinate w F) u := by
  induction w with
  | nil => exact h
  | cons i w ih => exact analyticAt_coordinatePartial ih i

theorem orderedCoordinate_eq_iterDirectional (w : List Index) {F : Joint → ℂ}
    {u : Joint} (h : AnalyticAt ℂ F u) :
    orderedCoordinate w F u = iterDirectional (w.map coordinateDirection) F u := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih =>
      change coordinatePartial i (orderedCoordinate w F) u =
        directional (coordinateDirection i) (iterDirectional (w.map coordinateDirection) F) u
      rw [coordinatePartial_eq_directional (analyticAt_orderedCoordinate w h)]
      have he : orderedCoordinate w F =ᶠ[𝓝 u] iterDirectional (w.map coordinateDirection) F :=
        h.eventually_analyticAt.mono (fun _ hy => ih hy)
      exact congrArg (fun L : Joint →L[ℂ] ℂ => L (coordinateDirection i))
        (he.fderiv_eq (𝕜 := ℂ))

theorem parameterPartial_orderedCoordinate (w : List Index) {F : Joint → ℂ}
    {u : Joint} (h : AnalyticAt ℂ F u) :
    parameterPartial (orderedCoordinate w F) u =
      orderedCoordinate w (parameterPartial F) u := by
  rw [parameterPartial_eq_directional (analyticAt_orderedCoordinate w h)]
  have he : orderedCoordinate w F =ᶠ[𝓝 u] iterDirectional (w.map coordinateDirection) F :=
    h.eventually_analyticAt.mono (fun _ hy => orderedCoordinate_eq_iterDirectional w hy)
  rw [show directional parameterDirection (orderedCoordinate w F) u =
    directional parameterDirection (iterDirectional (w.map coordinateDirection) F) u from
      congrArg (fun L : Joint →L[ℂ] ℂ => L parameterDirection) (he.fderiv_eq (𝕜 := ℂ))]
  rw [directional_iterDirectional (w.map coordinateDirection) parameterDirection h]
  have hp : directional parameterDirection F =ᶠ[𝓝 u] parameterPartial F :=
    h.eventually_analyticAt.mono (fun _ hy => (parameterPartial_eq_directional hy).symm)
  exact (iterDirectional_congr (w.map coordinateDirection) hp).eq_of_nhds.trans
    (orderedCoordinate_eq_iterDirectional w (analyticAt_parameterPartial h)).symm

theorem deriv_orderedPartial (w : List Index) {F : Joint → ℂ} {s : ℂ} {x : Point}
    (h : AnalyticAt ℂ F (s, x)) :
    deriv (fun t : ℂ => orderedPartial w (fun y => F (t, y)) x) s =
      orderedPartial w (fun y => deriv (fun t : ℂ => F (t, y)) s) x :=
  parameterPartial_orderedCoordinate w h

end ProjectiveTwistorEinsteinGerms.JointPartials
