module

public import LargeFugacity.LayerTransfer
import Mathlib.Tactic

/-!
# Exact local counts for the sharp layered example

This file evaluates the four local transfer weights defined in
`LargeFugacity.LayerTransfer`, corresponding to the matrix in
`large_fugacity.tex`, label `ex:layers`.  Each proof classifies the accepted
members of the powerset of the four edge labels.
-/

set_option autoImplicit false

@[expose] public section

namespace LargeFugacity.LayerLocalCounts

open LayerTransfer

/-- With the old boundary separated, the new boundary stays separated for
exactly the empty set, the four singletons, and the four doubletons whose two
edges have different sources. -/
theorem separatedToSeparated_eq (t : ℝ) :
    separatedToSeparated t = 1 + 4 * t + 4 * t ^ 2 := by
  unfold separatedToSeparated layerSum
  have hfilter : (Finset.univ : Finset (Fin 4)).powerset.filter
      (fun F => finiteForest separatedLayer F ∧
        ¬ (selectedGraph separatedLayer F).Reachable 2 3) =
      {∅, {0}, {1}, {2}, {3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}} := by decide
  rw [hfilter]
  simp +decide [Finset.sum_insert]
  ring

/-- With the old boundary separated, the new boundary is joined by either of
the two paths through an old vertex, or by any of the four three-edge trees. -/
theorem separatedToConnected_eq (t : ℝ) :
    separatedToConnected t = 2 * t ^ 2 + 4 * t ^ 3 := by
  unfold separatedToConnected layerSum
  have hfilter : (Finset.univ : Finset (Fin 4)).powerset.filter
      (fun F => finiteForest separatedLayer F ∧
        (selectedGraph separatedLayer F).Reachable 2 3) =
      {{0, 1}, {2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
  rw [hfilter]
  simp +decide [Finset.sum_insert]
  ring

/-- Collapsing the old boundary produces the parallel label pairs `0,2` and
`1,3`.  The labels remain distinct, so the new boundary is separated precisely
for the empty set and the four singletons. -/
theorem connectedToSeparated_eq (t : ℝ) :
    connectedToSeparated t = 1 + 4 * t := by
  exact LargeFugacity.LayerTransfer.connectedToSeparated_eq t

/-- In the collapsed layer, exactly one label must be selected from each of
the distinct parallel pairs `0,2` and `1,3`. -/
theorem connectedToConnected_eq (t : ℝ) :
    connectedToConnected t = 4 * t ^ 2 := by
  unfold connectedToConnected layerSum
  have hfilter : (Finset.univ : Finset (Fin 4)).powerset.filter
      (fun F => finiteForest connectedLayer F ∧
        (selectedGraph connectedLayer F).Reachable 1 2) =
      {{0, 1}, {0, 3}, {1, 2}, {2, 3}} := by decide
  rw [hfilter]
  simp +decide [Finset.sum_insert]
  ring

end LargeFugacity.LayerLocalCounts
