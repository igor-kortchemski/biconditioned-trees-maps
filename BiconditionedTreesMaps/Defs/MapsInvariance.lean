module

public import BiconditionedTreesMaps.Defs.MapsFinite
public import BiconditionedTreesMaps.Defs.MapsCRT
import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open scoped Topology
open Filter
open scoped NNReal

namespace BiconditionedTreesMaps

/-- An array with exactly (j+1) inner faces in row (j). -/
abbrev PrescribedBoundaryArray := (j : ℕ) → BoundaryRow (j + 1)

/-- The vertex counts of a prescribed degree array tend to infinity. -/
def BoundaryArrayGrows (a : PrescribedBoundaryArray) : Prop :=
  Tendsto (fun j => (a j).verticesSubOne) atTop atTop

/-- The prescribed-degree invariance principle from Marzouk [52], Theorems 1.1–1.3.
It gives relative compactness at the inverse square root of the sum of the half-perimeter
and `σ`, the Brownian sphere when the half-perimeter and maximum inner degree are
negligible, and the excursion CRT when the perimeter dominates the inner moment. The sphere law is supplied as a
parameter with no Lean definition of the Brownian sphere. It is uniquely pinned down
as the limit of quadrangulations with boundary length four. -/
structure MapInvariancePrinciple (sphereLaw : MapLaw) : Prop where
  compact : ∀ a : PrescribedBoundaryArray, BoundaryArrayGrows a →
    IsCompact (closure (Set.range (fun j =>
      (a j).boundaryLaw (Real.sqrt ((a j).sigma + (a j).perimeterHalf))⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg (a j).sigma_pos (Nat.cast_nonneg _)))))))
  sphere : ∀ a : PrescribedBoundaryArray, BoundaryArrayGrows a →
    Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop (𝓝 0) →
    Tendsto (fun j => (a j).delta / (a j).sigma) atTop (𝓝 0) →
    Tendsto (fun j => (a j).boundaryLaw (Real.sqrt (3 / (2 * (a j).sigma)))
      (Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos (by norm_num) (a j).sigma_pos))))
      atTop (𝓝 sphereLaw)
  tree : ∀ a : PrescribedBoundaryArray, BoundaryArrayGrows a →
    Tendsto (fun j => (a j).perimeterHalf / (a j).sigma) atTop atTop →
    Tendsto (fun j => (a j).boundaryLaw (Real.sqrt (2 * (a j).perimeterHalf))⁻¹
      (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by norm_num)
        (Nat.cast_pos.mpr (a j).perimeter_pos))))) atTop (𝓝 crtLaw)

end BiconditionedTreesMaps
