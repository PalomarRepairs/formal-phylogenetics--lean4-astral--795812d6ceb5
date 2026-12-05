module

public import Astral.Approach.Recursion

/-!
# Theorem 1: ASTRAL solves MQSST

Mirarab et al. 2014, Section 2, Theorem 1: "ASTRAL finds an optimal solution to MQSST, and runs in
`O(n²x²k)` time, where `n` is the number of species, `x` is the number of bipartitions in `𝒳` and
`k` is the number of gene trees. If `𝒳` is the set of bipartitions from the gene trees, then
`x = O(nk)`, and so ASTRAL runs in `O(n⁴k³)` time." This file has the first sentence and the
exact version; the running times are in `Astral.Approach.RunningTime`.

The recursion takes the weight `W` of each tripartition from its definition, the total weight of
the quartet trees associated with it. For binary gene trees, ASTRAL computes these weights from
the tripartitions of the gene trees (`Astral.supp_W`), with the same values.

## Hypotheses

An optimal solution exists only if some binary tree draws its bipartitions from `𝒳` (`hfeas`): the
paper takes it for granted. It holds in the default mode with at least one binary gene tree, and in
the exact version with at least one species.
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 1, its optimality** (`thm1`, Mirarab et al. 2014, Section 2). ASTRAL finds an optimal
solution to MQSST: if some binary tree draws its bipartitions from the set of bipartitions `𝒳`,
then ASTRAL returns a tree, and every tree it can return, whatever the rule for breaking ties, is
an optimal solution. -/
theorem theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) (hfeas : ∃ T, IsBinaryTree T ∧ DrawsFrom T 𝒳) :
    (∃ T, IsAstralOutput 𝒯 𝒳 T) ∧ ∀ T, IsAstralOutput 𝒯 𝒳 T → IsMQSSTOptimal 𝒯 𝒳 T := by
  sorry

/-- **The exact version** (`exact-version`, Mirarab et al. 2014, Section 2: "an exact version that
is guaranteed to return the globally optimal tree"). With all bipartitions, ASTRAL returns a tree,
and every tree it can return has the largest score among all binary trees. -/
theorem exact_version [Nonempty X] {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) :
    (∃ T, IsAstralOutput 𝒯 allBipartitions T) ∧
      ∀ T, IsAstralOutput 𝒯 allBipartitions T → IsWQCOptimal (geneWeight 𝒯) T := by
  sorry

/-- If all the gene trees, at least one, are the same binary tree `T`, ASTRAL in default mode returns
`T`: a check of the definitions, compared in the Challenge. -/
theorem returns_of_forall_eq {k : ℕ} (hk : 1 ≤ k) (𝒯 : Fin k → Finset (Finset X))
    {T : Finset (Finset X)} (hT : IsBinaryTree T) (h𝒯 : ∀ i, 𝒯 i = T) :
    Returns 𝒯 (defaultBipartitions 𝒯) T := by
  sorry

end Astral
