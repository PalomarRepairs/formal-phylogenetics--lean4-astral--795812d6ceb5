module

public import Astral.Approach.Theorem1

/-!
# The running time of ASTRAL, as counts of operations

Mirarab et al. 2014, Section 2, Theorem 1 ("runs in `O(n²x²k)` time ... If `𝒳` is the set of
bipartitions from the gene trees, then `x = O(nk)`, and so ASTRAL runs in `O(n⁴k³)` time"), and its
supplement, Section 1, Theorem 1 and Corollary 1, whose proof counts three steps:

1. computing the allowed tripartitions `(A'|A - A'|S - A)` from `X*`, "taking `O(nx²)` time, and
   producing a set of `O(x²)` allowed tripartitions";
2. computing the weight of each allowed tripartition by comparing it with each of the `O(nk)`
   tripartitions of the gene trees, "each comparison takes `O(n)` time";
3. the dynamic program, which for each `A ∈ X*` "looks at every `A' ∈ X*` that is a subset of `A`,
   and then performs `O(1)` operations".

## Conventions

There is no machine model: each count is the number of the operations that the supplement charges,
read from what the step enumerates. Step 1 charges `n` for each pair `(A, A')` of an allowed
cluster or `S` and an allowed cluster; step 2 charges `n` for each pair of an allowed tripartition
and a node of a gene tree; step 3 charges `1` for each pair `A' ⊂ A`. The nodes of a gene tree are
its tripartitions (`Astral.vertices`).

The bounds need at least one gene tree: with none, step 1 still costs `O(nx²)`, which the
supplement's sum `O(x² + n²kx²) = O(n²kx²)` absorbs into the weights. The gene trees are binary, as
in the supplement: step 2 compares each allowed tripartition with the tripartitions of the gene
trees, their nodes of degree three (`Astral.supp_W`).
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The allowed tripartitions, as the pairs `(A, A')` with `A ∈ X*` or `A = S`, `A' ∈ X*`, `A' ⊂ A`
and `A - A' ∈ X*`: the tripartition is `(A'|A - A'|S - A)`. -/
def allowedTripartitions (𝒞 : Finset (Finset X)) : Finset (Finset X × Finset X) :=
  ((insert univ 𝒞) ×ˢ 𝒞).filter fun p => p.2 ⊂ p.1 ∧ p.1 \ p.2 ∈ 𝒞

/-- Step 1: `n` operations for each pair of a cluster of `X* ∪ {S}` and a cluster of `X*`. -/
def tripartitionOperations (𝒞 : Finset (Finset X)) : ℕ :=
  Fintype.card X * #((insert univ 𝒞) ×ˢ 𝒞)

/-- Step 2: `n` operations for each pair of an allowed tripartition and a node of a gene tree. -/
def weightOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒞 : Finset (Finset X)) : ℕ :=
  Fintype.card X * (#(allowedTripartitions 𝒞) * ∑ i, #(vertices (𝒯 i)))

/-- Step 3: one operation for each `A'` of `X*` strictly inside a cluster `A` of `X* ∪ {S}`. -/
def recursionOperations (𝒞 : Finset (Finset X)) : ℕ :=
  ∑ A ∈ insert univ 𝒞, #(𝒞.filter fun A' => A' ⊂ A)

/-- The operations of ASTRAL on the gene trees `𝒯` with the allowed clusters `𝒞 = X*`. -/
def astralOperations {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒞 : Finset (Finset X)) : ℕ :=
  tripartitionOperations 𝒞 + weightOperations 𝒯 𝒞 + recursionOperations 𝒞

/-- An unrooted binary tree on `n` species has at most `n` nodes (exactly `n - 2` when `n ≥ 2`). -/
theorem card_vertices_le {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    #(vertices T) ≤ Fintype.card X := by
  sorry

/-- **Theorem 1 of the supplement** (`supp:thm1`, Mirarab et al. 2014, Supplement, Section 1).
ASTRAL runs in `O(n²kx²)` time: with `x` bipartitions in `𝒳`, `k ≥ 1` binary gene trees and `n`
species, step 1 takes at most `6nx²` operations and yields at most `6x²` allowed tripartitions, the
gene trees have at most `kn` tripartitions, step 3 takes at most `6x²` operations, and the total is
at most `18 n² k x²`. -/
theorem supp_theorem1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    tripartitionOperations (sides 𝒳) ≤ 6 * Fintype.card X * #𝒳 ^ 2 ∧
      #(allowedTripartitions (sides 𝒳)) ≤ 6 * #𝒳 ^ 2 ∧
      ∑ i, #(vertices (𝒯 i)) ≤ k * Fintype.card X ∧
      recursionOperations (sides 𝒳) ≤ 6 * #𝒳 ^ 2 ∧
      astralOperations 𝒯 (sides 𝒳) ≤ 18 * Fintype.card X ^ 2 * k * #𝒳 ^ 2 := by
  sorry

/-- **Corollary 1 of the supplement** (`supp:cor1`, Mirarab et al. 2014, Supplement, Section 1). In
default mode, `X*` contains only the distinct clades of the input gene trees, so that it has at most
`2(2n - 3)k` members, and ASTRAL runs in `O(n⁴k³)` time: at most `72 n⁴ k³` operations. -/
theorem supp_corollary1 {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) :
    sides (defaultBipartitions 𝒯) = univ.biUnion 𝒯 ∧
      #(sides (defaultBipartitions 𝒯)) ≤ 2 * (2 * Fintype.card X - 3) * k ∧
      astralOperations 𝒯 (sides (defaultBipartitions 𝒯)) ≤ 72 * Fintype.card X ^ 4 * k ^ 3 := by
  sorry

/-- **Theorem 1, its running time** (`thm1:time`, Mirarab et al. 2014, Section 2). ASTRAL runs in
`O(n²x²k)` time: at most `18 n² x² k` operations, for `k ≥ 1` binary gene trees. -/
theorem theorem1_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    astralOperations 𝒯 (sides 𝒳) ≤ 18 * Fintype.card X ^ 2 * #𝒳 ^ 2 * k := by
  sorry

/-- **Theorem 1, the default mode** (`thm1:default`, Mirarab et al. 2014, Section 2). If `𝒳` is the
set of bipartitions from the gene trees, then `x = O(nk)` (at most `2nk`), and ASTRAL runs in
`O(n⁴k³)` time (at most `72 n⁴ k³` operations), for `k ≥ 1` binary gene trees. -/
theorem theorem1_default {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    (hk : 1 ≤ k) :
    #(defaultBipartitions 𝒯) ≤ 2 * Fintype.card X * k ∧
      astralOperations 𝒯 (sides (defaultBipartitions 𝒯)) ≤ 72 * Fintype.card X ^ 4 * k ^ 3 := by
  sorry

end Astral
