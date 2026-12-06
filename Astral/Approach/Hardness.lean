module

public import Astral.Approach.MQSST
public import Astral.External.LafondScornavacca2019.Reduction

/-!
# The NP-hardness of MQSST: the reduction from Cyclic Ordering

Mirarab et al. 2014, Section 2: "This optimization problem is NP-hard (Jiang et al., 2001)". The
cited work treats quartet topologies as input, not gene trees (the report, E1). The proof here is
Lafond and Scornavacca's (Theor. Comput. Sci. 769 (2019), Theorem 1): a reduction from Cyclic
Ordering, NP-complete by Galil and Megiddo (1977), to the decision version of the exact problem,
whose bipartitions are all bipartitions of the species.

This module states the reduction's correctness for the paper's objective (`cyclicOrdering_iff`):
the gene trees `geneTrees C` of an instance `C` of Cyclic Ordering, binary trees on the elements and
the leaves of two rooted caterpillars `W` and `Z` (`isBinaryTree_geneTrees`), admit a binary tree
with score at least `threshold n m N` exactly when the instance is satisfiable. The source allows
`W` and `Z` any topology.
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics External.LafondScornavacca2019
open scoped Classical

variable {n N m : ℕ}

/-- The MQSST score of a tree against the gene trees of the reduction is the number of quartet
trees, with multiplicity, that it shares with them. -/
theorem score_geneTrees (C : Fin m → Fin n × Fin n × Fin n) (M : Finset (Finset (Leaf n N))) :
    score (geneTrees (N := N) C) M = score' C M := by
  unfold score quartetSupport geneWeight quartetCount score'
  have h : ∀ s : QuartetTree (Leaf n N),
      (if Displays M s then (#(univ.filter fun i => Displays (id (geneTrees (N := N) C i)) s) : ℝ)
        else 0) =
        ∑ g, if Displays M s ∧ Displays (geneTree (N := N) C g) s then (1 : ℝ) else 0 := by
    intro s
    rw [sum_boole]
    split_ifs with hM
    · simp only [hM, true_and, id]
      exact_mod_cast card_equiv (geneIndex m).symm fun i => by
        simp only [geneTrees, mem_filter, mem_univ, true_and]
        exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨mem_univ _, h⟩⟩
    · simp [hM]
  rw [sum_congr rfl fun s _ => h s, sum_comm, Nat.cast_sum]
  simp only [sum_boole]

/-- The gene trees of the reduction are binary trees. -/
theorem isBinaryTree_geneTrees (hN : 0 < N) (C : Fin m → Fin n × Fin n × Fin n) (i : Fin (m * 6)) :
    IsBinaryTree (geneTrees (N := N) C i) :=
  isBinaryTree_geneTree hN C _

/-- **Lafond and Scornavacca's reduction, for MQSST** (Lafond, Scornavacca 2019, the correctness of
the reduction in the proof of Theorem 1). For
an instance `C` of Cyclic Ordering on `n` elements with `m` triples of distinct elements, and
`N > 6mn⁴` leaves in each of the rooted caterpillars `W` and `Z`, the instance is satisfiable exactly when some binary tree,
which draws its bipartitions from all bipartitions, has MQSST score at least `threshold n m N`
against the gene trees `geneTrees C`. -/
theorem cyclicOrdering_iff (C : Fin m → Fin n × Fin n × Fin n) (hC : Distinct C)
    (hN : 6 * m * n ^ 4 < N) :
    CyclicOrdering.Satisfiable (List.ofFn C) ↔
      ∃ T : Finset (Finset (Leaf n N)), IsBinaryTree T ∧ DrawsFrom T allBipartitions ∧
        (threshold n m N : ℝ) ≤ score (geneTrees C) T := by
  rw [reduction C hC hN]
  constructor
  · rintro ⟨M, hM, h⟩
    refine ⟨M, hM, drawsFrom_allBipartitions hM.isUnrootedTree, ?_⟩
    rw [score_geneTrees]
    exact_mod_cast h
  · rintro ⟨M, hM, -, h⟩
    rw [score_geneTrees] at h
    exact ⟨M, hM, by exact_mod_cast h⟩

end Astral
