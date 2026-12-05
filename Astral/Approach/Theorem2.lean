module

public import Astral.Approach.Theorem1
public import Astral.Approach.Coalescent

/-!
# Theorem 2: statistical consistency

Mirarab et al. 2014, Section 2, Theorem 2: "ASTRAL is a statistically consistent estimator of the
species tree topology under the multi-species coalescent model, even when run in default mode–so
that `𝒳` is the set of bipartitions from the input gene trees." The proof sketch: each quartet
topology of the species tree `T*` is the most probable (`Astral.quartet_prob_lt`), so with high
probability it is the most frequent among the gene trees, and the score `C_𝒯(T)` attains its unique
maximum at `T = T*` (`unique_max`); ASTRAL run exactly solves MQSST. In default mode, with high
probability one of the gene trees has the topology of `T*` (`gene_tree_eq`), so that `𝒳` holds all
its bipartitions, and ASTRAL returns `T*`.

## Conventions

* Statistical consistency: the probability that ASTRAL returns the unrooted topology of the
  species tree, whatever its rule for breaking ties (`Astral.Returns`), tends to `1` as the number
  of gene trees grows.
* The species tree is binary: ASTRAL returns binary trees (the paper takes it for granted).
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The unique maximum** (`thm2:unique`, Mirarab et al. 2014, proof of Theorem 2). With high
probability, the score `C_𝒯(T)` of the unrooted species tree is larger than that of every other
binary tree. -/
theorem unique_max {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
      score (geneTrees G k ω) T < score (geneTrees G k ω) (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- **A gene tree with the topology of the species tree** (`thm2:gene-tree`, Mirarab et al. 2014,
proof of Theorem 2). With high probability, one of the gene trees is topologically identical to the
species tree, so that the bipartitions of the default mode hold all its bipartitions. -/
theorem gene_tree_eq {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | ∃ i < k, unroot (G i ω) = unroot σ.clusters}) atTop (𝓝 1) ∧
      ∀ k ω, (∃ i < k, unroot (G i ω) = unroot σ.clusters) →
        DrawsFrom (unroot σ.clusters) (defaultBipartitions (geneTrees G k ω)) := by
  sorry

/-- **Theorem 2, the exact version** (`thm2`, Mirarab et al. 2014, Section 2). ASTRAL run exactly
is a statistically consistent estimator of the unrooted species tree topology under the
multispecies coalescent. -/
theorem theorem2_exact {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) allBipartitions (unroot σ.clusters)})
      atTop (𝓝 1) := by
  sorry

/-- **Theorem 2, the default mode** (`thm2`, Mirarab et al. 2014, Section 2). ASTRAL run in default
mode, with the bipartitions of the input gene trees, is a statistically consistent estimator of the
unrooted species tree topology under the multispecies coalescent. -/
theorem theorem2_default {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Returns (geneTrees G k ω) (defaultBipartitions (geneTrees G k ω))
      (unroot σ.clusters)}) atTop (𝓝 1) := by
  sorry

/-- The species tree `{ab|cde, abc|de}` on `a, b, c, d, e = 0, …, 4`, by the sides of its splits. -/
def noteSpeciesTree : Finset (Finset (Fin 5)) :=
  {{0, 1}, {2, 3, 4}, {0, 1, 2}, {3, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
    {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}

/-- The gene tree `{ab|cde, abd|ce}`. -/
def noteGeneTree₁ : Finset (Finset (Fin 5)) :=
  {{0, 1}, {2, 3, 4}, {0, 1, 3}, {2, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
    {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}

/-- The gene tree `{ac|bde, abc|de}`. -/
def noteGeneTree₂ : Finset (Finset (Fin 5)) :=
  {{0, 2}, {1, 3, 4}, {0, 1, 2}, {3, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
    {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}

/-- **All the bipartitions of `T*` without `T*`** (`thm2-note`, Mirarab et al. 2014, proof of
Theorem 2: "`𝒳` may contain all the bipartitions from `T*` even without having `T*` among its gene
trees"). The bipartitions of the gene trees `{ab|cde, abd|ce}` and `{ac|bde, abc|de}` hold those of
the binary tree `{ab|cde, abc|de}`, which is neither of them. -/
theorem thm2_note :
    IsBinaryTree noteSpeciesTree ∧ IsBinaryTree noteGeneTree₁ ∧ IsBinaryTree noteGeneTree₂ ∧
      noteGeneTree₁ ≠ noteSpeciesTree ∧ noteGeneTree₂ ≠ noteSpeciesTree ∧
      DrawsFrom noteSpeciesTree (defaultBipartitions ![noteGeneTree₁, noteGeneTree₂]) := by
  sorry

end Astral
