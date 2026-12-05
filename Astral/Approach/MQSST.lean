module

public import Phylogenetics.Tree.AstralDP
public import Mathlib.Data.Fin.VecNotation

/-!
# The Maximum Quartet Support Species Tree problem

Mirarab et al. 2014, Section 2. The input to ASTRAL is a set `𝒯` of unrooted gene trees, each
leaf-labelled by the species set `S`, and a set `𝒳` of bipartitions of `S`. The output is a tree `T`
on `S` that draws its bipartitions from `𝒳` and maximizes `∑_{q ∈ Q(T)} w(q, 𝒯)`, where `Q(T)` is
the set of quartet trees induced by `T` and `w(q, 𝒯)` is the number of trees in `𝒯` that induce
`q`. The default mode sets `𝒳` to all the bipartitions of the input gene trees; the exact version
takes all bipartitions.

## Conventions

* The species are the finite type `X`. A gene tree, and any unrooted tree, is the family of the
  sides of its splits, pendant edges included (`Phylogenetics.IsUnrootedTree`); the input `𝒯` is a
  list `Fin k → Finset (Finset X)`, since gene trees may repeat.
* A bipartition `(A | S - A)` is the unordered pair `{A, Aᶜ}` of its sides, both nonempty
  (`bipartition`, `IsBipartition`); `X*` is the set of their sides (`sides`).
* MQSST is over binary trees (`IsMQSSTOptimal`): the dynamic program builds binary trees, and
  Section 2 works with "an unrooted binary tree `T`". Over all trees, Theorem 1 fails
  (`mqsst_not_optimal_of_nonbinary`).
* ASTRAL's output is the unrooted tree of a tree that backtracking produces from the recursion
  `Phylogenetics.astralValue`, with the allowed clusters `X*` and the weights `w(·, 𝒯)`, under any
  rule for breaking ties (`IsAstralOutput`).
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The bipartition `(A | S - A)` with side `A`: the unordered pair of its two sides. -/
def bipartition (A : Finset X) : Finset (Finset X) := {A, Aᶜ}

/-- A bipartition of the species: the pair of the two sides of a split, both nonempty. -/
def IsBipartition (b : Finset (Finset X)) : Prop :=
  ∃ A : Finset X, A.Nonempty ∧ Aᶜ.Nonempty ∧ b = bipartition A

/-- `X*`, the sets that are a side of a bipartition of `𝒳` (Mirarab et al. 2014, Section 2:
"`A ∈ X*` if and only if the bipartition `(A|S - A) ∈ X`"). -/
def sides (𝒳 : Finset (Finset (Finset X))) : Finset (Finset X) := 𝒳.biUnion id

/-- The tree `T` draws its bipartitions from `𝒳`: "for every edge `e` in `T`, the deletion of `e`
splits the leaf set into two parts, and that bipartition must be in `𝒳`". -/
def DrawsFrom (T : Finset (Finset X)) (𝒳 : Finset (Finset (Finset X))) : Prop :=
  ∀ A ∈ T, bipartition A ∈ 𝒳

/-- `w(q, 𝒯)`: the number of trees of the list `𝒯` that induce the quartet tree `q`. -/
def geneWeight {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (q : QuartetTree X) : ℝ :=
  quartetCount id 𝒯 q

/-- The MQSST objective `∑_{q ∈ Q(T)} w(q, 𝒯)`. -/
def score {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (T : Finset (Finset X)) : ℝ :=
  quartetSupport (geneWeight 𝒯) T

/-- **The MQSST problem** (`mqsst`, Mirarab et al. 2014, Section 2): `T` is an optimal solution, a
binary tree drawing its bipartitions from `𝒳` whose score is the largest among those trees. -/
structure IsMQSSTOptimal {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop where
  isBinaryTree : IsBinaryTree T
  drawsFrom : DrawsFrom T 𝒳
  le : ∀ T', IsBinaryTree T' → DrawsFrom T' 𝒳 → score 𝒯 T' ≤ score 𝒯 T

/-- The default mode (`default-mode`): all the bipartitions of the input gene trees. -/
def defaultBipartitions {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) : Finset (Finset (Finset X)) :=
  (univ.biUnion 𝒯).image bipartition

/-- The exact version: all bipartitions of the species. -/
def allBipartitions : Finset (Finset (Finset X)) :=
  (univ.filter fun A : Finset X => A.Nonempty ∧ Aᶜ.Nonempty).image bipartition

/-- An output of ASTRAL on the gene trees `𝒯` with the bipartitions `𝒳`: the unrooted tree of a
tree that backtracking produces from the recursion over the allowed clusters `X*`, for some rule
for breaking ties. -/
def IsAstralOutput {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  ∃ R, IsTraceback (geneWeight 𝒯) (sides 𝒳) univ R ∧ T = unroot R

/-- ASTRAL returns `T`: it returns a tree, and every tree it can return is `T`, whatever the rule
for breaking ties. -/
def Returns {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (𝒳 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop :=
  (∃ T', IsAstralOutput 𝒯 𝒳 T') ∧ ∀ T', IsAstralOutput 𝒯 𝒳 T' → T' = T

/-! ### Representation -/

/-- A tree draws its bipartitions from a set of bipartitions exactly when its sides lie in `X*`. -/
theorem drawsFrom_iff_subset_sides {T : Finset (Finset X)} {𝒳 : Finset (Finset (Finset X))}
    (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) : DrawsFrom T 𝒳 ↔ T ⊆ sides 𝒳 := by
  constructor
  · intro h A hA
    exact mem_biUnion.2 ⟨_, h A hA, by simp [bipartition]⟩
  · intro h A hA
    obtain ⟨b, hb, hAb⟩ := mem_biUnion.1 (h hA)
    obtain ⟨B, -, -, rfl⟩ := h𝒳 b hb
    simp only [bipartition, id, mem_insert, mem_singleton] at hAb
    rcases hAb with rfl | rfl
    · exact hb
    · simpa [bipartition, pair_comm] using hb

/-- `X*` is closed under complement. -/
theorem compl_mem_sides {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b)
    {A : Finset X} (hA : A ∈ sides 𝒳) : Aᶜ ∈ sides 𝒳 := by
  obtain ⟨b, hb, hAb⟩ := mem_biUnion.1 hA
  obtain ⟨B, -, -, rfl⟩ := h𝒳 b hb
  refine mem_biUnion.2 ⟨_, hb, ?_⟩
  simp only [bipartition, id, mem_insert, mem_singleton] at hAb ⊢
  rcases hAb with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (compl_compl B)

/-- `X*` has at most twice as many members as `𝒳`. -/
theorem card_sides_le {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) :
    #(sides 𝒳) ≤ 2 * #𝒳 := by
  unfold sides
  refine card_biUnion_le.trans ?_
  calc ∑ b ∈ 𝒳, #(id b) ≤ ∑ _b ∈ 𝒳, 2 := sum_le_sum fun b hb => by
        obtain ⟨B, -, -, rfl⟩ := h𝒳 b hb
        exact card_le_two
    _ = 2 * #𝒳 := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The bipartitions of the default mode are bipartitions. -/
theorem isBipartition_of_mem_defaultBipartitions {k : ℕ} {𝒯 : Fin k → Finset (Finset X)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) :
    ∀ b ∈ defaultBipartitions 𝒯, IsBipartition b := by
  intro b hb
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hb
  obtain ⟨i, -, hAi⟩ := mem_biUnion.1 hA
  exact ⟨A, (h𝒯 i).nonempty_of_mem hAi, (h𝒯 i).nonempty_of_mem ((h𝒯 i).compl_mem hAi), rfl⟩

/-- In the default mode, `X*` is the set of the sides of the input gene trees. -/
theorem sides_defaultBipartitions {k : ℕ} (𝒯 : Fin k → Finset (Finset X))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) :
    sides (defaultBipartitions 𝒯) = univ.biUnion 𝒯 := by
  ext A
  simp only [sides, defaultBipartitions, mem_biUnion, mem_image, id, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨B, ⟨i, hBi⟩, rfl⟩, hAB⟩
    simp only [bipartition, mem_insert, mem_singleton] at hAB
    rcases hAB with rfl | rfl
    · exact ⟨i, hBi⟩
    · exact ⟨i, (h𝒯 i).compl_mem hBi⟩
  · rintro ⟨i, hAi⟩
    exact ⟨_, ⟨A, ⟨i, hAi⟩, rfl⟩, by simp [bipartition]⟩

/-- The bipartitions of the exact version are bipartitions. -/
theorem isBipartition_of_mem_allBipartitions : ∀ b ∈ (allBipartitions : Finset (Finset (Finset X))),
    IsBipartition b := by
  intro b hb
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hb
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hA
  exact ⟨A, h1, h2, rfl⟩

/-- Every unrooted tree draws its bipartitions from all bipartitions. -/
theorem drawsFrom_allBipartitions {T : Finset (Finset X)} (hT : IsUnrootedTree T) :
    DrawsFrom T allBipartitions := fun A hA =>
  mem_image.2 ⟨A, mem_filter.2 ⟨mem_univ A, hT.nonempty_of_mem hA,
    hT.nonempty_of_mem (hT.compl_mem hA)⟩, rfl⟩

/-! ### MQSST over all trees -/

/-- The gene tree `{ab|cde, abc|de}` on the species `a, b, c, d, e = 0, …, 4`, by the sides of its
splits. -/
def e1GeneTree : Finset (Finset (Fin 5)) :=
  {{0, 1}, {2, 3, 4}, {0, 1, 2}, {3, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
    {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}

/-- The bipartitions `{trivial, ab|cde, ac|bde, ace|bd}`. -/
def e1Bipartitions : Finset (Finset (Finset (Fin 5))) :=
  ({{0, 1}, {0, 2}, {1, 3}, {0}, {1}, {2}, {3}, {4}} : Finset (Finset (Fin 5))).image bipartition

/-- The nonbinary tree `{ab|cde}`. -/
def e1Star : Finset (Finset (Fin 5)) :=
  {{0, 1}, {2, 3, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4}, {3}, {0, 1, 2, 4},
    {4}, {0, 1, 2, 3}}

/-- **MQSST over all trees** (`mqsst:nonbinary`). If the output of MQSST may be any tree drawing its
bipartitions from `𝒳`, Theorem 1 fails: with the bipartitions `{trivial, ab|cde, ac|bde, ace|bd}`
and the gene tree `{ab|cde, abc|de}`, the nonbinary tree `{ab|cde}` draws its bipartitions from
`𝒳` and has score `3`, while ASTRAL returns a tree, and every tree it can return has score `1`. -/
theorem mqsst_not_optimal_of_nonbinary :
    IsUnrootedTree e1Star ∧ DrawsFrom e1Star e1Bipartitions ∧ score ![e1GeneTree] e1Star = 3 ∧
      (∃ T, IsAstralOutput ![e1GeneTree] e1Bipartitions T) ∧
      ∀ T, IsAstralOutput ![e1GeneTree] e1Bipartitions T → score ![e1GeneTree] T = 1 := by
  sorry

end Astral
