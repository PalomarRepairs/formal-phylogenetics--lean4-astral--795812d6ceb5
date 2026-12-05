module

public import Astral.Approach.RunningTime

/-!
# MQSST over all trees

Mirarab et al. 2014, Section 2, define MQSST as the problem of finding a "tree `T` on species set `S`
that draws its bipartitions from `𝒳`" with the largest score, and Theorem 1 states that ASTRAL
finds an optimal solution. The dynamic program returns binary trees. If the output of MQSST may be
any tree, Theorem 1 fails: on five species, with the bipartitions
`{trivial, ab|cde, ac|bde, ace|bd}` and the gene tree `{ab|cde, abc|de}`, the only binary tree
drawing its bipartitions from `𝒳` is `{ac|bde, ace|bd}`, of score `1`, which ASTRAL returns, while
the nonbinary tree `{ab|cde}` draws its bipartitions from `𝒳` and has score `3`. The library reads
MQSST over binary trees (`Astral.IsMQSSTOptimal`).

The scores are counted through `Astral.card_filter_isSplitBy`: the quartet trees with a cherry split
between two parts and the other cherry inside a third. The finite checks on five species are by
`decide`.
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics Phylogenetics.TreeMetric
open scoped Classical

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

/-- The binary tree `{ac|bde, ace|bd}`. -/
def e1Binary : Finset (Finset (Fin 5)) :=
  {{0, 2}, {1, 3, 4}, {1, 3}, {0, 2, 4}, {0}, {1, 2, 3, 4}, {1}, {0, 2, 3, 4}, {2}, {0, 1, 3, 4},
    {3}, {0, 1, 2, 4}, {4}, {0, 1, 2, 3}}

/-- The quartet tree `ab|cd` has a cherry split between `A` and `B` and the other inside `C`. -/
theorem isSplitBy_quartetTree_iff {X : Type*} [DecidableEq X] {A B C : Finset X} {a b c d : X}
    (h : ({a, b, c, d} : Finset X).card = 4) :
    IsSplitBy A B C (quartetTree a b c d h) ↔
      ((a ∈ A ∧ b ∈ B ∨ b ∈ A ∧ a ∈ B) ∧ c ∈ C ∧ d ∈ C) ∨
        ((c ∈ A ∧ d ∈ B ∨ d ∈ A ∧ c ∈ B) ∧ a ∈ C ∧ b ∈ C) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h
  have hval : (quartetTree a b c d h).val = {{a, b}, {c, d}} := rfl
  have htaxa : (quartetTree a b c d h).taxa = {a, b} ∪ {c, d} := by
    simp [QuartetTree.taxa, hval]
  unfold IsSplitBy
  rw [hval, htaxa]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hs⟩
    have mem : ∀ z, z ∈ ({a, b} ∪ {c, d} : Finset X) → z ∉ ({x, y} : Finset X) → z ∈ C :=
      fun z hz hz' => hs (mem_sdiff.2 ⟨hz, hz'⟩)
    rcases mem_insert.1 hxy with e | e
    · rw [e] at mem
      have hc : c ∈ C := mem c (by simp) (by simp [hac.symm, hbc.symm])
      have hd' : d ∈ C := mem d (by simp) (by simp [had.symm, hbd.symm])
      rcases Finset.pair_eq_pair_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Or.inl ⟨hx, hy⟩, hc, hd'⟩
      · exact Or.inl ⟨Or.inr ⟨hx, hy⟩, hc, hd'⟩
    · have e := mem_singleton.1 e
      rw [e] at mem
      have ha : a ∈ C := mem a (by simp) (by simp [hac, had])
      have hb : b ∈ C := mem b (by simp) (by simp [hbc, hbd])
      rcases Finset.pair_eq_pair_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨Or.inl ⟨hx, hy⟩, ha, hb⟩
      · exact Or.inr ⟨Or.inr ⟨hx, hy⟩, ha, hb⟩
  · rintro (⟨⟨ha, hb⟩ | ⟨hb, ha⟩, hc, hd⟩ | ⟨⟨hc, hd⟩ | ⟨hd, hc⟩, ha, hb⟩)
    · refine ⟨a, ha, b, hb, by simp, fun z hz => ?_⟩
      simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hz
      rcases hz with ⟨(rfl | rfl) | (rfl | rfl), hz'⟩ <;> tauto
    · refine ⟨b, hb, a, ha, by simp [pair_comm], fun z hz => ?_⟩
      simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hz
      rcases hz with ⟨(rfl | rfl) | (rfl | rfl), hz'⟩ <;> tauto
    · refine ⟨c, hc, d, hd, by simp, fun z hz => ?_⟩
      simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hz
      rcases hz with ⟨(rfl | rfl) | (rfl | rfl), hz'⟩ <;> tauto
    · refine ⟨d, hd, c, hc, by simp [pair_comm], fun z hz => ?_⟩
      simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hz
      rcases hz with ⟨(rfl | rfl) | (rfl | rfl), hz'⟩ <;> tauto

/-- With one gene tree, the score of `T` is the number of quartet trees that `T` and the gene tree
both display. -/
theorem score_single {X : Type*} [Fintype X] [DecidableEq X] (g T : Finset (Finset X)) :
    score ![g] T = (#(univ.filter fun s => Displays T s ∧ Displays g s) : ℝ) := by
  unfold score quartetSupport geneWeight quartetCount
  rw [← sum_boole]
  refine sum_congr rfl fun s _ => ?_
  by_cases h1 : Displays T s <;> by_cases h2 : Displays g s <;> simp [h1, h2]

/-- **MQSST over all trees** (`mqsst:nonbinary`). If the output of MQSST may be any tree drawing its
bipartitions from `𝒳`, Theorem 1 fails: with the bipartitions `{trivial, ab|cde, ac|bde, ace|bd}`
and the gene tree `{ab|cde, abc|de}`, the nonbinary tree `{ab|cde}` draws its bipartitions from
`𝒳` and has score `3`, while ASTRAL returns a tree, and every tree it can return has score `1`. -/
theorem mqsst_not_optimal_of_nonbinary :
    IsUnrootedTree e1Star ∧ DrawsFrom e1Star e1Bipartitions ∧ score ![e1GeneTree] e1Star = 3 ∧
      (∃ T, IsAstralOutput ![e1GeneTree] e1Bipartitions T) ∧
      ∀ T, IsAstralOutput ![e1GeneTree] e1Bipartitions T → score ![e1GeneTree] T = 1 := by
  have hX2 : 2 ≤ Fintype.card (Fin 5) := by decide
  -- the trees, through rootings
  have hStar : IsUnrootedTree e1Star := ⟨{univ, {0, 1}, {0}, {1}, {2}, {3}, {4}},
    by unfold IsHierarchy; decide, by unfold unroot e1Star; decide⟩
  have hg : IsUnrootedTree e1GeneTree := ⟨{univ, {0, 1, 2}, {0, 1}, {3, 4}, {0}, {1}, {2}, {3}, {4}},
    by unfold IsHierarchy; decide, by unfold unroot e1GeneTree; decide⟩
  have hB : IsBinaryTree e1Binary := ⟨{univ, {1, 3}, {0, 2, 4}, {0, 2}, {0}, {1}, {2}, {3}, {4}},
    by unfold IsHierarchy; decide, by unfold unroot e1Binary; decide, by unfold childClusters; decide⟩
  have sfStar := hStar.isSplitFamily hX2
  have sfg := hg.isSplitFamily hX2
  have sfB := hB.isUnrootedTree.isSplitFamily hX2
  have h𝒳 : ∀ b ∈ e1Bipartitions, IsBipartition b := by
    intro b hb
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hb
    have : ∀ A ∈ ({{0, 1}, {0, 2}, {1, 3}, {0}, {1}, {2}, {3}, {4}} : Finset (Finset (Fin 5))),
        A.Nonempty ∧ Aᶜ.Nonempty := by decide
    exact ⟨A, (this A hA).1, (this A hA).2, rfl⟩
  -- the quartet trees displayed by a tree and by the gene tree
  have keyStar : ∀ s : QuartetTree (Fin 5),
      (Displays e1Star s ∧ Displays e1GeneTree s) ↔ IsSplitBy {0} {1} {2, 3, 4} s := by
    intro s
    obtain ⟨a, b, c, d, h, rfl⟩ := exists_eq_quartetTree s
    rw [displays_quartetTree_iff sfStar h, displays_quartetTree_iff sfg h, isSplitBy_quartetTree_iff h]
    revert a b c d h
    set_option synthInstance.maxSize 4096 in decide
  have keyB : ∀ s : QuartetTree (Fin 5),
      (Displays e1Binary s ∧ Displays e1GeneTree s) ↔ IsSplitBy {0} {2} {3, 4} s := by
    intro s
    obtain ⟨a, b, c, d, h, rfl⟩ := exists_eq_quartetTree s
    rw [displays_quartetTree_iff sfB h, displays_quartetTree_iff sfg h, isSplitBy_quartetTree_iff h]
    revert a b c d h
    set_option synthInstance.maxSize 4096 in decide
  have hscoreStar : score ![e1GeneTree] e1Star = 3 := by
    rw [score_single, filter_congr fun s _ => keyStar s,
      card_filter_isSplitBy (by decide) (by decide) (by decide)]
    have : (#({0} : Finset (Fin 5)) * #({1} : Finset (Fin 5)) *
        (#({2, 3, 4} : Finset (Fin 5))).choose 2 : ℕ) = 3 := by decide
    rw [this]
    norm_num
  have hscoreB : score ![e1GeneTree] e1Binary = 1 := by
    rw [score_single, filter_congr fun s _ => keyB s,
      card_filter_isSplitBy (by decide) (by decide) (by decide)]
    have : (#({0} : Finset (Fin 5)) * #({2} : Finset (Fin 5)) *
        (#({3, 4} : Finset (Fin 5))).choose 2 : ℕ) = 1 := by decide
    rw [this]
    norm_num
  -- the only binary tree drawing its bipartitions from `𝒳`
  have huniq : ∀ T, IsBinaryTree T → DrawsFrom T e1Bipartitions → T = e1Binary := by
    intro T hT hd
    have hsub : T ⊆ sides e1Bipartitions := (drawsFrom_iff_subset_sides h𝒳).1 hd
    have hcard : #T = 14 := by
      obtain ⟨H, hH, rfl⟩ := isBinaryTree_iff.1 hT
      rw [counts_card_unroot hH hX2]
      rfl
    have hsf := hT.isUnrootedTree.isSplitFamily hX2
    let triv : Finset (Finset (Fin 5)) := {{0}, {1}, {2}, {3}, {4}, {1, 2, 3, 4}, {0, 2, 3, 4},
      {0, 1, 3, 4}, {0, 1, 2, 4}, {0, 1, 2, 3}}
    let N6 : Finset (Finset (Fin 5)) := {{0, 1}, {2, 3, 4}, {0, 2}, {1, 3, 4}, {1, 3}, {0, 2, 4}}
    let B4 : Finset (Finset (Fin 5)) := {{0, 2}, {1, 3, 4}, {1, 3}, {0, 2, 4}}
    -- the trivial sides are sides of every tree
    have htriv : triv ⊆ T := by
      have hc : ∀ x : Fin 5, ({x}ᶜ : Finset (Fin 5)) ∈ T := fun x =>
        hsf.compl_mem _ (hsf.singleton_mem x)
      have e : triv = (univ.image fun x : Fin 5 => ({x} : Finset (Fin 5))) ∪
          univ.image fun x : Fin 5 => ({x} : Finset (Fin 5))ᶜ := by decide
      intro A hA
      rw [e] at hA
      rcases mem_union.1 hA with hA | hA <;> obtain ⟨x, -, rfl⟩ := mem_image.1 hA
      · exact hsf.singleton_mem x
      · exact hc x
    have hsides : sides e1Bipartitions = triv ∪ N6 := by
      unfold sides e1Bipartitions bipartition
      decide
    have hTeq : T = triv ∪ T.filter (· ∈ N6) := by
      ext A
      simp only [mem_union, mem_filter]
      constructor
      · intro hA
        have := hsub hA
        rw [hsides, mem_union] at this
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hA, h⟩
      · rintro (h | ⟨h, -⟩)
        · exact htriv h
        · exact h
    have hdisj : Disjoint triv N6 := by set_option maxRecDepth 200000 in decide +kernel
    have h4 : #(T.filter (· ∈ N6)) = 4 := by
      have h := congrArg card hTeq
      rw [card_union_of_disjoint (hdisj.mono_right fun A hA => (mem_filter.1 hA).2)] at h
      have h10 : #triv = 10 := by decide
      rw [h10, hcard] at h
      change 14 = 10 + #(T.filter (· ∈ N6)) at h
      omega
    have hN6 : N6 = {{0, 1}, {2, 3, 4}} ∪ B4 := by decide
    -- `ab|cde` is incompatible with the four other nontrivial sides
    have h01 : ({0, 1} : Finset (Fin 5)) ∉ T := by
      intro h01
      have hsub' : T.filter (· ∈ N6) ⊆ {{0, 1}, {2, 3, 4}} ∪ T.filter (· ∈ B4) := by
        intro A hA
        obtain ⟨hAT, hAN⟩ := mem_filter.1 hA
        rw [hN6, mem_union] at hAN
        rcases hAN with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_filter.2 ⟨hAT, h⟩)
      have hle := (card_le_card hsub').trans (card_union_le _ _)
      have h2 : #({{0, 1}, {2, 3, 4}} : Finset (Finset (Fin 5))) = 2 := by decide
      obtain ⟨A, hA⟩ : (T.filter (· ∈ B4)).Nonempty := by
        rw [← card_pos]
        omega
      obtain ⟨hAT, hAB⟩ := mem_filter.1 hA
      have hinc : ∀ A ∈ B4, ¬ (({0, 1} : Finset (Fin 5)) ⊆ A ∨ A ⊆ {0, 1} ∨ Disjoint {0, 1} A ∨
          ({0, 1} : Finset (Fin 5)) ∪ A = univ) := by decide
      exact hinc A hAB (hsf.compatible _ h01 A hAT)
    have h234 : ({2, 3, 4} : Finset (Fin 5)) ∉ T := by
      intro h
      have : ({2, 3, 4} : Finset (Fin 5))ᶜ = {0, 1} := by decide
      exact h01 (this ▸ hsf.compl_mem _ h)
    have hV : T.filter (· ∈ N6) = B4 := by
      refine eq_of_subset_of_card_le (fun A hA => ?_) (by rw [h4]; decide)
      obtain ⟨hAT, hAN⟩ := mem_filter.1 hA
      rw [hN6, mem_union] at hAN
      rcases hAN with h | h
      · simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact absurd hAT h01
        · exact absurd hAT h234
      · exact h
    rw [hTeq, hV]
    decide
  have hdB : DrawsFrom e1Binary e1Bipartitions := by
    unfold DrawsFrom e1Binary e1Bipartitions bipartition
    decide
  obtain ⟨hex, hopt⟩ := theorem1 ![e1GeneTree] h𝒳 ⟨e1Binary, hB, hdB⟩
  refine ⟨hStar, by unfold DrawsFrom e1Star e1Bipartitions bipartition; decide, hscoreStar, hex,
    fun T hT => ?_⟩
  have hO := hopt T hT
  rw [huniq T hO.isBinaryTree hO.drawsFrom, hscoreB]

end Astral
