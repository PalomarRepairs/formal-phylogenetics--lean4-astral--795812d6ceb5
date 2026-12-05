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
  have h𝒞 : ∀ A ∈ sides 𝒳, Aᶜ ∈ sides 𝒳 := fun A hA => compl_mem_sides h𝒳 hA
  obtain ⟨T₀, hT₀, hd₀⟩ := hfeas
  refine ⟨?_, ?_⟩
  · -- backtracking runs: `S` has a binary tree with clusters in `X*`
    have hne := astralValue_univ_ne_bot (w := geneWeight 𝒯) hT₀
      ((drawsFrom_iff_subset_sides h𝒳).1 hd₀)
    exact ⟨_, _, isTraceback_astralTrace (geneWeight 𝒯) (sides 𝒳) hne, rfl⟩
  · rintro T ⟨R, hR, rfl⟩
    obtain ⟨hRt, -⟩ := hR.spec
    refine ⟨hRt.isBinaryTree_unroot, (drawsFrom_iff_subset_sides h𝒳).2 (hRt.unroot_subset h𝒞),
      fun T' hT' hd' => ?_⟩
    -- a rooting of `T'` with clusters in `X*` has total support `2 · score T'`, at most `C(S)`,
    -- which is `2 · score T` for the tree that backtracking produces
    obtain ⟨H, hH, rfl⟩ := hT'.exists_isBinaryClusterTree ((drawsFrom_iff_subset_sides h𝒳).1 hd')
    have hfs := final_score (geneWeight 𝒯) (sides 𝒳)
    have h2 := (astralValue_eq_sup_nodeCount (geneWeight 𝒯) (sides 𝒳) ⟨H, hH⟩).2 H hH
    rw [hfs.1 H hH, hfs.2 R hR] at h2
    have h3 : 2 * score 𝒯 (unroot H) ≤ 2 * score 𝒯 (unroot R) := by exact_mod_cast h2
    linarith

/-- A binary rooted tree on `C` with clusters in `𝒞` whose total weight is the value of `C` is a
result of backtracking, under the rule for breaking ties that picks its splits: each of its splits is
optimal. -/
theorem isTraceback_of_eq {w : QuartetTree X → ℝ} {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (hR : IsBinaryClusterTree 𝒞 C R)
    (h : astralValue w 𝒞 C = ((treeWeight w R : ℝ) : WithBot ℝ)) : IsTraceback w 𝒞 C R := by
  revert h
  induction hR with
  | leaf x => exact fun _ => .leaf x
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    intro h
    have hAne := hRA.nonempty A hRA.self_mem
    have hBne := hRB.nonempty B hRB.self_mem
    have hcard : #(A ∪ B) ≠ 1 := by
      rw [card_union_of_disjoint hAB]
      have h1 := card_pos.2 hAne
      have h2 := card_pos.2 hBne
      omega
    have hAT : A ⊂ A ∪ B := by
      obtain ⟨x, hx⟩ := hBne
      exact (ssubset_iff_of_subset subset_union_left).2
        ⟨x, mem_union_right _ hx, fun hxA => disjoint_left.1 hAB hxA hx⟩
    have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    have hmem : A ∈ astralSplits 𝒞 (A ∪ B) := mem_filter.2 ⟨hA, hAne, hAT, by rwa [hsd]⟩
    have hw := IsBinaryClusterTree.treeWeight_node w hRA hRB hAB
    -- `C(A) + C(B) + W ≤ C(A ∪ B)`, the weight of the tree, with `weight(R_A) ≤ C(A)` and
    -- `weight(R_B) ≤ C(B)`: all are equalities
    have hle : astralValue w 𝒞 A + astralValue w 𝒞 B +
        ((tripartitionWeight w A B (A ∪ B)ᶜ : ℝ) : WithBot ℝ) ≤ astralValue w 𝒞 (A ∪ B) := by
      rw [astralValue_of_card_ne_one w 𝒞 hcard]
      have := le_sup (f := fun A' => astralValue w 𝒞 A' + astralValue w 𝒞 ((A ∪ B) \ A') +
        ((tripartitionWeight w A' ((A ∪ B) \ A') (A ∪ B)ᶜ : ℝ) : WithBot ℝ)) hmem
      simpa only [hsd] using this
    obtain ⟨a, ha, hRAa⟩ := WithBot.coe_le_iff.1 (hRA.coe_treeWeight_le (w := w))
    obtain ⟨b, hb, hRBb⟩ := WithBot.coe_le_iff.1 (hRB.coe_treeWeight_le (w := w))
    rw [h, hw, ha, hb] at hle
    have hle' : a + b + tripartitionWeight w A B (A ∪ B)ᶜ ≤
        treeWeight w RA + treeWeight w RB + tripartitionWeight w A B (A ∪ B)ᶜ := by
      exact_mod_cast hle
    have haeq : astralValue w 𝒞 A = ((treeWeight w RA : ℝ) : WithBot ℝ) := by
      rw [ha]
      congr 1
      linarith
    have hbeq : astralValue w 𝒞 B = ((treeWeight w RB : ℝ) : WithBot ℝ) := by
      rw [hb]
      congr 1
      linarith
    have hopt : A ∈ optimalSplits w 𝒞 (A ∪ B) := mem_filter.2 ⟨hmem, by
      rw [hsd, h, hw, haeq, hbeq, WithBot.coe_add, WithBot.coe_add]⟩
    exact .node hopt (ihA haeq) (by rw [hsd]; exact ihB hbeq)

/-- Every optimal solution of MQSST is a tree that ASTRAL can return, under some rule for breaking
ties: a rooting of it has total support `C(S)`. -/
theorem isAstralOutput_of_isMQSSTOptimal {k : ℕ} (𝒯 : Fin k → Finset (Finset X))
    {𝒳 : Finset (Finset (Finset X))} (h𝒳 : ∀ b ∈ 𝒳, IsBipartition b) {T : Finset (Finset X)}
    (hT : IsMQSSTOptimal 𝒯 𝒳 T) : IsAstralOutput 𝒯 𝒳 T := by
  have hsub : T ⊆ sides 𝒳 := (drawsFrom_iff_subset_sides h𝒳).1 hT.drawsFrom
  obtain ⟨H, hH, rfl⟩ := hT.isBinaryTree.exists_isBinaryClusterTree hsub
  have htot := (final_score (geneWeight 𝒯) (sides 𝒳)).1
  obtain ⟨⟨R, hR, hval⟩, hmax⟩ := astralValue_eq_sup_nodeCount (geneWeight 𝒯) (sides 𝒳) ⟨H, hH⟩
  rw [htot R hR] at hval
  have h1 := hmax H hH
  rw [htot H hH, hval] at h1
  have h1' : 2 * quartetSupport (geneWeight 𝒯) (unroot H) ≤
      2 * quartetSupport (geneWeight 𝒯) (unroot R) := by exact_mod_cast h1
  have h2 := hT.le _ hR.isBinaryTree_unroot
    ((drawsFrom_iff_subset_sides h𝒳).2 (hR.unroot_subset fun A hA => compl_mem_sides h𝒳 hA))
  unfold score at h2
  refine ⟨H, isTraceback_of_eq hH ?_, rfl⟩
  rw [hval, treeWeight_eq_sum_nodeCount, htot H hH]
  congr 1
  linarith

/-- **The exact version** (`exact-version`, Mirarab et al. 2014, Section 2: "an exact version that
is guaranteed to return the globally optimal tree"). With all bipartitions, ASTRAL returns a tree,
and every tree it can return has the largest score among all binary trees. -/
theorem exact_version [Nonempty X] {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) :
    (∃ T, IsAstralOutput 𝒯 allBipartitions T) ∧
      ∀ T, IsAstralOutput 𝒯 allBipartitions T → IsWQCOptimal (geneWeight 𝒯) T := by
  -- a binary tree exists: a caterpillar, splitting off one species at a time
  obtain ⟨R, hR⟩ := exists_isBinaryClusterTree (𝒞 := sides (allBipartitions (X := X)))
    (univ_nonempty (α := X)) fun D hD hDu => by
      obtain ⟨y, -, hy⟩ := exists_of_ssubset hDu
      exact mem_biUnion.2 ⟨bipartition D, mem_image.2 ⟨D, mem_filter.2
        ⟨mem_univ D, hD, ⟨y, mem_compl.2 hy⟩⟩, rfl⟩, by simp [bipartition]⟩
  have hfeas : ∃ T, IsBinaryTree T ∧ DrawsFrom T allBipartitions :=
    ⟨_, hR.isBinaryTree_unroot, drawsFrom_allBipartitions hR.isBinaryTree_unroot.isUnrootedTree⟩
  obtain ⟨hex', hopt⟩ := theorem1 𝒯 isBipartition_of_mem_allBipartitions hfeas
  refine ⟨hex', fun T hT => ⟨(hopt T hT).isBinaryTree, fun T' hT' => ?_⟩⟩
  exact (hopt T hT).le T' hT' (drawsFrom_allBipartitions hT'.isUnrootedTree)

/-- A binary tree displaying all the quartet trees of another binary tree is that tree. -/
theorem eq_of_forall_displays {T T' : Finset (Finset X)} (hT : IsBinaryTree T)
    (hT' : IsBinaryTree T') (h : ∀ s, Displays T s → Displays T' s) : T = T' := by
  have hU := hT.isUnrootedTree
  have hU' := hT'.isUnrootedTree
  refine Subset.antisymm (subset_of_forall_displays hU' hU h)
    (subset_of_forall_displays hU hU' fun s hs => ?_)
  obtain ⟨r, hr, hdr⟩ := hT.exists_displays s.card_taxa
  have e := hU'.displays_unique (h r hdr) hs (mem_treesOn.1 hr)
  rwa [← e]

/-- If all the gene trees, at least one, are the same binary tree `T`, ASTRAL in default mode returns
`T`: a check of the definitions, compared in the Challenge. -/
theorem returns_of_forall_eq {k : ℕ} (hk : 1 ≤ k) (𝒯 : Fin k → Finset (Finset X))
    {T : Finset (Finset X)} (hT : IsBinaryTree T) (h𝒯 : ∀ i, 𝒯 i = T) :
    Returns 𝒯 (defaultBipartitions 𝒯) T := by
  have hU : ∀ i, IsUnrootedTree (𝒯 i) := fun i => (h𝒯 i) ▸ hT.isUnrootedTree
  have h𝒳 := isBipartition_of_mem_defaultBipartitions hU
  have hdraw : DrawsFrom T (defaultBipartitions 𝒯) := by
    rw [drawsFrom_iff_subset_sides h𝒳, sides_defaultBipartitions 𝒯 hU]
    intro A hA
    exact mem_biUnion.2 ⟨⟨0, hk⟩, mem_univ _, (h𝒯 _).symm ▸ hA⟩
  obtain ⟨hex, hopt⟩ := theorem1 𝒯 h𝒳 ⟨T, hT, hdraw⟩
  refine ⟨hex, fun T' hT' => ?_⟩
  have hO := hopt T' hT'
  have hle := hO.le T hT hdraw
  -- the weights: every gene tree is `T`
  have hw : ∀ q, geneWeight 𝒯 q = if Displays T q then (k : ℝ) else 0 := fun q => by
    unfold geneWeight quartetCount
    simp only [id, h𝒯]
    split_ifs with h <;> simp [h]
  refine (eq_of_forall_displays hT hO.isBinaryTree fun q hq => ?_).symm
  by_contra hq'
  -- `T'` misses a quartet tree of `T`: its score is below that of `T`
  have hlt : score 𝒯 T' < score 𝒯 T := by
    unfold score quartetSupport
    simp_rw [hw]
    refine sum_lt_sum (fun r _ => ?_) ⟨q, mem_univ q, ?_⟩
    · split_ifs <;> simp
    · simp [hq, hq']
      exact_mod_cast hk
  linarith

end Astral
