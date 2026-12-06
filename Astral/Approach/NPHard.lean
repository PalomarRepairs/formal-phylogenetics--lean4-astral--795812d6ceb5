module

public import Astral.Approach.Hardness
public import Astral.Approach.Relabel
public import Astral.External.LafondScornavacca2019.PolyTime
public import Astral.External.GalilMegiddo1977.NPComplete

/-!
# MQSST is NP-hard

Mirarab et al. 2014, Section 2: "This optimization problem is NP-hard". The decision version of the
exact problem, on instances given as data: the number `s` of species `0, …, s - 1`, the gene trees,
each the list of the sides of its splits, each side the list of its species, and a threshold. An
instance belongs to the problem when its gene trees are unrooted trees on the species and some
binary tree, drawing its bipartitions from all bipartitions, has MQSST score at least the threshold
(`mqsst`). Instances are encoded in binary (`encMQSST`).

Cyclic Ordering reduces to it in polynomial time by Lafond and Scornavacca's construction
(`polyTimeReducible_cyclicOrdering_mqsst`); Cyclic Ordering is NP-complete (Galil, Megiddo 1977);
so the problem is NP-hard (`mqsst_npHard`). Polynomial time is that of multi-tape Turing machines,
and NP and NP-hardness are those of the CSLib frontier library.
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics External.LafondScornavacca2019 Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped Classical

/-! ### The decision problem -/

/-- An instance of the decision version of MQSST, as data: the number `s` of species, the gene
trees, each the list of the sides of its splits, and the threshold. -/
abbrev MQSSTInstance := ℕ × List (List (List ℕ)) × ℕ

/-- The encoding of an instance, in binary. -/
def encMQSST : MQSSTInstance ↪ List Bool :=
  encProd encNat (encProd (encList (encList (encList encNat))) encNat)

/-- The side `A`, as a set of the species `Fin s`. -/
def sideOf (s : ℕ) (A : List ℕ) : Finset (Fin s) := univ.filter fun i => (i : ℕ) ∈ A

/-- The gene tree `t`, as the family of its sides. -/
def treeOf (s : ℕ) (t : List (List ℕ)) : Finset (Finset (Fin s)) := (t.map (sideOf s)).toFinset

/-- The gene trees of an instance. -/
def geneTreesOf (x : MQSSTInstance) : Fin x.2.1.length → Finset (Finset (Fin x.1)) :=
  fun i => treeOf x.1 x.2.1[(i : ℕ)]

/-- **MQSST, the decision version** (exact version, with all bipartitions): the gene trees are
unrooted trees on the species, and some binary tree on the species, drawing its bipartitions from
all bipartitions, has score at least the threshold. -/
def mqsst : Set MQSSTInstance :=
  {x | (∀ t ∈ x.2.1, IsUnrootedTree (treeOf x.1 t)) ∧
    ∃ T : Finset (Finset (Fin x.1)), IsBinaryTree T ∧ DrawsFrom T allBipartitions ∧
      (x.2.2 : ℝ) ≤ score (geneTreesOf x) T}

theorem treeOf_append (s : ℕ) (t t' : List (List ℕ)) :
    treeOf s (t ++ t') = treeOf s t ∪ treeOf s t' := by
  simp [treeOf, List.toFinset_append]

/-! ### The gene trees of the construction -/

section Leaves

variable {n N : ℕ}

/-- The leaves numbered: the element `x` as `x`, the leaf `i` of `W` as `n + i`, the leaf `j` of
`Z` as `n + (N + j)`. -/
def leafEquiv (n N : ℕ) : Leaf n N ≃ Fin (n + (N + N)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv).trans finSumFinEquiv

@[simp] theorem leafEquiv_sp (x : Fin n) : (leafEquiv n N (sp x) : ℕ) = x := by
  simp [leafEquiv]

@[simp] theorem leafEquiv_wl (i : Fin N) : (leafEquiv n N (wl i) : ℕ) = n + i := by
  simp [leafEquiv]

@[simp] theorem leafEquiv_zl (j : Fin N) : (leafEquiv n N (zl j) : ℕ) = n + (N + j) := by
  simp [leafEquiv]
  omega

/-- The positions of the elements in the gene tree with parameters `(n, N, u, v, d)`. -/
def posOf (u v : ℕ) (d : Bool) (x : Fin n) : ℕ :=
  if d then fwdNat u v x else bwdNat n u v x

theorem rankNat_leafEquiv (u v : ℕ) (d : Bool) (b : Leaf n N) :
    rankNat (n, N, u, v, d) (leafEquiv n N b) = rank (posOf u v d) b := by
  rcases b with x | i | j
  · simp only [rankNat, leafEquiv_sp, x.isLt, ite_true, rank_sp, posOf]
  · have : ¬ n + (i : ℕ) < n := by omega
    simp only [rankNat, leafEquiv_wl, this, ite_false, rank_wl]
    rw [ite_eq_left (by omega)]
    omega
  · have h1 : ¬ n + (N + (j : ℕ)) < n := by omega
    have h2 : ¬ n + (N + (j : ℕ)) < n + N := by omega
    simp only [rankNat, leafEquiv_zl, h1, h2, ite_false, rank_zl]
    omega

theorem sideOf_leafEquiv {L : List ℕ} {A : Finset (Leaf n N)}
    (hL : ∀ y : ℕ, y ∈ L ↔ ∃ b ∈ A, (leafEquiv n N b : ℕ) = y) (P : Leaf n N → Prop)
    [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q]
    (hPQ : ∀ b, Q (leafEquiv n N b) ↔ P b) :
    sideOf (n + (N + N)) (L.filter fun y => decide (Q y)) = (A.filter P).image (leafEquiv n N) := by
  ext y
  simp only [sideOf, mem_filter, mem_univ, true_and, List.mem_filter, decide_eq_true_eq, mem_image]
  rw [hL]
  constructor
  · rintro ⟨⟨b, hb, hby⟩, hq⟩
    have : leafEquiv n N b = y := Fin.ext hby
    subst this
    exact ⟨b, ⟨hb, (hPQ b).1 hq⟩, rfl⟩
  · rintro ⟨b, ⟨hb, hp⟩, rfl⟩
    exact ⟨⟨b, hb, rfl⟩, (hPQ b).2 hp⟩

/-- The clusters of a caterpillar, computed, are those of the construction, numbered. -/
theorem treeOf_catNat (u v : ℕ) (d : Bool) {L : List ℕ} {A : Finset (Leaf n N)}
    (hL : ∀ y : ℕ, y ∈ L ↔ ∃ b ∈ A, (leafEquiv n N b : ℕ) = y) :
    treeOf (n + (N + N)) (catNat (n, N, u, v, d) L) =
      relabel (leafEquiv n N) (catClusters A (rank (posOf u v d))) := by
  ext B
  simp only [treeOf, catNat, List.map_append, List.map_map, List.toFinset_append, mem_union,
    List.mem_toFinset, List.mem_map, Function.comp_apply, relabel, catClusters, image_union,
    image_image]
  have hsing : ∀ b : Leaf n N, sideOf (n + (N + N)) [(leafEquiv n N b : ℕ)] =
      ({b} : Finset (Leaf n N)).image (leafEquiv n N) := fun b => by
    ext y
    simp only [sideOf, mem_filter, mem_univ, true_and, List.mem_singleton, image_singleton,
      mem_singleton]
    exact ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
  have hfil : ∀ b : Leaf n N, sideOf (n + (N + N))
      (L.filter fun y => decide (rankNat (n, N, u, v, d) y ≤
        rankNat (n, N, u, v, d) (leafEquiv n N b))) =
      (A.filter fun b' => rank (posOf u v d) b' ≤ rank (posOf u v d) b).image (leafEquiv n N) :=
    fun b => sideOf_leafEquiv hL _ _ fun b' => by rw [rankNat_leafEquiv, rankNat_leafEquiv]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> obtain ⟨b, hb, rfl⟩ := (hL a).1 ha
    · exact Or.inl (mem_image.2 ⟨b, hb, (hfil b).symm⟩)
    · exact Or.inr (mem_image.2 ⟨b, hb, (hsing b).symm⟩)
  · rintro (hB | hB) <;> obtain ⟨b, hb, rfl⟩ := mem_image.1 hB
    · exact Or.inl ⟨_, (hL _).2 ⟨b, hb, rfl⟩, hfil b⟩
    · exact Or.inr ⟨_, (hL _).2 ⟨b, hb, rfl⟩, hsing b⟩

theorem sideOf_complNat (u v : ℕ) (d : Bool) (A : List ℕ) :
    sideOf (n + (N + N)) (complNat (n, N, u, v, d) A) = (sideOf (n + (N + N)) A)ᶜ := by
  ext y
  simp [sideOf, complNat]

theorem mem_range_left (y : ℕ) :
    y ∈ List.range (n + N) ↔ ∃ b ∈ (zSet : Finset (Leaf n N))ᶜ, (leafEquiv n N b : ℕ) = y := by
  rw [List.mem_range]
  constructor
  · intro hy
    by_cases h : y < n
    · exact ⟨sp ⟨y, h⟩, by simp, by simp⟩
    · exact ⟨wl ⟨y - n, by omega⟩, by simp, by simp; omega⟩
  · rintro ⟨(x | i | j), hb, rfl⟩
    · simp only [leafEquiv_sp]; omega
    · simp only [leafEquiv_wl]; omega
    · simp at hb

theorem mem_range_right (y : ℕ) :
    y ∈ (List.range N).map (fun j => n + (N + j)) ↔
      ∃ b ∈ (zSet : Finset (Leaf n N)), (leafEquiv n N b : ℕ) = y := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨zl ⟨j, hj⟩, by simp, by simp⟩
  · rintro ⟨(x | i | j), hb, rfl⟩
    · simp at hb
    · simp at hb
    · exact ⟨j, j.isLt, by simp⟩

theorem treeOf_map_complNat (u v : ℕ) (d : Bool) (l : List (List ℕ)) :
    treeOf (n + (N + N)) (l.map (complNat (n, N, u, v, d))) =
      (treeOf (n + (N + N)) l).image compl := by
  ext B
  simp only [treeOf, List.mem_toFinset, List.mem_map, mem_image]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨sideOf _ A, ⟨A, hA, rfl⟩, (sideOf_complNat u v d A).symm⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, sideOf_complNat u v d A⟩

/-- **The gene trees, computed.** The sides computed for the parameters `(n, N, u, v, d)` are those
of the augmented caterpillar `tree (posOf u v d)`, numbered. -/
theorem treeOf_sidesNat (hN : 0 < N) (u v : ℕ) (d : Bool) :
    treeOf (n + (N + N)) (sidesNat (n, N, u, v, d)) =
      relabel (leafEquiv n N) (tree (posOf (n := n) u v d)) := by
  set X := catClusters (zSet : Finset (Leaf n N))ᶜ (rank (posOf u v d)) ∪
    catClusters zSet (rank (posOf u v d)) with hX
  have hcl : treeOf (n + (N + N)) (clustersNat (n, N, u, v, d)) = relabel (leafEquiv n N) X := by
    rw [clustersNat, treeOf_append, treeOf_catNat u v d mem_range_left,
      treeOf_catNat u v d mem_range_right, hX, relabel, relabel, relabel, image_union]
  have huniv : univ ∉ X := by
    intro h
    rcases mem_union.1 h with h | h
    · have := subset_of_mem_catClusters h
      exact (show zl ⟨0, hN⟩ ∉ (zSet : Finset (Leaf n N))ᶜ by simp) (this (mem_univ _))
    · have := subset_of_mem_catClusters h
      exact (show wl ⟨0, hN⟩ ∉ (zSet : Finset (Leaf n N)) by simp) (this (mem_univ _))
  have huniv' : univ ∉ relabel (leafEquiv n N) X := by
    rw [← image_univ_equiv (leafEquiv n N), image_mem_relabel]
    exact huniv
  rw [tree, ← unroot_relabel, hier, ← hX, relabel, image_insert, image_univ_equiv, ← relabel,
    sidesNat, treeOf_append, treeOf_map_complNat, hcl, unroot, erase_insert huniv']

end Leaves

/-! ### The instance of Cyclic Ordering, renamed -/

section Instance

variable (C : List (ℕ × ℕ × ℕ))

theorem mem_elements {k : ℕ} (hk : k < C.length) :
    C[k].1 ∈ CyclicOrdering.elements C ∧ C[k].2.1 ∈ CyclicOrdering.elements C ∧
      C[k].2.2 ∈ CyclicOrdering.elements C := by
  have h := List.getElem_mem hk
  exact ⟨List.mem_flatMap.2 ⟨_, h, by simp⟩, List.mem_flatMap.2 ⟨_, h, by simp⟩,
    List.mem_flatMap.2 ⟨_, h, by simp⟩⟩

theorem idxOf_lt {x : ℕ} (hx : x ∈ CyclicOrdering.elements C) :
    (CyclicOrdering.elements C).idxOf x < 3 * C.length := by
  rw [← CyclicOrdering.length_elements]
  exact List.idxOf_lt_length_iff.2 hx

/-- The triples renamed, as an instance on `Fin (3m)`. -/
def finTriples : Fin C.length → Fin (3 * C.length) × Fin (3 * C.length) × Fin (3 * C.length) :=
  fun k => (⟨_, idxOf_lt C (mem_elements C k.2).1⟩, ⟨_, idxOf_lt C (mem_elements C k.2).2.1⟩,
    ⟨_, idxOf_lt C (mem_elements C k.2).2.2⟩)

theorem relabelTriples_eq :
    relabelTriples C = (List.ofFn (finTriples C)).map (CyclicOrdering.mapTriple Fin.val) := by
  apply List.ext_getElem (by simp [relabelTriples])
  intro k h1 h2
  simp [relabelTriples, finTriples, CyclicOrdering.mapTriple]

theorem getD_relabelTriples {k : ℕ} (hk : k < C.length) :
    (relabelTriples C).getD k (0, 0, 0) =
      CyclicOrdering.mapTriple Fin.val (finTriples C ⟨k, hk⟩) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [relabelTriples, hk])]
  simp [relabelTriples, finTriples, CyclicOrdering.mapTriple]

/-- Cyclic Ordering on the renamed triples. -/
theorem mem_problem_iff_satisfiable :
    C ∈ CyclicOrdering.problem ↔ CyclicOrdering.Satisfiable (List.ofFn (finTriples C)) := by
  rw [CyclicOrdering.satisfiable_iff_mem_problem, ← relabelTriples_eq]
  have hinj : Set.InjOn (CyclicOrdering.elements C).idxOf {x | x ∈ CyclicOrdering.elements C} :=
    fun x hx y _ h => (List.idxOf_inj hx).1 h
  exact (CyclicOrdering.satisfiableOn_map_iff_of_injOn hinj).symm

theorem distinct_finTriples (h : distinctB C = true) : Distinct (finTriples C) := by
  intro k
  simp only [distinctB, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h _ (List.getElem_mem k.2)
  obtain ⟨m1, m2, m3⟩ := mem_elements C k.2
  simp only [finTriples, ne_eq, Fin.mk.injEq]
  exact ⟨fun e => h1 ((List.idxOf_inj m1).1 e), fun e => h2 ((List.idxOf_inj m2).1 e),
    fun e => h3 ((List.idxOf_inj m3).1 e)⟩

/-- The gene tree with index `i` is `(k, r, d)` with `i = 6k + 2r + d`. -/
theorem geneIndex_symm_apply {m i : ℕ} (hi : i < m * 6) :
    (geneIndex m).symm ⟨i, hi⟩ = (⟨i / 6, by omega⟩, ⟨i % 6 / 2, by omega⟩, decide (i % 2 = 1)) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  by_cases h : i % 2 = 1 <;>
    simp [geneIndex, finProdFinEquiv, finTwoEquiv, h] <;> omega

theorem posOf_genePos {m : ℕ} (D : Fin m → Fin (3 * m) × Fin (3 * m) × Fin (3 * m))
    (g : Fin m × Fin 3 × Bool) :
    genePos D g = posOf (pairOf (D g.1) g.2.1).1 (pairOf (D g.1) g.2.1).2 g.2.2 := by
  funext x
  by_cases hd : g.2.2 <;> simp [genePos, posOf, hd, fwd, bwd, fwdNat, bwdNat, Fin.ext_iff]

theorem pairNat_eq {k : ℕ} (t : Fin k × Fin k × Fin k) (r : Fin 3) :
    pairNat (CyclicOrdering.mapTriple Fin.val t) (r : ℕ) =
      (((pairOf t r).1 : ℕ), ((pairOf t r).2 : ℕ)) := by
  fin_cases r <;> simp [pairNat, pairOf, CyclicOrdering.mapTriple]

/-- **The computed gene trees are those of the construction**, numbered. -/
theorem treeOf_geneListUnary {i : ℕ} (hi : i < (geneListUnary C).length) :
    treeOf (3 * C.length + (numN C.length + numN C.length)) (geneListUnary C)[i] =
      relabel (leafEquiv _ _) (geneTrees (N := numN C.length) (finTriples C)
        ⟨i, by simpa [geneListUnary, mul_comm] using hi⟩) := by
  have hi' : i < 6 * C.length := by simpa [geneListUnary] using hi
  simp only [geneListUnary, List.getElem_map, List.getElem_range]
  have hp := pairNat_eq (finTriples C ⟨i / 6, by omega⟩) ⟨i % 6 / 2, by omega⟩
  rw [geneTrees, geneTree, geneIndex_symm_apply, posOf_genePos, paramsOf,
    getD_relabelTriples C (by omega), hp]
  exact treeOf_sidesNat (Nat.succ_pos _) _ _ _

/-- The instance of MQSST of triples with distinct elements belongs to the problem exactly when
the triples are consistent. -/
theorem mem_mqsst_iff (h : distinctB C = true) :
    ((3 * C.length + (numN C.length + numN C.length), geneListUnary C, thresholdNat C.length) :
      MQSSTInstance) ∈ mqsst ↔ C ∈ CyclicOrdering.problem := by
  have hlen : (geneListUnary C).length = C.length * 6 := by
    simp [geneListUnary, mul_comm]
  have hgenes : geneTreesOf ((3 * C.length + (numN C.length + numN C.length), geneListUnary C,
      thresholdNat C.length) : MQSSTInstance) =
      (fun j => relabel (leafEquiv _ _) (geneTrees (N := numN C.length) (finTriples C) j)) ∘
        finCongr hlen := by
    funext i
    exact treeOf_geneListUnary C i.2
  have hN : 6 * C.length * (3 * C.length) ^ 4 < numN C.length := Nat.lt_succ_self _
  rw [mem_problem_iff_satisfiable, cyclicOrdering_iff (finTriples C) (distinct_finTriples C h) hN,
    ← thresholdNat_eq]
  simp only [mqsst, Set.mem_ofPred_eq, hgenes, score_comp_equiv]
  constructor
  · rintro ⟨-, T, hT, -, hs⟩
    refine ⟨relabel (leafEquiv _ _).symm T, isBinaryTree_relabel _ hT,
      drawsFrom_allBipartitions (isBinaryTree_relabel _ hT).isUnrootedTree, ?_⟩
    rw [← score_relabel (leafEquiv _ _), relabel_relabel_symm]
    exact hs
  · rintro ⟨T, hT, -, hs⟩
    refine ⟨fun t ht => ?_, relabel (leafEquiv _ _) T, isBinaryTree_relabel _ hT,
      drawsFrom_allBipartitions (isBinaryTree_relabel _ hT).isUnrootedTree, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
      rw [treeOf_geneListUnary C hi]
      exact (isBinaryTree_relabel _ (isBinaryTree_geneTrees (Nat.succ_pos _) _ _)).isUnrootedTree
    · rw [score_relabel]
      exact hs

/-- The instance with no species, no gene tree and threshold `1` is not in the problem. -/
theorem not_mem_mqsst_empty : ((0, [], 1) : MQSSTInstance) ∉ mqsst := by
  rintro ⟨-, T, -, -, hs⟩
  have : score (geneTreesOf ((0, [], 1) : MQSSTInstance)) T = 0 := by
    unfold score quartetSupport geneWeight quartetCount
    simp
  rw [this] at hs
  norm_num at hs

/-- Triples that repeat an element are inconsistent. -/
theorem not_mem_problem_of_distinctB (h : distinctB C = false) : C ∉ CyclicOrdering.problem := by
  rintro ⟨f, -, hf⟩
  simp only [distinctB, List.all_eq_false, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and,
    Decidable.not_not] at h
  obtain ⟨t, ht, h⟩ := h
  have := hf t ht
  simp only [CyclicOrdering.CyclicBy] at this
  by_cases h1 : t.1 = t.2.1
  · rw [h1] at this
    omega
  · by_cases h2 : t.2.1 = t.2.2
    · rw [h2] at this
      omega
    · have h3 := h ⟨h1, h2⟩
      rw [h3] at this
      omega

/-- The construction maps exactly the consistent instances into the problem. -/
theorem mem_mqsst_toInstance_iff : toInstance C ∈ mqsst ↔ C ∈ CyclicOrdering.problem := by
  unfold toInstance
  split_ifs with h
  · exact mem_mqsst_iff C h
  · exact ⟨fun hm => absurd hm not_mem_mqsst_empty,
      fun hC => absurd hC (not_mem_problem_of_distinctB C (by simpa using h))⟩

end Instance

/-! ### NP-hardness -/

/-- **Lafond and Scornavacca's reduction** (Lafond, Scornavacca 2019, Theorem 1): Cyclic Ordering
reduces to MQSST in polynomial time. -/
theorem polyTimeReducible_cyclicOrdering_mqsst :
    PolyTimeReducible CyclicOrdering.encInstance encMQSST CyclicOrdering.problem mqsst :=
  ⟨toInstance, computableInPolyTime_toInstance, fun C => (mem_mqsst_toInstance_iff C).symm⟩

/-- **MQSST is NP-hard** (`np-hard`, Mirarab et al. 2014, Section 2: "This optimization problem is
NP-hard"): the decision version of the exact problem, with polynomial-time reductions on multi-tape
Turing machines. The proof is Lafond and Scornavacca's reduction (2019, Theorem 1) from Cyclic
Ordering, NP-complete by Galil and Megiddo (1977). -/
theorem mqsst_npHard : NPHard encMQSST mqsst :=
  External.GalilMegiddo1977.cyclicOrdering_npComplete.2.trans
    polyTimeReducible_cyclicOrdering_mqsst

end Astral
