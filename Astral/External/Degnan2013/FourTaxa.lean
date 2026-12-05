module

public import Allman2011.FourTaxa.Analysis
public import Allman2011.FourTaxa.Proposition3
public import Allman2011.Model

/-!
# No anomalous unrooted gene trees on four taxa (Degnan 2013)

J. H. Degnan, *Anomalous unrooted gene trees*, Syst. Biol. 62 (2013) 574–590, Introduction, p. 574:
"taking the most frequently occurring unrooted gene-tree topology is a consistent estimator of the
unrooted species-tree topology when there are only four species". Mirarab et al. 2014 use it in the
proof of their Theorem 2, "Unrooted quartet trees do not have anomaly zones (Degnan, 2013)", in the
strict form: the quartet topology of the species tree "will have higher probability than either of
the two alternative topologies".

Degnan argues from the most probable rooted gene tree, whose unrooted topology always matches the
species tree on four taxa; that alone does not compare the probabilities of unrooted topologies,
which are sums over rootings. The proof here is the argument of Allman, Degnan, Rhodes (2011),
Section 4.1: the unrooted gene trees on four taxa have probabilities `1 - (2/3) e^{-t}` for the
matching tree and `(1/3) e^{-t}` for each other quartet tree, where `t > 0` is the length of the
internal edge (`Allman2011.four_unrootedDist_of_mem`, `Allman2011.four_unrootedDist_of_ne_of_isBinary`),
and `0` for every other topology (`Allman2011.four_unrootedDist_eq_zero`), as formalized in
lean4-allman2011.
-/

@[expose] public section

namespace External.Degnan2013

open Finset Phylogenetics Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sides of the tree with the one nontrivial split `B | Bᶜ`: `B`, `Bᶜ`, and the trivial
sides. -/
theorem mem_treeOfClusters_singleton (hX : 2 ≤ Fintype.card X) {B : Finset X}
    (hB : B.Nonempty) (hB' : B ≠ univ) (C : Finset X) :
    C ∈ treeOfClusters {B} ↔ C = B ∨ C = Bᶜ ∨ #C = 1 ∨ #Cᶜ = 1 := by
  have hsu : ∀ x : X, ({x} : Finset X) ≠ univ := fun x e => by
    have := congrArg card e
    rw [card_singleton, card_univ] at this
    omega
  have hBc : Bᶜ ≠ univ := fun e => by
    rw [compl_eq_univ_iff] at e
    exact hB.ne_empty e
  have hmem : ∀ D : Finset X, D ≠ univ →
      (D ∈ insert univ ({B} ∪ univ.image fun x => ({x} : Finset X)) ↔ D = B ∨ #D = 1) := by
    intro D hD
    simp only [mem_insert, mem_union, mem_singleton, mem_image, mem_univ, true_and, hD, false_or,
      card_eq_one]
    constructor
    · rintro (h | ⟨x, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, rfl⟩
    · rintro (h | ⟨x, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨x, rfl⟩
  unfold treeOfClusters
  rw [mem_unroot]
  constructor
  · rintro (⟨h, hu⟩ | ⟨h, hu⟩)
    · rcases (hmem C hu).1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases (hmem Cᶜ hu).1 h with h | h
      · exact Or.inr (Or.inl (by rw [← h, compl_compl]))
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro (rfl | rfl | h | h)
    · exact Or.inl ⟨(hmem C hB').2 (Or.inl rfl), hB'⟩
    · exact Or.inr ⟨(hmem _ (by rwa [compl_compl])).2 (Or.inl (compl_compl B)),
        by rwa [compl_compl]⟩
    · have hu : C ≠ univ := by
        obtain ⟨x, rfl⟩ := card_eq_one.1 h
        exact hsu x
      exact Or.inl ⟨(hmem C hu).2 (Or.inr h), hu⟩
    · have hu : Cᶜ ≠ univ := by
        obtain ⟨x, hx⟩ := card_eq_one.1 h
        rw [hx]
        exact hsu x
      exact Or.inr ⟨(hmem _ hu).2 (Or.inr h), hu⟩

/-- The tree with the split `B | Bᶜ` is the tree with the split `Bᶜ | B`. -/
theorem treeOfClusters_compl (hX : 2 ≤ Fintype.card X) {B : Finset X} (hB : B.Nonempty)
    (hB' : B ≠ univ) : treeOfClusters {Bᶜ} = treeOfClusters {B} := by
  have hc : Bᶜ.Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, compl_eq_empty_iff]
    exact hB'
  have hc' : Bᶜ ≠ univ := fun e => by
    rw [compl_eq_univ_iff] at e
    exact hB.ne_empty e
  ext C
  rw [mem_treeOfClusters_singleton hX hc hc', mem_treeOfClusters_singleton hX hB hB', compl_compl]
  tauto

/-- On four taxa, the unrooted topology of a binary species tree is the tree with its nontrivial
split. -/
theorem unroot_eq_treeOfClusters (hX : Fintype.card X = 4) (σ : SpeciesTree X)
    {A : Finset X} (hA : A ∈ unroot σ.clusters) (hA2 : #A = 2) :
    unroot σ.clusters = treeOfClusters {A} := by
  have hne : A.Nonempty := card_pos.1 (by omega)
  have hu : A ≠ univ := fun e => by
    rw [e, card_univ] at hA2
    omega
  ext C
  rw [Allman2011.f1_mem_unroot_iff_of_split hX σ hA hA2 C,
    mem_treeOfClusters_singleton (by omega) hne hu C, card_compl, hX]
  have := card_le_univ C
  rw [hX] at this
  have h3 : 4 - #C = 1 ↔ #C = 3 := by omega
  rw [h3]
  tauto

/-- **No anomalous unrooted gene tree on four taxa** (`degnan2013:four`, Degnan 2013, Introduction).
For a binary species tree on four taxa, the unrooted gene tree topology that matches the species
tree is strictly more probable than every other unrooted topology. -/
theorem unrootedDist_lt_matching (hX : Fintype.card X = 4) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    {T : Finset (Finset X)} (hT : T ≠ unroot σ.clusters) :
    σ.unrootedDist id T < σ.unrootedDist id (unroot σ.clusters) := by
  obtain ⟨A, hA, hA2⟩ := Allman2011.f1_exists_split_of_isBinary hX σ hσ
  have hne : A.Nonempty := card_pos.1 (by omega)
  have hu : A ≠ univ := fun e => by
    rw [e, card_univ] at hA2
    omega
  have hmatch := unroot_eq_treeOfClusters hX σ hA hA2
  have ht := Allman2011.four_unrootedLength_pos σ hA
  have hp : σ.unrootedDist id (unroot σ.clusters) = 1 - 2 / 3 * exp (-σ.unrootedLength A) := by
    rw [hmatch]
    exact Allman2011.four_unrootedDist_of_mem hX σ hσ hA hA2
  have he : exp (-σ.unrootedLength A) < 1 := exp_lt_one_iff.2 (by linarith)
  have he0 : 0 < exp (-σ.unrootedLength A) := exp_pos _
  by_cases h : ∃ B : Finset X, #B = 2 ∧ T = treeOfClusters {B}
  · obtain ⟨B, hB2, rfl⟩ := h
    have hBA : B ≠ A := fun e => hT (by rw [hmatch, e])
    have hBA' : B ≠ Aᶜ := fun e => hT (by rw [hmatch, e, treeOfClusters_compl (by omega) hne hu])
    rw [Allman2011.four_unrootedDist_of_ne_of_isBinary hX σ hσ hA hA2 hB2 hBA hBA', hp]
    linarith
  · push Not at h
    rw [Allman2011.four_unrootedDist_eq_zero hX σ T fun B hB2 e => h B hB2 e, hp]
    linarith

end External.Degnan2013
