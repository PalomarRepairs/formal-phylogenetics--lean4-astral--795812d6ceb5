module

public import Astral.Approach.MQSST
public import Phylogenetics.Tree.Splice

/-!
# Relabelling the species

A bijection `e : X ≃ Y` of the species carries a family of sets of species to a family on `Y`
(`relabel`). It carries hierarchies to hierarchies, unrooted and binary trees to unrooted and binary
trees, and quartet trees to quartet trees, preserving display; so the MQSST score of the relabelled
tree against the relabelled gene trees is the score before relabelling (`score_relabel`).
-/

@[expose] public noncomputable section

namespace Astral

open Finset Phylogenetics
open scoped Classical

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-- The family `T` of sets of species, relabelled along `e`. -/
def relabel (e : X ≃ Y) (T : Finset (Finset X)) : Finset (Finset Y) := T.image fun A => A.image e

theorem image_image_symm (e : X ≃ Y) (B : Finset Y) : (B.image e.symm).image e = B := by
  rw [image_image]
  simp

theorem image_symm_image (e : X ≃ Y) (A : Finset X) : (A.image e).image e.symm = A := by
  rw [image_image]
  simp

omit [DecidableEq X] in
theorem image_injective_equiv (e : X ≃ Y) : Function.Injective fun A : Finset X => A.image e :=
  image_injective e.injective

theorem mem_relabel {e : X ≃ Y} {T : Finset (Finset X)} {B : Finset Y} :
    B ∈ relabel e T ↔ B.image e.symm ∈ T := by
  constructor
  · rintro hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    rwa [image_symm_image]
  · intro h
    exact mem_image.2 ⟨_, h, image_image_symm e B⟩

theorem image_mem_relabel {e : X ≃ Y} {T : Finset (Finset X)} {A : Finset X} :
    A.image e ∈ relabel e T ↔ A ∈ T := by
  rw [mem_relabel, image_symm_image]

theorem relabel_symm_relabel (e : X ≃ Y) (T : Finset (Finset X)) :
    relabel e.symm (relabel e T) = T := by
  ext A
  rw [mem_relabel, Equiv.symm_symm, image_mem_relabel]

theorem relabel_relabel_symm (e : X ≃ Y) (T : Finset (Finset Y)) :
    relabel e (relabel e.symm T) = T := by
  simpa using relabel_symm_relabel e.symm T

variable [Fintype X] [Fintype Y]

omit [DecidableEq X] in
theorem image_univ_equiv (e : X ≃ Y) : (univ : Finset X).image e = univ := by
  ext y
  simp only [mem_image, mem_univ, true_and, iff_true]
  exact ⟨e.symm y, by simp⟩

theorem image_compl_equiv (e : X ≃ Y) (A : Finset X) : Aᶜ.image e = (A.image e)ᶜ := by
  ext y
  simp only [mem_image, mem_compl]
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    exact hx (e.injective h ▸ hx')
  · intro h
    exact ⟨e.symm y, fun hy => h ⟨_, hy, by simp⟩, by simp⟩

/-! ### Trees -/

theorem isHierarchy_relabel (e : X ≃ Y) {H : Finset (Finset X)} (hH : IsHierarchy H) :
    IsHierarchy (relabel e H) := by
  obtain ⟨hu, hs, hn, hl⟩ := hH
  refine ⟨?_, fun y => ?_, fun B hB => ?_, fun B hB C hC => ?_⟩
  · rw [← image_univ_equiv e]
    exact image_mem_relabel.2 hu
  · have : ({y} : Finset Y) = ({e.symm y} : Finset X).image e := by simp
    rw [this]
    exact image_mem_relabel.2 (hs _)
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    exact (hn A hA).image _
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    obtain ⟨A', hA', rfl⟩ := mem_image.1 hC
    rcases hl A hA A' hA' with h | h | h
    · exact Or.inl (image_subset_image h)
    · exact Or.inr (Or.inl (image_subset_image h))
    · exact Or.inr (Or.inr ((disjoint_image e.injective).2 h))

theorem unroot_relabel (e : X ≃ Y) (H : Finset (Finset X)) :
    unroot (relabel e H) = relabel e (unroot H) := by
  have herase : (relabel e H).erase univ = relabel e (H.erase univ) := by
    rw [relabel, relabel, image_erase (image_injective_equiv e), image_univ_equiv]
  rw [unroot, unroot, herase, relabel, relabel, image_union, image_image, image_image]
  congr 2
  funext A
  exact (image_compl_equiv e A).symm

omit [DecidableEq X] [Fintype X] [Fintype Y] in
theorem ssubset_image_iff (e : X ≃ Y) {A B : Finset X} : A.image e ⊂ B.image e ↔ A ⊂ B := by
  simp only [ssubset_iff_subset_ne, image_subset_image_iff e.injective, ne_eq,
    (image_injective_equiv e).eq_iff]

theorem childClusters_relabel (e : X ≃ Y) (H : Finset (Finset X)) (A : Finset X) :
    childClusters (relabel e H) (A.image e) = relabel e (childClusters H A) := by
  ext B
  rw [mem_relabel]
  simp only [childClusters, mem_filter]
  rw [mem_relabel]
  have hB : B = (B.image e.symm).image e := (image_image_symm e B).symm
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun C hC h => ?_⟩
    · rw [hB, ssubset_image_iff] at h2
      exact h2
    · have := h3 (C.image e) (image_mem_relabel.2 hC)
      rw [hB, ssubset_image_iff, ssubset_image_iff] at this
      exact this h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, fun C hC h => ?_⟩
    · rw [hB, ssubset_image_iff]
      exact h2
    · rw [mem_relabel] at hC
      have hC' : C = (C.image e.symm).image e := (image_image_symm e C).symm
      rw [hC', ssubset_image_iff]
      rw [hB, hC', ssubset_image_iff] at h
      exact h3 _ hC h

theorem isUnrootedTree_relabel (e : X ≃ Y) {T : Finset (Finset X)} (hT : IsUnrootedTree T) :
    IsUnrootedTree (relabel e T) := by
  obtain ⟨H, hH, rfl⟩ := hT
  exact ⟨_, isHierarchy_relabel e hH, unroot_relabel e H⟩

theorem isBinaryTree_relabel (e : X ≃ Y) {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    IsBinaryTree (relabel e T) := by
  obtain ⟨H, hH, rfl, hbin⟩ := hT
  refine ⟨_, isHierarchy_relabel e hH, unroot_relabel e H, fun B hB h2 => ?_⟩
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
  rw [card_image_of_injective _ e.injective] at h2
  rw [childClusters_relabel, relabel, card_image_of_injective _ (image_injective_equiv e)]
  exact hbin A hA h2

/-! ### Quartet trees and the score -/

/-- Quartet trees, relabelled along `e`. -/
def quartetEquiv (e : X ≃ Y) : QuartetTree X ≃ QuartetTree Y where
  toFun := QuartetTree.map e.injective
  invFun := QuartetTree.map e.symm.injective
  left_inv s := Subtype.ext <| by
    simp only [QuartetTree.map_val, image_image]
    conv_rhs => rw [← image_id (s := s.val)]
    congr 1
    funext B
    simp [image_image]
  right_inv s := Subtype.ext <| by
    simp only [QuartetTree.map_val, image_image]
    conv_rhs => rw [← image_id (s := s.val)]
    congr 1
    funext B
    simp [image_image]

omit [Fintype X] [Fintype Y] in
theorem displays_relabel (e : X ≃ Y) (T : Finset (Finset X)) (s : QuartetTree X) :
    Displays (relabel e T) (quartetEquiv e s) ↔ Displays T s := by
  simp only [Displays, quartetEquiv, Equiv.coe_fn_mk, QuartetTree.map_val, QuartetTree.map_taxa]
  constructor
  · rintro ⟨B, hB, h⟩
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    rw [← image_inter _ _ e.injective, (image_injective_equiv e).mem_finset_image] at h
    exact ⟨A, hA, h⟩
  · rintro ⟨A, hA, h⟩
    refine ⟨A.image e, mem_image_of_mem _ hA, ?_⟩
    rw [← image_inter _ _ e.injective, (image_injective_equiv e).mem_finset_image]
    exact h

/-- **The score does not depend on the names of the species.** -/
theorem score_relabel (e : X ≃ Y) {k : ℕ} (𝒯 : Fin k → Finset (Finset X))
    (T : Finset (Finset X)) :
    score (fun i => relabel e (𝒯 i)) (relabel e T) = score 𝒯 T := by
  unfold score quartetSupport geneWeight quartetCount
  rw [← Equiv.sum_comp (quartetEquiv e)]
  simp only [displays_relabel, id]

/-- The score does not depend on the order of the gene trees. -/
theorem score_comp_equiv {k k' : ℕ} (σ : Fin k ≃ Fin k') (𝒯 : Fin k' → Finset (Finset X))
    (T : Finset (Finset X)) : score (𝒯 ∘ σ) T = score 𝒯 T := by
  unfold score quartetSupport geneWeight quartetCount
  congr 1
  funext s
  congr 2
  exact_mod_cast card_equiv σ fun i => by simp

end Astral
