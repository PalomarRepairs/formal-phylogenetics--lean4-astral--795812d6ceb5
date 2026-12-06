module

public import Astral.External.LafondScornavacca2019.Threshold
public import Complexity.CyclicOrdering.Problem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Tactic.PolyTime

/-!
# The construction of the reduction, computed

Lafond and Scornavacca (Theor. Comput. Sci. 769 (2019), proof of Theorem 1): "It is straightforward
to see that the construction of `T` from `S` and `C` can be carried out in polynomial time." This
file computes the construction on lists of natural numbers and proves that it runs in polynomial
time on multi-tape Turing machines.

The leaves are numbered: the element `x < n` as `x`, the leaf `i` of `W` as `n + i`, the leaf `j`
of `Z` as `n + (N + j)`. A gene tree is the list of the sides of its splits, each the list of its
leaves. The parameters of a gene tree are `(n, N, u, v, d)`: the gene tree of the pair `u < v`,
with the other elements increasing (`d = true`) or decreasing.
-/

@[expose] public section

namespace External.LafondScornavacca2019

open Cslib Turing.MultiTapeTM

/-- The parameters of a gene tree: `(n, N, u, v, d)`. -/
abbrev Params := ℕ × ℕ × ℕ × ℕ × Bool

/-- The encoding of the parameters, in unary. -/
abbrev encParams : Params ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encBool)))

/-- The positions `fwd u v`, on numbers. -/
def fwdNat (u v x : ℕ) : ℕ := if x = u then 0 else if x = v then 1 else 2 + x

/-- The positions `bwd u v` on `n` elements, on numbers. -/
def bwdNat (n u v x : ℕ) : ℕ := if x = u then 3 * n else if x = v then 3 * n + 1 else 2 * n - x

/-- The rank of a leaf, numbered, in the gene tree with parameters `P`. -/
def rankNat (P : Params) (y : ℕ) : ℕ :=
  if y < P.1 then
    P.2.1 + (if P.2.2.2.2 then fwdNat P.2.2.1 P.2.2.2.1 y else bwdNat P.1 P.2.2.1 P.2.2.2.1 y)
  else if y < P.1 + P.2.1 then y - P.1 else y - (P.1 + P.2.1)

theorem computableInPolyTime_rankNat :
    ComputableInPolyTime (fun q : Params × ℕ => rankNat q.1 q.2) (encProd encParams encUnary)
      encUnary := by
  unfold rankNat fwdNat bwdNat
  polytime

@[fun_prop]
theorem computableInPolyTime_rankNat' {γ : Type} {encIn : γ ↪ List Bool} {P : γ → Params}
    {y : γ → ℕ} (hP : ComputableInPolyTime P encIn encParams)
    (hy : ComputableInPolyTime y encIn encUnary) :
    ComputableInPolyTime (fun a => rankNat (P a) (y a)) encIn encUnary :=
  computableInPolyTime_rankNat.comp (hP.prod hy)

/-- The clusters of the rooted caterpillar on the leaves `A`, in the order of their ranks: those
of the leaves of rank at most that of a leaf, and the singletons. -/
def catNat (P : Params) (A : List ℕ) : List (List ℕ) :=
  A.map (fun a => A.filter fun b => decide (rankNat P b ≤ rankNat P a)) ++ A.map fun a => [a]

theorem computableInPolyTime_catNat :
    ComputableInPolyTime (fun q : Params × List ℕ => catNat q.1 q.2)
      (encProd encParams (encList encUnary)) (encList (encList encUnary)) := by
  unfold catNat
  polytime

@[fun_prop]
theorem computableInPolyTime_catNat' {γ : Type} {encIn : γ ↪ List Bool} {P : γ → Params}
    {A : γ → List ℕ} (hP : ComputableInPolyTime P encIn encParams)
    (hA : ComputableInPolyTime A encIn (encList encUnary)) :
    ComputableInPolyTime (fun a => catNat (P a) (A a)) encIn (encList (encList encUnary)) :=
  computableInPolyTime_catNat.comp (hP.prod hA)

/-- The clusters of the rooted augmented caterpillar but the root: those of the caterpillar on the
elements and the leaves of `W`, and those of the caterpillar on the leaves of `Z`. -/
def clustersNat (P : Params) : List (List ℕ) :=
  catNat P (List.range (P.1 + P.2.1)) ++
    catNat P ((List.range P.2.1).map fun j => P.1 + (P.2.1 + j))

/-- The complement of a set of leaves, among the `n + (N + N)` leaves. -/
def complNat (P : Params) (A : List ℕ) : List ℕ :=
  (List.range (P.1 + (P.2.1 + P.2.1))).filter fun y => !A.contains y

/-- The sides of the splits of the gene tree: the clusters of its rooting, but the root, and their
complements. -/
def sidesNat (P : Params) : List (List ℕ) := clustersNat P ++ (clustersNat P).map (complNat P)

theorem computableInPolyTime_clustersNat :
    ComputableInPolyTime clustersNat encParams (encList (encList encUnary)) := by
  unfold clustersNat
  polytime

theorem computableInPolyTime_sidesNat :
    ComputableInPolyTime sidesNat encParams (encList (encList encUnary)) := by
  unfold sidesNat complNat
  have := computableInPolyTime_clustersNat
  polytime

/-- The pair of the triple `t = (a, b, c)` with index `r`: `(a, b)`, `(b, c)` and `(c, a)`. -/
def pairNat (t : ℕ × ℕ × ℕ) (r : ℕ) : ℕ × ℕ :=
  if r = 0 then (t.1, t.2.1) else if r = 1 then (t.2.1, t.2.2) else (t.2.2, t.1)

/-- The parameters of the gene tree with index `i = 6k + 2r + d`: the pair `r` of the triple `k`,
with the other elements increasing when `d = 1`. -/
def paramsOf (n N : ℕ) (D : List (ℕ × ℕ × ℕ)) (i : ℕ) : Params :=
  (n, N, (pairNat (D.getD (i / 6) (0, 0, 0)) (i % 6 / 2)).1,
    (pairNat (D.getD (i / 6) (0, 0, 0)) (i % 6 / 2)).2, decide (i % 2 = 1))

theorem computableInPolyTime_paramsOf :
    ComputableInPolyTime (fun q : (ℕ × ℕ × List (ℕ × ℕ × ℕ)) × ℕ => paramsOf q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd (encProd encUnary (encProd encUnary
        (encList (encProd encUnary (encProd encUnary encUnary))))) encUnary) encParams := by
  unfold paramsOf pairNat
  polytime

/-- The triples with their elements renamed by their first occurrences: the element `x` as its index
in the list of the elements of the triples, below `3m`. -/
def relabelTriples (C : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  C.map fun t => ((CyclicOrdering.elements C).idxOf t.1, (CyclicOrdering.elements C).idxOf t.2.1,
    (CyclicOrdering.elements C).idxOf t.2.2)

theorem computableInPolyTime_relabelTriples :
    ComputableInPolyTime relabelTriples CyclicOrdering.encInstance
      (encList (encProd encUnary (encProd encUnary encUnary))) := by
  unfold relabelTriples CyclicOrdering.elements CyclicOrdering.encInstance
  polytime

/-- The number of leaves of each of `W` and `Z` for `m` triples on `3m` elements:
`6m(3m)⁴ + 1 > 6mn⁴`. -/
def numN (m : ℕ) : ℕ := 6 * m * (3 * m) ^ 4 + 1

/-- The gene trees of the instance, numbered in unary. -/
def geneListUnary (C : List (ℕ × ℕ × ℕ)) : List (List (List ℕ)) :=
  (List.range (6 * C.length)).map fun i =>
    sidesNat (paramsOf (3 * C.length) (numN C.length) (relabelTriples C) i)

theorem computableInPolyTime_length :
    ComputableInPolyTime (fun C : List (ℕ × ℕ × ℕ) => C.length) CyclicOrdering.encInstance
      encUnary :=
  ComputableInPolyTime.length_list _

theorem computableInPolyTime_const_mul_length (k : ℕ) :
    ComputableInPolyTime (fun C : List (ℕ × ℕ × ℕ) => k * C.length) CyclicOrdering.encInstance
      encUnary :=
  ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) computableInPolyTime_length

theorem computableInPolyTime_numN :
    ComputableInPolyTime (fun C : List (ℕ × ℕ × ℕ) => numN C.length) CyclicOrdering.encInstance
      encUnary := by
  unfold numN
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' (computableInPolyTime_const_mul_length 6)
      ((ComputableInPolyTime.unary_pow 4).comp (computableInPolyTime_const_mul_length 3)))
    (ComputableInPolyTime.const 1)

theorem computableInPolyTime_geneListUnary :
    ComputableInPolyTime geneListUnary CyclicOrdering.encInstance
      (encList (encList (encList encUnary))) := by
  have hg := (computableInPolyTime_const_mul_length 3).prod
    (computableInPolyTime_numN.prod computableInPolyTime_relabelTriples)
  have h2 := computableInPolyTime_sidesNat.comp
    (computableInPolyTime_paramsOf.comp ((hg.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)))
  exact ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (computableInPolyTime_const_mul_length 6)) h2

/-- The threshold for `m` triples on `n = 3m` elements, with `N = numN m`, in closed form. -/
def thresholdNat (m : ℕ) : ℕ :=
  6 * m * bFormula (3 * m) (numN m) +
    numN m * numN m * (m * (3 * ((3 * m).choose 2 - 1)) + 4 * m)

theorem thresholdNat_eq (m : ℕ) : thresholdNat m = threshold (3 * m) m (numN m) := by
  rw [thresholdNat, threshold, bCount_eq (show 0 < numN m from Nat.succ_pos _), sq]

theorem computableInPolyTime_thresholdNat : ComputableInPolyTime thresholdNat encUnary encNat := by
  have hm : ComputableInPolyTime (fun m : ℕ => m) encUnary encUnary := ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun m : ℕ => 3 * m) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hm
  have hN : ComputableInPolyTime numN encUnary encUnary := by
    unfold numN
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) hm)
        ((ComputableInPolyTime.unary_pow 4).comp hn)) (ComputableInPolyTime.const 1)
  have hmb := ComputableInPolyTime.unary_to_binary.comp hm
  have hnb := ComputableInPolyTime.unary_to_binary.comp hn
  have hNb := ComputableInPolyTime.unary_to_binary.comp hN
  have c2n := ComputableInPolyTime.binary_choose' hn (ComputableInPolyTime.const 2)
  have c2N := ComputableInPolyTime.binary_choose' hN (ComputableInPolyTime.const 2)
  have c3N := ComputableInPolyTime.binary_choose' hN (ComputableInPolyTime.const 3)
  have c4N := ComputableInPolyTime.binary_choose' hN (ComputableInPolyTime.const 4)
  have k : ∀ c : ℕ, ComputableInPolyTime (fun _ : ℕ => c) encUnary encNat :=
    fun c => ComputableInPolyTime.const c
  unfold thresholdNat bFormula
  simp only [Function.comp_def] at hmb hnb hNb
  refine ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (k 6) hmb) ?_) (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mul' hNb hNb) ?_)
  · refine ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' ?_ ?_) ?_) ?_) ?_) ?_
    · exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' (k 2) c2n) c2N
    · exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mul' (k 2) hnb) hNb) c2N
    · exact ComputableInPolyTime.binary_mul' c2N c2N
    · exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' (k 2) hnb) c3N
    · exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' (k 2) hNb) c3N
    · exact ComputableInPolyTime.binary_mul' (k 2) c4N
  · exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hmb
      (ComputableInPolyTime.binary_mul' (k 3) (ComputableInPolyTime.binary_sub' c2n (k 1))))
      (ComputableInPolyTime.binary_mul' (k 4) hmb)

/-- The triples have distinct elements. -/
def distinctB (C : List (ℕ × ℕ × ℕ)) : Bool :=
  C.all fun t => (t.1 != t.2.1) && (t.2.1 != t.2.2) && (t.2.2 != t.1)

theorem computableInPolyTime_distinctB :
    ComputableInPolyTime distinctB CyclicOrdering.encInstance encBool := by
  unfold distinctB CyclicOrdering.encInstance
  polytime

/-- **The construction** (Lafond, Scornavacca 2019, proof of Theorem 1), on an instance of Cyclic
Ordering given by its triples of natural numbers: the number `n + (N + N)` of leaves, the gene trees
and the threshold, for the `m` triples renamed to elements below `n = 3m`; and the instance with no
leaf, no gene tree and threshold `1` when a triple repeats an element. -/
def toInstance (C : List (ℕ × ℕ × ℕ)) : ℕ × List (List (List ℕ)) × ℕ :=
  if distinctB C then
    (3 * C.length + (numN C.length + numN C.length), geneListUnary C, thresholdNat C.length)
  else (0, [], 1)

/-- **The construction runs in polynomial time** (`lafond2019:polytime`, Lafond, Scornavacca 2019,
proof of Theorem 1: "It is straightforward to see that the construction of `T` from `S` and `C` can
be carried out in polynomial time"). -/
theorem computableInPolyTime_toInstance :
    ComputableInPolyTime toInstance CyclicOrdering.encInstance
      (encProd encNat (encProd (encList (encList (encList encNat))) encNat)) := by
  have hconv : ComputableInPolyTime (id : List (List (List ℕ)) → List (List (List ℕ)))
      (encList (encList (encList encUnary))) (encList (encList (encList encNat))) := by
    simpa using ComputableInPolyTime.map (ComputableInPolyTime.map
      (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary))
  have hs : ComputableInPolyTime
      (fun C : List (ℕ × ℕ × ℕ) => 3 * C.length + (numN C.length + numN C.length))
      CyclicOrdering.encInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add'
      (computableInPolyTime_const_mul_length 3)
      (ComputableInPolyTime.unary_add' computableInPolyTime_numN computableInPolyTime_numN))
  unfold toInstance
  exact ComputableInPolyTime.ite' computableInPolyTime_distinctB
    (hs.prod ((hconv.comp computableInPolyTime_geneListUnary).prod
      (computableInPolyTime_thresholdNat.comp computableInPolyTime_length)))
    (ComputableInPolyTime.const _)

end External.LafondScornavacca2019
