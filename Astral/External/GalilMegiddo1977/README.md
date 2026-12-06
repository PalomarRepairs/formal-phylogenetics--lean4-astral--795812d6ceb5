# Galil, Megiddo 1977

Z. Galil, N. Megiddo, *Cyclic ordering is NP-complete*, Theor. Comput. Sci. 5 (1977) 179-182,
[doi:10.1016/0304-3975(77)90005-6](https://doi.org/10.1016/0304-3975(77)90005-6).

## The statement

- [`External.GalilMegiddo1977.cyclicOrdering_npComplete`](NPComplete.lean#L22) (`galil1977:np-complete`): Cyclic Ordering,
  on lists of triples of natural numbers encoded in binary, is in NP and NP-hard, with polynomial
  time on multi-tape Turing machines.

## How the paper uses it

Mirarab et al. 2014 cite the NP-hardness of MQSST; its proof is Lafond and Scornavacca's reduction
from Cyclic Ordering ([`../LafondScornavacca2019`](../LafondScornavacca2019)), which starts from
this theorem. [`Astral.mqsst_npHard`](../../Approach/NPHard.lean#L375) ([`Astral/Approach/NPHard.lean`](../../Approach/NPHard.lean))
composes the two.

## The proof

The theorem of the package [lean4-complexity](https://github.com/vltanh/lean4-complexity),
[`CyclicOrdering.problem_npComplete`](https://github.com/vltanh/lean4-complexity/blob/4df0fac3d9cc910dd1a3b5ac6b7b48bcd0e9e375/Complexity/CyclicOrdering/GalilMegiddo/NPComplete.lean#L398), which proves the source's Lemma 1, Corollary 2 and Theorem 3 by
its arguments, on the polynomial-time computation, NP and the NP-completeness of 3-SAT of the
[CSLib frontier library](https://github.com/cslib-community/cslib-frontier).
