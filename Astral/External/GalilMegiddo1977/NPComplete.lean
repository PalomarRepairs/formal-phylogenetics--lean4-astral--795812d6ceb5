module

public import Complexity.CyclicOrdering.GalilMegiddo.NPComplete

/-!
# Cyclic Ordering is NP-complete

Z. Galil, N. Megiddo, *Cyclic ordering is NP-complete*, Theor. Comput. Sci. 5 (1977) 179–182. The
statement, on instances given as lists of triples of natural numbers in binary, proved by the
package lean4-complexity (`CyclicOrdering.problem_npComplete`), which follows the source's
arguments.
-/

@[expose] public section

namespace External.GalilMegiddo1977

open Cslib.Complexity

/-- **Cyclic Ordering is NP-complete** (`galil1977:np-complete`, Galil, Megiddo 1977): in NP, and
every problem of NP reduces to it in polynomial time. -/
theorem cyclicOrdering_npComplete :
    NPComplete CyclicOrdering.encInstance CyclicOrdering.problem :=
  CyclicOrdering.problem_npComplete

end External.GalilMegiddo1977
