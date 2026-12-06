# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization, chose its scope (the
  ASTRAL methods and their theory, in the collection of lean4-phylogenetics) and decided the
  questions of reading that the inventory raised.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`), in Claude Code 2.1.337 (VS Code extension), in
  one session, with sub-agents of the same model. There was no draft: the formalization started from the
  scaffold of lean4-phylogenetics' `scripts/new_paper.py`.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.1, with the conventions of the collection (lean4-phylogenetics, `docs/CONVENTIONS.md`).
- Review: no person has reviewed the proofs. Sub-agents (Claude Opus 5.5), each other than the
  writer, reviewed the statements against the paper before the proofs, compared the formal proofs
  with the paper's arguments and answered the checklist of hidden assumptions, and searched the
  literature for the report.

## First formalization (2026-12-05)

How it was made:

- Phase 0 and the inventory (main session): the paper and its supplement, read from the published
  text; the collection's libraries searched for what the paper needs (the trees, quartet trees,
  ASTRAL's recursion and the multispecies coalescent of lean4-phylogenetics, the four-taxon
  probabilities and the marginalization of lean4-allman2011). Four questions of reading were put to
  the maintainer: MQSST over binary trees, the supplement's descriptions of "mapped" and of `QI` as
  errors, the NP-hardness to be formalized by a reduction, the running times as counts of
  operations.
- Statements (main session), then their independent review against the paper (one sub-agent),
  whose findings were applied before the baseline commit.
- Proofs (main session): the supplement's Lemma 1 and the counts at a node, the weights, the
  recursion, Theorem 1 and the running times, the cited results (from lean4-allman2011), Theorem 2,
  the median tree, the counterexamples; then the Challenge's bridge and the Solution.
- Verification (main session): the axiom audit, the route check, Comparator. The route check found
  proofs that reached the paper's claims by other steps than the paper's (the two nodes of a quartet
  tree from the root library's argument on rooted trees, the recursion's correctness from the root
  library's lemma, Theorem 2 and the median tree through intermediate lemmas); they were rewritten
  along the paper's routes, through a bridge between the nodes of rooted and unrooted trees.
- Independent comparison of the proofs with the paper (one sub-agent); its findings were applied
  (the marginalization stated as a cited result, Lemma 1 without the binary hypothesis, the
  conventions of the counts of operations).
- Cleanup, the audit of the paper and the documents (main session), with a literature search (one
  sub-agent); the report's findings were checked against the paper's text by one sub-agent, and its
  account of the literature by another, which delegated part of the bibliography to a helper.

Figures, from 2026-12-05 14:42 CST (UTC-06:00) to the commit that completes [`REPORT.md`](REPORT.md):

- elapsed time: 2.9 hours (14:42 to 17:35 CST), in one session, which a summary of the context
  continued once;
- sub-agents: 6 (5 launched by the main session: the statement reviewer, the proof reviewer, the
  literature search, and the two checkers of the report; 1 launched by a checker), at most 2 running
  at once, 1.6 hours of working time in total; they read and searched, and did not build;
- sub-agents: 414 tool calls; tokens: 0.41 M output, 1.37 M input, 46 M cache reads;
- main session: 469 tool calls; tokens: 0.90 M output, 1.53 M input, 226 M cache reads;
- model calls: Claude Opus 5.5, 460 by the main session and 358 by the sub-agents.

The figures come from the session transcript (the skill's `scripts/session_stats.py`). They leave
out the maintainer's time, the questions on the ASTRAL family that preceded the request, and the
work after the commit that completes the report (these credits, the packaging checks).

## The NP-hardness (2026-12-05)

The paper cites the NP-hardness of MQSST. The maintainer decided that it be formalized by a
reduction, then that the whole proof be formalized, its general part in a package of its own,
[lean4-complexity](https://github.com/vltanh/lean4-complexity).

- Lafond and Scornavacca's reduction (main session): its correctness, with a converse that does not
  use their Lemma 3 (the report, Section 11), stated for the paper's score; then an independent
  review against the published paper (one sub-agent), whose findings were applied.
- Galil and Megiddo's Theorem 3 (main session, in lean4-complexity), by the source's arguments,
  with its table of orderings checked by the kernel.
- Polynomial time: a search for Lean libraries of complexity theory found that the CSLib frontier
  library, on this project's versions of Lean and Mathlib, proves the Cook–Levin theorem and the
  NP-completeness of 3-SAT with three distinct variables per clause, with combinators that certify
  polynomial time on multi-tape Turing machines. lean4-complexity requires it: there the reduction of
  Galil and Megiddo is computed, certified and proved correct through Theorem 3, Cyclic Ordering is
  proved in NP and NP-complete, and the result is packaged for Palomar.
- In this repository (main session): the closed form of `|B(T)|`, the construction computed on
  lists and certified polynomial-time, the transport of trees and scores along a renaming of the
  species, the encoded decision problem and its NP-hardness.
- Verification: the audits and the route checks of both repositories, Comparator, Palomar's local
  checks; the new statements reviewed by one sub-agent, which found no error and suggested an
  example that exercises chained inference, added to lean4-complexity's Palomar entry.

Figures, from 2026-12-05 17:45 CST, after the first publication, to 22:45 CST:

- elapsed time: 5.0 hours, in the same session, continued across summaries of the context;
- sub-agents: 2 (the reviewer of the reduction and the reviewer of the new statements), one at a
  time, 0.2 hours of working time; they read and searched, and did not build;
- sub-agents: 60 tool calls; tokens: 0.06 M output, 0.34 M input, 6 M cache reads;
- main session: 439 tool calls; tokens: 0.65 M output, 1.20 M input, 167 M cache reads.

