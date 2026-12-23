# equal-runs

Lean 4 proofs of two results about words of 0s and 1s.

## Equal runs minimize every rising cost of recent matches

Repeat a word of 0s and 1s forever, and fix a window size r ≥ 1. At each position, let b be the number of the r positions just before it that hold the same bit. Give that position the cost φ(b), where φ is any function that never decreases. Then no repeating word has a lower average cost than the best word made of two equal runs, 0<sup>R</sup>1<sup>R</sup> repeated, for some R with r/2 < R ≤ r. The function φ need not be convex. If it may decrease, the claim fails.

Two cases of it were conjectured:

- **φ(b) = b.** The least average number of equal pairs at distances 1 to r is reached by two equal runs. Dębski, Lonc and Rzążewski conjectured this in 2017 ([Discrete Applied Mathematics 225](https://doi.org/10.1016/j.dam.2017.03.017), [arXiv:1711.05091](https://arxiv.org/abs/1711.05091)). Two manuscripts posted in late 2026, not yet refereed, give or announce proofs of this case: a [Diderot preprint](https://projectdiderot.com/papers/6a01c68e-4dc8-4e58-bb7f-9c645a38bbac) and [one by Czajkowski](https://github.com/radoslawcz/chromatic-windows).
- **A logarithmic φ.** This gives the min-entropy rate of a family of binary sources. Blanco-Romero and Almenares Mendoza stated it as Conjecture 22 of [arXiv:2612.24304](https://arxiv.org/abs/2612.24304) (December 2026) and proved it for windows up to 5. For larger windows they wrote that "it remains open whether any periodic word has lower logarithmic cost than the best word with two equal runs."

On 22 December 2026, Christian Rolando posted [a record on Zenodo](https://zenodo.org/records/25521025), not yet refereed, with [Lean code](https://github.com/LegatronX/equal-runs-min-entropy-lean). It proves the main theorem for words in which every two neighboring runs together have length at least r, and, with computer certificates, Conjecture 22 for windows up to 25. None of our proofs uses it.

In Lean this is `EqualRuns.Word.Convex.minimum` in [`EqualRuns/Word/Convex/Minimum.lean`](EqualRuns/Word/Convex/Minimum.lean). There costs may take values in any linearly ordered commutative ring. The theorem says: for every `r ≥ 1` and every `φ` that is nondecreasing on `0, …, r`, there is a run length `R` with `r/2 < R ≤ r` such that every word `f` of every positive period `n` satisfies `n · Σ(0^R 1^R) ≤ 2R · Σ(f)`, where `Σ` adds the costs over one period. Dividing by `2R · n` gives the comparison of averages.

## The maximum cut of every power of a cycle and of a path

The rth power of a cycle C<sub>n</sub> joins every two vertices at distance at most r around the cycle. The rth power of a path P<sub>n</sub> does the same along the path. A cut splits the vertices into two sets, and its size is the number of edges between them. Coloring the vertices 0 and 1 turns a cut into a word, so a large cut is a word with few equal bits close together.

- **Cycles.** For every n > 2r, some maximum cut of C<sub>n</sub><sup>r</sup> has an even number of runs whose lengths differ by at most one. Its size has a formula. For each even m with 2 ≤ m ≤ 2n/(r + 1), divide n into m whole numbers a that differ by at most one, and add up a² − (r + 1)a + r(r + 1)/2 over them. The maximum cut is r·n minus the least of these sums. For r = 2 the value was known: Poljak and Turzík found it, and Mohar and Poljak (1990) state it.
- **Paths.** For n ≥ r + 2, the maximum cut of P<sub>n</sub><sup>r</sup> is the larger of two explicit maxima over the lengths of the end runs and the number of inner runs. For n ≤ r + 1 the graph is complete, and the maximum cut is ⌊n/2⌋·⌈n/2⌉. [Alcón and others](https://cdm.ucalgary.ca/article/view/72392) (2024) found the values for r ≤ 5 and for some other lengths. They asked when one of their canonical cuts, whose inner runs all have the same length, is maximum, and noted that an answer would also give a formula for the maximum cut. This theorem gives such a formula directly, and for each n and r it reduces their question to a comparison of explicit numbers.

In Lean: `EqualRuns.Word.Cut.maximumCut` in [`EqualRuns/Word/Cut/Exact.lean`](EqualRuns/Word/Cut/Exact.lean), and `EqualRuns.Word.Cut.Path.maximumPath` (n ≥ r + 2) and `EqualRuns.Word.Cut.Path.completePath` (n ≤ r + 1) in [`EqualRuns/Word/Cut/Paths.lean`](EqualRuns/Word/Cut/Paths.lean).

## Other theorems

`EqualRuns.Word.Convex.charging`, `EqualRuns.Word.Convex.runs` and `EqualRuns.Word.Convex.mixture` are the steps of the proof of the main theorem. `EqualRuns.Word.allPeriods` and `EqualRuns.Word.attain` give its case φ(b) = b with the best run length, and `EqualRuns.Word.Graph.minimum` states that case for closed walks in the de Bruijn graph. `EqualRuns.Word.Graph.conjecture`, in [`EqualRuns/Word/Conjecture.lean`](EqualRuns/Word/Conjecture.lean), states the conjecture of Dębski, Lonc and Rzążewski in their own terms: the least mean weight of a cycle in their de Bruijn graph, with their edge weights, equals their z<sub>k</sub>, the least of (C(t, 2) + C(k − t + 1, 2))/t over k/2 ≤ t ≤ k + 1. `EqualRuns.Word.Convex.balanced` and `EqualRuns.Word.Convex.candidate` restate the main theorem for any cost that never increases with the number of positions in the window that hold the other bit, the form that the min-entropy question takes. [`Checks.lean`](Checks.lean) prints the axioms of every theorem and lemma that the papers cite.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan). The file `lean-toolchain` selects Lean 4.34.1. The project uses only Lean's standard library.

```sh
lake build
lake env lean Checks.lean
lake env leanchecker --fresh EqualRuns
```

`lake build` checks every proof. `Checks.lean` prints the axioms each cited theorem depends on: none uses more than `propext`, `Classical.choice` and `Quot.sound`, and none uses `sorry`. `leanchecker` replays every declaration in Lean's kernel.

## Papers

Two papers by James Ide, posted as preprints on Zenodo in December 2026, describe these results:

- [Equal runs minimize every nondecreasing cost of recent matches](https://doi.org/10.5281/zenodo.25547838)
- [The maximum cut of every power of a cycle and of a path](https://doi.org/10.5281/zenodo.25548152)

Both cite commit `3c864ee`, the version of this repository that they describe.

## How this was made

These results were found and formalized with AI models, OpenAI's GPT (in Codex) and Anthropic's Claude (in Claude Code), working under the direction of James Ide. Lean checks every theorem in this repository.

## License

MIT. See [LICENSE](LICENSE).
