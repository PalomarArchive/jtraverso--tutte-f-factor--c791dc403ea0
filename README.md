# Tutte's f-factor theorem in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

Let `G` be a finite simple graph and `f : V → ℕ`. An *f-factor* of `G` is a spanning subgraph
`H ≤ G` with `deg_H v = f v` for every vertex `v`. For disjoint vertex sets `S` and `T`, let
`q(S, T)` (`TutteFactor.oddCount`) be the number of connected components `C` of `G − (S ∪ T)` for
which `∑_{v ∈ C} f v + e(C, T)` is odd, where `e(C, T)` is the number of edges between `C` and
`T`.

* `TutteFactor.tutte_f_factor`, **Tutte's f-factor theorem (1952, 1954)**. `G` has an f-factor if
  and only if, for all disjoint `S` and `T`,

  `q(S, T) ≤ ∑_{v ∈ S} f v − ∑_{v ∈ T} f v + ∑_{v ∈ T} deg_{G − S} v`,

  where `deg_{G − S} v` is the number of neighbours of `v` outside `S`.

The case `f ≡ 1` is Tutte's 1-factor theorem (taking `T = ∅` gives Tutte's condition), which is
in Mathlib (`SimpleGraph.tutte`); the general f-factor theorem is not.

## Files

- [`Challenge.lean`](Challenge.lean): the audited statement and the definition of `q(S, T)`. It
  imports only Mathlib.
- [`Solution.lean`](Solution.lean) and [`FFactorLib/`](FFactorLib): the proofs.
- [`comparator.json`](comparator.json): the theorem that is compared (the comparator also checks,
  declaration by declaration, every definition its statement uses, including `oddCount`).
- [`MATHLIB_DEFINITIONS.md`](MATHLIB_DEFINITIONS.md): verbatim copies of the Mathlib definitions
  used.
- [`formalization.yaml`](formalization.yaml): provenance, sources and process.

## How the proof goes

* **Necessity.** Let `H` be an f-factor. For a component `C` counted by `q(S, T)`, summing
  `deg_H` over `C` shows that `C` has an `H`-edge to `S` or a `G`-edge to `T` that is not in `H`
  (otherwise `∑_C f + e(C, T)` would be even). Counting these edges at `S` and at `T` gives the
  inequality.
* **Sufficiency.** Tutte's gadget: replace each vertex `v` by one vertex for each incident edge
  and `deg v − f v` inner vertices. The f-factors of `G` correspond to the perfect matchings of
  the gadget. If there is none, Mathlib's `SimpleGraph.tutte` gives a Tutte violator. A violator
  of minimal size can be normalised so that, at each vertex `v`, it contains either all inner and
  no outer vertices (put `v` in `T`), all outer and no inner vertices (put `v` in `S`), or none.
  Counting the odd components of the gadget minus the violator then shows that `S, T` violate the
  condition.

## Sources

* W. T. Tutte, *The factors of graphs*, Canad. J. Math. 4 (1952) 314–328,
  doi:10.4153/CJM-1952-028-2.
* W. T. Tutte, *A short proof of the factor theorem for finite graphs*, Canad. J. Math. 6 (1954)
  347–352, doi:10.4153/CJM-1954-033-3 (the gadget reduction to the 1-factor theorem).

## Authorship and use of AI

The author chose the result. The statement and proof plan were written with Claude in Claude
Code. Harmonic's Aristotle produced the proofs, which were audited and rebuilt locally. Lean
checks everything mechanically. See `formalization.yaml`.

## Building

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```bash
lake exe cache get
lake build
```
