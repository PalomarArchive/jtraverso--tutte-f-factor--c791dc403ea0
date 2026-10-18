/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import FFactorLib.FFactor

/-!
# Proofs of the statements in `Challenge.lean`

The theorem is proved in `FFactorLib/` (namespace `FFactor`). Necessity (`FFactorNec.lean`): every
component `C` counted by `q(S, T)` has an `H`-edge to `S` or a `G`-edge to `T` outside `H`, by a
parity (handshake) argument; counting these edges gives the inequality. Sufficiency: Tutte's
gadget (`FFactorGadget.lean`), whose perfect matchings are the f-factors of `G`, and Mathlib's
Tutte theorem `SimpleGraph.tutte`; a Tutte violator of minimal size of the gadget is normalised
(`FFactorComp.lean`, `FFactorSuff.lean`) and turned into disjoint sets `S, T` violating the
condition (`FFactorCount.lean`). The definition `oddCount` below is the same as `FFactor.oddCount`
in the library.
-/

@[expose] public section

open Finset SimpleGraph

namespace TutteFactor

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- `q(S, T)`: the number of connected components `C` of `G − (S ∪ T)` such that
`∑_{v ∈ C} f v + e(C, T)` is odd, where `e(C, T)` counts the edges between `C` and `T`. -/
noncomputable def oddCount (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V) : ℕ :=
  Nat.card {c : (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).ConnectedComponent //
    Odd (∑ w ∈ univ.filter (fun w : ↥(((S ∪ T : Finset V) : Set V)ᶜ) =>
        (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).connectedComponentMk w = c),
      (f w + #{t ∈ T | G.Adj w t}))}

/-- **Tutte's f-factor theorem.** A finite simple graph `G` has a spanning subgraph `H` with
`deg_H v = f v` for every vertex `v` if and only if, for all disjoint vertex sets `S` and `T`,
`q(S, T) ≤ ∑_{v ∈ S} f v − ∑_{v ∈ T} f v + ∑_{v ∈ T} deg_{G − S} v`. -/
theorem tutte_f_factor (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) :
    (∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧ ∀ v, H.degree v = f v) ↔
      ∀ S T : Finset V, Disjoint S T →
        (oddCount G f S T : ℤ) ≤ ∑ v ∈ S, (f v : ℤ) - ∑ v ∈ T, (f v : ℤ) +
          ∑ v ∈ T, (#{u ∈ G.neighborFinset v | u ∉ S} : ℤ) :=
  FFactor.tutte_f_factor G f

end TutteFactor
