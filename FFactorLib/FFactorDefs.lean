/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# A copy of `q(S, T)` used by the auxiliary files of the f-factor theorem

`FFactor.oddCnt` is definitionally the same expression as `FFactor.oddCount`.
-/

@[expose] public section

open Finset SimpleGraph

namespace FFactor

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Auxiliary copy of `q(S, T)`. -/
noncomputable def oddCnt (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V) : ℕ :=
  Nat.card {c : (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).ConnectedComponent //
    Odd (∑ w ∈ univ.filter (fun w : ↥(((S ∪ T : Finset V) : Set V)ᶜ) =>
        (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).connectedComponentMk w = c),
      (f w + #{t ∈ T | G.Adj w t}))}

end FFactor
