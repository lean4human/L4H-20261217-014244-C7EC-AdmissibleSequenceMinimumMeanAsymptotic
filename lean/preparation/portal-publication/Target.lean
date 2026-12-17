import Mathlib

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Adapted from FormalConjectures/ErdosProblems/1204.lean at
-- 9bc65daced6ad17f08f3fada894af359ce75c38b.

/-- A finite set is admissible when it omits a residue class modulo every prime. -/
def e1204IsAdmissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ a ∈ S, (a : ZMod p) ≠ r

open Filter Asymptotics

/-- The least sum of the elements of an admissible set of size k. -/
noncomputable def e1204MinSum (k : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ S : Finset ℕ, S.card = k ∧ e1204IsAdmissible S ∧ S.sum (fun a ↦ a) = s}

/-- The minimum mean for positive k, with division in the reals. -/
noncomputable def e1204MinMean (k : ℕ) : ℝ :=
  (e1204MinSum k : ℝ) / (k : ℝ)

def wishpool_target_prop : Prop :=
  (fun k : ℕ ↦ e1204MinMean k) ~[atTop]
    (fun k : ℕ ↦ (k : ℝ) * Real.log (k : ℝ) / 2)
