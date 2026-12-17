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

Adapted from the Challenge.lean file in Rivka Lipkovitz's Palomar submission
at commit 38d5164065e85d6ef02d1c39253389da1ca64fff. The submission credits
OpenAI Codex with developing the argument and Lean code. This adaptation
uses Mathlib directly, qualifies the definitions, and records the conclusion
as a closed proposition. The upstream submission credits Formal Conjectures
for the definitions of f and F.
-/

open MeasureTheory Real
open scoped BigOperators

/-- For each distinct prime divisor of `n`, sum its largest power at most `n`. -/
def Erdos878Equality.f (n : ℕ) : ℕ :=
  n.primeFactors.sum (fun p => p ^ Nat.log p n)

open scoped Classical in
/-- The largest sum of pairwise coprime terms in `[2, n]` whose prime divisors divide `n`. -/
noncomputable def Erdos878Equality.F (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).powerset.filter fun A ↦
    A ⊆ Finset.Icc 2 n ∧
      (A : Set ℕ).Pairwise (fun a b ↦ Nat.Coprime a b) ∧
      ∀ a ∈ A, ∀ p, p.Prime → p ∣ a → p ∣ n).sup fun A ↦ ∑ a ∈ A, a

/-- Count the positive integers less than `x` at which the two sums agree. -/
noncomputable def Erdos878Equality.E (x : ℕ) : ℝ :=
  ((Finset.Ico 1 x).filter fun n ↦ Erdos878Equality.f n = Erdos878Equality.F n).card

/-- The threshold for the largest prime in the cofactor decomposition. -/
noncomputable def Erdos878Equality.cofactorThreshold (x : ℕ) : ℝ :=
  Real.exp (Real.log (x : ℝ) ^ (2 / 3 : ℝ))

/-- The maximum number of distinct prime factors allowed in the cofactor. -/
noncomputable def Erdos878Equality.omegaCutoff (x : ℕ) : ℕ :=
  ⌊Real.log (x : ℝ) ^ (1 / 20 : ℝ)⌋₊

/-- The fixed prime factors of the cofactor and the one variable base. -/
abbrev Erdos878Equality.CofactorIndex (m : ℕ) := Option {p : ℕ // p ∈ m.primeFactors}

/-- The real bases used to test candidate summands. -/
def Erdos878Equality.cofactorBase (m : ℕ) (u : ℝ) : Erdos878Equality.CofactorIndex m → ℝ
  | none => u
  | some p => p.val

/-- The exponents needed by every summand no greater than `x`. -/
abbrev Erdos878Equality.CofactorExponents (x m : ℕ) :=
  Erdos878Equality.CofactorIndex m → Fin (Nat.log 2 x + 1)

/-- A candidate product of the fixed bases and the variable base. -/
noncomputable def Erdos878Equality.cofactorValue (x m : ℕ) (u : ℝ)
    (a : Erdos878Equality.CofactorExponents x m) : ℝ :=
  ∏ i, Erdos878Equality.cofactorBase m u i ^ (a i).val

/-- The largest permitted exponent for base `b` at the real endpoint `N`. -/
noncomputable def Erdos878Equality.realPrimeExponent (x : ℕ) (b N : ℝ) : ℕ :=
  ((Finset.range (Nat.log 2 x + 1)).filter fun k ↦ b ^ k ≤ N).sup id

/-- Compare each candidate product in `[2, m * u]` with the pure powers of its active bases. -/
def Erdos878Equality.cofactorGood (x m : ℕ) (u : ℝ) : Prop :=
  ∀ a : Erdos878Equality.CofactorExponents x m,
    2 ≤ Erdos878Equality.cofactorValue x m u a →
    Erdos878Equality.cofactorValue x m u a ≤ (m : ℝ) * u →
    Erdos878Equality.cofactorValue x m u a ≤
      ∑ i, if (a i).val = 0 then 0 else
        Erdos878Equality.cofactorBase m u i ^
          Erdos878Equality.realPrimeExponent x (Erdos878Equality.cofactorBase m u i) ((m : ℝ) * u)

/-- The lower endpoint for the variable base, with greatest prime factor defaulting to zero. -/
noncomputable def Erdos878Equality.cofactorLower (m : ℕ) (Y : ℝ) : ℝ :=
  max Y ((m.primeFactors.sup id : ℕ) : ℝ)

/-- The upper endpoint for the variable base. -/
noncomputable def Erdos878Equality.cofactorUpper (x m : ℕ) : ℝ := (x : ℝ) / m

/-- Cofactors which meet the size and prime-factor cutoffs. -/
noncomputable def Erdos878Equality.cofactorIndices (x K : ℕ) (Y : ℝ) : Finset ℕ :=
  (Finset.Ico 1 x).filter fun m ↦ m.primeFactors.card ≤ K ∧ Y < Erdos878Equality.cofactorUpper x m

/-- The logarithmic integral over the part of the open interval passing the cofactor test. -/
noncomputable def Erdos878Equality.cofactorIntegral (x m : ℕ) (l r : ℝ) : ℝ :=
  ∫ u in {u | u ∈ Set.Ioo l r ∧ Erdos878Equality.cofactorGood x m u}, (log u)⁻¹

/-- The finite sum of logarithmic integrals in the answer to part (iv). -/
noncomputable def Erdos878Equality.cofactorAnswer (x : ℕ) : ℝ :=
  ∑ m ∈ Erdos878Equality.cofactorIndices x (Erdos878Equality.omegaCutoff x)
      (Erdos878Equality.cofactorThreshold x),
    Erdos878Equality.cofactorIntegral x m
      (Erdos878Equality.cofactorLower m (Erdos878Equality.cofactorThreshold x))
      (Erdos878Equality.cofactorUpper x m)

/-- The equality count has the explicit asymptotic formula of Erdős problem 878(iv). -/
def wishpool_target_prop : Prop :=
  Asymptotics.IsEquivalent Filter.atTop Erdos878Equality.E Erdos878Equality.cofactorAnswer
