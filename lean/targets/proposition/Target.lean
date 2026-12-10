import Mathlib

open Filter Polynomial
open scoped BigOperators

/-- Zhang–Zhao, arXiv:2408.15506v1, Proposition 1.1 and formula (1.1).
    The polynomial and moment definitions follow the pinned TrureTuring formalization. -/
noncomputable def SpeyerNormality.g (n d : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.Icc 1 (min d (n - d)),
    C (((n - i - 1).factorial : ℝ) /
      ((d - i).factorial * (n - d - i).factorial * (i - 1).factorial)) * X ^ i

noncomputable def SpeyerNormality.mu (f : Polynomial ℝ) : ℝ :=
  (derivative f).eval 1 / f.eval 1

noncomputable def SpeyerNormality.sigmaSq (f : Polynomial ℝ) : ℝ :=
  (derivative (derivative f)).eval 1 / f.eval 1 +
    SpeyerNormality.mu f - SpeyerNormality.mu f ^ 2

noncomputable def SpeyerNormality.sigma (f : Polynomial ℝ) : ℝ :=
  Real.sqrt (SpeyerNormality.sigmaSq f)

noncomputable def SpeyerNormality.prob (f : Polynomial ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then f.coeff k.toNat / f.eval 1 else 0

/-- The uniform central limit in §4, pp. 8–9. -/
def SpeyerNormality.CLT (f : ℕ → Polynomial ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ℝ,
    |(∑ k ∈ (Finset.range ((f n).natDegree + 1)).filter
        (fun k : ℕ) => (k : ℝ) ≤ SpeyerNormality.mu (f n) + t * SpeyerNormality.sigma (f n)),
        SpeyerNormality.prob (f n) k) -
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t| < ε

/-- The uniform local limit with the integer floor in §4, p. 9. -/
def SpeyerNormality.LLT (f : ℕ → Polynomial ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : ℝ,
    |SpeyerNormality.sigma (f n) *
        SpeyerNormality.prob (f n) ⌊SpeyerNormality.mu (f n) + t * SpeyerNormality.sigma (f n)⌋ -
      ProbabilityTheory.gaussianPDFReal 0 1 t| < ε

/-- Conjecture 4.8, p. 13, on the integer ranks in §1, pp. 1–2. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ → ℕ,
    (∀ᶠ n in atTop, 1 ≤ d n ∧ d n ≤ n / 2) → Tendsto d atTop atTop →
    SpeyerNormality.CLT (fun n => SpeyerNormality.g n (d n)) ∧
      SpeyerNormality.LLT (fun n => SpeyerNormality.g n (d n))
