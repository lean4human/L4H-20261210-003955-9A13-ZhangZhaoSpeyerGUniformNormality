-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.Matroids.SpeyerUniformNormality

open Polynomial
open scoped BigOperators
open D5.S3.Combinatorics.Matroids
open D5.S3.Analytic.Probability

private theorem speyerNormalityCDF (t : ℝ) :
    StatLean.HypothesisTesting.stdNormalCDF t =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by
  rw [ProbabilityTheory.cdf_eq_real]
  rfl

private theorem speyerNormalityMu (f : Polynomial ℝ) :
    SpeyerNormality.mu f = BernoulliTriangularLimits.mu f := rfl

private theorem speyerNormalitySigma (f : Polynomial ℝ) :
    SpeyerNormality.sigma f = BernoulliTriangularLimits.sigma f := rfl

private theorem speyerNormalityProb (f : Polynomial ℝ) (k : ℤ) :
    SpeyerNormality.prob f k = BernoulliTriangularLimits.prob f k := by
  by_cases hk : 0 ≤ k
  · simp only [SpeyerNormality.prob, BernoulliTriangularLimits.prob, if_pos hk]
  · simp only [SpeyerNormality.prob, BernoulliTriangularLimits.prob, if_neg hk]

private theorem speyerNormalityCentralMass (f : Polynomial ℝ) (t : ℝ) :
    (∑ k ∈ (Finset.range (f.natDegree + 1)).filter
        (fun k : ℕ => (k : ℝ) ≤ SpeyerNormality.mu f + t * SpeyerNormality.sigma f),
        SpeyerNormality.prob f k) =
    (∑ k ∈ (Finset.range (f.natDegree + 1)).filter
        (fun k : ℕ => (k : ℝ) ≤
          BernoulliTriangularLimits.mu f + t * BernoulliTriangularLimits.sigma f),
        BernoulliTriangularLimits.prob f k) := by
  apply Finset.sum_congr
  · ext k
    simp only [Finset.mem_filter, speyerNormalityMu, speyerNormalitySigma]
  · intro k _
    exact speyerNormalityProb f k

theorem wishpool_solution : wishpool_target_prop := by
  intro d hadm hd
  have hg : (fun n => SpeyerNormality.g n (d n)) =
      (fun n => SpeyerUniformNormality.g n (d n)) := by
    funext n
    rfl
  have hLimits : BernoulliTriangularLimits.CLT (fun n => SpeyerNormality.g n (d n)) ∧
      BernoulliTriangularLimits.LLT (fun n => SpeyerNormality.g n (d n)) := by
    rw [hg]
    exact SpeyerUniformNormality.result d hadm hd
  constructor
  · intro ε hε
    filter_upwards [hLimits.1 ε hε] with n hn
    intro t
    rw [speyerNormalityCentralMass, ← speyerNormalityCDF t]
    exact hn t
  · intro ε hε
    filter_upwards [hLimits.2 ε hε] with n hn
    intro t
    rw [speyerNormalityMu, speyerNormalitySigma, speyerNormalityProb,
      ← StatLean.HypothesisTesting.stdNormalPDF_eq_gaussianPDFReal t]
    exact hn t
