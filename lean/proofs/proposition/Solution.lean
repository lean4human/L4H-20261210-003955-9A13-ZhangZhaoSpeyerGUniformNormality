-- trureturing-ref: b253d330cf4d798996da941c53ba792e34f46e40
import Target
import D5.S3.Combinatorics.Matroids.SpeyerUniformNormality

open D5.S3.Combinatorics.Matroids
open D5.S3.Analytic.Probability

private theorem speyerNormalityCDF (t : ℝ) :
    StatLean.HypothesisTesting.stdNormalCDF t =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t := by
  rw [ProbabilityTheory.cdf_eq_real]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro d hadm hd
  obtain ⟨hCLT, hLLT⟩ :=
    D5.S3.Combinatorics.Matroids.SpeyerUniformNormality.result d hadm hd
  constructor
  · simpa only [SpeyerNormality.CLT, BernoulliTriangularLimits.CLT,
      SpeyerNormality.g, SpeyerUniformNormality.g, SpeyerNormality.mu,
      BernoulliTriangularLimits.mu, SpeyerNormality.sigma,
      BernoulliTriangularLimits.sigma, SpeyerNormality.sigmaSq,
      BernoulliTriangularLimits.sigmaSq, SpeyerNormality.prob,
      BernoulliTriangularLimits.prob, speyerNormalityCDF] using hCLT
  · simpa only [SpeyerNormality.LLT, BernoulliTriangularLimits.LLT,
      SpeyerNormality.g, SpeyerUniformNormality.g, SpeyerNormality.mu,
      BernoulliTriangularLimits.mu, SpeyerNormality.sigma,
      BernoulliTriangularLimits.sigmaSq, SpeyerNormality.sigmaSq,
      SpeyerNormality.prob, BernoulliTriangularLimits.prob,
      StatLean.HypothesisTesting.stdNormalPDF_eq_gaussianPDFReal] using hLLT
