import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators

/-- The number of matrix indices carrying the label `b`. -/
def LaviConvexEntrywise.fiberSize {n r : ℕ} (c : Fin n → Fin r) (b : Fin r) : ℕ :=
  (Finset.univ.filter fun i => c i = b).card

/-- The matrix with a uniform doubly stochastic block on each nonempty fiber. -/
noncomputable def LaviConvexEntrywise.blockMatrix {n r : ℕ}
    (c : Fin n → Fin r) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if c j = c i then (LaviConvexEntrywise.fiberSize c (c i) : ℝ)⁻¹ else 0

/-- The partition score includes the baseline at zero. A zero size contributes zero. -/
noncomputable def LaviConvexEntrywise.partitionScore (n : ℕ) {r : ℕ}
    (f : ℝ → ℝ) (s : Fin r → ℕ) : ℝ :=
  (n : ℝ) ^ (2 : ℕ) * f 0 +
    ∑ b, (s b : ℝ) ^ (2 : ℕ) * (f ((s b : ℝ)⁻¹) - f 0)

/-- The finite partition formula for arbitrary convex entrywise objectives in Lavi §6.4. -/
def wishpool_target_prop : Prop :=
  ∀ (n r : ℕ), 1 ≤ r → r ≤ n → ∀ (f : ℝ → ℝ), ConvexOn ℝ (Set.Icc 0 1) f →
    (∀ s : Fin r → ℕ, (∑ b, s b) = n →
      ∃ c : Fin n → Fin r,
        (∀ b, LaviConvexEntrywise.fiberSize c b = s b) ∧
        LaviConvexEntrywise.blockMatrix c ∈ doublyStochastic ℝ (Fin n) ∧
        (LaviConvexEntrywise.blockMatrix c).rank ≤ r ∧
        (∑ i, ∑ j, f (LaviConvexEntrywise.blockMatrix c i j)) =
          LaviConvexEntrywise.partitionScore n f s) ∧
    ∃ s : Fin r → ℕ, (∑ b, s b) = n ∧
      (∀ t : Fin r → ℕ, (∑ b, t b) = n →
        LaviConvexEntrywise.partitionScore n f t ≤ LaviConvexEntrywise.partitionScore n f s) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A ∈ doublyStochastic ℝ (Fin n) → A.rank ≤ r →
        (∑ i, ∑ j, f (A i j)) ≤ LaviConvexEntrywise.partitionScore n f s
