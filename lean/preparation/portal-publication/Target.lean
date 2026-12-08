import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Matrix.Mul

open Matrix

/-- The in-degree of vertex j for binary adjacency A. -/
def moutsinasB3Indegree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i, A i j

/-- The Euclidean residual for the transposed in-degree Laplacian. -/
noncomputable def moutsinasB3ForwardResidual {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  let M := (Matrix.diagonal (moutsinasB3Indegree A) - A)ᵀ
  ‖(WithLp.toLp 2 (M *ᵥ x - moutsinasB3Indegree A) : EuclideanSpace ℝ (Fin n))‖

/-- Forward levels minimize the residual, then minimize Euclidean norm. -/
def MoutsinasB3IsForwardLevels {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) : Prop :=
  (∀ x, moutsinasB3ForwardResidual A g ≤ moutsinasB3ForwardResidual A x) ∧
    ∀ x, (∀ y, moutsinasB3ForwardResidual A x ≤ moutsinasB3ForwardResidual A y) →
      ‖(WithLp.toLp 2 g : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖

/-- Each arc contributes one to the total. -/
def moutsinasB3ArcTotal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j

/-- One minus the mean of the forward level differences over all arcs. -/
noncomputable def moutsinasB3ForwardDemocracy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) : ℝ :=
  1 - (∑ i, ∑ j, A i j * (g j - g i)) / moutsinasB3ArcTotal A

/-- The vertices of S receive no arc from outside S. -/
def MoutsinasB3NoIncoming {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) : Prop :=
  ∀ i ∉ S, ∀ j ∈ S, A i j = 0

/-- The vertex set of a minimal source subgraph. -/
def MoutsinasB3MinimalSource {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ MoutsinasB3NoIncoming A S ∧
    ∀ T, T.Nonempty → T ⊂ S → ¬ MoutsinasB3NoIncoming A T

/-- A strongly connected subgraph on two vertices has both opposite arcs. -/
def MoutsinasB3SourcePair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) : Prop :=
  ∃ u v, u ≠ v ∧ S = {u, v} ∧ A u v = 1 ∧ A v u = 1

/-- Moutsinas et al., Conjecture B.3, second sentence. -/
def wishpool_target_prop : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, A i j = 0 ∨ A i j = 1) → (∀ i, A i i = 0) →
    moutsinasB3ArcTotal A = (m : ℝ) → 3 < m →
    ∀ g, MoutsinasB3IsForwardLevels A g →
      (moutsinasB3ForwardDemocracy A g = 2 / (m : ℝ) ↔
        (SimpleGraph.fromRel fun i j => A i j = 1).Connected ∧
        ∃ S, MoutsinasB3MinimalSource A S ∧ MoutsinasB3SourcePair A S ∧
          ∀ T, MoutsinasB3MinimalSource A T → T ≠ S → T.card = 1)
