import Target
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix

private theorem moutsinasB3Norm (v : Fin 5 → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 5))‖ = √(∑ i, v i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 1, 0, 0, 0;
       1, 0, 0, 0, 0;
       0, 0, 0, 1, 0;
       0, 0, 0, 0, 1;
       0, 0, 0, 0, 0]
  let g : Fin 5 → ℝ := ![0, 0, -1, 0, 1]
  let M := (Matrix.diagonal (moutsinasB3Indegree A) - A)ᵀ
  have binary : ∀ i j, A i j = 0 ∨ A i j = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have diagonalZero : ∀ i, A i i = 0 := by
    intro i
    fin_cases i <;> simp [A]
  have arcTotal : moutsinasB3ArcTotal A = (4 : ℝ) := by
    norm_num [moutsinasB3ArcTotal, A, Fin.sum_univ_succ]
  have indegree : moutsinasB3Indegree A = ![1, 1, 0, 1, 1] := by
    funext j
    fin_cases j <;> norm_num [moutsinasB3Indegree, A, Fin.sum_univ_succ]
  have operator : M =
      !![1, -1, 0, 0, 0;
         -1, 1, 0, 0, 0;
         0, 0, 0, 0, 0;
         0, 0, -1, 1, 0;
         0, 0, 0, -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M, indegree, A, Matrix.transpose_apply]
  have residual (x : Fin 5 → ℝ) :
      moutsinasB3ForwardResidual A x =
        √(2 + 2 * (x 0 - x 1) ^ 2 + (x 3 - x 2 - 1) ^ 2 + (x 4 - x 3 - 1) ^ 2) := by
    change ‖(WithLp.toLp 2 (M *ᵥ x - moutsinasB3Indegree A) : EuclideanSpace ℝ (Fin 5))‖ = _
    rw [moutsinasB3Norm, operator, indegree]
    congr 1
    simp [dotProduct, Fin.sum_univ_succ]
    ring
  have residualAtLevels : moutsinasB3ForwardResidual A g = √2 := by
    rw [residual]
    norm_num [g]
  have levels : MoutsinasB3IsForwardLevels A g := by
    constructor
    · intro x
      rw [residualAtLevels, residual]
      apply Real.sqrt_le_sqrt
      linarith only [sq_nonneg (x 0 - x 1), sq_nonneg (x 3 - x 2 - 1), sq_nonneg (x 4 - x 3 - 1)]
    · intro x minimizes
      have noLarger := minimizes g
      rw [residual x, residualAtLevels, Real.sqrt_le_sqrt_iff (by norm_num : (0 : ℝ) ≤ 2)]
        at noLarger
      have first := sq_nonneg (x 0 - x 1)
      have second := sq_nonneg (x 3 - x 2 - 1)
      have third := sq_nonneg (x 4 - x 3 - 1)
      have samePair : x 1 = x 0 := by
        have hz : (x 0 - x 1) ^ 2 = 0 := by linarith
        linarith [sq_eq_zero_iff.mp hz]
      have chainStart : x 2 = x 3 - 1 := by
        have hz : (x 3 - x 2 - 1) ^ 2 = 0 := by linarith
        linarith [sq_eq_zero_iff.mp hz]
      have chainEnd : x 4 = x 3 + 1 := by
        have hz : (x 4 - x 3 - 1) ^ 2 = 0 := by linarith
        linarith [sq_eq_zero_iff.mp hz]
      rw [moutsinasB3Norm, moutsinasB3Norm]
      apply Real.sqrt_le_sqrt
      norm_num [Fin.sum_univ_succ, g, samePair, chainStart, chainEnd]
      nlinarith only [sq_nonneg (x 0), sq_nonneg (x 3)]
  have coefficient : moutsinasB3ForwardDemocracy A g = 2 / (4 : ℝ) := by
    unfold moutsinasB3ForwardDemocracy
    rw [arcTotal]
    norm_num [A, g, Fin.sum_univ_succ]
  let graph := SimpleGraph.fromRel fun i j => A i j = 1
  have staysInComponent (i j : Fin 5) (adj : graph.Adj i j) : i.val < 2 ↔ j.val < 2 := by
    fin_cases i <;> fin_cases j <;> norm_num [graph, SimpleGraph.fromRel_adj, A] at *
  have walkStaysInComponent {i j : Fin 5} (walk : graph.Walk i j) : i.val < 2 ↔ j.val < 2 := by
    induction walk with
    | nil => rfl
    | cons adj _ ih => exact (staysInComponent _ _ adj).trans ih
  have connected : graph.Connected :=
    ((claim 5 4 A binary diagonalZero (by simpa using arcTotal) (by decide) g levels).mp
      (by simpa using coefficient)).1
  obtain ⟨walk⟩ := connected.preconnected 0 2
  exact (by decide : ¬ ((0 : Fin 5).val < 2 ↔ (2 : Fin 5).val < 2)) (walkStaysInComponent walk)
