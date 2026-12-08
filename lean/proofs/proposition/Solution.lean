-- trureturing-ref: ee7fa2a38c08e960e55785b88191af7a521273ca
import Target
import D5.S3.LinearAlgebra.Matrix.LaviConvexEntrywise
import Mathlib.Data.Fintype.Sigma

open scoped BigOperators
open LaviConvexEntrywise (fiberSize blockMatrix partitionScore)

private theorem exists_labeling {n r : ℕ} (s : Fin r → ℕ) (hs : (∑ b, s b) = n) :
    ∃ c : Fin n → Fin r, ∀ b, fiberSize c b = s b := by
  let e : Fin n ≃ (Σ b, Fin (s b)) :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_sigma] using hs.symm)
  let c : Fin n → Fin r := fun i => (e i).1
  refine ⟨c, fun b => ?_⟩
  let embed : Fin (s b) ↪ Fin n :=
    ⟨fun a => e.symm ⟨b, a⟩, fun _ _ h => by simpa using e.symm.injective h⟩
  have hfilter : (Finset.univ.filter (fun i => c i = b)) = Finset.univ.map embed := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      have he : (e i).1 = b := hi
      cases h : e i with
      | mk label a =>
        rw [h] at he
        change label = b at he
        subst label
        refine ⟨a, ?_⟩
        change e.symm ⟨b, a⟩ = i
        rw [← h, e.symm_apply_apply]
    · rintro ⟨a, rfl⟩
      change (e (e.symm ⟨b, a⟩)).1 = b
      rw [e.apply_symm_apply]
  simp [fiberSize, hfilter]

-- The block calculations are adapted from the private lemmas of
-- D5/S3/LinearAlgebra/Matrix/LaviConvexEntrywise.lean (trureturing, Apache-2.0).
private theorem sum_fiber_const {n r : ℕ} (c : Fin n → Fin r) (b : Fin r) (x : ℝ) :
    (∑ i, if c i = b then x else 0) = (fiberSize c b : ℝ) * x := by
  rw [← Finset.sum_filter]
  simp [fiberSize, nsmul_eq_mul]

private theorem block_feasible {n r : ℕ} (c : Fin n → Fin r) :
    blockMatrix c ∈ doublyStochastic ℝ (Fin n) ∧ (blockMatrix c).rank ≤ r := by
  have rows (i : Fin n) : (∑ j, blockMatrix c i j) = 1 := by
    have size_pos : 0 < fiberSize c (c i) :=
      Finset.card_pos.mpr ⟨i, by simp⟩
    calc
      _ = (fiberSize c (c i) : ℝ) * (fiberSize c (c i) : ℝ)⁻¹ :=
        sum_fiber_const c (c i) _
      _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr size_pos.ne')
  have symmetric (i j : Fin n) : blockMatrix c i j = blockMatrix c j i := by
    by_cases h : c j = c i
    · simp [blockMatrix, h]
    · simp [blockMatrix, h, Ne.symm h]
  refine ⟨mem_doublyStochastic_iff_sum.mpr ⟨?_, rows, ?_⟩, ?_⟩
  · intro i j
    simp only [blockMatrix]
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  · intro j
    simpa only [symmetric _ j] using rows j
  · let U : Matrix (Fin n) (Fin r) ℝ := fun i b => if b = c i then 1 else 0
    let V : Matrix (Fin r) (Fin n) ℝ :=
      fun b j => if c j = b then (fiberSize c b : ℝ)⁻¹ else 0
    have hfactor : blockMatrix c = U * V := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (c i) (Finset.mem_univ _)]
      · simp [U, V, blockMatrix]
      · intro b _ hb
        simp [U, hb]
    rw [hfactor]
    simpa using (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

private theorem block_score {n r : ℕ} (c : Fin n → Fin r) (f : ℝ → ℝ) :
    (∑ i, ∑ j, f (blockMatrix c i j)) = partitionScore n f (fiberSize c) := by
  let contribution (b : Fin r) : ℝ :=
    (fiberSize c b : ℝ) * (f ((fiberSize c b : ℝ)⁻¹) - f 0)
  have centered :
      (∑ i, ∑ j, (f (blockMatrix c i j) - f 0)) =
        ∑ b, (fiberSize c b : ℝ) ^ (2 : ℕ) * (f ((fiberSize c b : ℝ)⁻¹) - f 0) := by
    calc
      _ = ∑ i, contribution (c i) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = ∑ j, if c j = c i then f ((fiberSize c (c i) : ℝ)⁻¹) - f 0 else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases h : c j = c i <;> simp [blockMatrix, h]
          _ = contribution (c i) := sum_fiber_const c (c i) _
      _ = ∑ b, ∑ _i ∈ Finset.univ.filter (fun i => c i = b), contribution b :=
        (Finset.sum_fiberwise' Finset.univ c contribution).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [Finset.sum_const, nsmul_eq_mul, fiberSize, contribution, pow_two, mul_assoc]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at centered
  simpa only [partitionScore, pow_two, mul_assoc, add_comm] using sub_eq_iff_eq_add.mp centered

theorem wishpool_solution : wishpool_target_prop := by
  intro n r hr _ f hf
  have hrealizes (s : Fin r → ℕ) (hs : (∑ b, s b) = n) :
      ∃ c : Fin n → Fin r, (∀ b, fiberSize c b = s b) ∧
        blockMatrix c ∈ doublyStochastic ℝ (Fin n) ∧ (blockMatrix c).rank ≤ r ∧
        (∑ i, ∑ j, f (blockMatrix c i j)) = partitionScore n f s := by
    obtain ⟨c, hc⟩ := exists_labeling s hs
    obtain ⟨hstoch, hrank⟩ := block_feasible c
    exact ⟨c, hc, hstoch, hrank, by simpa only [funext hc] using block_score c f⟩
  obtain ⟨c, hmax, _, _, _, hbound⟩ := LaviResult.exists_convex_entrywise_maximizer hr hf
  have hsize (d : Fin n → Fin r) : (∑ b, fiberSize d b) = n := by
    simpa [fiberSize] using Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin r)) d
  refine ⟨hrealizes, fiberSize c, hsize c, ?_, hbound⟩
  intro t ht
  obtain ⟨d, hd, _, _, _⟩ := hrealizes t ht
  have h := hmax d
  change partitionScore n f (fiberSize d) ≤ partitionScore n f (fiberSize c) at h
  simpa only [funext hd] using h
