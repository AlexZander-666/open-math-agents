import OMAReductions.R_oeis_a054408_R1
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Lattice.Fold

/-!
Existence of the greedy prime-partial-sum sequence.
Uses recurrence lemmas from the reduction by @hafidh561, under Apache-2.0.
-/

namespace OMA.GreedyExistence

open OMA.S_oeis_a054408
open OMA.R_oeis_a054408_R1

def candidate (s : ℕ × Finset ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ s.2 ∧ (s.1 + m).Prime

lemma candidate_exists (s : ℕ × Finset ℕ) : ∃ m, candidate s m := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (s.1 + s.2.sup id + 1)
  refine ⟨p - s.1, ?_, ?_, ?_⟩
  · omega
  · intro hmem
    have hle : p - s.1 ≤ s.2.sup id := Finset.le_sup (f := id) hmem
    omega
  · have hsp : s.1 + (p - s.1) = p := by omega
    rw [hsp]
    exact hprime

noncomputable def next (s : ℕ × Finset ℕ) : ℕ := by
  classical
  exact Nat.find (candidate_exists s)

lemma next_spec (s : ℕ × Finset ℕ) : candidate s (next s) := by
  classical
  exact Nat.find_spec (candidate_exists s)

lemma next_min (s : ℕ × Finset ℕ) (m : ℕ) (hm : candidate s m) : next s ≤ m := by
  classical
  exact Nat.find_min' (candidate_exists s) hm

noncomputable def states : ℕ → ℕ × Finset ℕ
  | 0 => (0, ∅)
  | n + 1 => ((states n).1 + next (states n), insert (next (states n)) (states n).2)

noncomputable def seq : ℕ → ℕ
  | 0 => 0
  | n + 1 => next (states n)

lemma states_eq (n : ℕ) : states n = (partialSum seq n, used seq n) := by
  induction n with
  | zero => simp only [states, partialSum_zero, used_zero]
  | succ n ih =>
    simp only [states, partialSum_succ, used_succ, seq, ih]

lemma isGreedy_seq : IsGreedy seq := by
  intro n
  have heq (m : ℕ) : eligible seq n m ↔ candidate (states n) m := by
    rw [states_eq]
    rfl
  exact ⟨(heq _).mpr (next_spec (states n)),
    fun m hm => next_min (states n) m ((heq m).mp hm)⟩

end OMA.GreedyExistence

theorem OMA.solution : OMA.R_oeis_a054408_R1.H1 := by
  exact ⟨OMA.GreedyExistence.seq, OMA.GreedyExistence.isGreedy_seq⟩
