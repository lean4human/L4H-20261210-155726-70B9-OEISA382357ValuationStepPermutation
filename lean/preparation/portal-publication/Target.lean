import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-- Two positive values are eligible neighbors when their 2-adic valuations differ by one. -/
def a382357Adjacent (x y : ℕ) : Prop :=
  padicValNat 2 x + 1 = padicValNat 2 y ∨ padicValNat 2 y + 1 = padicValNat 2 x

private def a382357ValueAtLevel (k r : ℕ) : ℕ := 2 ^ k * (2 * r + 1)

private theorem a382357ValueAtLevel_pos (k r : ℕ) : 0 < a382357ValueAtLevel k r := by
  unfold a382357ValueAtLevel
  positivity

private theorem a382357ValueAtLevel_val (k r : ℕ) :
    padicValNat 2 (a382357ValueAtLevel k r) = k := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ho : ¬2 ∣ 2 * r + 1 := by omega
  rw [a382357ValueAtLevel, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd ho, Nat.add_zero]

private theorem a382357Mem_le_sum (l : List ℕ) (m : ℕ) (hm : m ∈ l) : m ≤ l.sum := by
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) m hm

private theorem a382357Exists_next (l : List ℕ) (c : ℕ) :
    ∃ m, 0 < m ∧ m ∉ l ∧ a382357Adjacent c m := by
  refine ⟨a382357ValueAtLevel (padicValNat 2 c + 1) (l.sum + 1),
    a382357ValueAtLevel_pos _ _, ?_, ?_⟩
  · intro hm
    have hb := a382357Mem_le_sum _ _ hm
    have hp : 0 < 2 ^ (padicValNat 2 c + 1) := by positivity
    have hl := Nat.le_mul_of_pos_left (2 * (l.sum + 1) + 1) hp
    dsimp [a382357ValueAtLevel] at hb
    omega
  · exact Or.inl (a382357ValueAtLevel_val _ _).symm

/-- The least positive value outside the history whose valuation differs by one. -/
noncomputable def a382357Next (l : List ℕ) (c : ℕ) : ℕ := by
  classical exact Nat.find (a382357Exists_next l c)

/-- Reverse history through OEIS index n + 1, with the latest term first. -/
noncomputable def a382357History : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => a382357Next (a382357History n) ((a382357History n).headD 1) :: a382357History n

/-- OEIS A382357 with index 0 corresponding to OEIS index 1. -/
noncomputable def a382357Term (n : ℕ) : ℕ := (a382357History n).headD 1

/-- A382357 enumerates every positive integer exactly once. -/
def wishpool_target_prop : Prop :=
  Function.Injective a382357Term ∧ ∀ m : ℕ, 0 < m → ∃ n : ℕ, a382357Term n = m
