-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S3.Combinatorics.Permutation.ValuationStepPermutation

open D5.S3.Combinatorics.Permutation.ValuationStepPermutation

private theorem sameNext (history : List ℕ) (current : ℕ) :
    a382357Next history current = next history current := by
  rfl

private theorem sameHistory (n : ℕ) : a382357History n = terms n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [a382357History, terms, ih, sameNext]

private theorem sameTerms : a382357Term = a := by
  funext n
  exact congrArg (fun history : List ℕ => history.headD 1) (sameHistory n)

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [sameTerms]
  exact result
