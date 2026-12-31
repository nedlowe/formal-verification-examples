import «payout.def»

set_option velvet.semantics.termination "total"

-- The generated method invokes the pure mirror of the actual TypeScript.
-- Below the excess, the result is zero. Above it, the numerator is
-- nonnegative, so truncation toward zero agrees with Euclidean division.
prove_correct claimPayout by
  velvet_vcgen [claimPayout] with expose_names
  all_goals
    unfold Pure.claimPayout
    split
    · omega
    · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
      dsimp only
      split <;> omega
