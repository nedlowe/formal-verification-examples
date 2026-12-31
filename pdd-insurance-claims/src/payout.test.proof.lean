import «payout.test.def»

set_option velvet.semantics.termination "total"

-- Here claimPayout is opaque: each expected answer is derived from its
-- published contract, not by unfolding the implementation. The trust gate
-- checks that the other module proves that contract and checks false twins.
prove_correct spotAtExcess by
  velvet_vcgen [spotAtExcess] with expose_names
  all_goals
    unfold Pure.spotAtExcess
    have hs := claimPayout_spec 10000 10000 500000 (by decide) (by decide) (by decide)
    omega

prove_correct spotNormalClaim by
  velvet_vcgen [spotNormalClaim] with expose_names
  all_goals
    unfold Pure.spotNormalClaim
    have hs := claimPayout_spec 10000 1000 500000 (by decide) (by decide) (by decide)
    omega

prove_correct spotAnnualLimit by
  velvet_vcgen [spotAnnualLimit] with expose_names
  all_goals
    unfold Pure.spotAnnualLimit
    have hs := claimPayout_spec 10000 1000 5000 (by decide) (by decide) (by decide)
    omega

prove_correct spotRoundDown by
  velvet_vcgen [spotRoundDown] with expose_names
  all_goals
    unfold Pure.spotRoundDown
    have hs := claimPayout_spec 101 0 500000 (by decide) (by decide) (by decide)
    omega

prove_correct spotExhausted by
  velvet_vcgen [spotExhausted] with expose_names
  all_goals
    unfold Pure.spotExhausted
    have hs := claimPayout_spec 10000 1000 0 (by decide) (by decide) (by decide)
    omega
