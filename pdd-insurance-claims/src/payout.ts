// A single eligible claim, in integer cents. Policy terms are illustrative.

//@ requires eligibleCents >= 0n
//@ requires excessCents >= 0n
//@ requires remainingLimitCents >= 0n
// A payout is never negative or above the remaining annual limit.
//@ ensures \result >= 0n && \result <= remainingLimitCents
// A claim at or below its excess pays nothing.
//@ ensures eligibleCents <= excessCents ==> \result === 0n
// Above the excess, the payout never exceeds eighty percent of the eligible remainder.
//@ ensures eligibleCents > excessCents ==> 5n * \result <= 4n * (eligibleCents - excessCents)
// Unless the limit is exhausted, no additional whole cent can be paid at the stated rate.
//@ ensures eligibleCents > excessCents && \result < remainingLimitCents ==> 4n * (eligibleCents - excessCents) < 5n * (\result + 1n)
export function claimPayout(
  eligibleCents: bigint,
  excessCents: bigint,
  remainingLimitCents: bigint,
): bigint {
  if (eligibleCents <= excessCents) {
    return 0n;
  }
  const coveredCents = ((eligibleCents - excessCents) * 4n) / 5n;
  return coveredCents > remainingLimitCents ? remainingLimitCents : coveredCents;
}
