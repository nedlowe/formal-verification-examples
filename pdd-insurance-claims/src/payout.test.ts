import { test } from "node:test";
import assert from "node:assert/strict";
// TRUSTED: every SPOT and false twin passes three nonnegative bigint literals; the imported contract requires all three to be nonnegative, and the positive proofs explicitly supply these facts.
import { claimPayout } from "./payout.ts";

// pdd_spot: an eligible amount exactly equal to the excess pays zero.
//@ ensures \result === 0n
export function spotAtExcess(): bigint {
  return claimPayout(10000n, 10000n, 500000n);
}
test("spotAtExcess", () => assert.equal(spotAtExcess(), 0n));

// pdd_spot: eighty percent of a 9000-cent amount above the excess is 7200 cents.
//@ ensures \result === 7200n
export function spotNormalClaim(): bigint {
  return claimPayout(10000n, 1000n, 500000n);
}
test("spotNormalClaim", () => assert.equal(spotNormalClaim(), 7200n));

// pdd_spot: the remaining annual limit caps a payout otherwise worth 7200 cents.
//@ ensures \result === 5000n
export function spotAnnualLimit(): bigint {
  return claimPayout(10000n, 1000n, 5000n);
}
test("spotAnnualLimit", () => assert.equal(spotAnnualLimit(), 5000n));

// pdd_spot: 80.8 cents is rounded down to 80 cents, not up.
//@ ensures \result === 80n
export function spotRoundDown(): bigint {
  return claimPayout(101n, 0n, 500000n);
}
test("spotRoundDown", () => assert.equal(spotRoundDown(), 80n));

// pdd_spot: an exhausted annual limit pays zero.
//@ ensures \result === 0n
export function spotExhausted(): bigint {
  return claimPayout(10000n, 1000n, 0n);
}
test("spotExhausted", () => assert.equal(spotExhausted(), 0n));

// Negative proof tests: each deliberately false postcondition is on the
// same call as a positive SPOT. PDD Kit tries to prove it without the skip;
// the trust gate must reject an incorrectly provable false twin.

// pdd_refute: at_excess_pays_one_cent
//@ skip
//@ ensures \result === 1n
export function refuteAtExcess(): bigint {
  return claimPayout(10000n, 10000n, 500000n);
}

// pdd_refute: ignores_annual_limit
//@ skip
//@ ensures \result === 7200n
export function refuteAnnualLimit(): bigint {
  return claimPayout(10000n, 1000n, 5000n);
}

// pdd_refute: rounds_up
//@ skip
//@ ensures \result === 81n
export function refuteRoundDown(): bigint {
  return claimPayout(101n, 0n, 500000n);
}

// pdd_refute: underpays
//@ skip
//@ ensures \result === 7199n
export function refuteUnderpayment(): bigint {
  return claimPayout(10000n, 1000n, 500000n);
}
