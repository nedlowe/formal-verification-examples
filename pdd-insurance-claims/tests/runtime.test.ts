import { test } from "node:test";
import assert from "node:assert/strict";
import { claimPayout } from "../src/payout.ts";

test("below the excess, a one-cent remainder, and just enough annual cover", () => {
  assert.equal(claimPayout(9999n, 10000n, 100000n), 0n);
  assert.equal(claimPayout(10001n, 10000n, 100000n), 0n);
  assert.equal(claimPayout(10005n, 10000n, 4n), 4n);
});

test("integer arithmetic stays exact beyond Number.MAX_SAFE_INTEGER", () => {
  const eligible = 10n ** 40n + 1n;
  const limit = 10n ** 41n;
  assert.equal(claimPayout(eligible, 1n, limit), 8n * 10n ** 39n);
});

test("bounded runtime cross-check against an independent maximal-payout oracle", () => {
  let cases = 0;
  for (let eligible = 0n; eligible <= 14n; eligible++) {
    for (let excess = 0n; excess <= 14n; excess++) {
      for (let remaining = 0n; remaining <= 14n; remaining++) {
        // Search each feasible integer payment rather than using the implementation formula.
        const net = eligible > excess ? eligible - excess : 0n;
        let expected = 0n;
        for (let candidate = 0n; candidate <= remaining; candidate++) {
          if (5n * candidate <= 4n * net) expected = candidate;
        }
        assert.equal(claimPayout(eligible, excess, remaining), expected);
        cases++;
      }
    }
  }
  assert.equal(cases, 3375);
});
