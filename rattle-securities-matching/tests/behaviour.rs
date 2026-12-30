#[cfg(test)]
mod tests {
    use super::{apply_fill, match_order};

    #[test]
    fn price_beats_age() {
        // B arrived first, but A offers a better price.
        assert_eq!(match_order(100, 2, 50, 101, 1, 100, 101, 80), (50, 30, 0));
        assert_eq!(match_order(101, 1, 100, 100, 2, 50, 101, 80), (30, 50, 0));
    }

    #[test]
    fn equal_price_follows_fifo() {
        assert_eq!(match_order(100, 1, 50, 100, 2, 30, 101, 60), (50, 10, 0));
        assert_eq!(match_order(100, 2, 50, 100, 1, 30, 101, 60), (30, 30, 0));
        // Stable slot A wins an exact tie.
        assert_eq!(match_order(100, 1, 50, 100, 1, 30, 101, 60), (50, 10, 0));
    }

    #[test]
    fn limit_partial_and_zero() {
        assert_eq!(match_order(100, 1, 50, 101, 2, 30, 100, 80), (50, 0, 30));
        assert_eq!(match_order(100, 1, 50, 101, 2, 30, 99, 80), (0, 0, 80));
        assert_eq!(match_order(100, 1, 50, 101, 2, 30, 101, 0), (0, 0, 0));
        assert_eq!(match_order(100, 1, 0, 101, 2, 30, 101, 80), (0, 30, 50));
        assert_eq!(apply_fill(50, 30), 20);
    }

    #[test]
    fn machine_word_boundary() {
        let m = u64::MAX;
        assert_eq!(match_order(m, 1, m, m, 0, m, m, m), (0, m, 0));
        assert_eq!(match_order(m, 0, m - 1, m, 1, m, m, m), (m - 1, 1, 0));
        assert_eq!(apply_fill(m, m), 0);
    }

    #[test]
    fn tiny_exhaustive_domain_against_independent_oracle() {
        // 3^8 = 6,561 examples. Useful regression coverage, NOT proof.
        for pa in 0..3 { for sa in 0..3 { for qa in 0..3 {
        for pb in 0..3 { for sb in 0..3 { for qb in 0..3 {
        for limit in 0..3 { for demand in 0..3 {
            let actual = match_order(pa, sa, qa, pb, sb, qb, limit, demand);
            let mut asks = [(pa, sa, 0usize, qa), (pb, sb, 1usize, qb)];
            asks.sort_by_key(|&(p, s, slot, _)| (p, s, slot));
            let mut fills = [0; 2];
            let mut left = demand;
            for (p, _, slot, available) in asks {
                if p <= limit {
                    fills[slot] = available.min(left);
                    left -= fills[slot];
                }
            }
            assert_eq!(actual, (fills[0], fills[1], left));
            let (fa, fb, r) = actual;
            assert!(fa <= qa && fb <= qb && fa + fb + r == demand);
            assert!(fa == 0 || pa <= limit);
            assert!(fb == 0 || pb <= limit);
            if (pa, sa, 0) < (pb, sb, 1) && fb > 0 { assert_eq!(fa, qa); }
            if (pb, sb, 1) < (pa, sa, 0) && fa > 0 { assert_eq!(fb, qb); }
            if r > 0 && pa <= limit { assert_eq!(fa, qa); }
            if r > 0 && pb <= limit { assert_eq!(fb, qb); }
        }}}}}}}}
    }
}
