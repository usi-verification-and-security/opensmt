/*
 *  Copyright (c) 2026, Tomas Kolarik <tomaqa@gmail.com>
 *
 *  SPDX-License-Identifier: MIT
 */

#include "FastInteger.h"

#include <numeric>

namespace opensmt {
FastInteger FastInteger::fromRational(FastRational const & r) {
    assert(r.isInteger());
    if (auto numDen = r.tryGetNumDen()) {
        assert(numDen->second == 1);
        return FastInteger(static_cast<int64_t>(numDen->first));
    }
    mpq_class const q = r.getMpq();
    return FastInteger(q.get_num());
}

FastRational FastInteger::toRational() const {
    if (not big and small >= WORD_MIN and small <= WORD_MAX) { return FastRational(static_cast<word>(small)); }
    mpz_class z = toMpz();
    return FastRational(z.get_mpz_t());
}

void FastInteger::assign(mpz_srcptr x) {
    if (mpz_fits_slong_p(x)) {
        delete big;
        big = nullptr;
        small = mpz_get_si(x);
    } else if (big) {
        mpz_set(big->get_mpz_t(), x);
    } else {
        big = new mpz_class(x);
    }
}

void FastInteger::tryDemote() {
    assert(big);
    if (not mpz_fits_slong_p(big->get_mpz_t())) { return; }
    small = mpz_get_si(big->get_mpz_t());
    delete big;
    big = nullptr;
}

FastInteger gcd(FastInteger const & a, FastInteger const & b) {
    auto absVal = [](int64_t x) { return x < 0 ? -static_cast<uint64_t>(x) : static_cast<uint64_t>(x); };
    if (not a.big and not b.big) {
        uint64_t const res = std::gcd(absVal(a.small), absVal(b.small));
        // Only gcd(INT64_MIN, INT64_MIN) and gcd(INT64_MIN, 0) do not fit
        if (res <= static_cast<uint64_t>(INT64_MAX)) { return FastInteger(static_cast<int64_t>(res)); }
        return FastInteger(mpz_class(static_cast<unsigned long>(res)));
    }
    mpz_class res;
    if (a.big and b.big) {
        mpz_gcd(res.get_mpz_t(), a.big->get_mpz_t(), b.big->get_mpz_t());
    } else {
        mpz_class const & bigArg = a.big ? *a.big : *b.big;
        uint64_t const smallArg = absVal(a.big ? b.small : a.small);
        if (smallArg == 0) {
            mpz_abs(res.get_mpz_t(), bigArg.get_mpz_t());
        } else {
            unsigned long const g = mpz_gcd_ui(nullptr, bigArg.get_mpz_t(), smallArg);
            if (g <= static_cast<uint64_t>(INT64_MAX)) { return FastInteger(static_cast<int64_t>(g)); }
            return FastInteger(mpz_class(g));
        }
    }
    return FastInteger(res);
}
} // namespace opensmt
