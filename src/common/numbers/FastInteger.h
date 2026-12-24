/*
 *  Copyright (c) 2026, Tomas Kolarik <tomaqa@gmail.com>
 *
 *  SPDX-License-Identifier: MIT
 */

#ifndef OPENSMT_FAST_INTEGER_H
#define OPENSMT_FAST_INTEGER_H

#include "FastRational.h"

#include <gmpxx.h>

#include <cassert>
#include <cstdint>
#include <ostream>
#include <string>

namespace opensmt {
// Arbitrary-precision integer: a 64-bit machine word as long as the value fits into it, a GMP integer otherwise.
// Intended for integer arithmetic on hot paths (e.g. fraction-free rows of the simplex tableau), where most values
// are small but some may grow arbitrarily.
class FastInteger {
public:
    FastInteger() = default;
    FastInteger(int64_t x) : small{x} {}
    explicit FastInteger(mpz_class const & x) { assign(x); }
    FastInteger(FastInteger const & other) : small{other.small}, big{other.big ? new mpz_class(*other.big) : nullptr} {}
    FastInteger(FastInteger && other) noexcept : small{other.small}, big{other.big} { other.big = nullptr; }
    FastInteger & operator=(FastInteger const & other) {
        if (this == &other) { return *this; }
        if (not other.big) {
            delete big;
            big = nullptr;
            small = other.small;
        } else if (big) {
            *big = *other.big;
        } else {
            big = new mpz_class(*other.big);
        }
        return *this;
    }
    FastInteger & operator=(FastInteger && other) noexcept {
        std::swap(small, other.small);
        std::swap(big, other.big);
        return *this;
    }
    ~FastInteger() { delete big; }

    // The value must be an integer
    static FastInteger fromRational(FastRational const & r);
    FastRational toRational() const;
    mpz_class toMpz() const { return big ? *big : mpz_class(static_cast<long>(small)); }
    std::string toString() const { return big ? big->get_str() : std::to_string(small); }

    bool isWord() const { return not big; }
    int sign() const { return big ? sgn(*big) : (small > 0) - (small < 0); }
    bool isZero() const { return not big and small == 0; }
    bool isOne() const { return not big and small == 1; }

    void negate();
    FastInteger operator-() const {
        FastInteger res = *this;
        res.negate();
        return res;
    }

    FastInteger & operator*=(FastInteger const & b);
    friend FastInteger operator*(FastInteger const & a, FastInteger const & b) {
        FastInteger res = a;
        res *= b;
        return res;
    }
    // this += a * b
    void addMul(FastInteger const & a, FastInteger const & b);
    // Exact division, the divisor must divide this
    void divExact(FastInteger const & d);
    friend FastInteger divExact(FastInteger const & a, FastInteger const & d) {
        FastInteger res = a;
        res.divExact(d);
        return res;
    }
    // Non-negative greatest common divisor
    friend FastInteger gcd(FastInteger const & a, FastInteger const & b);

    friend bool operator==(FastInteger const & a, FastInteger const & b) {
        if (not a.big and not b.big) { return a.small == b.small; }
        return a.toMpz() == b.toMpz();
    }

    friend std::ostream & operator<<(std::ostream & out, FastInteger const & x) { return out << x.toString(); }

private:
    void assign(mpz_srcptr x);
    void assign(mpz_class const & x) { assign(x.get_mpz_t()); }
    void promote() {
        if (not big) { big = new mpz_class(static_cast<long>(small)); }
    }
    // Goes back to the word representation if the value fits
    void tryDemote();

    int64_t small{0};
    mpz_class * big{nullptr}; // Non-null iff the value does not fit into a word; then `small` is irrelevant
};

static_assert(sizeof(long) == sizeof(int64_t), "FastInteger relies on GMP's long being 64-bit");

inline void FastInteger::negate() {
    if (big) {
        mpz_neg(big->get_mpz_t(), big->get_mpz_t());
    } else if (small == INT64_MIN) {
        promote();
        mpz_neg(big->get_mpz_t(), big->get_mpz_t());
    } else {
        small = -small;
    }
}

inline FastInteger & FastInteger::operator*=(FastInteger const & b) {
    int64_t res;
    if (not big and not b.big and not __builtin_mul_overflow(small, b.small, &res)) {
        small = res;
        return *this;
    }
    promote();
    if (b.big) {
        mpz_mul(big->get_mpz_t(), big->get_mpz_t(), b.big->get_mpz_t());
    } else {
        mpz_mul_si(big->get_mpz_t(), big->get_mpz_t(), b.small);
    }
    tryDemote();
    return *this;
}

inline void FastInteger::addMul(FastInteger const & a, FastInteger const & b) {
    int64_t prod, res;
    if (not big and not a.big and not b.big and not __builtin_mul_overflow(a.small, b.small, &prod) and
        not __builtin_add_overflow(small, prod, &res)) {
        small = res;
        return;
    }
    promote();
    if (a.big and b.big) {
        mpz_addmul(big->get_mpz_t(), a.big->get_mpz_t(), b.big->get_mpz_t());
    } else if (a.big or b.big) {
        mpz_class const & bigArg = a.big ? *a.big : *b.big;
        int64_t const smallArg = a.big ? b.small : a.small;
        if (smallArg >= 0) {
            mpz_addmul_ui(big->get_mpz_t(), bigArg.get_mpz_t(), static_cast<unsigned long>(smallArg));
        } else {
            mpz_submul_ui(big->get_mpz_t(), bigArg.get_mpz_t(), -static_cast<unsigned long>(smallArg));
        }
    } else {
        mpz_class prodBig(static_cast<long>(a.small));
        mpz_mul_si(prodBig.get_mpz_t(), prodBig.get_mpz_t(), b.small);
        *big += prodBig;
    }
    tryDemote();
}

inline void FastInteger::divExact(FastInteger const & d) {
    assert(not d.isZero());
    if (not big and not d.big) {
        // INT64_MIN / -1 overflows
        if (not(small == INT64_MIN and d.small == -1)) {
            assert(small % d.small == 0);
            small /= d.small;
            return;
        }
    }
    promote();
    if (d.big) {
        mpz_divexact(big->get_mpz_t(), big->get_mpz_t(), d.big->get_mpz_t());
    } else if (d.small > 0) {
        mpz_divexact_ui(big->get_mpz_t(), big->get_mpz_t(), static_cast<unsigned long>(d.small));
    } else {
        mpz_divexact_ui(big->get_mpz_t(), big->get_mpz_t(), -static_cast<unsigned long>(d.small));
        mpz_neg(big->get_mpz_t(), big->get_mpz_t());
    }
    tryDemote();
}

inline bool isNegative(FastInteger const & x) {
    return x.sign() < 0;
}

inline bool isPositive(FastInteger const & x) {
    return x.sign() > 0;
}
} // namespace opensmt

#endif // OPENSMT_FAST_INTEGER_H
