#include <gtest/gtest.h>
#include <common/numbers/FastInteger.h>
#include <common/numbers/Real.h>

#include <cstdint>

namespace opensmt {

namespace {
    FastInteger big(char const * s) {
        return FastInteger(mpz_class(s));
    }
} // namespace

TEST(FastInteger_test, test_small_arithmetic)
{
    FastInteger x = 6;
    x *= -7;
    ASSERT_TRUE(x.isWord());
    ASSERT_EQ(x, FastInteger(-42));
    x.addMul(3, 14);
    ASSERT_TRUE(x.isZero());
    x = 12;
    x.divExact(-4);
    ASSERT_EQ(x, FastInteger(-3));
    ASSERT_EQ(gcd(FastInteger(-12), FastInteger(18)), FastInteger(6));
    ASSERT_EQ(gcd(FastInteger(0), FastInteger(-5)), FastInteger(5));
}

TEST(FastInteger_test, test_mul_overflow_and_back)
{
    FastInteger x = INT64_MAX;
    x *= 2;
    ASSERT_FALSE(x.isWord());
    ASSERT_EQ(x.toString(), "18446744073709551614");
    x.divExact(2);
    ASSERT_TRUE(x.isWord());
    ASSERT_EQ(x, FastInteger(INT64_MAX));
}

TEST(FastInteger_test, test_add_mul_overflow_and_back)
{
    FastInteger x = INT64_MAX;
    x.addMul(1, 1);
    ASSERT_FALSE(x.isWord());
    ASSERT_EQ(x.toString(), "9223372036854775808");
    x.addMul(-1, 1);
    ASSERT_TRUE(x.isWord());
    ASSERT_EQ(x, FastInteger(INT64_MAX));
}

TEST(FastInteger_test, test_int64_min)
{
    FastInteger x = INT64_MIN;
    x.negate();
    ASSERT_FALSE(x.isWord());
    ASSERT_EQ(x.toString(), "9223372036854775808");
    FastInteger y = INT64_MIN;
    y.divExact(-1);
    ASSERT_EQ(x, y);
    FastInteger g = gcd(FastInteger(INT64_MIN), FastInteger(0));
    ASSERT_EQ(g, x);
    ASSERT_EQ(gcd(FastInteger(INT64_MIN), FastInteger(6)), FastInteger(2));
}

TEST(FastInteger_test, test_big_operands)
{
    FastInteger const a = big("100000000000000000000000000000");
    FastInteger const b = big("-300000000000000000000000000000");
    ASSERT_EQ(gcd(a, b), a);
    ASSERT_EQ(gcd(a, FastInteger(-8)), FastInteger(8));
    FastInteger x = b;
    x.addMul(a, 3);
    ASSERT_TRUE(x.isZero());
    ASSERT_TRUE(x.isWord());
    x = a;
    x.addMul(-3, a);
    ASSERT_EQ(x, a * -2);
    x.divExact(a);
    ASSERT_EQ(x, FastInteger(-2));
    ASSERT_TRUE(x.isWord());
    ASSERT_EQ(a.sign(), 1);
    ASSERT_EQ(b.sign(), -1);
}

TEST(FastInteger_test, test_rational_conversions)
{
    ASSERT_EQ(FastInteger::fromRational(Real(-5)), FastInteger(-5));
    FastInteger const a = big("100000000000000000000000000000");
    ASSERT_EQ(FastInteger::fromRational(a.toRational()), a);
    ASSERT_EQ(FastInteger(INT64_MAX).toRational(), Real("9223372036854775807"));
    ASSERT_EQ(FastInteger(-7).toRational(), Real(-7));
}

TEST(FastInteger_test, test_copy_and_move)
{
    FastInteger const a = big("100000000000000000000000000000");
    FastInteger b = a;
    ASSERT_EQ(a, b);
    FastInteger c = std::move(b);
    ASSERT_EQ(a, c);
    c = 5;
    ASSERT_TRUE(c.isWord());
    c = a;
    ASSERT_EQ(a, c);
}

} // namespace opensmt
