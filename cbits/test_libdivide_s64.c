#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

int64_t iqn_libdivide_s64(int64_t numerator, int64_t denominator);

static void check(int64_t numerator, int64_t denominator, int64_t expected) {
    const int64_t actual = iqn_libdivide_s64(numerator, denominator);
    if (actual != expected) {
        fprintf(stderr, "%" PRId64 " / %" PRId64 ": expected %" PRId64 ", got %" PRId64 "\n",
                numerator, denominator, expected, actual);
        assert(actual == expected);
    }
}

int main(void) {
    check(10, 3, 3);
    check(-10, 3, -3);
    check(10, -3, -3);
    check(-10, -3, 3);
    check(17, 4, 4);
    check(-17, 4, -4);
    check(INT64_MIN, 1, INT64_MIN);
    check(INT64_MAX, INT64_MIN, 0);
    check(INT64_MIN, 3, -3074457345618258602LL);
    check(INT64_MAX, -7, -1317624576693539401LL);
    puts("libdivide signed-64 quotient tests passed");
    return 0;
}
