#include <stdint.h>
#include <limits.h>
#include "libdivide.h"

_Static_assert(sizeof(int64_t) == sizeof(intptr_t), "libdivide FFI requires 64-bit Haskell Int");

/* Exact signed 64-bit quotient via libdivide.h's branchful API.
   The divisor must be nonzero, as required by libdivide. */
int64_t iqn_libdivide_s64(int64_t numerator, int64_t denominator) {
    const struct libdivide_s64_t fast_denominator = libdivide_s64_gen(denominator);
    return libdivide_s64_do(numerator, &fast_denominator);
}
