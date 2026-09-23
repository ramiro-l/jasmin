#include <stdio.h>
#include <stdint.h>

uint32_t arith__U32__add(uint32_t x, uint32_t y) {
    uint32_t r = x + y;
    printf("USED IN JASMIN: arith::U32::add(%u, %u) = %u\n",
           (unsigned)x, (unsigned)y, (unsigned)r);
    return r;
}

uint64_t arith__U64__add(uint64_t x, uint64_t y) {
    uint64_t r = x + y;
    printf("USED IN JASMIN: arith::U64::add(%lu, %lu) = %lu\n",
           (unsigned long)x, (unsigned long)y, (unsigned long)r);
    return r;
}

extern uint32_t run_add_u32(uint32_t, uint32_t);
extern uint64_t run_add_u64(uint64_t, uint64_t);

int main(void) {
    uint32_t r32;
    uint64_t r64;

    r32 = run_add_u32(40, 2);
    printf("RESULT        : run_add_u32(40, 2) = %u\n", (unsigned)r32);

    r64 = run_add_u64(40, 2);
    printf("RESULT        : run_add_u64(40, 2) = %lu\n", (unsigned long)r64);

    printf("\n");

    r32 = run_add_u32(200, 55);
    printf("RESULT        : run_add_u32(200,55) = %u\n", (unsigned)r32);

    r64 = run_add_u64(1000, 337);
    printf("RESULT        : run_add_u64(1000,337) = %lu\n", (unsigned long)r64);

    return 0;
}
