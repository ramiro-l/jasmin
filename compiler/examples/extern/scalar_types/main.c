#include <stdio.h>
#include <stdint.h>

uint8_t add_u8(uint8_t x, uint8_t y) {
    uint8_t r = (uint8_t)((unsigned)x + (unsigned)y);
    printf("USED IN JASMIN: add_u8(%u, %u) = %u\n",
           (unsigned)x, (unsigned)y, (unsigned)r);
    return r;
}

uint16_t add_u16(uint16_t x, uint16_t y) {
    uint16_t r = (uint16_t)((unsigned)x + (unsigned)y);
    printf("USED IN JASMIN: add_u16(%u, %u) = %u\n",
           (unsigned)x, (unsigned)y, (unsigned)r);
    return r;
}

uint32_t add_u32(uint32_t x, uint32_t y) {
    uint32_t r = x + y;
    printf("USED IN JASMIN: add_u32(%u, %u) = %u\n",
           (unsigned)x, (unsigned)y, (unsigned)r);
    return r;
}

uint64_t add_u64(uint64_t x, uint64_t y) {
    uint64_t r = x + y;
    printf("USED IN JASMIN: add_u64(%lu, %lu) = %lu\n",
           (unsigned long)x, (unsigned long)y, (unsigned long)r);
    return r;
}

extern uint8_t probe_u8(uint8_t, uint8_t);
extern uint16_t probe_u16(uint16_t, uint16_t);
extern uint32_t probe_u32(uint32_t, uint32_t);
extern uint64_t probe_u64(uint64_t, uint64_t);

uint8_t add_ui8(uint8_t x, uint8_t y) {
    uint8_t r = (uint8_t)((unsigned)x + (unsigned)y);
    printf("USED IN JASMIN: add_ui8(%u, %u) = %u\n",
           (unsigned)x, (unsigned)y, (unsigned)r);
    return r;
}

uint16_t add_ui16(uint16_t x, uint16_t y) {
    uint16_t r = (uint16_t)((unsigned)x + (unsigned)y);
    printf("USED IN JASMIN: add_ui16(%u, %u) = %u\n",
           (unsigned)x, (unsigned)y, (unsigned)r);
    return r;
}

uint32_t add_ui32(uint32_t x, uint32_t y) {
    uint32_t r = x + y;
    printf("USED IN JASMIN: add_ui32(%u, %u) = %u\n",
           (unsigned)x, (unsigned)y, (unsigned)r);
    return r;
}

uint64_t add_ui64(uint64_t x, uint64_t y) {
    uint64_t r = x + y;
    printf("USED IN JASMIN: add_ui64(%lu, %lu) = %lu\n",
           (unsigned long)x, (unsigned long)y, (unsigned long)r);
    return r;
}

extern uint8_t probe_ui8(uint8_t, uint8_t);
extern uint16_t probe_ui16(uint16_t, uint16_t);
extern uint32_t probe_ui32(uint32_t, uint32_t);
extern uint64_t probe_ui64(uint64_t, uint64_t);

int8_t add_si8(int8_t x, int8_t y) {
    int8_t r = (int8_t)((int)x + (int)y);
    printf("USED IN JASMIN: add_si8(%d, %d) = %d\n",
           (int)x, (int)y, (int)r);
    return r;
}

int16_t add_si16(int16_t x, int16_t y) {
    int16_t r = (int16_t)((int)x + (int)y);
    printf("USED IN JASMIN: add_si16(%d, %d) = %d\n",
           (int)x, (int)y, (int)r);
    return r;
}

int32_t add_si32(int32_t x, int32_t y) {
    int32_t r = (int32_t)((int)x + (int)y);
    printf("USED IN JASMIN: add_si32(%d, %d) = %d\n",
           (int)x, (int)y, (int)r);
    return r;
}

int64_t add_si64(int64_t x, int64_t y) {
    int64_t r = (int64_t)((long)x + (long)y);
    printf("USED IN JASMIN: add_si64(%ld, %ld) = %ld\n",
           (long)x, (long)y, (long)r);
    return r;
}

extern int8_t probe_si8(int8_t, int8_t);
extern int16_t probe_si16(int16_t, int16_t);
extern int32_t probe_si32(int32_t, int32_t);
extern int64_t probe_si64(int64_t, int64_t);

int main(void) {
    printf("RESULT        : probe_u8(%u, %u) = %u\n",
           200u, 55u, (unsigned)probe_u8(200u, 55u));
    printf("RESULT        : probe_u16(%u, %u) = %u\n",
           60000u, 5535u, (unsigned)probe_u16(60000u, 5535u));
    printf("RESULT        : probe_u32(%u, %u) = %u\n",
           4000000000u, 294967295u, (unsigned)probe_u32(4000000000u, 294967295u));
    printf("RESULT        : probe_u64(%lu, %lu) = %lu\n",
           9000000000000000000ul, 446744073709551615ul,
           (unsigned long)probe_u64(9000000000000000000ul, 446744073709551615ul));

    printf("\n");

    printf("RESULT        : probe_ui8(%u, %u) = %u\n",
           40u, 60u, (unsigned)probe_ui8(40u, 60u));
    printf("RESULT        : probe_ui16(%u, %u) = %u\n",
           40u, 60u, (unsigned)probe_ui16(40u, 60u));
    printf("RESULT        : probe_ui32(%u, %u) = %u\n",
           40u, 60u, (unsigned)probe_ui32(40u, 60u));
    printf("RESULT        : probe_ui64(%lu, %lu) = %lu\n",
           40ul, 60ul, (unsigned long)probe_ui64(40ul, 60ul));

    printf("\n");

    printf("RESULT        : probe_si8(%d, %d) = %d\n",
           40, 60, (int)probe_si8(40, 60));
    printf("RESULT        : probe_si16(%d, %d) = %d\n",
           40, 60, (int)probe_si16(40, 60));
    printf("RESULT        : probe_si32(%d, %d) = %d\n",
           40, 60, (int)probe_si32(40, 60));
    printf("RESULT        : probe_si64(%ld, %ld) = %ld\n",
           40l, 60l, (long)probe_si64(40l, 60l));

    return 0;
}
