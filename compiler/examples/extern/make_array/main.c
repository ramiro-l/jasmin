#include <stdio.h>
#include <stdint.h>

static uint64_t buffer[8];

uint64_t *make_array_len_8(uint64_t seed) {
    uint64_t i;
    for (i = 0; i < 8; i++) {
        buffer[i] = seed + i;
    }
    printf("USED IN JASMIN: make_array_len_8(%lu) = [", seed);
    for (i = 0; i < 8; i++) {
        printf(" %lu", buffer[i]);
    }
    printf(" ]\n");
    return buffer;
}

extern uint64_t run_make_array(uint64_t seed);

int main(void) {
    uint64_t result;

    result = run_make_array(10);
    printf("RESULT        : run_make_array(10) = %lu \n", result);

    printf("\n");

    result = run_make_array(100);
    printf("RESULT        : run_make_array(100) = %lu \n", result);

    return 0;
}
