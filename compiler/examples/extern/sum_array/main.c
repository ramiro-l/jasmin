#include <stdio.h>
#include <stdint.h>

uint64_t sum_array(uint64_t *a, uint64_t len) {
    uint64_t s = 0;
    uint64_t i;
    printf("USED IN JASMIN: sum_array([");
    for (i = 0; i < len; i++) {
        printf(" %lu", a[i]);
        s += a[i];
    }
    printf(" ]) = %lu\n", s);
    return s;
}

extern uint64_t run_sum_array(uint64_t seed);

int main(void) {
    uint64_t result;

    result = run_sum_array(1);
    printf("RESULT        : run_sum_array(1) = %lu \n", result);

    printf("\n");

    result = run_sum_array(100);
    printf("RESULT        : run_sum_array(100) = %lu \n", result);

    return 0;
}
