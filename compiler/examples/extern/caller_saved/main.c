#include <stdio.h>
#include <stdint.h>

void mix_registers() {
    __asm__ __volatile__(
        "movq $-1, %%rax\n\t"
        "movq $-2, %%rcx\n\t"
        "movq $-3, %%rdx\n\t"
        "movq $-4, %%rsi\n\t"
        "movq $-5, %%rdi\n\t"
        "movq $-6, %%r8\n\t"
        "movq $-7, %%r9\n\t"
        "movq $-8, %%r10\n\t"
        "movq $-9, %%r11\n\t"
        :
        :
        : "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "memory");

    printf("USED IN JASMIN: mix_registers()\n");
}

extern uint64_t probe();

int main(void) {
    uint64_t result;

    result = probe();
    printf("RESULT        : probe() = %lu\n", (unsigned long)result);

    return 0;
}
