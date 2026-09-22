#include <stdio.h>
#include <stdint.h>

/*
 * Esta funcion es sensible a la ALINEACION DE PILA (convencion SysV x86-64).
 *
 * Usa una variable local `volatile` de 16 bytes (un vector SSE). GCC la mueve
 * con instrucciones ALINEADAS (movaps / movdqa), que exigen que la direccion
 * sea multiplo de 16. GCC calcula esa direccion a partir de %rbp suponiendo
 * que el llamador respeto el ABI (RSP alineado a 16 en el `call`).
 *
 * Si Jasmin no dejara %rsp alineado a 16 antes del `call`, la direccion del
 * vector quedaria desalineada y el acceso SSE produciria SIGSEGV (el programa
 * no imprimiria nada). Si todo esta bien, devuelve x + (x+1) = 2*x + 1.
 */
typedef uint64_t v2u64 __attribute__((vector_size(16)));

uint64_t stack_probe(uint64_t x) {
    volatile v2u64 box;      /* local de 16 bytes, alineado a 16 */
    v2u64 v = { x, x + 1 };

    box = v;                 /* store ALINEADO (movaps/movdqa) a la pila */

    printf("USED IN JASMIN: stack_probe(%lu)\n", (unsigned long)x);

    return (uint64_t)(box[0] + box[1]);
}

extern uint64_t run(uint64_t seed);

int main(void) {
    uint64_t result;

    result = run(5);
    printf("RESULT        : run(5) = %lu\n", (unsigned long)result);

    printf("\n");

    result = run(100);
    printf("RESULT        : run(100) = %lu\n", (unsigned long)result);

    return 0;
}
