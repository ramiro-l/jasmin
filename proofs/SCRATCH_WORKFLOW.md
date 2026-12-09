# Workflow: iterar pruebas de Coq en un archivo scratch

Cuando haya que desarrollar o depurar un lema dentro de un archivo `.v` grande
(por ejemplo `stack_alloc_proof_2.v`, ~5000 líneas), **no recompilar el archivo
grande en cada intento**. Compilar un scratch que importe el `.vo` ya compilado:
tarda segundos en vez de minutos.

## Procedimiento

1. Crear `proofs/compiler/scratch_<tema>.v` con los imports y settings del
   archivo grande. Ejemplo:

   ```coq
   From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat seq eqtype ssralg.
   From Coq Require Import ZArith.
   From ITree Require Import Basics ITree ITreeFacts Exception.
   Import Basics.Monads.
   Require Import psem psem_facts compiler_util.
   Require Import utils syscall wsize word type low_memory sem_type values wseq.
   Require Import it_sems_core_defs core_logics xrutt xrutt_facts rutt_extras.
   Require Import stack_alloc_proof_2.

   Local Open Scope Z_scope.
   Import MonadNotation ITreeNotations.
   Local Open Scope monad_scope.

   Section SCRATCH.
   Context {ep : sem_params.EstateParams}.
   (* Context (pmap : pos_map). etc. según lo que use el lema *)

   (* ... lema a desarrollar ... *)

   End SCRATCH.
   ```

2. Agregar el scratch a `proofs/_CoqProject` (temporalmente) para que `make`
   use exactamente los mismos flags:

   ```
   compiler/scratch_<tema>.v
   ```

3. Iterar con:

   ```
   make compiler/scratch_<tema>.vo
   ```

   Eso compila/chequea **solo el scratch** y carga el `.vo` grande ya compilado.

4. Cuando el lema cierra (`Qed.`), copiarlo al archivo real y compilar ese `.vo`
   **una sola vez**.

5. Recién al final quitar la línea de `_CoqProject` y borrar el scratch.
   Mientras se itera, **no borrarlo**.

## Tips que ahorran tiempo

- Usar `Show.` y `let T := type of H in idtac "T:" T.` para inspeccionar goals
  e hipótesis sin adivinar.
- Si un `rewrite` falla por `eval_atype` vs `cword` o por `[seq ...]` vs `::`,
  probar `cbn [map]` (reduce el `[seq]` sin desenvolver `val_of_wseq`) y
  `change ... in H` para alinear la forma sintáctica.
- Si un `Fixpoint` no se pela con `t_xrbindP`, usar `change` a la forma `Let`
  exacta y después `rewrite`.
- Para branches imposibles, usar `discriminate`/`done` y, si hace falta,
  `change (type_error = ok _ -> False)` o un lema de error dedicado.
- Mantener el scratch en `proofs/compiler/` (no en `/tmp`) para que `-R compiler
  Jasmin` y `make` resuelvan los imports sin flags extra.
