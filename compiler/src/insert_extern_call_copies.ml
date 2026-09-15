open Utils
open Wsize
open Prog

(* ------------------------------------------------------------------------ *)
(* Materialización de los argumentos y los resultados de las llamadas a
   funciones externas.

   Una llamada a una función externa sigue la convención de llamada de la
   arquitectura: sus argumentos y sus resultados se asignan respectivamente a
   [Arch.argument_vars] y [Arch.ret_vars]; ver
   [Regalloc.allocate_forced_registers] y los campos [call_reg_args] /
   [call_reg_ret] de la convención de llamada.

   La asignación de registros sólo *restringe* las variables que recibe a esos
   registros; nunca introduce las copias que hacen falta cuando la misma
   variable se usa en otro lado.  Eso pasa apenas:

     - una variable es a la vez argumento y resultado ([r = @add(r, b)]):
       tendría que vivir en dos registros a la vez;
     - un argumento sigue vivo después de la llamada ([s = @f(x)] y después se
       usa [x]): los registros de la ABI son volátiles, así que el valor se
       destruiría;
     - los argumentos no son variables ([@f(x + 1)]).

   Por eso normalizamos toda llamada externa cuyos argumentos y resultados van
   a registros (no arrays) de esta forma:

     t_1 = e_1; ... t_n = e_n;
     u_1, ..., u_m = @f(t_1, ..., t_n);
     l_1 = u_1; ... l_m = u_m;

   donde los [t_i] y los [u_j] son variables frescas y de vida corta: son las
   únicas restringidas por la ABI, y mueren apenas se hace la llamada, de modo
   que los registros de la ABI quedan libres.

   Es la misma transformación que la asignación de stack hace para
   [#randombytes] (ver [alloc_syscall] en [proofs/compiler/stack_alloc.v],
   donde el puntero argumento, el largo y el resultado se renombran a variables
   frescas).

   La transformación se aplica antes de entrar al compilador de Coq: el
   pipeline de Coq verifica que la asignación de registros sólo renombre
   variables (ver [check_sprog] y [allocation.ml]), así que las copias que pide
   la ABI no se pueden introducir ahí.  Todos los pases de Coq ven entonces las
   llamadas ya normalizadas, como si en la fuente se hubieran escrito así. *)

(* Los registros de la ABI sólo pueden contener valores escalares: los arrays y
   otros tipos complejos se rechazan (por ahora) y se dejan intactos. *)
let is_abi_ty = function
  | Bty (U _) -> true
  | _ -> false

let doit (f : ('info, 'asm) func) : ('info, 'asm) func =
  let count = ref 0 in
  let fresh loc ty =
    let name = Format.sprintf "__extern_%d" !count in
    incr count;
    V.mk name (Reg (Normal, Direct)) ty loc []
  in
  (* Las instrucciones que introducimos llevan una ubicación fresca, porque
     algunos pases (p.ej. la eliminación de código muerto) indexan información
     por ubicación. *)
  let mk i d = { i with i_desc = d; i_loc = L.refresh_i_loc i.i_loc } in
  let rec trans_i (i : ('info, 'asm) instr) : ('info, 'asm) instr list =
    match i.i_desc with
    | Cif (e, s1, s2) ->
       [ { i with i_desc = Cif (e, trans_s s1, trans_s s2) } ]
    | Cfor (x, r, s) ->
       [ { i with i_desc = Cfor (x, r, trans_s s) } ]
    | Cwhile (a, s1, e, info, s2) ->
       [ { i with i_desc = Cwhile (a, trans_s s1, e, info, trans_s s2) } ]
    | Csyscall (lvs, Syscall_t.ExternFun (name, tin, tout), es) ->
       trans_call i lvs (name, tin, tout) es
    | _ -> [ i ]

  and trans_s (s : ('info, 'asm) stmt) : ('info, 'asm) stmt =
    List.flatten (List.map trans_i s)

  and trans_call i lvs (name, tin, tout) es =
    if List.length es <> List.length tin
       || List.length lvs <> List.length tout
       || not (List.for_all is_abi_ty (tin @ tout))
    then [ i ] (* las llamadas mal tipadas se rechazan más adelante; los arrays
                  todavía no están soportados *)
    else
      let loc = i.i_loc.base_loc in
      let var ty = fresh loc ty in
      let lval x = Lvar (L.mk_loc loc x) in
      let expr x = Pvar (gkvar (L.mk_loc loc x)) in
      let arg (e, ty) =
        let x = var ty in
        mk i (Cassgn (lval x, E.AT_none, ty, e)), expr x
      in
      let res (lv, ty) =
        (* Un resultado ignorado lo reemplaza por una variable fresca
           [Regalloc.fill_in_missing_names]. *)
        match lv with
        | Lnone _ -> None, lv
        | _ ->
          let x = var ty in
          Some (mk i (Cassgn (lv, E.AT_none, ty, expr x))), lval x
      in
      let args, es = List.split (List.map arg (List.combine es tin)) in
      let rs, lvs = List.split (List.map res (List.combine lvs tout)) in
      let call =
        (* La instrucción original conserva su ubicación. *)
        { i with i_desc = Csyscall (lvs, Syscall_t.ExternFun (name, tin, tout), es) }
      in
      args @ (call :: List.filter_map (fun x -> x) rs)
  in
  { f with f_body = trans_s f.f_body }
