type state = unit

(* FIXME syscall : I don't think that this implementation is a good one.
   But it allows to have something quick for the evaluator, so
   it is not crutial
*)

let _ =
  Random.self_init ()

let initial_state () = ()

let random_char _ =
  let n = Random.int 256 in
  Word0.wrepr Wsize.U8 (CoreConv.cz_of_int n)

let get_random (s : state) (z:BinNums.coq_Z) =
  let n = CoreConv.int_of_cz z in
  assert (0 <= n);
  s, List.init n random_char

(* Oráculo de llamadas externas para el evaluador.
   El evaluador no tiene forma de conocer el cuerpo de una función externa,
   así que lo único honesto es devolver una lista vacía de resultados: no
   afirmamos saber qué devuelve.  Alcanza para que [exec_syscall_s] no falle
   de forma inesperada, pero un extern que devuelva algo seguirá dando un
   error de tipo, que es el comportamiento correcto mientras el evaluador no
   sepa simular la función externa. *)
let extern_call (s : state) (_name : string) (_vs : Values.values) =
  s, ([] : Values.values)

let sc_sem : state Syscall.syscall_sem =
  { Syscall.get_random; Syscall.extern_call }
