(* The simultaneous induction discharges node binding provenance from
   the real instantiated positivity derivation, including cache resets. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_binding_goal;;
open Source_positivity_binding_telescope;;
open Source_positivity_binding_constructors;;
open Source_positivity_binding_containers;;
let SOURCE_POS_INST_DERIV_BINDINGS = prove
 (`!r env ctx j ts. source_posInstDeriv r env ctx j ts ==>
   !S cval phi base. source_callsSound S cval env phi r /\
    source_envScoped env /\ source_ctxFind ctx=Env_find env /\
    LENGTH base=source_hiAt ctx 0 ==> source_posBindingJ ctx base j ts`,
  MATCH_MP_TAC SOURCE_POS_INST_DERIV_INDUCT THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SOURCE_POS_BINDING_EMPTY] THENL
   [ASM_MESON_TAC[SOURCE_POS_BINDING_PI];
    ASM_MESON_TAC[SOURCE_POS_BINDING_FRESH];
    ASM_MESON_TAC[SOURCE_POS_BINDING_CACHED];
    ASM_MESON_TAC[SOURCE_POS_BINDING_FRAME];
    ASM_MESON_TAC[SOURCE_POS_BINDING_CTORS];
    ASM_MESON_TAC[SOURCE_POS_BINDING_TELE]]);;
let source_positivity_binding_induction_theorems=[
 "SOURCE_POS_INST_DERIV_BINDINGS",SOURCE_POS_INST_DERIV_BINDINGS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY BINDING INDUCTION VERIFIED] %s\n%!" name)source_positivity_binding_induction_theorems;;
