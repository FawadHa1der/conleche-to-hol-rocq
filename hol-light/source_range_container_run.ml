(* The actual container guards supply the parameter frame used by the
   mutually recursive preservation proof; no additional runtime guard. *)
open Con_leche;;
open Source_range_container_state;;
let SOURCE_NEST_CONT_RANGE_STATE = prove
 (`!ctx r env stored fuel prog dep kb n us args st out.
   source_whnfFrames r env /\ source_envScoped stored /\ source_ctxFind ctx=Env_find stored /\
   source_nestStackRange ctx prog /\ ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\
   ALL(source_frame dep)args /\ source_nfsRange(source_ctxNumParams ctx) st /\
   (!prog' d e before q. source_nestStackRange ctx prog' /\ source_frame d e /\ source_nfsRange(source_ctxNumParams ctx) before /\
     source_nestPos r env ctx fuel prog' d 0 e before=INR q ==> source_nfsRange(source_ctxNumParams ctx)(SND(SND q))) /\
   source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st=INR out ==>
   source_nfsRange(source_ctxNumParams ctx)(SND out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NEST_CONT_KEY_RANGE_STATE THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`stored:kenv`;`fuel:num`;
    `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`source_take(FST(x:num#(constant_val#num)list))(args:kexpr list)`;
    `FST(x:num#(constant_val#num)list)`;`FST(x'''':num#kexpr)`;`SND(x'''':num#kexpr)`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[PAIR] THEN MATCH_MP_TAC SOURCE_NEST_ARGUMENT_FRAMES THEN EXISTS_TAC `dep:num` THEN ASM_REWRITE_TAC[]);;
let source_range_container_run_theorems=[
 "SOURCE_NEST_CONT_RANGE_STATE",SOURCE_NEST_CONT_RANGE_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RANGE CONTAINER RUN VERIFIED] %s\n%!" name)source_range_container_run_theorems;;
