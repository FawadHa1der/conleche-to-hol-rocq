(* The actual field loop appends a restored constructor with parameter-only
   free indices; its recursive continuation preserves the same table bound. *)
open Con_leche;;
open Source_normal_record_state;;
open Source_range_table_state;;
let SOURCE_NEST_RECORD_STATE_RANGE = prove
 (`!ctx r env fuel prog hi n crest st ks fs body st' us ds cv.
   source_whnfFrames r env /\ source_frame hi crest /\ source_nestStackRange ctx prog /\ hi=source_hiAt ctx(LENGTH prog) /\
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_ctxParams ctx) /\ source_nfsRange(source_ctxNumParams ctx) st /\
   (!dep e before q. source_frame dep e /\ source_nfsRange(source_ctxNumParams ctx) before /\
     source_nestPos r env ctx fuel prog dep 0 e before=INR q ==> source_nfsRange(source_ctxNumParams ctx)(SND(SND q))) /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi n 0 crest st=INR(ks,(fs,(body,st'))) ==>
   source_nfsRange(source_ctxNumParams ctx)(SourceNestState(source_stateKeys st')(source_stateActive st')
     (APPEND(source_stateCtorNfs st')[source_nestCtorNf ctx prog hi us ds cv fs body]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NFS_RANGE_RECORD THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`n:num`;`source_ctxNumParams ctx`;`source_nestPos r env ctx fuel`;`prog:source_nest_hole list`;`hi:num`;`0`;
      `crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`fs:kexpr list`;`body:kexpr`;`st':source_nest_state`]
      SOURCE_NEST_FIELDS_RANGE_STATE) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_NEST_FIELDS_NF_RANGE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`fuel:num`;`n:num`;`crest:kexpr`;`st:source_nest_state`;
      `ks:source_nest_kind list`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_range_record_state_theorems=[
 "SOURCE_NEST_RECORD_STATE_RANGE",SOURCE_NEST_RECORD_STATE_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RANGE RECORD STATE VERIFIED] %s\n%!" name)source_range_record_state_theorems;;
