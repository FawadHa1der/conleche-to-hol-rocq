(* The constructor loop appends exactly the restored normalized record
   produced by the field walk before invoking its continuation. *)
open Con_leche;;
open Source_normal_table_state;;
let SOURCE_NEST_CTORS_STATE_STEP = prove
 (`!ctx r env rec prog hi us ds names holes cv nf cs st out.
   source_nestCtors ctx r env rec prog hi us ds names holes(CONS(cv,nf)cs)st=INR out ==>
   ?crest q rest.
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_nestFields(rec crest)prog hi nf 0 crest st=INR q /\
    source_nestCtors ctx r env rec prog hi us ds names holes cs
      (SourceNestState(source_stateKeys(SND(SND(SND q))))(source_stateActive(SND(SND(SND q))))
       (APPEND(source_stateCtorNfs(SND(SND(SND q))))
        [source_nestCtorNf ctx prog hi us ds cv(FST(SND q))(FST(SND(SND q)))]))=INR rest /\
    out=(CONS(FST q,source_closeTelescope(FST(SND q))hi(FST(SND(SND q))))(FST rest),SND rest)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_CTORS;SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;
    LET_DEF;LET_END_DEF;FST;SND;injectivity "sum";PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`x':kexpr`;`x'''':source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`;
    `x''''''':(source_nest_kind list#kexpr)list#source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_NEST_RECORD_STATE_CLOSED = prove
 (`!ctx r env fuel prog hi n crest st ks fs body st' us ds cv.
   source_whnfFrames r env /\ source_frame hi crest /\ source_nestStackClosed prog /\
   ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\ source_nfsClosed st /\
   (!dep e before q. source_frame dep e /\ source_nfsClosed before /\
     source_nestPos r env ctx fuel prog dep 0 e before=INR q ==> source_nfsClosed(SND(SND q))) /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi n 0 crest st=INR(ks,(fs,(body,st'))) ==>
   source_nfsClosed(SourceNestState(source_stateKeys st')(source_stateActive st')
     (APPEND(source_stateCtorNfs st')[source_nestCtorNf ctx prog hi us ds cv fs body]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_NFS_CLOSED_RECORD THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`n:num`;`source_nestPos r env ctx fuel`;`prog:source_nest_hole list`;`hi:num`;`0`;
      `crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`fs:kexpr list`;`body:kexpr`;`st':source_nest_state`]
      SOURCE_NEST_FIELDS_CLOSED_STATE) THEN ASM_REWRITE_TAC[ADD_CLAUSES];
    MATCH_MP_TAC SOURCE_NEST_FIELDS_NF_CLOSED THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`fuel:num`;`n:num`;`crest:kexpr`;`st:source_nest_state`;
      `ks:source_nest_kind list`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[]]);;
let source_normal_record_state_theorems=[
 "SOURCE_NEST_CTORS_STATE_STEP",SOURCE_NEST_CTORS_STATE_STEP;
 "SOURCE_NEST_RECORD_STATE_CLOSED",SOURCE_NEST_RECORD_STATE_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL RECORD STATE VERIFIED] %s\n%!" name)source_normal_record_state_theorems;;
