(* Actual container expansion and active-key transitions preserve the
   concrete execution provenance of every retained constructor record. *)
open Con_leche;;
open Source_constructor_property;;
open Source_nest_frames;;
let SOURCE_NESTED_RECORD_RULE = new_definition
 `source_nestedRecordRule P ctx r env <=>
   !prog n cty us ds np grp cs.
    source_nestGrowGroup ctx(source_hiAt ctx(LENGTH prog))us ds(source_nestFrameMates ctx n)[(n,cty)]=INR grp /\
    source_nestGroupCtors ctx np(MAP FST grp)=INR cs ==>
    source_ctorRecordRule P ctx r env
     (APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)(source_hiAt ctx(LENGTH prog)))grp))prog)
     (source_hiAt ctx(LENGTH prog)+LENGTH grp)us ds(MAP FST grp)
     (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)cs`;;
let SOURCE_NEST_FRAME_PROPERTY = prove
 (`!P ctx r env fuel prog hi us ds np grp st out.
   (!cs. source_nestGroupCtors ctx np(MAP FST grp)=INR cs ==>
     source_ctorRecordRule P ctx r env(APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog)
      (hi+LENGTH grp)us ds(MAP FST grp)(source_mapIdx(\i p. EFVar(hi+i)(SND p))grp)cs) /\
   source_nfAll P st /\
   (!prog' dep e before q. source_nfAll P before /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==>
     source_nfAll P(SND(SND q))) /\
   source_nestFrame ctx r env(source_nestPos r env ctx fuel)prog hi us ds np grp st=INR out ==>
   source_nfAll P out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FRAME;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:source_nest_state` then SUBST_ALL_TAC(SYM th) else failwith "frame result") THEN
  MATCH_MP_TAC SOURCE_NEST_CTORS_PROPERTY THEN
  MAP_EVERY EXISTS_TAC[`x':(constant_val#num)list`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`\crest:kexpr. fuel:num`;
    `APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)hi)(grp:(kname#kexpr)list)))prog`;`hi+LENGTH(grp:(kname#kexpr)list)`;
    `us:klevel list`;`ds:kexpr list`;`MAP FST(grp:(kname#kexpr)list)`;
    `source_mapIdx(\i p:kname#kexpr. EFVar(hi+i)(SND p))grp`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_NEST_CONT_NEW_PROPERTY = prove
 (`!P ctx r env fuel prog kb n us ds np cty st out.
   source_nestedRecordRule P ctx r env /\ source_nfAll P st /\
   (!prog' dep e before q. source_nfAll P before /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==>
     source_nfAll P(SND(SND q))) /\
   source_nestContNew ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np cty st=INR out ==>
   source_nfAll P(SND out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_NEW;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nfAll P(x':source_nest_state)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_FRAME_PROPERTY THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
      `source_nestWalkStack ctx prog ds`;`source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))`;
      `us:klevel list`;`ds:kexpr list`;`np:num`;`x:(kname#kexpr)list`;
      `SourceNestState(source_stateKeys st)(APPEND(MAP(\p. SourceNestKey(FST p)us ds)(x:(kname#kexpr)list))(source_stateActive st))(source_stateCtorNfs st)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `cs:(constant_val#num)list` THEN DISCH_TAC THEN
      UNDISCH_TAC `source_nestedRecordRule P ctx r env` THEN REWRITE_TAC[SOURCE_NESTED_RECORD_RULE] THEN
      DISCH_THEN(MP_TAC o SPECL[`source_nestWalkStack ctx prog ds`;`n:kname`;`cty:kexpr`;`us:klevel list`;
       `ds:kexpr list`;`np:num`;`x:(kname#kexpr)list`;`cs:(constant_val#num)list`]) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_NF_ALL_REKEY THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`out:source_nest_kind#source_nest_state` then SUBST_ALL_TAC(SYM th) else failwith "container result") THEN
  REWRITE_TAC[SND] THEN MATCH_MP_TAC SOURCE_NF_ALL_REKEY THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_CONT_KEY_PROPERTY = prove
 (`!P ctx r env fuel prog kb n us ds np cty st out.
   source_nestedRecordRule P ctx r env /\ source_nfAll P st /\
   (!prog' dep e before q. source_nfAll P before /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==>
     source_nfAll P(SND(SND q))) /\
   source_nestContKey ctx r env(source_nestPos r env ctx fuel)prog kb n us ds np cty st=INR out ==>
   source_nfAll P(SND out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_KEY] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FAIL;distinctness "sum";injectivity "sum"]) THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[SND];
    MATCH_MP_TAC SOURCE_NEST_CONT_NEW_PROPERTY THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
      `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`np:num`;`cty:kexpr`;`st:source_nest_state`] THEN
    ASM_REWRITE_TAC[]]);;
let SOURCE_NEST_CONT_PROPERTY = prove
 (`!P ctx r env fuel prog kb n us args st out.
   source_nestedRecordRule P ctx r env /\ source_nfAll P st /\
   (!prog' dep e before q. source_nfAll P before /\
     source_nestPos r env ctx fuel prog' dep 0 e before=INR q ==>
     source_nfAll P(SND(SND q))) /\
   source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st=INR out ==>
   source_nfAll P(SND out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NEST_CONT_KEY_PROPERTY THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
    `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`source_take(FST(x:num#(constant_val#num)list))(args:kexpr list)`;
    `FST(x:num#(constant_val#num)list)`;`SND(x'''':num#kexpr)`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[]);;
let source_container_property_theorems=[
 "SOURCE_NEST_FRAME_PROPERTY",SOURCE_NEST_FRAME_PROPERTY;
 "SOURCE_NEST_CONT_NEW_PROPERTY",SOURCE_NEST_CONT_NEW_PROPERTY;
 "SOURCE_NEST_CONT_KEY_PROPERTY",SOURCE_NEST_CONT_KEY_PROPERTY;
 "SOURCE_NEST_CONT_PROPERTY",SOURCE_NEST_CONT_PROPERTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER PROPERTY VERIFIED] %s\n%!" name)source_container_property_theorems;;
