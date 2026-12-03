(* The actual IH-opening result is read identically before and after
   constructor installation. Its support follows from the executed opening,
   rather than a separately supplied support property for each index. *)
open Con_leche;;
open Source_call_row_resolution;;
open Source_resolution_fields;;
open Source_resolution_reading;;
open Source_generated_call_data;;
let SOURCE_EXECUTED_IH_RETAINED_READINGS = prove
 (`!g t tele w d vs indices S cval env next out phi rho args.
   source_ihParts g t tele w d=SOME(vs,indices) /\
   source_constsResolve env w /\ source_retainedNames cval env next out ==>
   (source_spineFit S next out phi rho(source_readFields d(MAP source_fvarTypeD vs))args <=>
    source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD vs))args) /\
   MAP(\a. interp S next out(source_readAt(d+LENGTH vs)a)phi rho)indices=
   MAP(\a. interp S cval env(source_readAt(d+LENGTH vs)a)phi rho)indices`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`t:num`;`tele:num`;`w:kexpr`;`d:num`;`vs:kexpr list`;`indices:kexpr list`;
   `env:kenv`]SOURCE_IH_PARTS_RESOLVED) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVED_SPINE_FIT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC SOURCE_RESOLVE_READ_AT THEN
      MP_TAC(REWRITE_RULE[GSYM ALL_MEM](ASSUME `ALL(source_constsResolve env)(indices:kexpr list)`)) THEN
      DISCH_THEN(MP_TAC o SPEC `a:kexpr`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]]]);;
let SOURCE_EXECUTED_CALL_TARGET_RETAINED = prove
 (`!g rd x fvs ws q vs indices S cval env next out phi tup rho prefix fields args.
   source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   source_constsResolve env(source_getDefault ws(FST q)(EBVar 0)) /\
   source_constsResolve env(source_getDefault fvs(FST q)(EBVar 0)) /\
   source_retainedNames cval env next out ==>
   source_callTarget S next out phi tup rho(source_callRow g rd x fvs ws q)prefix fields args=
   source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws q)prefix fields args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;
   `q:num#num#num`;`vs:kexpr list`;`indices:kexpr list`;`env:kenv`]SOURCE_CALL_ROW_RESOLVED) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN
   `MAP(\e. interp S next out e phi(source_callValuation rho prefix fields args))
      (FST(SND(SND(source_callRow g rd x fvs ws(q:num#num#num)))))=
    MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))
      (FST(SND(SND(source_callRow g rd x fvs ws q))))` ASSUME_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_RESOLVED_INTERP THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[GSYM ALL_MEM](ASSUME
     `ALL(source_constsResolve env)(FST(SND(SND(source_callRow g rd x fvs ws(q:num#num#num)))))`)) THEN
    DISCH_THEN(MP_TAC o SPEC `e:kexpr`) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CALL_TARGET] THEN ASM_SIMP_TAC[SOURCE_RESOLVED_INTERP]);;
let source_executed_ih_retained_readings_theorems=[
 "SOURCE_EXECUTED_IH_RETAINED_READINGS",SOURCE_EXECUTED_IH_RETAINED_READINGS;
 "SOURCE_EXECUTED_CALL_TARGET_RETAINED",SOURCE_EXECUTED_CALL_TARGET_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE EXECUTED IH RETAINED READINGS VERIFIED] %s\n%!" name)source_executed_ih_retained_readings_theorems;;
