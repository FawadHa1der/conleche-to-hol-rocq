(* Actual sequential constructor processing appends only supported normal
   forms. Recursive fields propagate the same concrete table invariant. *)
open Con_leche;;
open Source_nf_resolved_record;;
open Source_nf_execution;;
open Source_nested_resolved_state;;
open Source_resolution_crest;;
open Source_resolution_syntax;;
open Source_record_property;;
open Source_nest_fields;;
let SOURCE_NEST_CTORS_NFS_RESOLVED = prove
 (`!cs support ctx r env fuel prog hi us ds names holes st out.
   source_resolutionCalls support env r /\
   ALL(\c. source_constsResolve support(cv_type(FST c)))cs /\
   ALL(source_constsResolve support)(APPEND ds holes) /\
   (!i h. source_nestHoleImg ctx prog i=SOME h ==> source_constsResolve support h) /\
   source_nfAll(source_nfResolved support)st /\
   (!crest dep e before q. source_nfAll(source_nfResolved support)before /\ source_constsResolve support e /\
     source_nestPos r env ctx(fuel crest)prog dep 0 e before=INR q ==>
     source_nfAll(source_nfResolved support)(SND(SND q))) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=INR out ==>
   source_nfAll(source_nfResolved support)(SND out)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_CTORS;injectivity "sum"] THEN MESON_TAC[SND];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ctors_tail") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `FST(h:constant_val#num)`;`SND(h:constant_val#num)`;`t:(constant_val#num)list`;`st:source_nest_state`;
    `out:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_NEST_CTORS_EXECUTION_STEP) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `u:klevel`
    (X_CHOOSE_THEN `q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`
     (X_CHOOSE_THEN `rest:(source_nest_kind list#kexpr)list#source_nest_state` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `source_constsResolve support crest` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CREST_RESOLVES THEN MAP_EVERY EXISTS_TAC
     [`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams(FST(h:constant_val#num)))us(cv_type(FST h))`] THEN
    ASM_REWRITE_TAC[SOURCE_RESOLVE_LEVELS] THEN
    MP_TAC(ASSUME `ALL(\c. source_constsResolve support(cv_type(FST c)))(CONS(h:constant_val#num)t)`) THEN
    SIMP_TAC[ALL];ALL_TAC] THEN
  ABBREV_TAC `next=SourceNestState(source_stateKeys(SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))))
     (source_stateActive(SND(SND(SND q))))(APPEND(source_stateCtorNfs(SND(SND(SND q))))
       [source_nestCtorNf ctx prog hi us ds(FST(h:constant_val#num))(FST(SND q))(FST(SND(SND q)))])` THEN
  SUBGOAL_THEN `source_nfAll(source_nfResolved support)next` ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN MATCH_MP_TAC SOURCE_NF_ALL_RECORD THEN CONJ_TAC THENL
     [MP_TAC(SPECL[`SND(h:constant_val#num)`;`support:kenv`;`source_nestPos r env ctx((fuel:kexpr->num)crest)`;
       `source_nfAll(source_nfResolved support)`;`prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;
       `st:source_nest_state`;`FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
       `FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
       `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
       `SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]
       SOURCE_NEST_FIELDS_RESOLVED_STATE) THEN ASM_REWRITE_TAC[PAIR] THEN
      DISCH_THEN MATCH_MP_TAC THEN MAP_EVERY X_GEN_TAC[`dep:num`;`e:kexpr`;`before:source_nest_state`;
       `q':source_nest_kind#(kexpr#source_nest_state)`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`crest:kexpr`;`dep:num`;`e:kexpr`;`before:source_nest_state`;
       `q':source_nest_kind#(kexpr#source_nest_state)`]) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_EXECUTED_NF_RESOLVED THEN
      MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;`SND(h:constant_val#num)`;
       `crest:kexpr`;`st:source_nest_state`;
       `FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
       `SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`] THEN
      ASM_REWRITE_TAC[PAIR]];ALL_TAC] THEN
  USE_THEN "ctors_tail"(MP_TAC o SPECL[`support:kenv`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `next:source_nest_state`;`rest:(source_nest_kind list#kexpr)list#source_nest_state`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL];ASM_REWRITE_TAC[SND]]);;
let source_nf_resolved_constructors_theorems=["SOURCE_NEST_CTORS_NFS_RESOLVED",SOURCE_NEST_CTORS_NFS_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF RESOLVED CONSTRUCTORS VERIFIED] %s\n%!" name)source_nf_resolved_constructors_theorems;;
