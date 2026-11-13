(* The actual positivity output keeps prior name support. Nested container
   checks return the normalized input; only Pi reconstruction is recursive. *)
open Con_leche;;
open Source_resolution_install;;
let SOURCE_NEST_POS_RESOLVES = prove
 (`!fuel support r env ctx prog dep kb e st q. source_resolutionCalls support env r /\ source_constsResolve support e /\
   source_nestPos r env ctx fuel prog dep kb e st=INR q ==> source_constsResolve support(FST(SND q))`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NEST_POS;SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
   `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]SOURCE_NEST_POS_OUTPUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[];ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support A /\ source_constsResolve support B` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `source_constsResolve support(EForall A B)` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];REWRITE_TAC[SOURCE_CONSTS_RESOLVE]];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support(source_inst1(EFVar dep A)0 B)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support(FST(SND(qr:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`support:kenv`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `SUC dep`;`SUC kb`;`source_inst1(EFVar dep A)0 B`;`st:source_nest_state`;`qr:source_nest_kind#(kexpr#source_nest_state)`]) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN MATCH_MP_TAC SOURCE_RESOLVE_ABSTRACT THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_FIELDS_RESOLVES = prove
 (`!n support ctx r env fuel prog base j cur st ks nds body st'. source_resolutionCalls support env r /\ source_constsResolve support cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   ALL(source_constsResolve support)nds /\ source_constsResolve support body`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))` STRIP_ASSUME_TAC))))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_CONSTS_RESOLVE](ASSUME `source_constsResolve support(EForall a0 a1)`)) THEN
  SUBGOAL_THEN `source_constsResolve support(source_inst1(EFVar(base+j)a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_POS_RESOLVES];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)(FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))) /\
    source_constsResolve support(FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))))` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`support:kenv`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
      `prog:source_nest_hole list`;`base:num`;`SUC j`;`source_inst1(EFVar(base+j)a0)0 a1`;
      `SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
      `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
      `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
      `FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
      `SND(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[PAIR];ALL_TAC] THEN
  ASM_MESON_TAC[ALL;FST;SND]);;
let SOURCE_CLOSE_TELESCOPE_RESOLVES = prove
 (`!ds support i body. ALL(source_constsResolve support)ds /\ source_constsResolve support body ==>
   source_constsResolve support(source_closeTelescope ds i body)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_CLOSE_TELESCOPE;SOURCE_CONSTS_RESOLVE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_RESOLVE_ABSTRACT THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_NEST_CTOR_RESOLVES = prove
 (`!support ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'.
   source_resolutionCalls support env r /\
   (!crest. source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
      source_constsResolve support crest) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==> source_constsResolve support closed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;
   `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
   `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
   `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_RESOLVES THEN
  MATCH_MP_TAC SOURCE_NEST_FIELDS_RESOLVES THEN MAP_EVERY EXISTS_TAC[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
   `(fuel:kexpr->num)crest`;`prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;
   `ks:source_nest_kind list`;`next:source_nest_state`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_resolution_positivity_theorems=[
 "SOURCE_NEST_POS_RESOLVES",SOURCE_NEST_POS_RESOLVES;
 "SOURCE_NEST_FIELDS_RESOLVES",SOURCE_NEST_FIELDS_RESOLVES;
 "SOURCE_CLOSE_TELESCOPE_RESOLVES",SOURCE_CLOSE_TELESCOPE_RESOLVES;
 "SOURCE_NEST_CTOR_RESOLVES",SOURCE_NEST_CTOR_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION POSITIVITY VERIFIED] %s\n%!" name)source_resolution_positivity_theorems;;
