(* Bound-variable closure before abstraction. These facts prevent a
   generated closing telescope from hiding a pre-existing loose index. *)
open Con_leche;;
open Source_frame;;
open Source_parameter_comparison;;
open Source_nest_syntax;;
let SOURCE_INSTANTIATE_BVAR_CLOSED = prove
 (`!body a. source_bvarBound body<=1 /\ source_bvarBound a=0 ==>
   source_bvarBound(source_inst1 a 0 body)=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM ONE](SPECL[`body:kexpr`;`a:kexpr`;`0`]SOURCE_BOUND_INSTANTIATE)) THEN ASM_REWRITE_TAC[LE]);;
let SOURCE_TELESCOPE_BVAR_CLOSED = prove
 (`!fs d body. ALL(\e. source_bvarBound e=0)fs /\ source_bvarBound body=0 ==>
   source_bvarBound(source_closeTelescope fs d body)=0`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CLOSE_TELESCOPE];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_bvarBound(source_closeTelescope t(SUC d)body)=0` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLOSE_TELESCOPE;SOURCE_BVARBOUND;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`source_closeTelescope t(SUC d)body`;`d:num`;`0`]SOURCE_ABSTRACT_BOUND) THEN ASM_REWRITE_TAC[LE_REFL;GSYM ONE]);;
let SOURCE_OPEN_BVAR_CLOSED = prove
 (`!n e d fvs body. source_openPisAtFvars n e d=SOME(fvs,body) /\ source_bvarBound e=0 ==>
   ALL(\a. source_bvarBound a=0)(MAP source_fvarTypeD fvs) /\
   ALL(\a. source_bvarBound a=0)fvs /\ source_bvarBound body=0`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[MAP;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_bvarBound A=0 /\ source_bvarBound B<=1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BVARBOUND;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO];ALL_TAC] THEN
  SUBGOAL_THEN `source_bvarBound(source_inst1(EFVar d A)0 B)=0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_BVAR_CLOSED THEN ASM_REWRITE_TAC[SOURCE_BVARBOUND];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`;`body:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[MAP;ALL;SOURCE_FVAR_TYPE;SOURCE_BVARBOUND]);;
let SOURCE_INST_PIS_BVAR_CLOSED = prove
 (`!args e tail. source_instPisWith args e=SOME tail /\
   ALL(\a. source_bvarBound a=0)args /\ source_bvarBound e=0 ==> source_bvarBound tail=0`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL;SOURCE_BVARBOUND;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h 0 a1`;`tail:kexpr`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_INSTANTIATE_BVAR_CLOSED THEN ASM_REWRITE_TAC[]);;
let SOURCE_APP_ARGS_BVAR_CLOSED = prove
 (`!e. source_bvarBound e=0 ==> ALL(\a. source_bvarBound a=0)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_BVARBOUND;getAppArgs;ALL;ALL_APPEND;LEVEL_MAX_ZERO] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_APPS_BVAR_CLOSED = prove
 (`!args f. source_bvarBound f=0 /\ ALL(\a. source_bvarBound a=0)args ==>
   source_bvarBound(mkAppN f args)=0`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[mkAppN] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;mkAppN] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_BVARBOUND;LEVEL_MAX_ZERO]);;
let SOURCE_TARGET_DOMAINS_BVAR_CLOSED = prove
 (`!vs e ws. source_targetPiDomsWith vs e=SOME ws /\ ALL(\a. source_bvarBound a=0)vs /\ source_bvarBound e=0 ==>
   ALL(\a. source_bvarBound a=0)ws`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;injectivity "option"] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;distinctness "option";SOURCE_OPTION_MAP_SOME;ALL;SOURCE_BVARBOUND;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ALL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `source_inst1 h 0 a1` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_INSTANTIATE_BVAR_CLOSED THEN ASM_REWRITE_TAC[]);;
let source_generated_closure_theorems=[
 "SOURCE_INSTANTIATE_BVAR_CLOSED",SOURCE_INSTANTIATE_BVAR_CLOSED;
 "SOURCE_TELESCOPE_BVAR_CLOSED",SOURCE_TELESCOPE_BVAR_CLOSED;
 "SOURCE_OPEN_BVAR_CLOSED",SOURCE_OPEN_BVAR_CLOSED;
 "SOURCE_INST_PIS_BVAR_CLOSED",SOURCE_INST_PIS_BVAR_CLOSED;
 "SOURCE_APP_ARGS_BVAR_CLOSED",SOURCE_APP_ARGS_BVAR_CLOSED;
 "SOURCE_APPS_BVAR_CLOSED",SOURCE_APPS_BVAR_CLOSED;
 "SOURCE_TARGET_DOMAINS_BVAR_CLOSED",SOURCE_TARGET_DOMAINS_BVAR_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED CLOSURE VERIFIED] %s\n%!" name)source_generated_closure_theorems;;
