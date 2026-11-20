(* Actual successful rule generation supplies every IH opening. Source
   variable bounds provide the complete call-row reading prerequisites. *)
open Con_leche;;
open Source_generated_rule_calls;;
open Source_generated_ih_spine;;
open Source_generated_minor_closure;;
open Source_opened_rule_bounds;;
let SOURCE_TARGET_DOMAINS_RANGE = prove
 (`!vs e ws d. source_targetPiDomsWith vs e=SOME ws /\
   ALL(\a. source_fvarRange a<=d)vs /\ source_fvarRange e<=d ==>
   ALL(\a. source_fvarRange a<=d)ws`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;injectivity "option"] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;distinctness "option";SOURCE_OPTION_MAP_SOME;ALL;SOURCE_FVARRANGE;UC_MAX_LE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ALL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `source_inst1 h 0 a1` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_RANGE_INSTANTIATE_BOUND THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERATED_CALL_ROWS_READY = prove
 (`!g recOf us c x rhs.
   source_classGenRule g recOf us c x=SOME rhs /\
   source_fvarRange(source_ctorWalked x)<=LENGTH(source_genPrefix g) /\ source_bvarBound(source_ctorWalked x)=0 /\
   ALL(\q. source_fvarRange(source_motVar g(FST(SND q)))<=LENGTH(source_genPrefix g)+source_ctorNumFields x)(source_ihRows x) ==>
   ?fvs rest ws.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    !l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`c:num`;`x:source_class_ctor`;`rhs:kexpr`]
    SOURCE_GENERATED_RULE_CALL_ROWS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`(X_CHOOSE_THEN `ws:kexpr list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x /\ LENGTH(ws:kexpr list)=source_ctorNumFields x` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH;SOURCE_TARGET_PI_DOMS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound a=0)fvs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_OPEN_PIS_VARIABLE_BOUNDS THEN MAP_EVERY EXISTS_TAC[`source_ctorDeclared x`;`rest:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_fvarRange a<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound a=0)ws` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN REWRITE_TAC[TAUT `p ==> q /\ r <=> (p ==> q) /\ (p ==> r)`;FORALL_AND_THM] THEN REWRITE_TAC[ALL_MEM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_TARGET_DOMAINS_RANGE THEN MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`source_ctorWalked x`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[ALL_MEM];MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `LENGTH(source_genPrefix g)` THEN ASM_REWRITE_TAC[LE_ADD]];
      MATCH_MP_TAC SOURCE_TARGET_DOMAINS_BVAR_CLOSED THEN MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`source_ctorWalked x`] THEN
       ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]];ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM(source_getDefault(source_ihRows x)l(0,(0,0)))(source_ihRows x)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN ASM_MESON_TAC[MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `FST(source_getDefault(source_ihRows x)l(0,(0,0)))<source_ctorNumFields x` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IH_ROW_FIELD_BOUND THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CALL_ROW_READY;LET_DEF;LET_END_DEF] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`FST(source_getDefault(source_ihRows x)l(0,(0,0)))`;
      `FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;`SND(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`]) THEN
    ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[];
    ALL_TAC;ALL_TAC;ALL_TAC;ALL_TAC;
    ASM_MESON_TAC[ALL_MEM];
    REWRITE_TAC[SOURCE_MOT_VAR;SOURCE_SLOT_VAR;SOURCE_BVARBOUND]] THEN
  MP_TAC(ISPECL[`ws:kexpr list`;`\a. source_fvarRange a<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound a=0`;
    `FST(source_getDefault(source_ihRows x)l(0,(0,0)))`;`EBVar 0`]SOURCE_GET_DEFAULT_ALL) THEN
  MP_TAC(ISPECL[`fvs:kexpr list`;`\a. source_fvarRange a<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound a=0`;
    `FST(source_getDefault(source_ihRows x)l(0,(0,0)))`;`EBVar 0`]SOURCE_GET_DEFAULT_ALL) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_generated_call_ready_theorems=[
 "SOURCE_TARGET_DOMAINS_RANGE",SOURCE_TARGET_DOMAINS_RANGE;
 "SOURCE_GENERATED_CALL_ROWS_READY",SOURCE_GENERATED_CALL_ROWS_READY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CALL READY VERIFIED] %s\n%!" name)source_generated_call_ready_theorems;;
