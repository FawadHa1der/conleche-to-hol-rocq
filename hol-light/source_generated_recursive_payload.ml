(* The actual opened call reads the selected constructor field and its
   supplied argument values. This calculation is independent of whether
   the constructor fields belong to the true or an admissible carrier. *)
open Con_leche;;
open Source_generated_arguments;;
open Source_opened_rule_bounds;;
open Source_reading_lift;;
open Source_generated_call_data;;
open Source_block_telescope;;
open Source_table_scope;;
open Source_nat_reduction;;
open Spine_model;;
open Source_member_holes;;
open Source_nest_context;;
let SOURCE_OPENED_RECURSIVE_FIELD_PAYLOAD = prove
 (`!n ctor d fvs rest k walked vs result fields args i S cval env phi rho.
   source_openPisAtFvars n ctor d=SOME(fvs,rest) /\
   source_openPisAtFvars k walked(d+n)=SOME(vs,result) /\
   LENGTH(fields:V list)=n /\ LENGTH(args:V list)=k /\ i<n ==>
   interp S cval env(source_readAt(d+n+k)(mkAppN(source_getDefault fvs i(EBVar 0))vs))phi
    (source_consValues args(source_consValues fields rho))=
   spine_apps S(EL i fields)args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=n` ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`ctor:kexpr`;`d:num`;`fvs:kexpr list`;`rest:kexpr`]SOURCE_OPEN_PIS_LENGTH) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`ctor:kexpr`;`d:num`;`fvs:kexpr list`;`rest:kexpr`;
   `fields:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
   SOURCE_OPEN_PIS_FIELD_VALUES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\values:V list. EL i values`) THEN
  ASM_SIMP_TAC[EL_MAP] THEN BETA_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `interp S cval env(source_readAt(d+n)(source_getDefault fvs i(EBVar 0)))phi
   (source_consValues fields rho)=EL i(fields:V list)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_GET_DEFAULT];ALL_TAC] THEN
  MP_TAC(SPECL[`k:num`;`walked:kexpr`;`d+n`;`vs:kexpr list`;`result:kexpr`;
   `args:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `source_consValues fields rho`]SOURCE_OPEN_PIS_FIELD_VALUES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`n:num`;`ctor:kexpr`;`d:num`;`fvs:kexpr list`;`rest:kexpr`]SOURCE_OPEN_PIS_VARIABLE_BOUNDS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_getDefault fvs i(EBVar 0))<=d+n /\
   source_bvarBound(source_getDefault fvs i(EBVar 0))=0` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`fvs:kexpr list`;`\v:kexpr. source_fvarRange v<=d+n /\ source_bvarBound v=0`;
     `i:num`;`EBVar 0`]SOURCE_GET_DEFAULT_ALL) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`d+n`;`source_getDefault fvs i(EBVar 0)`;`args:V list`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues fields rho`]
   SOURCE_BOUNDS_LIFT_READ) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ASSUME `LENGTH(args:V list)=k`] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN
  ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SPINE_INTERP_APPS;GSYM MAP_o;o_DEF;ADD_ASSOC]);;
let SOURCE_GENERATED_CALL_TARGET_PAYLOAD = prove
 (`!g rd x fvs rest ws q vs indices result args fields S cval env phi tup rho prefix.
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   source_openPisAtFvars(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,result) /\
   LENGTH(fields:V list)=source_ctorNumFields x /\ LENGTH(args:V list)=SND(SND q) /\
   FST q<source_ctorNumFields x ==>
   source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws q)prefix fields args=
   c_unionTagged(st_core S)(source_callRecursor rd(FST(SND q)))
    (tup(source_callRecursor rd(FST(SND q)))
     (MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH vs)a)phi
      (source_consValues args(source_consValues(APPEND prefix fields)rho)))indices))
    (spine_apps S(EL(FST q)fields)args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(vs:kexpr list)=SND(SND(q:num#num#num))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`SND(SND(q:num#num#num))`;`source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;
     `LENGTH(source_genPrefix g)+source_ctorNumFields x`;`vs:kexpr list`;`result:kexpr`]SOURCE_OPEN_PIS_LENGTH) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;
   `ws:kexpr list`;`q:num#num#num`;`vs:kexpr list`;`indices:kexpr list`]SOURCE_CALL_ROW_PARTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CALL_TARGET;FST;SND;GSYM MAP_o;o_DEF;SOURCE_CALL_VALUATION] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[SOURCE_CONS_VALUES_APPEND] THEN
  REWRITE_TAC[ASSUME `LENGTH(vs:kexpr list)=SND(SND(q:num#num#num))`] THEN
  MATCH_MP_TAC SOURCE_OPENED_RECURSIVE_FIELD_PAYLOAD THEN
  MAP_EVERY EXISTS_TAC[`source_ctorDeclared x`;`rest:kexpr`;`source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;`result:kexpr`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_generated_recursive_payload_theorems=[
 "SOURCE_OPENED_RECURSIVE_FIELD_PAYLOAD",SOURCE_OPENED_RECURSIVE_FIELD_PAYLOAD;
 "SOURCE_GENERATED_CALL_TARGET_PAYLOAD",SOURCE_GENERATED_CALL_TARGET_PAYLOAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED RECURSIVE PAYLOAD VERIFIED] %s\n%!" name)source_generated_recursive_payload_theorems;;
