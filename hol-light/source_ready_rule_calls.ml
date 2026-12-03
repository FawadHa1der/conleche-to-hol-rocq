(* The checked sequential call rows supply the scope conditions of every
   recursive lambda emitted by the actual rule generator. *)
open Con_leche;;
open Source_generated_ih_spine;;
open Source_rule_body_bounds;;
let SOURCE_READY_CALL_ROWS_BOUNDS = prove
 (`!g x fvs ws. (!l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l) ==>
   !i t tele. MEM(i,(t,tele))(source_ihRows x) ==>
    source_fvarRange(source_getDefault ws i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
    source_bvarBound(source_getDefault ws i(EBVar 0))=0 /\
    source_fvarRange(source_getDefault fvs i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
    source_bvarBound(source_getDefault fvs i(EBVar 0))=0`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ready") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MEM_EXISTS_EL] THEN DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `(i:num,t:num,tele:num)=EL l(source_ihRows x)` THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  USE_THEN "ready"(MP_TAC o SPEC `l:num`) THEN REWRITE_TAC[SOURCE_CALL_ROW_READY;LET_DEF;LET_END_DEF] THEN ASM_SIMP_TAC[SOURCE_GET_DEFAULT] THEN
  ASM_REWRITE_TAC[FST;SND] THEN MESON_TAC[]);;
let SOURCE_READY_RULE_IHS_BOUNDS = prove
 (`!g recOf us x fvs ws ihs. source_generationReady g /\ source_boundVariables(source_genParams g) /\
   source_optionFilterMapM(source_ruleIH g recOf us x fvs ws)(list_of_seq(\i. i)(source_ctorNumFields x))=SOME ihs /\
   (!l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l) ==>
   ALL(\ih. source_fvarRange ih<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound ih=0)ihs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_RULE_IHS_BOUNDS)))SOURCE_RULE_IHS_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_GENERATION_READY];
      MATCH_MP_TAC SOURCE_READY_CALL_ROWS_BOUNDS THEN ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_ready_rule_calls_theorems=[
 "SOURCE_READY_CALL_ROWS_BOUNDS",SOURCE_READY_CALL_ROWS_BOUNDS;
 "SOURCE_READY_RULE_IHS_BOUNDS",SOURCE_READY_RULE_IHS_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE READY RULE CALLS VERIFIED] %s\n%!" name)source_ready_rule_calls_theorems;;
