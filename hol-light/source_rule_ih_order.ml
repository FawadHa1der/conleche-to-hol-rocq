(* The successful rule's filtered lambda outputs have exactly the same
   order as source_ihRows, including interspersed ordinary fields. *)
open Con_leche;;
open Source_generated_rule_calls;;
open Source_filter_map_reading;;
let SOURCE_RULE_IH_RECURSIVE_CALLEE = prove
 (`!g recOf us x fvs ws i t tele q.
   source_getDefault(source_ctorKinds x)i SourceFieldOrdinary=SourceFieldRecursive t tele /\
   source_ruleIH g recOf us x fvs ws i=SOME q ==>
   ?vs indices name ih.
    source_ihParts g t tele(source_getDefault ws i(EBVar 0))(LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
    recOf t=SOME name /\ q=SOME ih`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_ruleIH g recOf us x fvs ws i=SOME q` THEN
  ASM_REWRITE_TAC[SOURCE_RULE_IH;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_RULE_IH_ORDER = prove
 (`!g recOf us x fvs ws ihs read:kexpr->A. !value:(num#num#num)->A.
   source_optionFilterMapM(source_ruleIH g recOf us x fvs ws)(list_of_seq(\i. i)(source_ctorNumFields x))=SOME ihs /\
   (!i t tele ih. MEM(i,(t,tele))(source_ihRows x) /\ source_ruleIH g recOf us x fvs ws i=SOME(SOME ih) ==>
     read ih=value(i,(t,tele))) ==>
   MAP read ihs=MAP value(source_ihRows x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_IH_ROWS] THEN
  MATCH_MP_TAC SOURCE_FILTER_MAP_READING THEN
  EXISTS_TAC `source_ruleIH g recOf us x fvs ws` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`q:kexpr option`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `i<source_ctorNumFields x` ASSUME_TAC THENL
   [UNDISCH_TAC `MEM i(list_of_seq(\i:num. i)(source_ctorNumFields x))` THEN REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN MESON_TAC[];ALL_TAC] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:num`(X_CHOOSE_THEN `tele:num` ASSUME_TAC))
    (ISPEC `source_getDefault(source_ctorKinds x)i SourceFieldOrdinary`(cases "source_class_field")) THENL
   [SUBGOAL_THEN `q:kexpr option=NONE` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `source_ruleIH g recOf us x fvs ws i=SOME q` THEN ASM_REWRITE_TAC[SOURCE_RULE_IH;injectivity "option"] THEN MESON_TAC[];
      ASM_REWRITE_TAC[SOURCE_OPTION_MAP]];
    MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`x:source_class_ctor`;`fvs:kexpr list`;
      `ws:kexpr list`;`i:num`;`t:num`;`tele:num`;`q:kexpr option`]SOURCE_RULE_IH_RECURSIVE_CALLEE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `vs:kexpr list`(X_CHOOSE_THEN `indices:kexpr list`
      (X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `ih:kexpr` STRIP_ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_MAP;injectivity "option"] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SOURCE_IH_ROWS_MEMBER]]);;
let source_rule_ih_order_theorems=[
 "SOURCE_RULE_IH_RECURSIVE_CALLEE",SOURCE_RULE_IH_RECURSIVE_CALLEE;
 "SOURCE_RULE_IH_ORDER",SOURCE_RULE_IH_ORDER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RULE IH ORDER VERIFIED] %s\n%!" name)source_rule_ih_order_theorems;;
