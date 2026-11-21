(* Read every generated recursive lambda in its actual filtered order.
   The name fallback is unreachable in the successful source run. *)
open Con_leche;;
open Source_rule_ih_order;;
open Source_scoped_rule_ih;;
let SOURCE_RULE_CALLEE_NAME = new_definition
 `source_ruleCalleeName recOf t=match recOf t with SOME name -> name | NONE -> NAnon`;;
let SOURCE_RULE_IH_VALUES = prove
 (`!g rd recOf us x fvs ws ihs S cval env phi rho prefix fields.
   source_boundVariables(source_genParams g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   LENGTH(prefix:V list)=LENGTH(source_genPrefix g) /\ LENGTH(fields:V list)=source_ctorNumFields x /\
   source_optionFilterMapM(source_ruleIH g recOf us x fvs ws)(list_of_seq(\i. i)(source_ctorNumFields x))=SOME ihs /\
   (!i t tele. MEM(i,(t,tele))(source_ihRows x) ==>
    source_fvarRange(source_getDefault ws i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
    source_bvarBound(source_getDefault ws i(EBVar 0))=0 /\
    source_fvarRange(source_getDefault fvs i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
    source_bvarBound(source_getDefault fvs i(EBVar 0))=0) ==>
   MAP(\ih. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)ih)phi
       (source_consValues(APPEND prefix fields)rho))ihs=
   MAP(\row. source_namedCallHypothesis S cval env phi rho prefix fields(source_callRow g rd x fvs ws row)
       (source_ruleCalleeName recOf(FST(SND row)))us)(source_ihRows x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`x:source_class_ctor`;
    `fvs:kexpr list`;`ws:kexpr list`;`ihs:kexpr list`;
    `\ih. interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)ih)phi
      (source_consValues(APPEND prefix fields)rho)`;
    `\row:num#num#num. source_namedCallHypothesis S cval env phi rho prefix fields(source_callRow g rd x fvs ws row)
       (source_ruleCalleeName recOf(FST(SND row)))us`]SOURCE_RULE_IH_ORDER) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC[`i:num`;`t:num`;`tele:num`;`ih:kexpr`] THEN STRIP_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_getDefault(source_ctorKinds x)i SourceFieldOrdinary=SourceFieldRecursive t tele` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IH_ROWS_MEMBER];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`x:source_class_ctor`;
    `fvs:kexpr list`;`ws:kexpr list`;`i:num`;`t:num`;`tele:num`;`SOME(ih:kexpr)`]SOURCE_RULE_IH_RECURSIVE_CALLEE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `vs:kexpr list`(X_CHOOSE_THEN `indices:kexpr list`
    (X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `ih':kexpr` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[SOURCE_RULE_CALLEE_NAME;FST;SND] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`recOf:num->kname option`;`us:klevel list`;
    `x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;`i:num`;`t:num`;`tele:num`;`vs:kexpr list`;`indices:kexpr list`;
    `name:kname`;`ih:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `prefix:V list`;`fields:V list`]SOURCE_SCOPED_RULE_IH_READING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_THEN MATCH_ACCEPT_TAC]);;
let source_rule_ih_values_theorems=["SOURCE_RULE_IH_VALUES",SOURCE_RULE_IH_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RULE IH VALUES VERIFIED] %s\n%!" name)source_rule_ih_values_theorems;;
