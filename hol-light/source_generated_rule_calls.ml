(* A successful actual generated rule discharges every recursive-call
   fallback: the field opening, restored domains, ihParts and callee all ran. *)
open Con_leche;;
open Source_generated_ih;;
let SOURCE_RULE_IH = new_definition
 `source_ruleIH g recOf rlvls x fvs ws i=
  match source_getDefault(source_ctorKinds x)i SourceFieldOrdinary with
   SourceFieldOrdinary -> SOME NONE
   | SourceFieldRecursive t tele ->
     source_optionBind(source_ihParts g t tele(source_getDefault ws i(EBVar 0))
       (LENGTH(source_genPrefix g)+source_ctorNumFields x))(\q.
     source_optionBind(recOf t)(\rc.
      SOME(SOME(source_closeLams(MAP source_fvarTypeD(FST q))(LENGTH(source_genPrefix g)+source_ctorNumFields x)
       (mkAppN(EConst rc rlvls)(APPEND
        (MAP(\i. if i<source_genNumParams g then source_getDefault(source_genParams g)i(EBVar 0)
          else source_slotVar g(i-source_genNumParams g))(list_of_seq(\i. i)(LENGTH(source_genPrefix g))))
        (APPEND(SND q)[mkAppN(source_getDefault fvs i(EBVar 0))(FST q)])))))))`;;
let SOURCE_RULE_CALL_PARTS = prove
 (`!g recOf us c x rhs. source_classGenRule g recOf us c x=SOME rhs ==>
   ?fvs rest ws ihs.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    source_optionFilterMapM(source_ruleIH g recOf us x fvs ws)(list_of_seq(\i. i)(source_ctorNumFields x))=SOME ihs`,
  REWRITE_TAC[SOURCE_CLASS_GEN_RULE;LET_DEF;LET_END_DEF;
    GSYM(REWRITE_RULE[LET_DEF;LET_END_DEF]SOURCE_RULE_IH)] THEN
  REWRITE_TAC[SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND;injectivity "option";ETA_AX] THEN MESON_TAC[]);;
let SOURCE_FILTER_MAPM_INPUT = prove
 (`!xs:A list. !f:A->(B option)option. !ys a.
   source_optionFilterMapM f xs=SOME ys /\ MEM a xs ==> ?value. f a=SOME value`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM;SOURCE_OPTION_FILTER_MAP_M;SOURCE_OPTION_BIND_SOME] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_GENERATED_RULE_CALL_ROWS = prove
 (`!g recOf us c x rhs. source_classGenRule g recOf us c x=SOME rhs ==>
   ?fvs rest ws.
    source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
    source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
    !i t tele. MEM(i,(t,tele))(source_ihRows x) ==> ?vs indices name.
     source_ihParts g t tele(source_getDefault ws i(EBVar 0))(LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
     recOf t=SOME name`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`c:num`;`x:source_class_ctor`;`rhs:kexpr`]SOURCE_RULE_CALL_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `rest:kexpr`(X_CHOOSE_THEN `ws:kexpr list`
    (X_CHOOSE_THEN `ihs:kexpr list` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`fvs:kexpr list`;`rest:kexpr`;`ws:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`t:num`;`tele:num`] THEN REWRITE_TAC[SOURCE_IH_ROWS_MEMBER] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`list_of_seq(\i:num. i)(source_ctorNumFields x)`;`source_ruleIH g recOf us x fvs ws`;`ihs:kexpr list`;`i:num`]
    SOURCE_FILTER_MAPM_INPUT) THEN ASM_REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN ANTS_TAC THENL
   [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `value:kexpr option` MP_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_RULE_IH;SOURCE_OPTION_BIND_SOME;EXISTS_PAIR_THM;FST;SND] THEN MESON_TAC[]);;
let source_generated_rule_calls_theorems=[
 "SOURCE_RULE_CALL_PARTS",SOURCE_RULE_CALL_PARTS;
 "SOURCE_FILTER_MAPM_INPUT",SOURCE_FILTER_MAPM_INPUT;
 "SOURCE_GENERATED_RULE_CALL_ROWS",SOURCE_GENERATED_RULE_CALL_ROWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED RULE CALLS VERIFIED] %s\n%!" name)source_generated_rule_calls_theorems;;
