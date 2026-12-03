(* Every filtered recursive lambda keeps the scope of the opened fields;
   the generated body therefore has no additional free or bound variables. *)
open Con_leche;;
open Source_rule_ih_bounds;;
open Source_rule_ih_order;;
let SOURCE_FILTER_MAPM_OUTPUT = prove
 (`!xs:A list. !f:A->(B option)option. !ys b.
   source_optionFilterMapM f xs=SOME ys /\ MEM b ys ==>
   ?a. MEM a xs /\ f a=SOME(SOME b)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPTION_FILTER_MAP_M;injectivity "option"] THEN MESON_TAC[MEM];
    POP_ASSUM(LABEL_TAC "IH")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPTION_FILTER_MAP_M;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `q:B option`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `zs:B list` STRIP_ASSUME_TAC)))ASSUME_TAC) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `a:B` SUBST_ALL_TAC)(ISPEC `q:B option`(cases "option")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[injectivity "option"]) THENL
   [UNDISCH_TAC `(zs:B list)=ys` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    USE_THEN "IH"(MP_TAC o SPECL[`f:A->(B option)option`;`zs:B list`;`b:B`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) THEN EXISTS_TAC `a0:A` THEN ASM_REWRITE_TAC[MEM]];
    UNDISCH_TAC `CONS(a:B)zs=ys` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `MEM(b:B)(CONS a zs)` THEN REWRITE_TAC[MEM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
     [EXISTS_TAC `h:A` THEN ASM_REWRITE_TAC[MEM];
      USE_THEN "IH"(MP_TAC o SPECL[`f:A->(B option)option`;`zs:B list`;`b:B`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) THEN EXISTS_TAC `a0:A` THEN ASM_REWRITE_TAC[MEM]]]]);;
let SOURCE_RULE_IHS_BOUNDS = prove
 (`!g recOf us x fvs ws ihs.
   source_boundVariables(source_genParams g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_optionFilterMapM(source_ruleIH g recOf us x fvs ws)(list_of_seq(\i. i)(source_ctorNumFields x))=SOME ihs /\
   (!i t tele. MEM(i,(t,tele))(source_ihRows x) ==>
    source_fvarRange(source_getDefault ws i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
    source_bvarBound(source_getDefault ws i(EBVar 0))=0 /\
    source_fvarRange(source_getDefault fvs i(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
    source_bvarBound(source_getDefault fvs i(EBVar 0))=0) ==>
   ALL(\ih. source_fvarRange ih<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound ih=0)ihs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `ih:kexpr` THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`list_of_seq(\i:num. i)(source_ctorNumFields x)`;`source_ruleIH g recOf us x fvs ws`;
    `ihs:kexpr list`;`ih:kexpr`]SOURCE_FILTER_MAPM_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `i<source_ctorNumFields x` ASSUME_TAC THENL
   [UNDISCH_TAC `MEM i(list_of_seq(\i:num. i)(source_ctorNumFields x))` THEN REWRITE_TAC[SOURCE_SEQ_MEMBER] THEN MESON_TAC[];ALL_TAC] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:num`(X_CHOOSE_THEN `tele:num` ASSUME_TAC))
    (ISPEC `source_getDefault(source_ctorKinds x)i SourceFieldOrdinary`(cases "source_class_field")) THENL
   [UNDISCH_TAC `source_ruleIH g recOf us x fvs ws i=SOME(SOME ih)` THEN
    ASM_REWRITE_TAC[SOURCE_RULE_IH;injectivity "option";distinctness "option"];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(i,(t,tele))(source_ihRows x)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_IH_ROWS_MEMBER];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`x:source_class_ctor`;
    `fvs:kexpr list`;`ws:kexpr list`;`i:num`;`t:num`;`tele:num`;`SOME(ih:kexpr)`]SOURCE_RULE_IH_RECURSIVE_CALLEE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `vs:kexpr list`(X_CHOOSE_THEN `indices:kexpr list`
    (X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `other:kexpr` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL[`g:source_class_gen`;`recOf:num->kname option`;`us:klevel list`;`x:source_class_ctor`;
    `fvs:kexpr list`;`ws:kexpr list`;`i:num`;`t:num`;`tele:num`;`vs:kexpr list`;`indices:kexpr list`;`name:kname`;`ih:kexpr`]
    SOURCE_RULE_IH_BOUNDS) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_THEN MATCH_ACCEPT_TAC]);;
let SOURCE_READY_RECURSIVE_BODY_BOUNDS = prove
 (`!g s x fvs body ihs. source_generationReady g /\ s<LENGTH(source_genSlots g) /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,body) /\
   ALL(\ih. source_fvarRange ih<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound ih=0)ihs ==>
   source_fvarRange(mkAppN(source_slotVar g s)(APPEND fvs ihs))<=LENGTH(source_genPrefix g)+LENGTH fvs /\
   source_bvarBound(mkAppN(source_slotVar g s)(APPEND fvs ihs))=0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_ctorNumFields x` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`s:num`;`source_ctorNumFields x`;`source_ctorDeclared x`;
    `fvs:kexpr list`;`body:kexpr`]SOURCE_READY_RULE_BODY_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[MKAPPN_APPEND] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_APPS_RANGE;MATCH_MP_TAC SOURCE_APPS_BVAR_CLOSED] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM]);;
let source_rule_body_bounds_theorems=[
 "SOURCE_FILTER_MAPM_OUTPUT",SOURCE_FILTER_MAPM_OUTPUT;
 "SOURCE_RULE_IHS_BOUNDS",SOURCE_RULE_IHS_BOUNDS;
 "SOURCE_READY_RECURSIVE_BODY_BOUNDS",SOURCE_READY_RECURSIVE_BODY_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RULE BODY BOUNDS VERIFIED] %s\n%!" name)source_rule_body_bounds_theorems;;
