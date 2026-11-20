(* The actual source telescope closes and reopens only fresh variables;
   its field arity property therefore survives the generator's opening. *)
open Con_leche;;
open Source_leaf_arity_property;;
open Source_restored_product_arity;;
open Source_class_generate;;
let SOURCE_LEAF_PREFIX_ARITY = new_recursive_definition num_RECURSION
 `(!names n arity e. source_leafPrefixArity 0 names n arity e <=> T) /\
  (!k names n arity e. source_leafPrefixArity(SUC k)names n arity e <=>
    ?A B. e=EForall A B /\ source_fieldLeafArity names n arity A /\ source_leafPrefixArity k names n arity B)`;;
let SOURCE_LEAF_PREFIX_PI = prove
 (`!k names n arity A B. source_leafPrefixArity(SUC k)names n arity(EForall A B) <=>
   source_fieldLeafArity names n arity A /\ source_leafPrefixArity k names n arity B`,
  REWRITE_TAC[SOURCE_LEAF_PREFIX_ARITY;injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_LEAF_PREFIX_OPEN = prove
 (`!k names n arity e v A j. source_leafPrefixArity k names n arity e ==>
   source_leafPrefixArity k names n arity(source_inst1(EFVar v A)j e)`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_LEAF_PREFIX_ARITY];ALL_TAC] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[SOURCE_LEAF_PREFIX_ARITY] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:kexpr`(X_CHOOSE_THEN `B:kexpr` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[SOURCE_INST1;SOURCE_LEAF_PREFIX_PI] THEN
  ASM_MESON_TAC[SOURCE_FIELD_LEAF_ARITY_OPEN]);;
let SOURCE_LEAF_PREFIX_RESTORED_ABSTRACT = prove
 (`!k e names n arity f d j. f d=NONE /\ source_leafPrefixArity k names n arity(source_replaceFVars f e) ==>
   source_leafPrefixArity k names n arity(source_replaceFVars f(source_abstract1 d j e))`,
  INDUCT_TAC THENL [REWRITE_TAC[SOURCE_LEAF_PREFIX_ARITY];POP_ASSUM(LABEL_TAC "abstract_IH")] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_REPLACE_FVARS] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS]) THEN
  REWRITE_TAC[SOURCE_LEAF_PREFIX_PI] THEN
  TRY(REWRITE_TAC[SOURCE_LEAF_PREFIX_ARITY;distinctness "kexpr"] THEN NO_TAC) THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_LEAF_ARITY_RESTORED_ABSTRACT THEN ASM_REWRITE_TAC[];
    USE_THEN "abstract_IH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CLOSED_TELESCOPE_LEAF_ARITY = prove
 (`!nds names n arity f hi body.
   (!d. hi<=d ==> f d=NONE) /\
   ALL(\nd. source_fieldLeafArity names n arity(source_replaceFVars f nd))nds ==>
   source_leafPrefixArity(LENGTH nds)names n arity(source_replaceFVars f(source_closeTelescope nds hi body))`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;SOURCE_LEAF_PREFIX_ARITY];POP_ASSUM(LABEL_TAC "close_IH")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;LENGTH;SOURCE_CLOSE_TELESCOPE;SOURCE_REPLACE_FVARS;SOURCE_LEAF_PREFIX_PI] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_LEAF_PREFIX_RESTORED_ABSTRACT THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LE_REFL];
    REMOVE_THEN "close_IH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `SUC hi` THEN ASM_REWRITE_TAC[LE;LE_REFL]]);;
let SOURCE_TARGET_DOMS_LEAF_ARITY = prove
 (`!xs e ds names n arity. ALL(\x. ?v A. x=EFVar v A)xs /\
   source_leafPrefixArity(LENGTH xs)names n arity e /\ source_targetPiDomsWith xs e=SOME ds ==>
   ALL(source_fieldLeafArity names n arity)ds`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;injectivity "option"] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL;LENGTH;SOURCE_LEAF_PREFIX_ARITY] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2(X_CHOOSE_THEN `v:num`(X_CHOOSE_THEN `A:kexpr` ASSUME_TAC))ASSUME_TAC)
   (CONJUNCTS_THEN2(X_CHOOSE_THEN `D:kexpr`(X_CHOOSE_THEN `B:kexpr` STRIP_ASSUME_TAC))ASSUME_TAC)) THEN
  UNDISCH_TAC `source_targetPiDomsWith(CONS h t)e=SOME ds` THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:kexpr list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ds=CONS(D:kexpr)rest` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ALL] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `source_inst1(EFVar v A)0 B` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_LEAF_PREFIX_OPEN THEN ASM_REWRITE_TAC[]);;
let SOURCE_OPEN_PIS_FRESH_VARIABLES = prove
 (`!k e d xs body. source_openPisAtFvars k e d=SOME(xs,body) ==> ALL(\x. ?v A. x=EFVar v A)xs`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THENL [MESON_TAC[];FIRST_X_ASSUM MATCH_MP_TAC THEN
   MAP_EVERY EXISTS_TAC[`source_inst1(EFVar d A)0 B`;`SUC d`;`body:kexpr`] THEN ASM_REWRITE_TAC[]]);;
let source_leaf_arity_telescope_theorems=[
 "SOURCE_LEAF_PREFIX_PI",SOURCE_LEAF_PREFIX_PI;
 "SOURCE_LEAF_PREFIX_OPEN",SOURCE_LEAF_PREFIX_OPEN;
 "SOURCE_LEAF_PREFIX_RESTORED_ABSTRACT",SOURCE_LEAF_PREFIX_RESTORED_ABSTRACT;
 "SOURCE_CLOSED_TELESCOPE_LEAF_ARITY",SOURCE_CLOSED_TELESCOPE_LEAF_ARITY;
 "SOURCE_TARGET_DOMS_LEAF_ARITY",SOURCE_TARGET_DOMS_LEAF_ARITY;
 "SOURCE_OPEN_PIS_FRESH_VARIABLES",SOURCE_OPEN_PIS_FRESH_VARIABLES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE LEAF ARITY TELESCOPE VERIFIED] %s\n%!" name)source_leaf_arity_telescope_theorems;;
