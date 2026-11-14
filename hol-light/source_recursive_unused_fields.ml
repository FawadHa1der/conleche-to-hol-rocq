(* U4 is a syntactic dependency test on the retained telescope.  A rejected
   bit excludes precisely the reversed earlier-field slot from later fields. *)
open Con_leche;;
open Source_syntax;;
open Source_block_shape;;
open Source_nest_syntax;;
open Source_recursive_unused_syntax;;
let SOURCE_LOOSE_MK_PIS_FIELD = prove
 (`!fs body i j f. source_nthOption fs j=SOME f /\
   ~source_hasLooseBVar i(source_mkPis fs body) ==>
   ~source_hasLooseBVar(i+j)f`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[SOURCE_NTH_OPTION_CONS;SOURCE_MK_PIS;SOURCE_HAS_LOOSE_BVAR;ADD_CLAUSES;injectivity "option"] THEN
  ASM_MESON_TAC[ADD_CLAUSES]);;
let SOURCE_USED_LATER_PI = prove
 (`!a e j. source_structUsedLater(EForall a e)0(SUC j) <=> source_structUsedLater e 0 j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRUCT_USED_LATER;ONE;ADD_CLAUSES] THEN
  REWRITE_TAC[SPECL[`SUC j`;`EForall a e`](CONJUNCT2 SOURCE_STRIP_PIS)] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `p:kexpr list#kexpr` SUBST1_TAC)
   (ISPEC `source_stripPis(SUC j)e`(cases "option")) THENL
   [REWRITE_TAC[SOURCE_OPTION_MAP];
    SPEC_TAC(`p:kexpr list#kexpr`,`p:kexpr list#kexpr`) THEN
    REWRITE_TAC[FORALL_PAIR_THM;SOURCE_OPTION_MAP;FST;SND]]);;
let SOURCE_USED_LATER_FIELD = prove
 (`!fs body j l f. j<l /\ source_nthOption fs l=SOME f /\
   ~source_structUsedLater(source_mkPis fs body)0 j ==>
   ~source_hasLooseBVar(l-1-j)f`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  GEN_TAC THEN INDUCT_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[LT_REFL;SOURCE_NTH_OPTION_CONS;SOURCE_MK_PIS;SOURCE_STRUCT_USED_LATER;
      ONE;ADD_CLAUSES;SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;SUC_SUB1;SUB_0] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL[`t:kexpr list`;`body:kexpr`;`0`;`l:num`;`f:kexpr`]SOURCE_LOOSE_MK_PIS_FIELD) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    INDUCT_TAC THEN REWRITE_TAC[LT;SOURCE_NTH_OPTION_CONS;SOURCE_MK_PIS;SOURCE_USED_LATER_PI;LT_SUC] THEN
    REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUC_SUB1;SOURCE_SUB_ASSOC;ONE;ADD_CLAUSES;SUB_SUC]) THEN ASM_MESON_TAC[]]);;
let SOURCE_STRIP_MK_PIS_PREFIX = prove
 (`!n fs body. n<=LENGTH fs ==> ?bs rest. source_stripPis n(source_mkPis fs body)=SOME(bs,rest)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_STRIP_PIS] THEN MESON_TAC[];ALL_TAC] THEN
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH;LE;NOT_SUC];ALL_TAC] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LENGTH;LE_SUC;SOURCE_MK_PIS;SOURCE_STRIP_PIS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?bs rest. source_stripPis n(source_mkPis t body)=SOME(bs,rest)`
   (X_CHOOSE_THEN `bs:kexpr list`(X_CHOOSE_THEN `rest:kexpr` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_MAP] THEN MESON_TAC[]);;
let source_recursive_unused_fields_theorems = [
 "SOURCE_LOOSE_MK_PIS_FIELD",SOURCE_LOOSE_MK_PIS_FIELD;
 "SOURCE_USED_LATER_PI",SOURCE_USED_LATER_PI;
 "SOURCE_USED_LATER_FIELD",SOURCE_USED_LATER_FIELD;
 "SOURCE_STRIP_MK_PIS_PREFIX",SOURCE_STRIP_MK_PIS_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE UNUSED FIELDS VERIFIED] %s\n%!" name)source_recursive_unused_fields_theorems;;
