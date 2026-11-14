(* The source U4 guard inspects loose bound variables in the retained raw
   telescope. Closing its free variables preserves the inspected slots. *)
open Con_leche;;
open Source_nest_syntax;;
open Source_constructor_reading_parts;;
let SOURCE_LOOSE_CLOSE_LOW = prove
 (`!e d k i. i<k ==>
   (source_hasLooseBVar i(source_closeN d k e) <=> source_hasLooseBVar i e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CLOSEN;SOURCE_HAS_LOOSE_BVAR] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[LT_SUC] THEN
  ASM_MESON_TAC[LE_ADD;LTE_TRANS;LT_REFL]);;
let SOURCE_STRIP_CLOSE_INVERSE = prove
 (`!n e d k bs rest. source_stripPis n(source_closeN d k e)=SOME(bs,rest) ==>
   ?ads tail. source_stripPis n e=SOME(ads,tail) /\ rest=source_closeN d(k+n)tail`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_STRIP_PIS;injectivity "option";PAIR_EQ;ADD_CLAUSES] THEN
    STRIP_TAC THEN MAP_EVERY EXISTS_TAC[`[]:kexpr list`;`e:kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CLOSEN;SOURCE_STRIP_PIS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `parts:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`a1:kexpr`;`d:num`;`SUC k`;`FST(parts:kexpr list#kexpr)`;`SND(parts:kexpr list#kexpr)`]) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(X_CHOOSE_THEN `ads:kexpr list`(X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`CONS(a0:kexpr)ads`;`tail:kexpr`] THEN
  ASM_REWRITE_TAC[SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;FST;SND;ADD_CLAUSES] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(ads:kexpr list,tail:kexpr)` THEN REWRITE_TAC[FST;SND];
    RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ;ADD_CLAUSES]) THEN ASM_MESON_TAC[]]);;
let SOURCE_USED_LATER_CLOSE = prove
 (`!e d j bs rest. source_stripPis(SUC j)(source_readAt d e)=SOME(bs,rest) /\
   ~source_structUsedLater e 0 j ==> ~source_structUsedLater(source_readAt d e)0 j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`SUC j`;`e:kexpr`;`d:num`;`0`;`bs:kexpr list`;`rest:kexpr`]SOURCE_STRIP_CLOSE_INVERSE) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_READ_AT;ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `ads:kexpr list`(X_CHOOSE_THEN `tail:kexpr` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `~source_structUsedLater e 0 j` THEN
  ASM_REWRITE_TAC[SOURCE_STRUCT_USED_LATER;ONE;ADD_CLAUSES] THEN
  ASM_SIMP_TAC[SOURCE_LOOSE_CLOSE_LOW;LT_0]);;
let source_recursive_unused_syntax_theorems = [
 "SOURCE_LOOSE_CLOSE_LOW",SOURCE_LOOSE_CLOSE_LOW;
 "SOURCE_STRIP_CLOSE_INVERSE",SOURCE_STRIP_CLOSE_INVERSE;
 "SOURCE_USED_LATER_CLOSE",SOURCE_USED_LATER_CLOSE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE UNUSED SYNTAX VERIFIED] %s\n%!" name)source_recursive_unused_syntax_theorems;;
