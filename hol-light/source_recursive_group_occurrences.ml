(* Exact admissible-item decomposition for the executed mutual-container
   group extension: a new group member or an original enclosing occurrence. *)
open Con_leche;;
open Source_known_variables;;
open Source_recursive_stack_occurrences;;
let SOURCE_NTH_APPEND_SPLIT = prove
 (`!xs:A list. !ys i. source_nthOption(APPEND xs ys)i=
   if i<LENGTH xs then source_nthOption xs i else source_nthOption ys(i-LENGTH xs)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `i<LENGTH(xs:A list)` THEN
  ASM_SIMP_TAC[SOURCE_NTH_OPTION_APPEND_LEFT] THEN
  SUBGOAL_THEN `(i-LENGTH(xs:A list)<LENGTH(ys:A list)) <=> i<LENGTH xs+LENGTH ys` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BULK_SUB_LT THEN ASM_REWRITE_TAC[GSYM NOT_LT];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH_APPEND;EL_APPEND]);;
let SOURCE_REVERSE_NTH_SOME = prove
 (`!xs:A list. !i h. source_nthOption(REVERSE xs)i=SOME h <=>
   ?j. source_nthOption xs j=SOME h /\ i=LENGTH xs-1-j`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `i<LENGTH(xs:A list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH_REVERSE];ALL_TAC] THEN
    EXISTS_TAC `LENGTH(xs:A list)-1-i` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_REVERSE_NTH];ASM_MESON_TAC[SOURCE_HOLE_REVERSE_INDEX]];
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `j<LENGTH(xs:A list)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
    MP_TAC(ISPECL[`xs:A list`;`LENGTH(xs:A list)-1-j`]SOURCE_REVERSE_NTH) THEN
    ASM_SIMP_TAC[SOURCE_LAST_INDEX_BOUND;SOURCE_HOLE_REVERSE_INDEX]]);;
let SOURCE_GROUP_OCCURRENCE = prove
 (`!ctx prog news i arity.
   source_closedOccurrence ctx(APPEND(REVERSE news)prog)(source_hiAt ctx(LENGTH prog)+LENGTH news)i arity <=>
    (?j h. source_nthOption news j=SOME h /\ i=LENGTH news-1-j /\
      arity+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h))) \/
    (LENGTH news<=i /\ source_closedOccurrence ctx prog(source_hiAt ctx(LENGTH prog))(i-LENGTH news)arity)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_hiAt ctx(LENGTH(prog:source_nest_hole list))+LENGTH(news:source_nest_hole list)=
   source_hiAt ctx(LENGTH(APPEND(REVERSE news)prog))` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;LENGTH_APPEND;LENGTH_REVERSE] THEN
    MESON_TAC[ADD_ASSOC;ADD_SYM];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLOSED_OCCURRENCE_STACK] THEN
  SUBGOAL_THEN `APPEND(APPEND(REVERSE(news:source_nest_hole list))prog)(REVERSE(source_rootHoles ctx))=
    APPEND(REVERSE news)(APPEND prog(REVERSE(source_rootHoles ctx)))` SUBST1_TAC THENL
   [REWRITE_TAC[APPEND_ASSOC];ALL_TAC] THEN
  REWRITE_TAC[ISPECL[`REVERSE(news:source_nest_hole list)`;
    `APPEND(prog:source_nest_hole list)(REVERSE(source_rootHoles ctx))`;`i:num`]SOURCE_NTH_APPEND_SPLIT] THEN
  REWRITE_TAC[LENGTH_REVERSE] THEN
  ASM_CASES_TAC `i<LENGTH(news:source_nest_hole list)` THEN ASM_REWRITE_TAC[GSYM NOT_LT] THENL
   [REWRITE_TAC[SOURCE_REVERSE_NTH_SOME] THEN MESON_TAC[];
    EQ_TAC THENL [MESON_TAC[];ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `h:source_nest_hole` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;SOURCE_LAST_INDEX_BOUND];ASM_MESON_TAC[]]]);;
let source_recursive_group_occurrences_theorems = [
 "SOURCE_NTH_APPEND_SPLIT",SOURCE_NTH_APPEND_SPLIT;
 "SOURCE_REVERSE_NTH_SOME",SOURCE_REVERSE_NTH_SOME;
 "SOURCE_GROUP_OCCURRENCE",SOURCE_GROUP_OCCURRENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE GROUP OCCURRENCES VERIFIED] %s\n%!" name)source_recursive_group_occurrences_theorems;;
