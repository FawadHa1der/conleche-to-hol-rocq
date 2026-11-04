(* Nonempty.rec at Prop proves actual inhabitation; the ordinary HOL selector
   then constructs the Classical.choice value at each universe. *)
open Con_leche;;
open Source_logic_values;;
open Source_propext_values;;
let SOURCE_NONEMPTY_INTRO_TYPE = new_definition
 `source_nonemptyIntroType S nonempty u=st_piV S (st_typeU S u)(\A.
   st_piV S A(\a:V. st_app S nonempty A))`;;
let SOURCE_NONEMPTY_MINOR_TYPE = new_definition
 `source_nonemptyMinorType S intro A motive=st_piV S A(\a. st_app S motive(st_app S (st_app S intro A)a))`;;
let SOURCE_NONEMPTY_REC_TYPE = new_definition
 `source_nonemptyRecType S nonempty intro u=st_piV S (st_typeU S u)(\A.
   st_piV S (st_piV S (st_app S nonempty A)(\h:V. st_typeU S 0))(\motive.
    st_piV S (source_nonemptyMinorType S intro A motive)(\minor:V.
      st_piV S (st_app S nonempty A)(\h. st_app S motive h))))`;;
let SOURCE_CHOICE_TYPE = new_definition
 `source_choiceType S nonempty u=st_piV S (st_typeU S u)(\A. st_piV S (st_app S nonempty A)(\h:V. A))`;;
let SOURCE_CHOICE_VALUE = new_definition
 `source_choiceValue S nonempty u=st_lamV S (st_typeU S u)(\A.
   st_lamV S (st_app S nonempty A)(\h:V. @a. st_mem S a A))`;;
let SOURCE_NONEMPTY_INTRO_MEMBER = prove
 (`!S nonempty intro u A a. SetTheory S /\ st_mem S intro(source_nonemptyIntroType S nonempty u) /\
   st_mem S A(st_typeU S u) /\ st_mem S a A ==> st_mem S (st_app S (st_app S intro A)a)(st_app S nonempty A)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  let head=REWRITE_RULE[SOURCE_NONEMPTY_INTRO_TYPE] (ASSUME `st_mem S intro(source_nonemptyIntroType S nonempty u)`) in
  MATCH_ACCEPT_TAC(List.fold_left (sp_apply (ASSUME `SetTheory S`)) head
   [ASSUME `st_mem S A(st_typeU S u)`; ASSUME `st_mem S a A`]));;
let SOURCE_NONEMPTY_INHABITED = prove
 (`!S nonempty intro recursor u A h. SetTheory S /\ st_mem S intro(source_nonemptyIntroType S nonempty u) /\
   st_mem S recursor(source_nonemptyRecType S nonempty intro u) /\ st_mem S A(st_typeU S u) /\
   st_mem S h(st_app S nonempty A) ==> ?a. st_mem S a A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `motive=st_lamV S (st_app S nonempty A)(\h:V. st_truthVal S (?a:V. st_mem S a A))` THEN
  SUBGOAL_THEN `st_mem S motive(st_piV S (st_app S nonempty A)(\h:V. st_typeU S 0))` ASSUME_TAC THENL
   [EXPAND_TAC "motive" THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[SOURCE_TRUTH_TYPEU; ST_ISTY_TYPEU]; ALL_TAC] THEN
  ABBREV_TAC `minor=st_lamV S A(\a:V. st_pt S)` THEN
  SUBGOAL_THEN `st_mem S minor(source_nonemptyMinorType S intro A motive)` ASSUME_TAC THENL
   [EXPAND_TAC "minor" THEN REWRITE_TAC[SOURCE_NONEMPTY_MINOR_TYPE] THEN MATCH_MP_TAC ST_LAMV_MEM THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!a:V. st_mem S a A ==> st_app S motive(st_app S (st_app S intro A)a)=st_truthVal S (?b:V. st_mem S b A)` ASSUME_TAC THENL
     [X_GEN_TAC `a:V` THEN DISCH_TAC THEN EXPAND_TAC "motive" THEN MATCH_MP_TAC ST_APP_LAMV_ALL THEN
      ASM_MESON_TAC[SOURCE_NONEMPTY_INTRO_MEMBER]; ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_TRUTH_ISTY; ST_MEM_TRUTHVAL] THEN MESON_TAC[];
    ALL_TAC] THEN
  let head=REWRITE_RULE[SOURCE_NONEMPTY_REC_TYPE] (ASSUME `st_mem S recursor(source_nonemptyRecType S nonempty intro u)`) in
  MP_TAC(List.fold_left (sp_apply (ASSUME `SetTheory S`)) head
   [ASSUME `st_mem S A(st_typeU S u)`;
    ASSUME `st_mem S motive(st_piV S (st_app S nonempty A)(\h:V. st_typeU S 0))`;
    ASSUME `st_mem S minor(source_nonemptyMinorType S intro A motive)`;
    ASSUME `st_mem S h(st_app S nonempty A)`]) THEN
  EXPAND_TAC "motive" THEN ASM_SIMP_TAC[ST_APP_LAMV_ALL; ST_MEM_TRUTHVAL]);;
let SOURCE_CHOICE_MEMBER = prove
 (`!S nonempty intro recursor u. SetTheory S /\ st_mem S intro(source_nonemptyIntroType S nonempty u) /\
   st_mem S recursor(source_nonemptyRecType S nonempty intro u) ==>
   st_mem S (source_choiceValue S nonempty u)(source_choiceType S nonempty u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CHOICE_VALUE; SOURCE_CHOICE_TYPE] THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `A:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `h:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?a:V. st_mem S a A` MP_TAC THENL
     [ASM_MESON_TAC[SOURCE_NONEMPTY_INHABITED]; DISCH_THEN(MATCH_ACCEPT_TAC o SELECT_RULE)];
    ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]]);;
let source_choice_values_theorems = [
 "SOURCE_NONEMPTY_INTRO_MEMBER",SOURCE_NONEMPTY_INTRO_MEMBER;
 "SOURCE_NONEMPTY_INHABITED",SOURCE_NONEMPTY_INHABITED;
 "SOURCE_CHOICE_MEMBER",SOURCE_CHOICE_MEMBER];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE CHOICE VALUES VERIFIED] %s\n%!" name) source_choice_values_theorems;;
