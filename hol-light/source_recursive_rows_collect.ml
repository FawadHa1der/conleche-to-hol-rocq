(* Select accessibility witnesses at their actual partial table positions. *)
open Con_leche;;
open Source_recursive_operator;;
let SOURCE_PARTIAL_ROWS_CHOICE = prove
 (`!fields:num->A list. !R:num->num->A->B->bool. !k.
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs ==> ?a. R m j fs a) ==>
   ?af. !m j fs. m<k /\ source_nthOption(fields m)j=SOME fs ==> R m j fs(af m j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
  MAP_EVERY X_GEN_TAC[`m:num`;`j:num`] THEN ASM_CASES_TAC `m<k` THEN ASM_REWRITE_TAC[] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `fs:A` ASSUME_TAC)
   (ISPEC `source_nthOption((fields:num->A list)m)j`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN ASM_MESON_TAC[injectivity "option"]);;
let SOURCE_RECURSIVE_ROWS_COLLECT = prove
 (`!S cval env phi params w k ids iws indices fields results ord.
   (!m j fs. m<k /\ source_nthOption(fields m)j=SOME fs ==>
    ?a. (!n s s'. source_telescopeAgree k(ord m j)n s s' ==> a n s=a n s') /\
     source_ordinaryReadings S cval env phi k(ord m j)0 fs /\
     source_teleAcc S cval env phi w a 0(source_memberOccurrence k ids)
      (source_candidateRel S cval env phi params w k ids iws indices)fs /\
     ALL(source_noHoles(source_afterHoles(\i. i<k)fs))(source_getDefault(results m)j[])) ==>
   ?af. source_recursiveRows S cval env phi params w k ids iws indices fields results ord af`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RECURSIVE_ROWS] THEN
  MP_TAC(ISPECL[`fields:num->(kexpr list)list`;
   `\m j fs (a:num->(num->V)->V).
     (!n s s'. source_telescopeAgree k((ord:num->num->num->bool)m j)n s s' ==> a n s=a n s') /\
     source_ordinaryReadings S cval env phi k(ord m j)0 fs /\
     source_teleAcc S cval env phi w a 0(source_memberOccurrence k ids)
      (source_candidateRel S cval env phi params w k ids iws indices)fs /\
     ALL(source_noHoles(source_afterHoles(\i. i<k)fs))(source_getDefault((results:num->(kexpr list)list)m)j[])`;
   `k:num`]SOURCE_PARTIAL_ROWS_CHOICE) THEN BETA_TAC THEN ASM_REWRITE_TAC[]);;
let source_recursive_rows_collect_theorems=[
 "SOURCE_PARTIAL_ROWS_CHOICE",SOURCE_PARTIAL_ROWS_CHOICE;
 "SOURCE_RECURSIVE_ROWS_COLLECT",SOURCE_RECURSIVE_ROWS_COLLECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE ROWS COLLECT VERIFIED] %s\n%!" name)source_recursive_rows_collect_theorems;;
