(* Exact source lookup through a group extension separates inherited
   holes from the freshly enumerated group members in their source order. *)
open Con_leche;;
open Source_positivity_tree;;
open Source_recursive_group_occurrences;;
open Source_stored_group_occurrences;;
let SOURCE_POS_GROUP_OLD_HOLE = prove
 (`!ctx prog us ds grp slot. slot<source_hiAt ctx(LENGTH prog) ==>
   source_nestHoleAt ctx(source_posGroupStack ctx prog us ds grp)slot=source_nestHoleAt ctx prog slot`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_POS_GROUP_STACK;SOURCE_NEST_HOLE_AT;REVERSE_APPEND;REVERSE_REVERSE;APPEND_ASSOC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_NTH_OPTION_APPEND_LEFT THEN
  REWRITE_TAC[LENGTH_APPEND;SOURCE_ROOT_HOLES_LENGTH;LENGTH_REVERSE] THEN
  MP_TAC(SPECL[`slot:num`;`source_ctxNumParams ctx`;`LENGTH(source_ctxNames ctx)+LENGTH(prog:source_nest_hole list)`]
    SOURCE_BULK_SUB_LT) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_HI_AT;ADD_ASSOC]);;
let SOURCE_POS_GROUP_NEW_HOLE = prove
 (`!ctx prog us ds grp j.
   source_nestHoleAt ctx(source_posGroupStack ctx prog us ds grp)(source_hiAt ctx(LENGTH prog)+j)=
   source_optionMap(\p:kname#kexpr. SourceNestHole(SourceNestKey(FST p)us ds)(source_hiAt ctx(LENGTH prog)))
    (source_nthOption grp j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_POS_GROUP_STACK;SOURCE_NEST_HOLE_AT;REVERSE_APPEND;REVERSE_REVERSE;APPEND_ASSOC] THEN
  SUBGOAL_THEN `source_ctxNumParams ctx<=source_hiAt ctx(LENGTH(prog:source_nest_hole list))+j` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;GSYM ADD_ASSOC;LE_ADD];ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_NTH_APPEND_SPLIT;LENGTH_APPEND;SOURCE_ROOT_HOLES_LENGTH;LENGTH_REVERSE] THEN
  REWRITE_TAC[SOURCE_HI_AT;GSYM ADD_ASSOC;ADD_SUB2] THEN
  REWRITE_TAC[ADD_ASSOC;GSYM NOT_LE;LE_ADD;ADD_SUB2;SOURCE_NTH_OPTION_MAP]);;
let source_positivity_group_holes_theorems=[
 "SOURCE_POS_GROUP_OLD_HOLE",SOURCE_POS_GROUP_OLD_HOLE;
 "SOURCE_POS_GROUP_NEW_HOLE",SOURCE_POS_GROUP_NEW_HOLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY GROUP HOLES VERIFIED] %s\n%!" name)source_positivity_group_holes_theorems;;
