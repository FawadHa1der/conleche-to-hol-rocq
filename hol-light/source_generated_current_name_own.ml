(* The executed class constructor source distinguishes the current block
   by name. A current-block hole cannot silently become an outside class. *)
open Con_leche;;
open Source_major_ctor_source;;
open Source_group_replacement;;
let SOURCE_MAJOR_CURRENT_NAME_OWN = prove
 (`!env p ctors major. source_majorCtorSource env p ctors major /\
   MEM(source_majorInd major)(source_memberNames p) ==> ~(source_majorMember major=NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ASSUME `source_majorCtorSource env p ctors major`) THEN
  REWRITE_TAC[SOURCE_MAJOR_CTOR_SOURCE;ASSUME `source_majorMember major=NONE`] THEN
  MP_TAC(ASSUME `MEM(source_majorInd major)(source_memberNames p)`) THEN
  REWRITE_TAC[SOURCE_FIND_INDEX_PRESENT] THEN MESON_TAC[distinctness "option"]);;
let SOURCE_GENERATED_CURRENT_NAME_OWN = prove
 (`!r env genEnv p params ctors rd classes tys tbl generated major.
   source_checkBlockClasses r env p params ctors=INR(rd,classes) /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\ MEM major generated /\
   MEM(source_majorInd major)(source_memberNames p) ==> ~(source_majorMember major=NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_majorCtorSource env p ctors)classes` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_CLASSES_CTOR_SOURCE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`params:kexpr list`;`rd:source_class_read`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`classes:source_target_major list`;`r:source_calls`;`genEnv:kenv`;`p:source_block_shape`;
   `tys:kexpr list`;`tbl:source_nest_ctor_nf list`;`generated:source_target_major list`;`env:kenv`;
   `ctors:((constant_val#num)list)list`]SOURCE_CLASSES_NFS_CTOR_SOURCE) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`p:source_block_shape`;`ctors:((constant_val#num)list)list`;`major:source_target_major`]
   SOURCE_MAJOR_CURRENT_NAME_OWN) THEN ANTS_TAC THENL [CONJ_TAC THENL
   [MP_TAC(ASSUME `ALL(source_majorCtorSource env p ctors)generated`) THEN
    MP_TAC(ASSUME `MEM(major:source_target_major)generated`) THEN MESON_TAC[ALL_MEM];FIRST_ASSUM ACCEPT_TAC];DISCH_THEN ACCEPT_TAC]);;
let source_generated_current_name_own_theorems=[
 "SOURCE_MAJOR_CURRENT_NAME_OWN",SOURCE_MAJOR_CURRENT_NAME_OWN;
 "SOURCE_GENERATED_CURRENT_NAME_OWN",SOURCE_GENERATED_CURRENT_NAME_OWN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CURRENT NAME OWN VERIFIED] %s\n%!" name)source_generated_current_name_own_theorems;;
