(* Recursive IH rows inherit their motive bounds through the actual
   checked constructor classification and the unique source minor slot. *)
open Con_leche;;
open Source_class_field_targets;;
open Source_class_minor_entry;;
open Source_generated_ih;;
let SOURCE_IH_ROWS_TARGETS = prove
 (`!x P. ALL(source_fieldTarget P)(source_ctorKinds x) ==>
   ALL(\q. P(FST(SND q)))(source_ihRows x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `q:num#num#num` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`x:source_class_ctor`;`FST(q:num#num#num)`;`FST(SND(q:num#num#num))`;`SND(SND(q:num#num#num))`]
    SOURCE_IH_ROWS_MEMBER) THEN ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `source_fieldTarget P(source_getDefault(source_ctorKinds x)(FST(q:num#num#num))SourceFieldOrdinary)` MP_TAC THENL
   [REWRITE_TAC[SOURCE_GET_DEFAULT] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FIELD_TARGET] THEN ASM_MESON_TAC[ALL_EL];
    ASM_REWRITE_TAC[SOURCE_FIELD_TARGET]]);;
let SOURCE_CLASS_CTOR_RECURSIVE_MOTIVES = prove
 (`!r env p tys rd ms c ca out g s ihs.
   source_classCtorOf r env p tys rd ms c ca=INR out /\
   source_classMinorSlot rd c(cv_name(FST ca))=INR(s,ihs) /\
   source_genSlots g=source_readSlots rd /\ source_recursiveSlotsOrdered 0(source_genSlots g) ==>
   ALL(\q. source_fvarRange(source_motVar g(FST(SND q)))<=source_genNumParams g+s)(source_ihRows out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_IH_ROWS_TARGETS THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`rd:source_class_read`;
    `ms:source_target_major list`;`c:num`;`ca:constant_val#num`;`out:source_class_ctor`;
    `\t. source_fvarRange(source_motVar g t)<=source_genNumParams g+s`]SOURCE_CLASS_CTOR_TARGETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN MAP_EVERY X_GEN_TAC[`s':num`;`meta:(num#num)list`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `s':num=s /\ (meta:(num#num)list)=ihs` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLASS_MINOR_SLOT_TARGET_RANGE THEN
  MAP_EVERY EXISTS_TAC[`rd:source_class_read`;`c:num`;`cv_name(FST(ca:constant_val#num))`] THEN ASM_REWRITE_TAC[]);;
let source_ctor_recursive_motives_theorems=[
 "SOURCE_IH_ROWS_TARGETS",SOURCE_IH_ROWS_TARGETS;
 "SOURCE_CLASS_CTOR_RECURSIVE_MOTIVES",SOURCE_CLASS_CTOR_RECURSIVE_MOTIVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR RECURSIVE MOTIVES VERIFIED] %s\n%!" name)source_ctor_recursive_motives_theorems;;
