(* The source classMinorSlot success exposes its unique actual source slot,
   so reader ordering applies to the metadata used to classify constructors. *)
open Con_leche;;
open Source_class_fields;;
open Source_recursive_motive_prior;;
let SOURCE_SINGLETON_RESULT = prove
 (`!xs:A list. !y. (match xs with [x] -> INR x | _ -> source_fail SourceInvalid SourceParameterMismatch)=INR y ==> xs=[y]`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FAIL;distinctness "sum"];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `t:A list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_FAIL;distinctness "sum";injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CLASS_MINOR_SLOT_ENTRY = prove
 (`!rd c ctor s ihs. source_classMinorSlot rd c ctor=INR(s,ihs) ==>
   source_nthOption(source_readSlots rd)s=SOME(SourceMinor c ctor ihs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_filterMap(\i. match source_nthOption(source_readSlots rd)i with
    SOME(SourceMinor c' ctor' ihs') -> if c'=c /\ ctor'=ctor then SOME(i,ihs') else NONE | _ -> NONE)
    (list_of_seq I(LENGTH(source_readSlots rd)))=[(s,ihs)]` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_SINGLETON_RESULT THEN ASM_REWRITE_TAC[GSYM SOURCE_CLASS_MINOR_SLOT];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(s,ihs)(source_filterMap(\i. match source_nthOption(source_readSlots rd)i with
    SOME(SourceMinor c' ctor' ihs') -> if c'=c /\ ctor'=ctor then SOME(i,ihs') else NONE | _ -> NONE)
    (list_of_seq I(LENGTH(source_readSlots rd))))` MP_TAC THENL
   [ASM_REWRITE_TAC[MEM];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FILTER_MAP_MEMBER] THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM MP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a:source_class_slot` ASSUME_TAC)
    (ISPEC `source_nthOption(source_readSlots rd)i`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN
  DISJ_CASES_THEN2(X_CHOOSE_THEN `key:source_class_key` SUBST_ALL_TAC)
    (X_CHOOSE_THEN `cls:num`(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `meta:(num#num)list` SUBST_ALL_TAC)))
    (ISPEC `a:source_class_slot`(cases "source_class_slot")) THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option";injectivity "option";PAIR_EQ] THEN STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_CLASS_MINOR_SLOT_TARGET_RANGE = prove
 (`!g rd c ctor s ihs.
   source_genSlots g=source_readSlots rd /\ source_recursiveSlotsOrdered 0(source_genSlots g) /\
   source_classMinorSlot rd c ctor=INR(s,ihs) ==>
   ALL(\q. source_fvarRange(source_motVar g(SND q))<=source_genNumParams g+s)ihs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption(source_genSlots g)s=SOME(SourceMinor c ctor ihs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_MINOR_SLOT_ENTRY];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `q:num#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_RECURSIVE_MINOR_TARGET_RANGE THEN MAP_EVERY EXISTS_TAC[`c:num`;`ctor:kname`;`ihs:(num#num)list`] THEN
  ASM_REWRITE_TAC[]);;
let source_class_minor_entry_theorems=[
 "SOURCE_SINGLETON_RESULT",SOURCE_SINGLETON_RESULT;
 "SOURCE_CLASS_MINOR_SLOT_ENTRY",SOURCE_CLASS_MINOR_SLOT_ENTRY;
 "SOURCE_CLASS_MINOR_SLOT_TARGET_RANGE",SOURCE_CLASS_MINOR_SLOT_TARGET_RANGE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS MINOR ENTRY VERIFIED] %s\n%!" name)source_class_minor_entry_theorems;;
