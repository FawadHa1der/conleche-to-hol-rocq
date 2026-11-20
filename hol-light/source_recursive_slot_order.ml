(* Strong ordering of the actual class-reader slots: every recursive IH
   target, not only the minor target, comes from an earlier motive. *)
open Con_leche;;
open Source_recursive_slot_read;;
open Source_slot_prefix_count;;
let SOURCE_RECURSIVE_SLOTS_ORDERED = new_recursive_definition list_RECURSION
 `(!n. source_recursiveSlotsOrdered n [] <=> T) /\
  (!n slot rest. source_recursiveSlotsOrdered n(CONS slot rest) <=> match slot with
    SourceMotive key -> source_recursiveSlotsOrdered(SUC n)rest
    | SourceMinor c ctor ihs -> c<n /\ ALL(\q. SND q<n)ihs /\ source_recursiveSlotsOrdered n rest)`;;
let SOURCE_CLASS_READ_SLOTS_RECURSIVE_ORDERED = prove
 (`!n nPc np motPos d e slots. source_classReadSlots nPc np n motPos d e=SOME slots ==>
   source_recursiveSlotsOrdered(LENGTH motPos)slots`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_READ_SLOTS;injectivity "option"] THEN MESON_TAC[SOURCE_RECURSIVE_SLOTS_ORDERED];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_READ_SLOTS;GSYM SOURCE_CLASS_SLOT_HEAD] THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option";SOURCE_OPTION_BIND_SOME;LET_DEF;LET_END_DEF;injectivity "option"] THEN
  DISCH_THEN(X_CHOOSE_THEN `slot:source_class_slot`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `rest:source_class_slot list` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `CONS(slot:source_class_slot)rest=slots` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `source_isMotive slot \/ (?c ctor ihs. slot=SourceMinor c ctor ihs /\ c<LENGTH(motPos:num list) /\ ALL(\q. SND q<LENGTH(motPos:num list))ihs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_SLOT_RECURSIVE_PRIOR];ALL_TAC] THEN
  MP_TAC(ISPEC `slot:source_class_slot`(cases "source_class_slot")) THEN
  DISCH_THEN(DISJ_CASES_THEN2(X_CHOOSE_THEN `key:source_class_key` SUBST_ALL_TAC)
    (X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `ctor:kname`(X_CHOOSE_THEN `ihs:(num#num)list` SUBST_ALL_TAC)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_IS_MOTIVE;injectivity "source_class_slot"]) THEN
  ASM_REWRITE_TAC[SOURCE_RECURSIVE_SLOTS_ORDERED] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`nPc:kname->num`;`np:num`;`APPEND(motPos:num list)[d-np]`;`SUC d`;
      `source_inst1(EFVar d a0)0 a1`;`rest:source_class_slot list`]) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES];
    FIRST_X_ASSUM(MP_TAC o SPECL[`nPc:kname->num`;`np:num`;`motPos:num list`;`SUC d`;
      `source_inst1(EFVar d a0)0 a1`;`rest:source_class_slot list`]) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_IS_MOTIVE;injectivity "source_class_slot"]]);;
let SOURCE_CLASS_READ_RECURSIVE_ORDERED = prove
 (`!np nPc recs rd. source_classRead np nPc recs=SOME rd ==> source_recursiveSlotsOrdered 0(source_readSlots rd)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_READ;SOURCE_OPTION_BIND_SOME;LET_DEF;LET_END_DEF;injectivity "option"] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SOURCE_READ_SLOTS] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP SOURCE_CLASS_READ_SLOTS_RECURSIVE_ORDERED th)) THEN REWRITE_TAC[LENGTH]);;
let SOURCE_RECURSIVE_SLOTS_ORDERED_WEAK = prove
 (`!slots n. source_recursiveSlotsOrdered n slots ==> source_slotsOrdered n slots`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_RECURSIVE_SLOTS_ORDERED;SOURCE_SLOTS_ORDERED];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `h:source_class_slot`(cases "source_class_slot")) THEN
  REWRITE_TAC[SOURCE_RECURSIVE_SLOTS_ORDERED;SOURCE_SLOTS_ORDERED] THEN ASM_MESON_TAC[]);;
let SOURCE_RECURSIVE_ORDERED_MINOR_PREFIX = prove
 (`!slots n i c ctor ihs. source_recursiveSlotsOrdered n slots /\ source_nthOption slots i=SOME(SourceMinor c ctor ihs) ==>
   c<n+LENGTH(FILTER source_isMotive(source_take i slots)) /\
   ALL(\q. SND q<n+LENGTH(FILTER source_isMotive(source_take i slots)))ihs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `h:source_class_slot`(cases "source_class_slot")) THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_RECURSIVE_SLOTS_ORDERED;SOURCE_NTH_OPTION_CONS;SOURCE_TAKE;SOURCE_TAKE_ZERO;NOT_SUC;SUC_SUB1;
    distinctness "source_class_slot";injectivity "option";injectivity "source_class_slot";FILTER;SOURCE_IS_MOTIVE;LENGTH;ADD_CLAUSES] THEN
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(fun th -> let l,r=dest_eq(concl th) in
    if is_var l || is_var r then SUBST_ALL_TAC th else failwith "variable equation")) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL[`n:num`;`n':num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`]th) THEN
    MP_TAC(SPECL[`SUC n`;`n':num`;`c:num`;`ctor:kname`;`ihs:(num#num)list`]th)) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN MESON_TAC[]);;
let source_recursive_slot_order_theorems=[
 "SOURCE_CLASS_READ_SLOTS_RECURSIVE_ORDERED",SOURCE_CLASS_READ_SLOTS_RECURSIVE_ORDERED;
 "SOURCE_CLASS_READ_RECURSIVE_ORDERED",SOURCE_CLASS_READ_RECURSIVE_ORDERED;
 "SOURCE_RECURSIVE_SLOTS_ORDERED_WEAK",SOURCE_RECURSIVE_SLOTS_ORDERED_WEAK;
 "SOURCE_RECURSIVE_ORDERED_MINOR_PREFIX",SOURCE_RECURSIVE_ORDERED_MINOR_PREFIX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE SLOT ORDER VERIFIED] %s\n%!" name)source_recursive_slot_order_theorems;;
