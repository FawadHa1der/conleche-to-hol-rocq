(* The source class-reader loop maintains the count of previously seen
   motives. Every accepted minor refers to that prior count. *)
open Con_leche;;
open Source_slot_order;;
let SOURCE_CLASS_SLOT_HEAD = new_definition
 `source_classSlotHead nPc np motPos d dom=match source_piResult dom with ESort s ->
   source_optionBind(source_lastOpt(FST(source_piBinders dom)))(\mdom.
    match getAppFn mdom with EConst i us -> SOME(SourceMotive(SourceClassKey i us(source_take(nPc i)(getAppArgs mdom)))) | _ -> NONE)
   | _ -> source_classReadMinor np motPos d dom`;;
let SOURCE_CLASS_SLOT_MOTIVE = prove
 (`!nPc np motPos d dom u slot. source_piResult dom=ESort u /\
   source_classSlotHead nPc np motPos d dom=SOME slot ==> source_isMotive slot`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `source_classSlotHead nPc np motPos d dom=SOME slot` THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_SLOT_HEAD;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `mdom:kexpr` STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM MP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn mdom`(cases "kexpr")) THEN REWRITE_TAC[distinctness "option";injectivity "option"] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SOURCE_IS_MOTIVE]);;
let SOURCE_CLASS_SLOT_MINOR = prove
 (`!nPc np motPos d dom. ~(?u. source_piResult dom=ESort u) ==>
   source_classSlotHead nPc np motPos d dom=source_classReadMinor np motPos d dom`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_SLOT_HEAD] THEN
  STRUCT_CASES_TAC(ISPEC `source_piResult dom`(cases "kexpr")) THEN REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_CLASS_SLOT_PRIOR = prove
 (`!nPc np motPos d dom slot. source_classSlotHead nPc np motPos d dom=SOME slot ==>
   source_isMotive slot \/ (?c ctor ihs. slot=SourceMinor c ctor ihs /\ c<LENGTH motPos)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `?u. source_piResult dom=ESort u` THENL
   [ASM_MESON_TAC[SOURCE_CLASS_SLOT_MOTIVE];
    ASM_MESON_TAC[SOURCE_CLASS_SLOT_MINOR;SOURCE_READ_MINOR_PRIOR_CLASS]]);;
let SOURCE_SLOTS_ORDERED = new_recursive_definition list_RECURSION
 `(!n. source_slotsOrdered n [] <=> T) /\
  (!n slot rest. source_slotsOrdered n(CONS slot rest) <=> match slot with
    SourceMotive key -> source_slotsOrdered(SUC n)rest
    | SourceMinor c ctor ihs -> c<n /\ source_slotsOrdered n rest)`;;
let SOURCE_CLASS_READ_SLOTS_ORDERED = prove
 (`!n nPc np motPos d e slots. source_classReadSlots nPc np n motPos d e=SOME slots ==>
   source_slotsOrdered(LENGTH motPos)slots`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_READ_SLOTS;injectivity "option"] THEN MESON_TAC[SOURCE_SLOTS_ORDERED];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_READ_SLOTS;GSYM SOURCE_CLASS_SLOT_HEAD] THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option";SOURCE_OPTION_BIND_SOME;LET_DEF;LET_END_DEF;injectivity "option"] THEN
  DISCH_THEN(X_CHOOSE_THEN `slot:source_class_slot`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `rest:source_class_slot list` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `CONS(slot:source_class_slot)rest=slots` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `source_isMotive slot \/ (?c ctor ihs. slot=SourceMinor c ctor ihs /\ c<LENGTH(motPos:num list))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_SLOT_PRIOR];ALL_TAC] THEN
  MP_TAC(ISPEC `slot:source_class_slot`(cases "source_class_slot")) THEN
  DISCH_THEN(DISJ_CASES_THEN2(X_CHOOSE_THEN `key:source_class_key` SUBST_ALL_TAC)
    (X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `ctor:kname`(X_CHOOSE_THEN `ihs:(num#num)list` SUBST_ALL_TAC)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_IS_MOTIVE;injectivity "source_class_slot"]) THEN
  ASM_REWRITE_TAC[SOURCE_SLOTS_ORDERED] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`nPc:kname->num`;`np:num`;`APPEND(motPos:num list)[d-np]`;`SUC d`;
      `source_inst1(EFVar d a0)0 a1`;`rest:source_class_slot list`]) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES];
    FIRST_X_ASSUM(MP_TAC o SPECL[`nPc:kname->num`;`np:num`;`motPos:num list`;`SUC d`;
      `source_inst1(EFVar d a0)0 a1`;`rest:source_class_slot list`]) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_IS_MOTIVE;injectivity "source_class_slot"]]);;
let SOURCE_CLASS_READ_ORDERED = prove
 (`!np nPc recs rd. source_classRead np nPc recs=SOME rd ==> source_slotsOrdered 0(source_readSlots rd)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_READ;SOURCE_OPTION_BIND_SOME;LET_DEF;LET_END_DEF;injectivity "option"] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[SOURCE_READ_SLOTS] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP SOURCE_CLASS_READ_SLOTS_ORDERED th)) THEN REWRITE_TAC[LENGTH]);;
let source_slot_reader_order_theorems=[
 "SOURCE_CLASS_SLOT_MOTIVE",SOURCE_CLASS_SLOT_MOTIVE;
 "SOURCE_CLASS_SLOT_MINOR",SOURCE_CLASS_SLOT_MINOR;
 "SOURCE_CLASS_SLOT_PRIOR",SOURCE_CLASS_SLOT_PRIOR;
 "SOURCE_CLASS_READ_SLOTS_ORDERED",SOURCE_CLASS_READ_SLOTS_ORDERED;
 "SOURCE_CLASS_READ_ORDERED",SOURCE_CLASS_READ_ORDERED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SLOT READER ORDER VERIFIED] %s\n%!" name)source_slot_reader_order_theorems;;
