(* The actual class reader keeps the earlier-motive bound for every IH
   metadata row, as well as for the minor's own motive. *)
open Con_leche;;
open Source_slot_reader_order;;
open Source_generated_ih;;
let SOURCE_READER_IHS = new_definition
 `source_readerIhs np motPos d fvs=source_filterMap(\j.
   let ty=source_piResult(source_fvarTypeD(source_getDefault fvs j(EBVar 0))) in
   match getAppFn ty with EFVar p' ty' ->
    source_optionBind(source_classOfMotiveVar np motPos p')(\t.
     source_optionBind(source_lastOpt(getAppArgs ty))(\arg.
      match getAppFn arg with EFVar f ft -> if d<=f then SOME(f-d,t) else NONE | _ -> NONE))
   | _ -> NONE)(list_of_seq(\i. i)(LENGTH fvs))`;;
let SOURCE_READER_IHS_BOUND = prove
 (`!np motPos d fvs. ALL(\q. SND q<LENGTH motPos)(source_readerIhs np motPos d fvs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM;SOURCE_READER_IHS;SOURCE_FILTER_MAP_MEMBER] THEN
  X_GEN_TAC `row:num#num` THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `((let ty=source_piResult(source_fvarTypeD(source_getDefault fvs j(EBVar 0))) in
   match getAppFn ty with EFVar p' ty' ->
    source_optionBind(source_classOfMotiveVar np motPos p')(\t.
     source_optionBind(source_lastOpt(getAppArgs ty))(\arg.
      match getAppFn arg with EFVar f ft -> if d<=f then SOME(f-d,t) else NONE | _ -> NONE))
   | _ -> NONE)=SOME(row:num#num))` THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn(source_piResult(source_fvarTypeD(source_getDefault fvs j(EBVar 0))))`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option";SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `target:num`(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `arg:kexpr` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM MP_TAC THEN STRUCT_CASES_TAC(ISPEC `getAppFn arg`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option"] THEN COND_CASES_TAC THEN
  REWRITE_TAC[distinctness "option";injectivity "option"] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SND] THEN
  ASM_MESON_TAC[SOURCE_CLASS_OF_MOTIVE_BOUND]);;
let SOURCE_READ_MINOR_PRIOR_IHS = prove
 (`!np motPos d dom slot. source_classReadMinor np motPos d dom=SOME slot ==>
   ?c ctor ihs. slot=SourceMinor c ctor ihs /\ c<LENGTH motPos /\ ALL(\q. SND q<LENGTH motPos)ihs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_READ_MINOR;GSYM SOURCE_READER_IHS;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `((let fvs=FST q in let concl=SND q in
   match getAppFn concl with EFVar p ty ->
    source_optionBind(source_classOfMotiveVar np motPos p)(\c.
    source_optionBind(source_lastOpt(getAppArgs concl))(\a.
     match getAppFn a with EConst ctor us ->
      let ihs=source_readerIhs np motPos d fvs in SOME(SourceMinor c ctor ihs)
     | _ -> NONE))
   | _ -> NONE)=SOME slot)` THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn(SND(q:kexpr list#kexpr))`(cases "kexpr")) THEN REWRITE_TAC[distinctness "option";SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a:kexpr` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM MP_TAC THEN STRUCT_CASES_TAC(ISPEC `getAppFn a`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option";injectivity "option"] THEN DISCH_TAC THEN
  ASM_MESON_TAC[SOURCE_CLASS_OF_MOTIVE_BOUND;SOURCE_READER_IHS_BOUND]);;
let SOURCE_CLASS_SLOT_RECURSIVE_PRIOR = prove
 (`!nPc np motPos d dom slot. source_classSlotHead nPc np motPos d dom=SOME slot ==>
   source_isMotive slot \/ (?c ctor ihs. slot=SourceMinor c ctor ihs /\ c<LENGTH motPos /\ ALL(\q. SND q<LENGTH motPos)ihs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `?u. source_piResult dom=ESort u` THENL
   [ASM_MESON_TAC[SOURCE_CLASS_SLOT_MOTIVE];
    ASM_MESON_TAC[SOURCE_CLASS_SLOT_MINOR;SOURCE_READ_MINOR_PRIOR_IHS]]);;
let source_recursive_slot_read_theorems=[
 "SOURCE_READER_IHS_BOUND",SOURCE_READER_IHS_BOUND;
 "SOURCE_READ_MINOR_PRIOR_IHS",SOURCE_READ_MINOR_PRIOR_IHS;
 "SOURCE_CLASS_SLOT_RECURSIVE_PRIOR",SOURCE_CLASS_SLOT_RECURSIVE_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE SLOT READ VERIFIED] %s\n%!" name)source_recursive_slot_read_theorems;;
