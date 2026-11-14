(* The actual class reader can reference only motives already encountered
   when it recognizes a minor binder. *)
open Con_leche;;
open Source_class_read;;
open Source_motive_rank;;
let SOURCE_FIND_INDEX_LENGTH = prove
 (`!xs:A list. !x i. source_findIndex x xs=SOME i ==> i<LENGTH xs`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_FIND_INDEX;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FIND_INDEX;LENGTH] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LT_SUC_LE;LE_0];ALL_TAC] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `j:num` ASSUME_TAC)
    (ISPEC `source_findIndex(x:A)(t:A list)`(cases "option")) THEN
  ASM_REWRITE_TAC[distinctness "option";injectivity "option"] THEN ASM_MESON_TAC[LT_SUC]);;
let SOURCE_CLASS_OF_MOTIVE_BOUND = prove
 (`!np motPos p c. source_classOfMotiveVar np motPos p=SOME c ==> c<LENGTH motPos`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_OF_MOTIVE] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN MESON_TAC[SOURCE_FIND_INDEX_LENGTH]);;
let SOURCE_READ_MINOR_PRIOR_CLASS = prove
 (`!np motPos d dom slot. source_classReadMinor np motPos d dom=SOME slot ==>
   ?c ctor ihs. slot=SourceMinor c ctor ihs /\ c<LENGTH motPos`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_READ_MINOR;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `((let fvs=FST q in let concl=SND q in
   match getAppFn concl with EFVar p ty ->
    source_optionBind(source_classOfMotiveVar np motPos p)(\c.
    source_optionBind(source_lastOpt(getAppArgs concl))(\a.
     match getAppFn a with EConst ctor us ->
      let ihs=source_filterMap(\j.
       let ty=source_piResult(source_fvarTypeD(source_getDefault fvs j(EBVar 0))) in
       match getAppFn ty with EFVar p' ty' ->
        source_optionBind(source_classOfMotiveVar np motPos p')(\t.
        source_optionBind(source_lastOpt(getAppArgs ty))(\arg.
         match getAppFn arg with EFVar f ft -> if d<=f then SOME(f-d,t) else NONE | _ -> NONE))
       | _ -> NONE)(list_of_seq(\i. i)(LENGTH fvs)) in
      SOME(SourceMinor c ctor ihs)
     | _ -> NONE))
   | _ -> NONE)=SOME slot)` THEN
  REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn(SND(q:kexpr list#kexpr))`(cases "kexpr")) THEN REWRITE_TAC[distinctness "option";SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `a:kexpr` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM MP_TAC THEN STRUCT_CASES_TAC(ISPEC `getAppFn a`(cases "kexpr")) THEN
  REWRITE_TAC[distinctness "option";injectivity "option"] THEN DISCH_TAC THEN
  ASM_MESON_TAC[SOURCE_CLASS_OF_MOTIVE_BOUND]);;
let source_slot_order_theorems=[
 "SOURCE_FIND_INDEX_LENGTH",SOURCE_FIND_INDEX_LENGTH;
 "SOURCE_CLASS_OF_MOTIVE_BOUND",SOURCE_CLASS_OF_MOTIVE_BOUND;
 "SOURCE_READ_MINOR_PRIOR_CLASS",SOURCE_READ_MINOR_PRIOR_CLASS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SLOT ORDER VERIFIED] %s\n%!" name)source_slot_order_theorems;;
