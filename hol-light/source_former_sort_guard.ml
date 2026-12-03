(* Accepted former metadata connects the actual non-propositional firing
   guard to its semantic result sort. Universe substitution remains exact. *)
open Con_leche;;
open Source_iota;;
open Source_pass_former_caps;;
open Source_former_results;;
open Level_zeroness;;
open Source_parameters;;
open Source_constants;;
open Source_declaration_checks;;
open Source_block_telescope;;
open Source_block_formers;;
open Source_block_metadata;;
open Level_compare;;
open Source_former_checked;;
open Source_container_instance_telescope;;
let SOURCE_ACCEPTED_FORMER_SORT_GUARD = prove
 (`!r env p isRec out cvs p1 i name cv caps.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption(source_memberNames p1)i=SOME name /\ Env_find out name=SOME(CIIndAll cv caps) ==>
   caps_sortZ caps=uc_zeroness(source_bs_resSort p1) /\
   (!phi. Level_eval phi(source_formerSort cv)=Level_eval phi(source_bs_resSort p1)) /\
   source_levelParams(cv_lparams cv)(source_formerSort cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`i:num`;`name:kname`]SOURCE_ACCEPTED_FORMER_NAME_CAPS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `actual:constant_val=cv /\ caps=source_blockCapsAt p1 i isRec` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option";injectivity "constant_info"];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`cv:constant_val`]SOURCE_BLOCK_MEMBER_SORT) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
    ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]];ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ms:source_member_shape` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_closedWithParams(cv_lparams cv)(cv_type cv)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECK_CONSTANT_SCOPE THEN MAP_EVERY EXISTS_TAC[`r:source_calls`;`env:kenv`] THEN
    MATCH_MP_TAC SOURCE_BLOCK_FORMER_CHECKED THEN MAP_EVERY EXISTS_TAC
      [`source_bs_nP p`;`ms:source_member_shape`;`source_formerSort cv`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`source_bs_nP p`;`ms:source_member_shape`;`cv:constant_val`;
    `source_formerSort cv`]SOURCE_BLOCK_TELE_SHAPE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `ds:kexpr list` STRIP_ASSUME_TAC)] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_REWRITE_TAC[SOURCE_BLOCK_CAPS_COMMON];
    UNDISCH_TAC `source_closedWithParams(cv_lparams cv)(cv_type cv)` THEN
    ONCE_REWRITE_TAC[GSYM(ASSUME `source_mkPis ds(ESort(source_formerSort cv))=cv_type cv`)] THEN
    REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS;SOURCE_MK_PIS_PARAMS;SOURCE_EXPR_PARAMS] THEN MESON_TAC[]]);;
let SOURCE_ACCEPTED_FORMER_NEVER_ZERO = prove
 (`!r env p isRec out cvs p1 i name cv caps us.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption(source_memberNames p1)i=SOME name /\ Env_find out name=SOME(CIIndAll cv caps) /\
   source_capsNeverZero(cv_lparams cv)us caps ==>
   !phi. ~(Level_eval phi(uc_subst(cv_lparams cv)us(source_formerSort cv))=0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`i:num`;`name:kname`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_ACCEPTED_FORMER_SORT_GUARD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`source_bs_resSort p1`;`cv_lparams cv`;`us:klevel list`]UC_SUBST_PW_NEVER_SOUND) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_CAPS_NEVER_ZERO];ALL_TAC] THEN
  REWRITE_TAC[UC_EVAL_SUBST] THEN ASM_REWRITE_TAC[]);;
let SOURCE_ACCEPTED_FORMER_NEVER_PROP_LEVEL = prove
 (`!r env p isRec out cvs p1 i name cv caps us.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption(source_memberNames p1)i=SOME name /\ Env_find out name=SOME(CIIndAll cv caps) /\
   source_capsNeverZero(cv_lparams cv)us caps /\
   LENGTH(cv_lparams cv)=LENGTH us ==>
   !phi. ~(Level_eval(Level_substFn phi(cv_lparams cv)us)(source_formerSort cv)=0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`i:num`;`name:kname`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_ACCEPTED_FORMER_SORT_GUARD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`i:num`;`name:kname`;`cv:constant_val`;`caps:ind_caps`;
    `us:klevel list`]SOURCE_ACCEPTED_FORMER_NEVER_ZERO) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[SOURCE_LEVEL_SUBST_LEGACY;LEVEL_EVAL_SUBST]]);;
let SOURCE_ACCEPTED_IOTA_NEVER_PROP_LEVEL = prove
 (`!r env p isRec out cvs p1 i name cv caps ctor levels us.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_nthOption(source_memberNames p1)i=SOME name /\ Env_find out name=SOME(CIIndAll cv caps) /\
   getAppFn(source_piResult(cv_type ctor))=EConst name levels /\ source_iotaCtorNeverProp out ctor us ==>
   !phi. ~(Level_eval(Level_substFn phi(cv_lparams cv)us)(source_formerSort cv)=0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_IOTA_CTOR_NEVER_PROP;
    ASSUME `getAppFn(source_piResult(cv_type ctor))=EConst name levels`;
    ASSUME `Env_find out name=SOME(CIIndAll cv caps)`](ASSUME `source_iotaCtorNeverProp out ctor us`)) THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`;`i:num`;`name:kname`;`cv:constant_val`;`caps:ind_caps`;
    `us:klevel list`]SOURCE_ACCEPTED_FORMER_NEVER_PROP_LEVEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_former_sort_guard_theorems=[
 "SOURCE_ACCEPTED_IOTA_NEVER_PROP_LEVEL",SOURCE_ACCEPTED_IOTA_NEVER_PROP_LEVEL;
 "SOURCE_ACCEPTED_FORMER_SORT_GUARD",SOURCE_ACCEPTED_FORMER_SORT_GUARD;
 "SOURCE_ACCEPTED_FORMER_NEVER_ZERO",SOURCE_ACCEPTED_FORMER_NEVER_ZERO;
 "SOURCE_ACCEPTED_FORMER_NEVER_PROP_LEVEL",SOURCE_ACCEPTED_FORMER_NEVER_PROP_LEVEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FORMER SORT GUARD VERIFIED] %s\n%!" name)source_former_sort_guard_theorems;;
