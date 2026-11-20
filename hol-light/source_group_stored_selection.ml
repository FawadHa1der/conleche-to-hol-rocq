(* The executed group traversal selects a concrete member and constructor
   row.  No field correspondence or selected-row witness is supplied. *)
open Con_leche;;
open Source_container_stored_selection;;
open Source_stored_group_selection;;
let SOURCE_LFP_GROUP_CTOR_SELECTED = prove
 (`!S D env ctx names np cs cv nf.
   source_lfpFormerSyntax D env /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ source_ctxFind ctx=Env_find env /\
   (!name. MEM name names ==> MEM name(source_lfpNames D)) /\
   source_nestGroupCtors ctx np names=INR cs /\ MEM(cv,nf)cs ==>
   ?name j fs. MEM name names /\
    source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
    source_lfpMember D name<source_lfpMembers D /\
    source_nthOption(source_lfpCtorNames D(source_lfpMember D name))j=SOME(cv_name cv) /\
    source_nthOption(source_lfpFields D(source_lfpMember D name))j=SOME fs /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D(source_lfpMember D name)j cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`ctx:source_nest_ctx`;`np:num`;
    `cs:(constant_val#num)list`;`(cv:constant_val,nf:num)`]SOURCE_NEST_GROUP_CTOR_ORIGIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `actual:num`
    (X_CHOOSE_THEN `local:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_nthOption(source_lfpNames D)(source_lfpMember D name)=SOME name /\
    source_lfpMember D name<source_lfpMembers D` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_MEMBER_SELECTED THEN ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_lfpFormerSyntax D env` THEN REWRITE_TAC[SOURCE_LFP_FORMER_SYNTAX] THEN
  DISCH_THEN(MP_TAC o SPECL[`source_lfpMember D name`;`name:kname`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`ctx:source_nest_ctx`;
    `source_lfpMember D name`;`name:kname`;`former:constant_val`;`caps:ind_caps`;
    `actual:num`;`local:(constant_val#num)list`;`cv:constant_val`;`nf:num`]SOURCE_LFP_CONTAINER_CTOR_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `fs:kexpr list` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`name:kname`;`j:num`;`fs:kexpr list`] THEN ASM_REWRITE_TAC[]);;
let source_group_stored_selection_theorems=[
 "SOURCE_LFP_GROUP_CTOR_SELECTED",SOURCE_LFP_GROUP_CTOR_SELECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GROUP STORED SELECTION VERIFIED] %s\n%!" name)source_group_stored_selection_theorems;;
