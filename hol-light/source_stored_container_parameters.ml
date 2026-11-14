(* The parameter count returned by nestContainer is taken from its first
   accepted constructor, or from the former caps for an empty list.  The
   constructed table companion proves both branches use the same raw
   common-parameter count. *)
open Con_leche;;
open Source_stored_lfp_shape;;
open Source_stored_group_selection;;
let SOURCE_NEST_CTOR_PARAMETER = prove
 (`!ind cv np nf entry. source_nestCtorEntry ind(CICtor cv np nf)=SOME entry ==>
   FST(SND entry)=np`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CTOR_ENTRY] THEN
  REPEAT(source_identity_match_case_tac THEN ASM_REWRITE_TAC[distinctness "option"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";injectivity "option"]) THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[FST;SND]);;
let SOURCE_NEST_CONTAINER_PARAMETERS = prove
 (`!ctx ind cv caps np cs actual.
   source_ctxFind ctx ind=SOME(CIIndAll cv caps) /\ caps_nparams caps=np /\
   (!n. MEM n(caps_ctors caps) ==> ?ctor nf. source_ctxFind ctx n=SOME(CICtor ctor np nf)) /\
   source_nestContainer ctx ind=SOME(actual,cs) ==> actual=np`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestContainer ctx ind=SOME(actual,cs)` THEN
  ASM_REWRITE_TAC[SOURCE_NEST_CONTAINER;LET_DEF;LET_END_DEF] THEN
  MP_TAC(ISPEC `source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry ind))(caps_ctors caps)`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `head:constant_val#num#num`(X_CHOOSE_THEN `tail:(constant_val#num#num)list` ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[injectivity "option";PAIR_EQ] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(head:constant_val#num#num)
    (source_filterMap(\n. source_optionBind(source_ctxFind ctx n)(source_nestCtorEntry ind))(caps_ctors caps))` MP_TAC THENL
   [ASM_REWRITE_TAC[MEM];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FILTER_MAP_MEMBER;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `ci:constant_info` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `?ctor nf. source_ctxFind ctx n=SOME(CICtor ctor np nf)`
    (X_CHOOSE_THEN `ctor:constant_val`(X_CHOOSE_THEN `nf:num` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ci=CICtor ctor np nf` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ASM_MESON_TAC[SOURCE_NEST_CTOR_PARAMETER]]);;
let SOURCE_LFP_STORED_CONTAINER_PARAMETERS = prove
 (`!S D env ctx n cv caps m actual cs.
   source_lfpFormerEntry D env m n cv caps /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ m<source_lfpMembers D /\
   source_ctxFind ctx=Env_find env /\ source_nestContainer ctx n=SOME(actual,cs) ==>
   actual=LENGTH(source_lfpParams D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Env_find env n=SOME(CIIndAll cv caps) /\
    caps_nparams caps=LENGTH(source_lfpParams D) /\ caps_ctors caps=source_lfpCtorNames D m` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_NEST_CONTAINER_PARAMETERS THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`cs:(constant_val#num)list`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `name:kname` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?j. source_nthOption(source_lfpCtorNames D m)j=SOME name`
    (X_CHOOSE_TAC `j:num`) THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EXISTS_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`name:kname`]
    SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_stored_container_parameters_theorems=[
 "SOURCE_NEST_CTOR_PARAMETER",SOURCE_NEST_CTOR_PARAMETER;
 "SOURCE_NEST_CONTAINER_PARAMETERS",SOURCE_NEST_CONTAINER_PARAMETERS;
 "SOURCE_LFP_STORED_CONTAINER_PARAMETERS",SOURCE_LFP_STORED_CONTAINER_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CONTAINER PARAMETERS VERIFIED] %s\n%!" name)source_stored_container_parameters_theorems;;
