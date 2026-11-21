(* The real container query permits absent constructor names. Any retained
   constructor must still carry the common parameter count; the empty
   filter uses the former capabilities exactly as in the source checker. *)
open Con_leche;;
open Source_stored_container_parameters;;
open Source_nat_growth;;
let SOURCE_NEST_CONTAINER_FORMER_EXISTS = prove
 (`!ctx n cv caps. source_ctxFind ctx n=SOME(CIIndAll cv caps) ==>
   ?np cs. source_nestContainer ctx n=SOME(np,cs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_NEST_CONTAINER;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `source_filterMap(\k. source_optionBind(source_ctxFind ctx k)(source_nestCtorEntry n))(caps_ctors caps)`(cases "list")) THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_PARTIAL_CONTAINER_PARAMETERS = prove
 (`!ctx ind cv caps np cs actual.
   source_ctxFind ctx ind=SOME(CIIndAll cv caps) /\ caps_nparams caps=np /\
   (!n ci. MEM n(caps_ctors caps) /\ source_ctxFind ctx n=SOME ci ==> ?ctor nf. ci=CICtor ctor np nf) /\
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
  SUBGOAL_THEN `?ctor nf. ci=CICtor ctor np nf`
    (X_CHOOSE_THEN `ctor:constant_val`(X_CHOOSE_THEN `nf:num` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ci=CICtor ctor np nf` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ASM_MESON_TAC[SOURCE_NEST_CTOR_PARAMETER]]);;
let SOURCE_LFP_EARLIER_CONTAINER_PARAMETERS = prove
 (`!S D env earlier n cv caps m.
   source_lfpFormerEntry D env m n cv caps /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ m<source_lfpMembers D /\
   source_lookupGrowth earlier env /\ Env_find earlier n=SOME(CIIndAll cv caps) ==>
   ?cs. source_targetCtorsOf earlier n=SOME(LENGTH(source_lfpParams D),cs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find earlier)`;`n:kname`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_NEST_CONTAINER_FORMER_EXISTS) THEN ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF] THEN
  DISCH_THEN(X_CHOOSE_THEN `actual:num`(X_CHOOSE_THEN `cs:(constant_val#num)list` ASSUME_TAC)) THEN
  SUBGOAL_THEN `actual=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PARTIAL_CONTAINER_PARAMETERS THEN
    MAP_EVERY EXISTS_TAC[`SourceNestCtx [] [] 0 [] [] LZero(Env_find earlier)`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`cs:(constant_val#num)list`] THEN
    ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC[`name:kname`;`ci:constant_info`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Env_find env name=SOME ci` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
    SUBGOAL_THEN `MEM name(source_lfpCtorNames D m)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
    SUBGOAL_THEN `?j. source_nthOption(source_lfpCtorNames D m)j=SOME name`
      (X_CHOOSE_TAC `j:num`) THENL
     [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EXISTS_EL];ALL_TAC] THEN
    MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`name:kname`]
      SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN ASM_MESON_TAC[injectivity "option"];
    EXISTS_TAC `cs:(constant_val#num)list` THEN ASM_MESON_TAC[]]);;
let source_partial_container_parameters_theorems=[
 "SOURCE_NEST_CONTAINER_FORMER_EXISTS",SOURCE_NEST_CONTAINER_FORMER_EXISTS;
 "SOURCE_PARTIAL_CONTAINER_PARAMETERS",SOURCE_PARTIAL_CONTAINER_PARAMETERS;
 "SOURCE_LFP_EARLIER_CONTAINER_PARAMETERS",SOURCE_LFP_EARLIER_CONTAINER_PARAMETERS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PARTIAL CONTAINER PARAMETERS VERIFIED] %s\n%!" name)source_partial_container_parameters_theorems;;
