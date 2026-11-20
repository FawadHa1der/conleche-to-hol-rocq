(* Select the stored datum and its retained checked companions from the
   actual container lookup and grown group. No selected datum is supplied. *)
open Con_leche;;
open Source_stored_group_n2;;
open Source_group_former_lookup;;
open Source_stored_ctor_syntax_state;;
open Source_stored_ctor_return_guards;;
open Source_stored_ctor_results;;
open Source_stored_field_bounds_state;;
let SOURCE_STORED_NESTED_SELECTION = prove
 (`!S env cval blocks ctx n hi us ds ni ty grp np cs.
   source_lfpSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\
   source_lfpCtorSyntaxCoverage env blocks /\ source_lfpCtorReturnGuardCoverage env blocks /\
   source_lfpCtorResultCoverage env blocks /\ source_lfpFieldBoundCoverage S blocks /\
   source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_nestContainer ctx n=SOME(np,cs) /\ LENGTH ds=np /\ ALL(source_frame hi)ds /\
   source_nestInstType ctx hi(SourceNestKey n us ds)=INR(ni,ty) /\
   source_nestGrowGroup ctx hi us ds(source_nestFrameMates ctx n)[(n,ty)]=INR grp ==>
   ?D. MEM D blocks /\ source_lfpFormerRecord S D env cval /\
    source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
    source_lfpCtorSyntax D env /\ source_lfpCtorReturnGuards D env /\ source_lfpCtorResults D env /\
    source_lfpFieldBounds S D /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    LENGTH ds=LENGTH(source_lfpParams D) /\
    (!name. MEM name(MAP FST grp) <=> MEM name(source_lfpNames D)) /\
    source_nthOption(source_lfpNames D)(source_lfpMember D n)=SOME n /\
    (!phi. source_lfpLevel D(Level_substFn phi(source_lfpLparams D)us)=Level_eval phi(source_ctxSort ctx))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. Env_find env n=SOME(CIIndAll cv caps)`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_NEST_CONTAINER_FORMER_LOOKUP];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `ctx:source_nest_ctx`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
    `ni:num`;`ty:kexpr`;`grp:(kname#kexpr)list`;`np:num`;`cs:(constant_val#num)list`]SOURCE_STORED_GROUP_N2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM n(MAP FST(grp:(kname#kexpr)list))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`hi:num`;`us:klevel list`;`ds:kexpr list`;
      `[(n:kname,ty:kexpr)]`;`grp:(kname#kexpr)list`]SOURCE_NEST_GROW_GROUP_NAMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(fun th->REWRITE_TAC[th;MAP;FST;APPEND;MEM])];ALL_TAC] THEN
  EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_SYNTAX_COVERAGE];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_RETURN_GUARD_COVERAGE];
    ASM_MESON_TAC[SOURCE_LFP_CTOR_RESULT_COVERAGE];
    ASM_MESON_TAC[SOURCE_LFP_FIELD_BOUND_COVERAGE_LOOKUP];
    ASM_MESON_TAC[SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_NAME_COVERAGE];
    ASM_MESON_TAC[SOURCE_LFP_MEMBER_SELECTED]]);;
let source_stored_nested_selection_theorems=["SOURCE_STORED_NESTED_SELECTION",SOURCE_STORED_NESTED_SELECTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED NESTED SELECTION VERIFIED] %s\n%!" name)source_stored_nested_selection_theorems;;
