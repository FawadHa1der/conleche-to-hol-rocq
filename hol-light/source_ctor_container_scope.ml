(* Actual constructor insertion preserves native container queries whenever
   its checked return head is already covered by a stored datum. *)
open Con_leche;;
open Source_noncontainer_retention;;
open Source_positivity_expansion_scope;;
open Source_ctor_return_guards;;
open Source_block_constructors;;
open Source_nest_context;;
open Source_stored_lfp_data;;
let SOURCE_CHECKED_CTOR_FOREIGN_ENTRY = prove
 (`!support t lps np ni cv nf n.
   source_ctorReturnChecked support t lps np ni cv nf /\ ~(n=t) ==>
   source_nestCtorEntry n(CICtor cv np nf)=NONE`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTOR_RETURN_CHECKED;SOURCE_CTOR_RESID_OK] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_stripPis(np+nf)(cv_type cv)=SOME(FST raw,SND raw)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN
  SUBGOAL_THEN `~(t:kname=n)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NEST_CTOR_ENTRY] THEN
  ONCE_REWRITE_TAC[ASSUME `source_stripPis(np+nf)(cv_type cv)=SOME(FST raw,SND raw)`] THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF]);;
let SOURCE_COVERED_TARGET_EXPANSION_SCOPE = prove
 (`!env ci blocks.
   source_posExpansionScope env blocks [] /\ Env_find env(ci_name ci)=NONE /\
   ~(?cv caps. ci=CIIndAll cv caps) /\
   (!n. ~(source_nestCtorEntry n ci=NONE) ==>
    ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n) ==>
   source_posExpansionScope(MK_env(CONS ci(env_consts env))(env_tables env))blocks []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_EXPANSION_SCOPE;MEM] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_find env n=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NONFORMER_LOOKUP_REFLECT THEN EXISTS_TAC `ci:constant_info` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_CASES_TAC `?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME(n:kname)` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestCtorEntry n ci=NONE` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`n:kname`;`cv:constant_val`;`caps:ind_caps`]
    (REWRITE_RULE[SOURCE_POS_EXPANSION_SCOPE](ASSUME `source_posExpansionScope env blocks []`))) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP th(ASSUME `Env_find env n=SOME(CIIndAll cv caps)`))) THEN
  ASM_REWRITE_TAC[MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `cs:(constant_val#num)list` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `cs:(constant_val#num)list` THEN
  MP_TAC(SPECL[`env:kenv`;`ci:constant_info`;`n:kname`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_FRESH_IGNORED_CONTAINER_LOOKUP) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[];DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
     ACCEPT_TAC(ASSUME `source_targetCtorsOf env n=SOME(0,cs)`))]);;
let SOURCE_CHECKED_CTOR_EXPANSION_SCOPE = prove
 (`!env blocks support t lps np ni cv nf D m.
   source_posExpansionScope env blocks [] /\ Env_find env(cv_name cv)=NONE /\
   source_ctorReturnChecked support t lps np ni cv nf /\
   MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME t ==>
   source_posExpansionScope(MK_env(CONS(CICtor cv np nf)(env_consts env))(env_tables env))blocks []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_COVERED_TARGET_EXPANSION_SCOPE THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN
  X_GEN_TAC `n:kname` THEN DISCH_TAC THEN
  SUBGOAL_THEN `n:kname=t` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_CTOR_FOREIGN_ENTRY];
    MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`] THEN ASM_REWRITE_TAC[]]);;
let source_ctor_container_scope_theorems=[
 "SOURCE_CHECKED_CTOR_FOREIGN_ENTRY",SOURCE_CHECKED_CTOR_FOREIGN_ENTRY;
 "SOURCE_COVERED_TARGET_EXPANSION_SCOPE",SOURCE_COVERED_TARGET_EXPANSION_SCOPE;
 "SOURCE_CHECKED_CTOR_EXPANSION_SCOPE",SOURCE_CHECKED_CTOR_EXPANSION_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR CONTAINER SCOPE VERIFIED] %s\n%!" name)source_ctor_container_scope_theorems;;
