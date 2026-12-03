(* The finite native installation fold cannot change an earlier former's
   filtered constructor query: each new constructor returns its own fresh
   native former, never an existing user or native former. *)
open Con_leche;;
open Source_noncontainer_retention;;
open Source_basis_heads;;
open Source_basis_stage;;
open Source_basis_syntax;;
open Source_nest_context;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_syntax;;
open Source_block_shape;;
let SOURCE_BASIS_IGNORED_CONTAINER_FOLD = prove
 (`!ds env ind cv caps.
   source_basisFresh ds env /\ Env_find env ind=SOME(CIIndAll cv caps) /\
   ALL(\ci. source_nestCtorEntry ind ci=NONE)ds ==>
   source_targetCtorsOf(source_basisInstalled ds env)ind=source_targetCtorsOf env ind`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_BASIS_INSTALLED];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BASIS_FRESH;SOURCE_BASIS_INSTALLED;ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ind:kname=ci_name h)` ASSUME_TAC THENL
   [ASM_MESON_TAC[distinctness "option"];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find(n_add h env)ind=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
   [REWRITE_TAC[n_add;ENV_FIND;env_consts;find_const] THEN ASM_REWRITE_TAC[GSYM ENV_FIND];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`n_add h env`;`ind:kname`;`cv:constant_val`;`caps:ind_caps`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[n_add] THEN
  MATCH_MP_TAC SOURCE_FRESH_IGNORED_CONTAINER_LOOKUP THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[]);;
let SOURCE_BASIS_OLD_CONTAINER_ENTRIES = prove
 (`!kind env ind.
   source_basisFresh(source_basisDeclarations kind)env /\ ~(Env_find env ind=NONE) ==>
   ALL(\ci. source_nestCtorEntry ind ci=NONE)(source_basisDeclarations kind)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`source_basisDeclarations kind`;`env:kenv`;`ind:kname`]SOURCE_BASIS_FRESH_OLD_NAMES) THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`kind:basis_kind`,`kind:basis_kind`) THEN
  MATCH_MP_TAC basis_kind_INDUCT THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;SOURCE_BASIS_NAMES;ALL] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_NEST_CTOR_ENTRY;eqCI;e_reflRaw;e_recRaw;n_natRaw;n_zeroRaw;n_succRaw;n_recRaw;
   emptyCI;falseCI;z_emptyRec;z_falseRec;z_recRaw;q_raw;q_mkRaw;q_liftRaw;q_indRaw;q_soundRaw;
   e_reflType;e_ap3;e_ap2;e_eqConst;n_natT;q_mkType;q_ap2;q_quotConst;q_u;cv_type;SOURCE_STRIP_PIS;SOURCE_OPTION_MAP;
   getAppFn;LET_DEF;LET_END_DEF;FST;SND;ADD_CLAUSES;num_CONV `2`;ONE] THEN
  ASM_MESON_TAC[]);;
let SOURCE_BASIS_OLD_CONTAINER_LOOKUP = prove
 (`!kind env out ind cv caps.
   source_checkBasis env kind=INR out /\ Env_find env ind=SOME(CIIndAll cv caps) ==>
   source_targetCtorsOf out ind=source_targetCtorsOf env ind`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BASIS_IGNORED_CONTAINER_FOLD THEN
  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BASIS_OLD_CONTAINER_ENTRIES THEN EXISTS_TAC `env:kenv` THEN
  ASM_REWRITE_TAC[distinctness "option"]);;
let source_basis_container_retention_theorems=[
 "SOURCE_BASIS_IGNORED_CONTAINER_FOLD",SOURCE_BASIS_IGNORED_CONTAINER_FOLD;
 "SOURCE_BASIS_OLD_CONTAINER_ENTRIES",SOURCE_BASIS_OLD_CONTAINER_ENTRIES;
 "SOURCE_BASIS_OLD_CONTAINER_LOOKUP",SOURCE_BASIS_OLD_CONTAINER_LOOKUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BASIS CONTAINER RETENTION VERIFIED] %s\n%!" name)source_basis_container_retention_theorems;;
