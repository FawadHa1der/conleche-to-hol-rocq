(* Native basis installation preserves the concrete expansion boundary.
   Eq has a real stored datum; the other native formers retain their exact
   zero-parameter container queries and singleton or empty mutual names. *)
open Con_leche;;
open Source_basis_container_retention;;
open Source_native_container_counts;;
open Source_positivity_expansion_scope;;
open Source_basis_grading;;
open Source_basis_recursors;;
open Source_basis_stage;;
open Source_basis_syntax;;
let SOURCE_NATIVE_BASIS_NAT_LOOKUPS = prove
 (`!env out. source_checkBasis env BasisNat=INR out ==>
   Env_find out natName=SOME n_natRaw /\ Env_find out natZeroName=SOME n_zeroRaw /\
   Env_find out natSuccName=SOME n_succRaw`,
  REWRITE_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_INSTALLED_EXACT] THEN
  MESON_TAC[N_INSTALLED_LOOKUPS]);;
let SOURCE_BASIS_NEW_FORMER_SCOPE = prove
 (`!kind env out n cv caps.
   source_checkBasis env kind=INR out /\ Env_find out n=SOME(CIIndAll cv caps) /\
   MEM(CIIndAll cv caps)(source_basisDeclarations kind) ==>
   (kind=BasisEq /\ n=eqName) \/
   ((caps_all caps=[] \/ caps_all caps=[n]) /\ ?cs. source_targetCtorsOf out n=SOME(0,cs))`,
  MATCH_MP_TAC basis_kind_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BASIS_DECLARATIONS;MEM;eqCI;e_reflRaw;e_recRaw;n_natRaw;n_zeroRaw;n_succRaw;n_recRaw;
   emptyCI;falseCI;z_emptyRec;z_falseRec;z_recRaw;q_raw;q_mkRaw;q_liftRaw;q_indRaw;q_soundRaw;
   distinctness "constant_info";injectivity "constant_info"] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`out:kenv`;`n:kname`;`CIIndAll cv caps`]SOURCE_LOOKUP_NAME) THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;cv_name] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[SYM th]) THEN SUBST1_TAC(SYM th)) THEN
  ASM_REWRITE_TAC[cv_name;caps_all;distinctness "basis_kind"] THENL
   [EXISTS_TAC `[(toConstantVal n_zeroRaw,0);(toConstantVal n_succRaw,1)]` THEN
    MATCH_MP_TAC SOURCE_NATIVE_NAT_CONTAINER THEN MATCH_MP_TAC SOURCE_NATIVE_BASIS_NAT_LOOKUPS THEN
    EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `[]:(constant_val#num)list` THEN MATCH_MP_TAC SOURCE_NATIVE_EMPTY_CONTAINER THEN ASM_REWRITE_TAC[emptyCI];
    EXISTS_TAC `[]:(constant_val#num)list` THEN MATCH_MP_TAC SOURCE_NATIVE_FALSE_CONTAINER THEN ASM_REWRITE_TAC[falseCI];
    EXISTS_TAC `[]:(constant_val#num)list` THEN MATCH_MP_TAC SOURCE_NATIVE_QUOT_CONTAINER THEN ASM_REWRITE_TAC[q_raw]]);;
let SOURCE_BASIS_EXPANSION_SCOPE = prove
 (`!kind env out blocks nextblocks.
   source_posExpansionScope env blocks [] /\ source_checkBasis env kind=INR out /\
   (!D. MEM D blocks ==> MEM D nextblocks) /\
   (kind=BasisEq ==> ?D m. MEM D nextblocks /\ source_nthOption(source_lfpNames D)m=SOME eqName) ==>
   source_posExpansionScope out nextblocks []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_EXPANSION_SCOPE;MEM] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM(CIIndAll cv caps)(source_basisDeclarations kind) \/ Env_find env n=SOME(CIIndAll cv caps)`
    DISJ_CASES_TAC THENL
   [MP_TAC(SPECL[`source_basisDeclarations kind`;`env:kenv`;`n:kname`;`CIIndAll cv caps`]
      SOURCE_BASIS_LOOKUP) THEN
    UNDISCH_TAC `source_checkBasis env kind=INR out` THEN
    REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN STRIP_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`kind:basis_kind`;`env:kenv`;`out:kenv`;`n:kname`;`cv:constant_val`;`caps:ind_caps`]
      SOURCE_BASIS_NEW_FORMER_SCOPE) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(SPECL[`n:kname`;`cv:constant_val`;`caps:ind_caps`]
      (REWRITE_RULE[SOURCE_POS_EXPANSION_SCOPE](ASSUME `source_posExpansionScope env blocks []`))) THEN
    ASM_REWRITE_TAC[MEM] THEN
    SUBGOAL_THEN `source_targetCtorsOf out n=source_targetCtorsOf env n` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_BASIS_OLD_CONTAINER_LOOKUP THEN
      MAP_EVERY EXISTS_TAC[`kind:basis_kind`;`cv:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]);;
let source_basis_container_scope_theorems=[
 "SOURCE_NATIVE_BASIS_NAT_LOOKUPS",SOURCE_NATIVE_BASIS_NAT_LOOKUPS;
 "SOURCE_BASIS_NEW_FORMER_SCOPE",SOURCE_BASIS_NEW_FORMER_SCOPE;
 "SOURCE_BASIS_EXPANSION_SCOPE",SOURCE_BASIS_EXPANSION_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BASIS CONTAINER SCOPE VERIFIED] %s\n%!" name)source_basis_container_scope_theorems;;
