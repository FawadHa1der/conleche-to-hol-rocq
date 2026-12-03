(* Actual former lookups are current, stored, or native nullary groups.
   The native branch retains exact source metadata and container execution. *)
open Con_leche;;
open Source_stored_lfp_state;;
open Source_target_major;;
open Source_nest_records;;
open Source_group_former_lookup;;
let SOURCE_POS_EXPANSION_SCOPE = new_definition
 `source_posExpansionScope env blocks roots <=> !n cv caps.
   Env_find env n=SOME(CIIndAll cv caps) ==>
   (MEM n roots /\ caps_all caps=roots) \/
   (?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n) \/
   ((caps_all caps=[] \/ caps_all caps=[n]) /\
    ?cs. source_targetCtorsOf env n=SOME(0,cs))`;;
let SOURCE_POS_EXPANSION_SCOPE_EMPTY = prove
 (`source_posExpansionScope Env_empty [] []`,
  REWRITE_TAC[SOURCE_POS_EXPANSION_SCOPE;ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let SOURCE_POS_EXPANSION_SCOPE_APPEND = prove
 (`!env blocks more roots. source_posExpansionScope env blocks roots ==>
   source_posExpansionScope env(APPEND blocks more)roots`,
  REWRITE_TAC[SOURCE_POS_EXPANSION_SCOPE;MEM_APPEND] THEN MESON_TAC[]);;
let SOURCE_POS_EXPANSION_ROOTS_COVERED = prove
 (`!env blocks roots. source_posExpansionScope env blocks roots /\
   (!n. MEM n roots ==> ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n) ==>
   source_posExpansionScope env blocks []`,
  REWRITE_TAC[SOURCE_POS_EXPANSION_SCOPE;MEM] THEN MESON_TAC[]);;
let SOURCE_POS_EXPANSION_POSITIVE_MEMBER = prove
 (`!env blocks roots n np cs. source_posExpansionScope env blocks roots /\
   ~MEM n roots /\ source_targetCtorsOf env n=SOME(np,cs) /\ 0<np ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cv caps. Env_find env n=SOME(CIIndAll cv caps)`
   (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [MP_TAC(SPECL[`SourceNestCtx [] [] 0 [] [] LZero(Env_find env)`;`n:kname`;`np:num`;`cs:(constant_val#num)list`]
     SOURCE_NEST_CONTAINER_FORMER_LOOKUP) THEN ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF];ALL_TAC] THEN
  MP_TAC(MP(SPECL[`n:kname`;`cv:constant_val`;`caps:ind_caps`]
   (REWRITE_RULE[SOURCE_POS_EXPANSION_SCOPE](ASSUME `source_posExpansionScope env blocks roots`)))
   (ASSUME `Env_find env n=SOME(CIIndAll cv caps)`)) THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC(DISJ_CASES_THEN2 ACCEPT_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `nativeCtors:(constant_val#num)list` ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ASSUME `source_targetCtorsOf env n=SOME(0,nativeCtors)`) THEN
  REWRITE_TAC[ASSUME `source_targetCtorsOf env n=SOME(np,cs)`;injectivity "option";PAIR_EQ] THEN
  ASM_MESON_TAC[LT_REFL]);;
let source_positivity_expansion_scope_theorems=[
 "SOURCE_POS_EXPANSION_SCOPE_EMPTY",SOURCE_POS_EXPANSION_SCOPE_EMPTY;
 "SOURCE_POS_EXPANSION_SCOPE_APPEND",SOURCE_POS_EXPANSION_SCOPE_APPEND;
 "SOURCE_POS_EXPANSION_ROOTS_COVERED",SOURCE_POS_EXPANSION_ROOTS_COVERED;
 "SOURCE_POS_EXPANSION_POSITIVE_MEMBER",SOURCE_POS_EXPANSION_POSITIVE_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EXPANSION SCOPE VERIFIED] %s\n%!" name)source_positivity_expansion_scope_theorems;;
