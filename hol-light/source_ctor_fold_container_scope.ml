(* The literal constructor insertion fold preserves native-safe expansion
   scope when its checked return targets are represented by stored data. *)
open Con_leche;;
open Source_ctor_container_scope;;
open Source_ctor_model_fold;;
open Source_block_metadata;;
open Source_former_fold;;
open Source_ctor_checked_signatures;;
let SOURCE_CTORS_EXPANSION_SCOPE = prove
 (`!cs np env blocks.
   source_posExpansionScope env blocks [] /\ source_formersFresh env(MAP FST cs) /\
   ALL(\c. !n. ~(source_nestCtorEntry n(CICtor(FST c)np(SND c))=NONE) ==>
    ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n)cs ==>
   source_posExpansionScope(source_consSumCtors np cs env)blocks []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CONS_SUM_CTORS;ALL;MAP] THENL
   [MESON_TAC[];ALL_TAC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_COVERED_TARGET_EXPANSION_SCOPE THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"] THEN
    MP_TAC(SPECL[`env:kenv`;`h:constant_val#num`;`t:(constant_val#num)list`;`np:num`]
      SOURCE_CTORS_FRESH_STEP) THEN ASM_REWRITE_TAC[MAP] THEN MESON_TAC[];
    MP_TAC(SPECL[`env:kenv`;`h:constant_val#num`;`t:(constant_val#num)list`;`np:num`]
      SOURCE_CTORS_FRESH_STEP) THEN ASM_REWRITE_TAC[MAP] THEN MESON_TAC[]]);;
let SOURCE_BLOCK_CTORS_EXPANSION_SCOPE = prove
 (`!css np env blocks.
   source_posExpansionScope env blocks [] /\ source_formersFresh env(MAP FST(source_flat css)) /\
   ALL(ALL(\c. !n. ~(source_nestCtorEntry n(CICtor(FST c)np(SND c))=NONE) ==>
    ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n))css ==>
   source_posExpansionScope(source_consBlockCtors np css env)blocks []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT] THEN
  MATCH_MP_TAC SOURCE_CTORS_EXPANSION_SCOPE THEN ASM_REWRITE_TAC[SOURCE_FLAT_ALL]);;
let source_ctor_fold_container_scope_theorems=[
 "SOURCE_CTORS_EXPANSION_SCOPE",SOURCE_CTORS_EXPANSION_SCOPE;
 "SOURCE_BLOCK_CTORS_EXPANSION_SCOPE",SOURCE_BLOCK_CTORS_EXPANSION_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR FOLD CONTAINER SCOPE VERIFIED] %s\n%!" name)source_ctor_fold_container_scope_theorems;;
