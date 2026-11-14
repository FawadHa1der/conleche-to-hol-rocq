(* Exact source universe/parameter specialization of the former telescope.
   The raw telescope is interpreted at the preserving universe substitution;
   the actual parameter arguments still read at the original source valuation. *)
open Con_leche;;
open Source_container_index_instances;;
open Source_universe_telescope;;
open Source_stored_group_relation;;
let SOURCE_MK_PIS_PARAMS = prove
 (`!fs body ks. source_exprParams ks(source_mkPis fs body) <=>
   ALL(source_exprParams ks)fs /\ source_exprParams ks body`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;SOURCE_EXPR_PARAMS;ALL] THEN MESON_TAC[]);;
let SOURCE_TELE_EQ_LEVEL_SPECIALIZED = prove
 (`!args cty ps fs s ty d ks us S cval env phi rho rho' base base'.
   source_closedWithParams ks cty /\ cty=source_mkPis ps(source_mkPis fs(ESort s)) /\
   LENGTH ps=LENGTH args /\ LENGTH ks=LENGTH us /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   source_instPisWith args(source_instantiateLevels ks us cty)=SOME ty ==>
   (source_teleEq S cval env phi rho rho'(source_readCtorFields d(LENGTH fs)ty) <=>
    source_teleEq S cval env(Level_substFn phi ks us)
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)base)
     (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho')args)base')fs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_instantiateLevels ks us cty)=0 /\
    source_bvarBound(source_instantiateLevels ks us cty)=0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_INSTANTIATE_CLOSED THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_instantiateLevels ks us cty =
   source_mkPis(MAP(source_instantiateLevels ks us)ps)
    (source_mkPis(MAP(source_instantiateLevels ks us)fs)(source_instantiateLevels ks us(ESort s)))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[SOURCE_LEVELS_MK_PIS];ALL_TAC] THEN
  MP_TAC(SPECL[`args:kexpr list`;`source_instantiateLevels ks us cty`;
   `MAP(source_instantiateLevels ks us)ps`;
   `source_mkPis(MAP(source_instantiateLevels ks us)fs)(source_instantiateLevels ks us(ESort s))`;
   `MAP(source_instantiateLevels ks us)fs`;`source_instantiateLevels ks us(ESort s)`;
   `ty:kexpr`;`LENGTH(fs:kexpr list)`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `env:kenv`;`phi:kname->num`;`rho:num->V`;`rho':num->V`;`base:num->V`;`base':num->V`]
    SOURCE_TELE_EQ_SPECIALIZED_RAW_BASE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `LENGTH(args:kexpr list)=LENGTH(MAP(source_instantiateLevels ks us)ps)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[LENGTH_MAP];REWRITE_TAC[SOURCE_STRIP_MK_PIS]];
      SUBGOAL_THEN `LENGTH(fs:kexpr list)=LENGTH(MAP(source_instantiateLevels ks us)fs)` SUBST1_TAC THENL
       [REWRITE_TAC[LENGTH_MAP];REWRITE_TAC[SOURCE_STRIP_MK_PIS]]];ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ALL(source_exprParams ks)fs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS;SOURCE_MK_PIS_PARAMS];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_TELE_EQ_LEVELS]);;
let source_container_instance_telescope_theorems=[
 "SOURCE_MK_PIS_PARAMS",SOURCE_MK_PIS_PARAMS;
 "SOURCE_TELE_EQ_LEVEL_SPECIALIZED",SOURCE_TELE_EQ_LEVEL_SPECIALIZED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER INSTANCE TELESCOPE VERIFIED] %s\n%!" name)source_container_instance_telescope_theorems;;
