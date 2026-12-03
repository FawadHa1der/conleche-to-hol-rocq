(* Restrict only the interpretation of a declared context. The value
   assignment, including every candidate carrier and index pack, is fixed. *)
open Con_leche;;
open Spine_model;;
open Source_level_support;;
let SOURCE_GSAT_INSTANTIATE_LEVELS = prove
 (`!Gamma S cval env phi ks us rho.
   GSat S cval env(MAP(instL ks us)Gamma)phi rho <=>
   GSat S cval env Gamma(Level_substFn phi ks us)rho`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;GSat;GRADED_INSTL;INTERP_INSTL]);;
let SOURCE_GSAT_DECLARED_LEVELS = prove
 (`!Gamma S cval env phi ks rho. ALL(source_exprParams ks)Gamma ==>
   (GSat S cval env Gamma phi rho <=>
    GSat S cval env Gamma(Level_substFn phi ks(MAP LParam ks))rho)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `MAP(instL ks(MAP LParam ks))Gamma=Gamma` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(source_exprParams ks)Gamma` THEN
    SPEC_TAC(`Gamma:kexpr list`,`Gamma:kexpr list`) THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[MAP;ALL] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_EXPR_IDENTITY];ALL_TAC] THEN
  MP_TAC(SPECL[`Gamma:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`ks:kname list`;`MAP LParam ks`;`rho:num->V`]SOURCE_GSAT_INSTANTIATE_LEVELS) THEN
  ASM_REWRITE_TAC[]);;
let source_context_declared_levels_theorems=[
 "SOURCE_GSAT_INSTANTIATE_LEVELS",SOURCE_GSAT_INSTANTIATE_LEVELS;
 "SOURCE_GSAT_DECLARED_LEVELS",SOURCE_GSAT_DECLARED_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTEXT DECLARED LEVELS VERIFIED] %s\n%!" name)source_context_declared_levels_theorems;;
