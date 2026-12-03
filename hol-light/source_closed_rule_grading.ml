(* Runtime level substitution preserves a checked closed rule's grading;
   its actual fitted argument slots establish the returned application. *)
open Con_leche;;
open Source_closed_rule_application;;
let SOURCE_CLOSED_RULE_GRADED_APPLICATION = prove
 (`!S cval env phi rho ks us rhs d args.
   source_closedWithParams ks rhs /\ LENGTH us=LENGTH ks /\
   (!base. GradedDenoted S cval env(source_readAt 0 rhs)(Level_substFn phi ks us)base) /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args /\
   spine_slots S(interp S cval env(source_readAt 0 rhs)(Level_substFn phi ks us)(\i. st_empty S))
    (MAP(\a. interp S cval env(source_readAt d a)phi rho)args) ==>
   GradedDenoted S cval env(source_readAt d(mkAppN(source_instantiateLevels ks us rhs)args))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(rhs:kexpr)=0 /\ source_exprParams ks rhs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt 0 rhs=rhs` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS];ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt d(source_instantiateLevels ks us rhs)=source_instantiateLevels ks us rhs`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS;SOURCE_LEVELS_RANGE];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d(source_instantiateLevels ks us rhs))phi rho`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SOURCE_GRADED_LEVELS] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d(source_instantiateLevels ks us rhs))phi rho=
    interp S cval env(source_readAt 0 rhs)(Level_substFn phi ks us)(\i. st_empty S)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
      `ks:kname list`;`us:klevel list`;`rhs:kexpr`;`d:num`;`[]:kexpr list`]SOURCE_CLOSED_RULE_APPLICATION) THEN
    ASM_REWRITE_TAC[mkAppN;MAP;spine_apps];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_MKAPPN] THEN MATCH_MP_TAC GRADED_SPINE_OF_SLOTS THEN
  ASM_REWRITE_TAC[ALL_MAP;GSYM MAP_o;o_DEF] THEN
  ASM_MESON_TAC[]);;
let source_closed_rule_grading_theorems=["SOURCE_CLOSED_RULE_GRADED_APPLICATION",SOURCE_CLOSED_RULE_GRADED_APPLICATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLOSED RULE GRADING VERIFIED] %s\n%!" name)source_closed_rule_grading_theorems;;
