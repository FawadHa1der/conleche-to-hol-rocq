(* An actual root hole, after any constructor/argument prefix, is the
   candidate's own member. Its frozen fitted index spine supplies the
   exact coordinate even when its value is proof irrelevant. *)
open Con_leche;;
open Source_positivity_root_hole_values;;
open Source_positivity_hole_cases;;
open Source_candidate_hole_prefix;;
open Source_hole_leaf_descent;;
open Source_stored_hole_support;;
open Source_stored_group_coverage;;
open Set_model_access;;
let SOURCE_POS_ROOT_HOLE_DESCENT = prove
 (`!S cval env phi D ctx params X xs slot h m d candidate leaf ty indices y.
   SetTheory S /\ source_lfpTableShape D /\ source_lfpNames D=source_ctxNames ctx /\
   source_lfpWidth D=source_lfpMembers D /\ source_nestHoleAt ctx[]slot=SOME h /\
   m=source_lfpMember D(source_keyName(source_holeKey h)) /\
   d=source_hiAt ctx 0+LENGTH xs /\ candidate=source_consValues xs(source_lfpFrame S D phi params X) /\
   getAppFn leaf=EFVar slot ty /\
   indices=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi params(source_lfpIndices D m)indices /\
   st_mem S y(interp S cval env(source_readAt d leaf)phi candidate) ==>
   m<source_lfpWidth D /\
   st_mem S(source_tupW S(source_lfpIndexLevel D phi m)indices)(source_lfpIndexSpace S D phi params m) /\
   st_mem S y(st_app S(X m)(source_tupW S(source_lfpIndexLevel D phi m)indices))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`ctx:source_nest_ctx`;`params:num->V`;
   `X:num->V`;`slot:num`;`h:source_nest_hole`]SOURCE_POS_ROOT_HOLE_VALUE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `m=source_lfpMember D(source_keyName(source_holeKey h))`)] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m<source_lfpWidth D` ASSUME_TAC THENL [REWRITE_TAC[ASSUME `source_lfpWidth D=source_lfpMembers D`] THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `slot<source_hiAt ctx 0` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`slot:num`;`h:source_nest_hole`]SOURCE_NEST_HOLE_CASES) THEN
    ASM_REWRITE_TAC[LENGTH;LT];ALL_TAC] THEN
  SUBGOAL_THEN `candidate(d-1-slot)=source_lfpHole S D phi params X m` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `candidate=source_consValues xs(source_lfpFrame S D phi params X)`;
     ASSUME `d=source_hiAt ctx 0+LENGTH(xs:V list)`] THEN
    MP_TAC(ISPECL[`xs:V list`;`source_hiAt ctx 0`;`slot:num`;`source_lfpFrame S D phi params X`]SOURCE_HOLE_PREFIX_VALUE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S y(spine_apps S(source_lfpHole S D phi params X m)indices)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
     `leaf:kexpr`;`slot:num`;`ty:kexpr`;`candidate:num->V`]SOURCE_HOLE_LEAF_APPLICATION) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    REWRITE_TAC[ASSUME `candidate(d-1-slot)=source_lfpHole S D phi params X m`;
     GSYM(ASSUME `indices=MAP(\a. interp S cval env(source_readAt d a)phi candidate)(getAppArgs leaf)`)] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`D:source_lfp_datum`;`phi:kname->num`;`params:num->V`;`X:num->V`;`m:num`;
   `indices:V list`;`y:V`]SOURCE_LFP_HOLE_FITTING) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ASSUME `st_mem S y(spine_apps S(source_lfpHole S D phi params X m)indices)`;
   c_inTup;FST;SND;GSYM st_mem;GSYM st_app] THEN MESON_TAC[]);;
let source_positivity_root_hole_descent_theorems=["SOURCE_POS_ROOT_HOLE_DESCENT",SOURCE_POS_ROOT_HOLE_DESCENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ROOT HOLE DESCENT VERIFIED] %s\n%!" name)source_positivity_root_hole_descent_theorems;;
