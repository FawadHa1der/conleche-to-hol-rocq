(* The actual state cases carry prior name support into each smaller-fuel
   call and the named-container branch. *)
open Con_leche;;
open Source_declaration_checks;;

open Source_container_walk_cases;;
open Source_resolution_syntax;;
let SOURCE_CONTAINER_NEST_POS_PRIOR_STATE_STEP = prove
 (`!P fuel r env ctx prog dep kb e st q prior.
   P st /\ source_resolutionCalls prior env r /\ source_constsResolve prior e /\
   (!prog' d kb' e' before qr. P before /\ source_constsResolve prior e' /\
     source_nestPos r env ctx fuel prog' d kb' e' before=INR qr ==> P(SND(SND qr))) /\
   (!n us args res. source_resolved prior n /\ ALL(source_constsResolve prior)args /\
     ~MEM n(source_ctxNames ctx) /\
     source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))(mkAppN(EConst n us)args) /\
     source_nestCont ctx r env(source_nestPos r env ctx fuel)prog kb n us args st=INR res ==> P(SND res)) /\
   source_nestPos r env ctx(SUC fuel)prog dep kb e st=INR q ==> P(SND(SND q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `dep:num`;`kb:num`;`e:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]SOURCE_NEST_POS_CONTAINER_STATE_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:kexpr`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `source_constsResolve prior w` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[];
    SUBGOAL_THEN `source_constsResolve prior A /\ source_constsResolve prior B` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CONSTS_RESOLVE];ALL_TAC] THEN
    SUBGOAL_THEN `source_constsResolve prior(source_inst1(EFVar dep A)0 B)` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];ASM_MESON_TAC[]];
    SUBGOAL_THEN `source_resolved prior n /\ ALL(source_constsResolve prior)(getAppArgs w)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(SPECL[`w:kexpr`;`prior:kenv`]SOURCE_RESOLVE_HEAD) THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE];
        ASM_MESON_TAC[SOURCE_RESOLVE_ARGS]];
      SUBGOAL_THEN `mkAppN(EConst n us)(getAppArgs w)=w` ASSUME_TAC THENL
       [ASM_MESON_TAC[MKAPPN_GETAPP];ASM_MESON_TAC[]]]]);;
let source_container_nested_prior_state_step_theorems=["SOURCE_CONTAINER_NEST_POS_PRIOR_STATE_STEP",SOURCE_CONTAINER_NEST_POS_PRIOR_STATE_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PRIOR STATE STEP VERIFIED] %s\n%!" name)source_container_nested_prior_state_step_theorems;;
