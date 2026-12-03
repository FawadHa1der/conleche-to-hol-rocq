(* Only the universe names occurring in the actual call expressions affect
   predecessor membership. The ambient elimination level remains independent. *)
open Con_leche;;
open Source_level_support;;
open Source_hole_spines;;
open Source_generated_call_data;;
let SOURCE_SPINE_FIT_LEVEL_AGREEMENT = prove
 (`!fs ks S cval env phi psi rho xs.
   ALL(source_exprParams ks)fs /\ (!n. MEM n ks ==> phi n=psi n) ==>
   (source_spineFit S cval env phi rho fs xs <=> source_spineFit S cval env psi rho fs xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_SPINE_FIT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_SIMP_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_INTERP_PARAM_SUPPORT]);;
let SOURCE_CALL_TARGET_LEVEL_AGREEMENT = prove
 (`!ks S cval env phi psi tup rho q prefix fields args.
   ALL(source_exprParams ks)(FST(SND(SND(q:num#kexpr list#kexpr list#kexpr)))) /\
   source_exprParams ks(SND(SND(SND q))) /\ (!n. MEM n ks ==> phi n=psi n) ==>
   source_callTarget S cval env phi tup rho q prefix fields args=
   source_callTarget S cval env psi tup rho q prefix fields args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CALL_TARGET] THEN
  SUBGOAL_THEN
   `MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))
     (FST(SND(SND(q:num#kexpr list#kexpr list#kexpr))))=
    MAP(\e. interp S cval env e psi(source_callValuation rho prefix fields args))
     (FST(SND(SND(q:num#kexpr list#kexpr list#kexpr))))` SUBST1_TAC THENL
   [MATCH_MP_TAC MAP_EQ THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC SOURCE_INTERP_PARAM_SUPPORT THEN EXISTS_TAC `ks:kname list` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ALL_MEM];FIRST_ASSUM ACCEPT_TAC];
    AP_TERM_TAC THEN MATCH_MP_TAC SOURCE_INTERP_PARAM_SUPPORT THEN EXISTS_TAC `ks:kname list` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_GENERATED_CALL_LEVEL_AGREEMENT = prove
 (`!ks S cval env phi psi tup rho ihd prefix c j fields target.
   ALL(\q:num#kexpr list#kexpr list#kexpr.
    ALL(source_exprParams ks)(FST(SND q)) /\
    ALL(source_exprParams ks)(FST(SND(SND q))) /\ source_exprParams ks(SND(SND(SND q))))(ihd c j) /\
   (!n. MEM n ks ==> phi n=psi n) ==>
   (source_generatedCall S cval env phi tup rho ihd prefix c j fields target <=>
    source_generatedCall S cval env psi tup rho ihd prefix c j fields target)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q:num#kexpr list#kexpr list#kexpr. MEM q(ihd c j) ==> !args:V list.
   (source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args <=>
    source_spineFit S cval env psi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args) /\
   source_callTarget S cval env phi tup rho q prefix fields args=
    source_callTarget S cval env psi tup rho q prefix fields args` ASSUME_TAC THENL
   [X_GEN_TAC `q:num#kexpr list#kexpr list#kexpr` THEN DISCH_TAC THEN X_GEN_TAC `args:V list` THEN
    SUBGOAL_THEN `ALL(source_exprParams ks)(FST(SND(q:num#kexpr list#kexpr list#kexpr))) /\
     ALL(source_exprParams ks)(FST(SND(SND q))) /\ source_exprParams ks(SND(SND(SND q)))`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_SPINE_FIT_LEVEL_AGREEMENT THEN EXISTS_TAC `ks:kname list`;
      MATCH_MP_TAC SOURCE_CALL_TARGET_LEVEL_AGREEMENT THEN EXISTS_TAC `ks:kname list`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SOURCE_GENERATED_CALL] THEN ASM_MESON_TAC[]]);;
let source_generated_call_level_transport_theorems=[
 "SOURCE_SPINE_FIT_LEVEL_AGREEMENT",SOURCE_SPINE_FIT_LEVEL_AGREEMENT;
 "SOURCE_CALL_TARGET_LEVEL_AGREEMENT",SOURCE_CALL_TARGET_LEVEL_AGREEMENT;
 "SOURCE_GENERATED_CALL_LEVEL_AGREEMENT",SOURCE_GENERATED_CALL_LEVEL_AGREEMENT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CALL LEVEL TRANSPORT VERIFIED] %s\n%!" name)source_generated_call_level_transport_theorems;;
