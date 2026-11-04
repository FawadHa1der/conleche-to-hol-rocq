(* Exact projection-comparison fallback and bounded lazy projection loop. *)
open Con_leche;;
open Source_claims;;
open Source_defeq;;
open Source_lambda;;
open Source_projection;;
open Source_defeq_body;;
open Source_delta_sound;;
let SOURCE_PROJ_FALLBACK_SOUND = prove
 (`!S cval mode r env phi d sn i a b.
    SetTheory S /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_reduceProjCore mode r env d sn i x=INR (SOME y) ==> source_redClaim S cval env phi d (EProj sn i x) y) /\
    source_bind (source_reduceProjCore mode r env d sn i a) (\x. match x with
      SOME x -> source_bind (source_reduceProjCore mode r env d sn i b) (\y.
        match y with SOME y -> source_call_defeq r env d x y | NONE -> source_call_defeq r env d a b)
      | NONE -> source_call_defeq r env d a b)=INR T ==>
    source_defeqClaim S cval env phi d (EProj sn i a) (EProj sn i b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `x:kexpr option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `a2:kexpr` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_BIND_SUCCESS]) THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_PROJECTION THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y:kexpr option` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `y:kexpr option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `b2:kexpr` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_PROJECTION THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDL THEN EXISTS_TAC `a2:kexpr` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDR THEN EXISTS_TAC `b2:kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_LAZY_PROJ_LOOP_SOUND = prove
 (`!n S cval mode r env phi d sn i a b.
    SetTheory S /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_reduceProjCore mode r env d sn i x=INR (SOME y) ==> source_redClaim S cval env phi d (EProj sn i x) y) /\
    (!x y q. source_lazyDeltaStep mode r env d x y=INR q ==> source_deltaStepSem S cval env phi d x y q) /\
    source_lazyDeltaProjReduction mode r env d sn i n a b=INR T ==>
    source_defeqClaim S cval env phi d (EProj sn i a) (EProj sn i b)`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LAZY_DELTA_PROJ_REDUCTION; SOURCE_FAIL; distinctness "sum"]; ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LAZY_DELTA_PROJ_REDUCTION; SOURCE_FAIL; distinctness "sum"; SOURCE_BIND_SUCCESS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_deltaStepSem S cval env phi d a b x` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `x:source_delta_step` (cases "source_delta_step")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `a2:kexpr` (X_CHOOSE_THEN `b2:kexpr` SUBST_ALL_TAC))
   (DISJ_CASES_THEN2 SUBST_ALL_TAC (DISJ_CASES_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_DELTA_STEP_SEM]) THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_REDL THEN EXISTS_TAC `EProj sn i a2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RED_PROJECTION THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_DEFEQ_REDR THEN EXISTS_TAC `EProj sn i b2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RED_PROJECTION THEN ASM_MESON_TAC[]; MATCH_MP_TAC ih THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[SOURCE_DELTA_STEP_SEM]];
    MATCH_MP_TAC SOURCE_DEFEQ_PROJECTION THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_PROJ_FALLBACK_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_PROJ_FALLBACK_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]]));;
let SOURCE_PROJ_PAIR_SUCCESS = prove
 (`!mode r env d a b. source_defeqProjPair mode r env d a b=INR T ==>
    ?sn i x y. a=EProj sn i x /\ b=EProj sn i y /\
      source_lazyDeltaProjReduction mode r env d sn i source_defeqLoopFuel x y=INR T`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `a:kexpr` (cases "kexpr")) THEN
  STRUCT_CASES_TAC(ISPEC `b:kexpr` (cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEFEQ_PROJ_PAIR; injectivity "sum"] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_PROJ_PAIR_SOUND = prove
 (`!S cval mode r env phi d a b.
    SetTheory S /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!sn i x y. source_reduceProjCore mode r env d sn i x=INR (SOME y) ==> source_redClaim S cval env phi d (EProj sn i x) y) /\
    (!x y q. source_lazyDeltaStep mode r env d x y=INR q ==> source_deltaStepSem S cval env phi d x y q) /\
    source_defeqProjPair mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`r:source_calls`;`env:kenv`;`d:num`;`a:kexpr`;`b:kexpr`] SOURCE_PROJ_PAIR_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `sn:kname` (X_CHOOSE_THEN `i:num`
    (X_CHOOSE_THEN `x:kexpr` (X_CHOOSE_THEN `y:kexpr` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_LAZY_PROJ_LOOP_SOUND THEN
  MAP_EVERY EXISTS_TAC [`source_defeqLoopFuel`;`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]);;
let source_lazy_projection_sound_theorems = [
 "SOURCE_PROJ_FALLBACK_SOUND",SOURCE_PROJ_FALLBACK_SOUND;
 "SOURCE_LAZY_PROJ_LOOP_SOUND",SOURCE_LAZY_PROJ_LOOP_SOUND;
 "SOURCE_PROJ_PAIR_SUCCESS",SOURCE_PROJ_PAIR_SUCCESS;
 "SOURCE_PROJ_PAIR_SOUND",SOURCE_PROJ_PAIR_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE LAZY PROJECTION SOUND VERIFIED] %s\n%!" name) source_lazy_projection_sound_theorems;;
