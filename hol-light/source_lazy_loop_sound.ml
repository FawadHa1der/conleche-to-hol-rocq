(* The bounded lazy comparison loop preserves pending expressions and only
   reports positive verdicts under the corresponding semantic equality. *)
open Con_leche;;
open Source_claims;;
open Source_defeq;;
open Source_lambda;;
open Source_defeq_body;;
open Source_delta_sound;;
let SOURCE_GUARDED_NATIVE_SUCCESS = prove
 (`!test r env d e out.
    (if test then source_reduceNat r env d e else INR NONE)=INR (SOME out) ==>
    source_reduceNat r env d e=INR (SOME out)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"; distinctness "option"]);;
let SOURCE_LAZY_VERDICT_EQUALITY = prove
 (`!S cval env phi d a b v.
    (v ==> source_defeqClaim S cval env phi d a b) ==>
    source_lazyResultSem S cval env phi d a b (SourceLazyVerdict v)`,
  REWRITE_TAC[SOURCE_LAZY_RESULT_SEM]);;
let SOURCE_LAZY_NATIVE_LEFT = prove
 (`!S cval r env phi d a b test res.
    (!x y. source_reduceNat r env d x=INR (SOME y) ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (?mid v. (if test then source_reduceNat r env d a else INR NONE)=INR (SOME mid) /\
       source_call_defeq r env d mid b=INR v /\ res=SourceLazyVerdict v) ==>
    source_lazyResultSem S cval env phi d a b res`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_LAZY_RESULT_SEM] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDL THEN EXISTS_TAC `mid:kexpr` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_GUARDED_NATIVE_SUCCESS]; ASM_MESON_TAC[]]);;
let SOURCE_LAZY_NATIVE_RIGHT = prove
 (`!S cval r env phi d a b test res.
    (!x y. source_reduceNat r env d x=INR (SOME y) ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (?mid v. (if test then source_reduceNat r env d b else INR NONE)=INR (SOME mid) /\
       source_call_defeq r env d a mid=INR v /\ res=SourceLazyVerdict v) ==>
    source_lazyResultSem S cval env phi d a b res`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_LAZY_RESULT_SEM] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_DEFEQ_REDR THEN EXISTS_TAC `mid:kexpr` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_GUARDED_NATIVE_SUCCESS]; ASM_MESON_TAC[]]);;
let SOURCE_LAZY_LOOP_SUCCESS = prove
 (`!mode r env d n a b res.
    source_lazyDeltaReduction mode r env d (SUC n) a b=INR res ==>
    (?v. source_defeqOffset r env d a b=INR (SOME v) /\ res=SourceLazyVerdict v) \/
    (?mid v. (if source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0) then source_reduceNat r env d a else INR NONE)=INR (SOME mid) /\
      source_call_defeq r env d mid b=INR v /\ res=SourceLazyVerdict v) \/
    (?mid v. (if source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0) then source_reduceNat r env d b else INR NONE)=INR (SOME mid) /\
      source_call_defeq r env d a mid=INR v /\ res=SourceLazyVerdict v) \/
    (?q. source_lazyDeltaStep mode r env d a b=INR q /\
      (match q with SourceDeltaCont a' b' -> source_lazyDeltaReduction mode r env d n a' b'
       | SourceDeltaEq -> INR (SourceLazyVerdict T) | SourceDeltaDiff -> INR (SourceLazyVerdict F)
       | SourceDeltaUnknown -> INR (SourceLazyStuck a b))=INR res)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LAZY_DELTA_REDUCTION; SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `off:bool option` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `off:bool option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `v:bool` SUBST_ALL_TAC)) THENL
   [ALL_TAC; RULE_ASSUM_TAC(REWRITE_RULE[injectivity "sum"]) THEN ASM_MESON_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_BIND_SUCCESS]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `an:kexpr option` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `an:kexpr option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `mid:kexpr` SUBST_ALL_TAC)) THENL
   [ALL_TAC; RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_BIND_SUCCESS; injectivity "sum"]) THEN ASM_MESON_TAC[]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_BIND_SUCCESS]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `bn:kexpr option` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `bn:kexpr option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `mid:kexpr` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_BIND_SUCCESS; injectivity "sum"]) THEN ASM_MESON_TAC[]);;
let SOURCE_LAZY_LOOP_SOUND = prove
 (`!n S cval mode r env phi d a b res.
    (!x y. source_defeqOffset r env d x y=INR (SOME T) ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_reduceNat r env d x=INR (SOME y) ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y q. source_lazyDeltaStep mode r env d x y=INR q ==> source_deltaStepSem S cval env phi d x y q) /\
    source_lazyDeltaReduction mode r env d n a b=INR res ==>
    source_lazyResultSem S cval env phi d a b res`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LAZY_DELTA_REDUCTION; SOURCE_FAIL; distinctness "sum"]; ALL_TAC] THEN
  POP_ASSUM(fun ih -> REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`mode:source_mode`;`r:source_calls`;`env:kenv`;`d:num`;`n:num`;`a:kexpr`;`b:kexpr`;`res:source_lazy_result`] SOURCE_LAZY_LOOP_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `v:bool` STRIP_ASSUME_TAC) ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[SOURCE_LAZY_RESULT_SEM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_LAZY_NATIVE_LEFT THEN
    MAP_EVERY EXISTS_TAC [`r:source_calls`;`source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:source_delta_step` STRIP_ASSUME_TAC)) THENL
   [MATCH_MP_TAC SOURCE_LAZY_NATIVE_RIGHT THEN
    MAP_EVERY EXISTS_TAC [`r:source_calls`;`source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0)`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_deltaStepSem S cval env phi d a b q` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `q:source_delta_step` (cases "source_delta_step")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `a2:kexpr` (X_CHOOSE_THEN `b2:kexpr` SUBST_ALL_TAC))
   (DISJ_CASES_THEN2 SUBST_ALL_TAC (DISJ_CASES_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_DELTA_STEP_SEM; injectivity "sum"]) THENL
   [MATCH_MP_TAC SOURCE_LAZY_RESULT_REDL THEN EXISTS_TAC `a2:kexpr` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_LAZY_RESULT_REDR THEN EXISTS_TAC `b2:kexpr` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; MATCH_MP_TAC ih THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[SOURCE_DELTA_STEP_SEM]];
    SUBGOAL_THEN `res=SourceLazyVerdict T` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[SOURCE_LAZY_RESULT_SEM] THEN ASM_MESON_TAC[]];
    SUBGOAL_THEN `res=SourceLazyVerdict F` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[SOURCE_LAZY_RESULT_SEM]];
    SUBGOAL_THEN `res=SourceLazyStuck a b` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[SOURCE_LAZY_RESULT_SEM; SOURCE_RED_REFL]]]));;
let source_lazy_loop_sound_theorems = [
 "SOURCE_GUARDED_NATIVE_SUCCESS",SOURCE_GUARDED_NATIVE_SUCCESS;
 "SOURCE_LAZY_VERDICT_EQUALITY",SOURCE_LAZY_VERDICT_EQUALITY;
 "SOURCE_LAZY_NATIVE_LEFT",SOURCE_LAZY_NATIVE_LEFT;
 "SOURCE_LAZY_NATIVE_RIGHT",SOURCE_LAZY_NATIVE_RIGHT;
 "SOURCE_LAZY_LOOP_SUCCESS",SOURCE_LAZY_LOOP_SUCCESS;
 "SOURCE_LAZY_LOOP_SOUND",SOURCE_LAZY_LOOP_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE LAZY LOOP SOUND VERIFIED] %s\n%!" name) source_lazy_loop_sound_theorems;;
