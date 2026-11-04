(* All full source inference branches, with the installed projection-table
   contract explicit until its environment-preservation proof is connected. *)
open Con_leche;;
open Source_syntax;;
open Source_claims;;
open Source_constants;;
open Source_inference;;
open Source_lambda;;
open Source_full;;
open Source_literal_sound;;
open Source_prop_execution;;
let SOURCE_GUARD_SUCCESS = prove
 (`!p kind site x. source_guard p kind site = INR x <=> p /\ x=T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GUARD] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FAIL; injectivity "sum"; distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_INFER_APP_SUCCESS = prove
 (`!r env d f a out. source_inferFullBody r env d (EApp f a) = INR out ==>
    ?tf A B ta. source_call_infer r env d f = INR tf /\ source_call_whnf r env d tf = INR (EForall A B) /\
      source_call_infer r env d a = INR ta /\ source_defeqArg r env d a ta A = INR T /\ out=source_inst1 a 0 B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `tf:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `tfw:kexpr` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM MP_TAC THEN MP_TAC(ISPEC `tfw:kexpr` (cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; SOURCE_GUARD_SUCCESS; SOURCE_FAIL; injectivity "sum"; distinctness "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_INFER_CONST_SUCCESS = prove
 (`!r env d c us out. source_inferFullBody r env d (EConst c us) = INR out ==>
    ?ci. Env_find env c=SOME ci /\ LENGTH us=LENGTH (cv_lparams (toConstantVal ci)) /\
      out=source_instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY] THEN
  MP_TAC(ISPEC `Env_find env c` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SUCCESS; SOURCE_GUARD_SUCCESS; SOURCE_UNKNOWN_CONST; SOURCE_FAIL;
    injectivity "sum"; distinctness "sum"] THEN TRY(COND_CASES_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_FAIL; distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_INFER_ARGUMENT_SOUND = prove
 (`!S cval r env phi d a ta A.
    (!x y. source_call_defeq r env d x y = INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_call_defeqe r env d x y = INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_defeqArg r env d a ta A = INR T ==> source_defeqClaim S cval env phi d ta A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_ARG] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_INFER_CONST_SOUND = prove
 (`!S cval r env phi d c us out. GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci))) /\
    source_inferFullBody r env d (EConst c us)=INR out ==> source_fullClaim S cval env phi d (EConst c us) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`; `env:kenv`; `d:num`; `c:kname`; `us:klevel list`; `out:kexpr`] SOURCE_INFER_CONST_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ci:constant_info` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_CONSTANT_INFER THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_INFER_APP_SOUND = prove
 (`!S cval r env phi d f a out. SetTheory S /\
    (!e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!e ty. source_call_whnf r env d e=INR ty ==> source_redClaim S cval env phi d e ty) /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!x y. source_call_defeqe r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_inferFullBody r env d (EApp f a)=INR out ==> source_fullClaim S cval env phi d (EApp f a) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`; `env:kenv`; `d:num`; `f:kexpr`; `a:kexpr`; `out:kexpr`] SOURCE_INFER_APP_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tf:kexpr` (X_CHOOSE_THEN `A:kexpr`
    (X_CHOOSE_THEN `B:kexpr` (X_CHOOSE_THEN `ta:kexpr` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FULL_APPLICATION THEN MAP_EVERY EXISTS_TAC [`tf:kexpr`; `A:kexpr`; `ta:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_INFER_ARGUMENT_SOUND THEN MAP_EVERY EXISTS_TAC [`r:source_calls`; `a:kexpr`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_INFER_LAM_SUCCESS = prove
 (`!r env d A b out. source_inferFullBody r env d (ELam A b)=INR out ==>
    ?s u bt. source_call_infer r env d A=INR s /\ source_ensureSort r env d s=INR u /\
      source_call_infer r env (SUC d) (source_inst1 (EFVar d A) 0 b)=INR bt /\ out=EForall A (source_abstract1 d 0 bt)`,
  REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_INFER_PI_SUCCESS = prove
 (`!r env d A b out. source_inferFullBody r env d (EForall A b)=INR out ==>
    ?s u t v. source_call_infer r env d A=INR s /\ source_ensureSort r env d s=INR u /\
      source_call_infer r env (SUC d) (source_inst1 (EFVar d A) 0 b)=INR t /\
      source_ensureSort r env (SUC d) t=INR v /\ out=ESort (LIMax u v)`,
  REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_INFER_LET_SUCCESS = prove
 (`!r env d A v b out. source_inferFullBody r env d (ELet A v b)=INR out ==>
    ?s u tv. source_call_infer r env d A=INR s /\ source_ensureSort r env d s=INR u /\
      source_call_infer r env d v=INR tv /\ source_call_defeq r env d tv A=INR T /\
      source_call_infer r env d (source_inst1 v 0 b)=INR out`,
  REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; SOURCE_BIND_SUCCESS; SOURCE_GUARD_SUCCESS; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_INFER_LAM_SOUND = prove
 (`!S cval r env phi d A b out. SetTheory S /\
    (!d e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!d e ty. source_call_whnf r env d e=INR ty ==> source_redClaim S cval env phi d e ty) /\
    source_inferFullBody r env d (ELam A b)=INR out ==> source_fullClaim S cval env phi d (ELam A b) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`; `env:kenv`; `d:num`; `A:kexpr`; `b:kexpr`; `out:kexpr`] SOURCE_INFER_LAM_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:kexpr` (X_CHOOSE_THEN `u:klevel` (X_CHOOSE_THEN `bt:kexpr` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FULL_LAMBDA THEN MAP_EVERY EXISTS_TAC [`s:kexpr`; `u:klevel`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[SOURCE_ENSURE_SORT_SUCCESS]);;
let SOURCE_INFER_PI_SOUND = prove
 (`!S cval r env phi d A b out. SetTheory S /\
    (!d e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!d e ty. source_call_whnf r env d e=INR ty ==> source_redClaim S cval env phi d e ty) /\
    source_inferFullBody r env d (EForall A b)=INR out ==> source_fullClaim S cval env phi d (EForall A b) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`; `env:kenv`; `d:num`; `A:kexpr`; `b:kexpr`; `out:kexpr`] SOURCE_INFER_PI_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:kexpr` (X_CHOOSE_THEN `u:klevel`
    (X_CHOOSE_THEN `t:kexpr` (X_CHOOSE_THEN `v:klevel` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FULL_PI THEN MAP_EVERY EXISTS_TAC [`s:kexpr`; `t:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[SOURCE_ENSURE_SORT_SUCCESS]);;
let SOURCE_INFER_LET_SOUND = prove
 (`!S cval r env phi d A v b out.
    (!d e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
    source_inferFullBody r env d (ELet A v b)=INR out ==> source_fullClaim S cval env phi d (ELet A v b) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`; `env:kenv`; `d:num`; `A:kexpr`; `v:kexpr`; `b:kexpr`; `out:kexpr`] SOURCE_INFER_LET_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:kexpr` (X_CHOOSE_THEN `u:klevel` (X_CHOOSE_THEN `tv:kexpr` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC SOURCE_FULL_LET THEN EXISTS_TAC `tv:kexpr` THEN CONJ_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_INFER_LITERAL_SOUND = prove
 (`!l S cval r env phi d out. SetTheory S /\ GradedEnvModel S env cval /\
    source_inferFullBody r env d (ELit l)=INR out ==> source_fullClaim S cval env phi d (ELit l) out`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `l:kliteral` (cases "kliteral")) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FAIL; injectivity "sum"; distinctness "sum"] THEN
  ASM_MESON_TAC[SOURCE_NAT_FULL_CLAIM; SOURCE_STR_FULL_CLAIM]);;
let SOURCE_INFER_FULL_BODY_SOUND = prove
 (`!e S cval r env phi d out. SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci))) /\
    (!d a ty. source_call_infer r env d a=INR ty ==> source_fullClaim S cval env phi d a ty) /\
    (!d a b. source_call_whnf r env d a=INR b ==> source_redClaim S cval env phi d a b) /\
    (!d a b. source_call_defeq r env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
    (!d a b. source_call_defeqe r env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
    (!d sn i sub ty ty' T. source_inferProjection env sn i sub ty'=INR T /\
      source_fullClaim S cval env phi d sub ty /\ source_redClaim S cval env phi d ty ty' ==>
      source_fullClaim S cval env phi d (EProj sn i sub) T) /\
    source_inferFullBody r env d e=INR out ==> source_fullClaim S cval env phi d e out`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; SOURCE_FAIL; distinctness "sum"];
    REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[SOURCE_FAIL; injectivity "sum"; distinctness "sum"] THEN MESON_TAC[SOURCE_FULL_FVAR];
    REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; injectivity "sum"] THEN MESON_TAC[SOURCE_FULL_SORT];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_INFER_CONST_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_INFER_APP_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_INFER_LAM_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_INFER_PI_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_INFER_LET_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_INFER_LITERAL_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]);;
let source_infer_full_sound_theorems = [
 "SOURCE_GUARD_SUCCESS",SOURCE_GUARD_SUCCESS;
 "SOURCE_INFER_APP_SUCCESS",SOURCE_INFER_APP_SUCCESS;
 "SOURCE_INFER_CONST_SUCCESS",SOURCE_INFER_CONST_SUCCESS;
 "SOURCE_INFER_ARGUMENT_SOUND",SOURCE_INFER_ARGUMENT_SOUND;
 "SOURCE_INFER_CONST_SOUND",SOURCE_INFER_CONST_SOUND;
 "SOURCE_INFER_APP_SOUND",SOURCE_INFER_APP_SOUND;
 "SOURCE_INFER_LAM_SUCCESS",SOURCE_INFER_LAM_SUCCESS;
 "SOURCE_INFER_PI_SUCCESS",SOURCE_INFER_PI_SUCCESS;
 "SOURCE_INFER_LET_SUCCESS",SOURCE_INFER_LET_SUCCESS;
 "SOURCE_INFER_LAM_SOUND",SOURCE_INFER_LAM_SOUND;
 "SOURCE_INFER_PI_SOUND",SOURCE_INFER_PI_SOUND;
 "SOURCE_INFER_LET_SOUND",SOURCE_INFER_LET_SOUND;
 "SOURCE_INFER_LITERAL_SOUND",SOURCE_INFER_LITERAL_SOUND;
 "SOURCE_INFER_FULL_BODY_SOUND",SOURCE_INFER_FULL_BODY_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE INFER FULL SOUND VERIFIED] %s\n%!" name) source_infer_full_sound_theorems;;
