(* Hereditary infer-only assembly. The Pi rigidity premise is discharged by
   source_knot_shapes for the actual recursion, without a runtime check. *)
open Con_leche;;
open Source_syntax;;
open Source_claims;;
open Source_constants;;
open Source_inference;;
open Source_lambda;;
open Source_io;;
open Source_io_app;;
open Source_io_let;;
open Source_io_pi;;
open Source_literal_sound;;
open Source_prop_execution;;
open Source_infer_full_sound;;
let SOURCE_IO_VIEW_WHNF = prove
 (`!r. source_call_whnf (source_ioView r)=source_call_whnf r`,
  REWRITE_TAC[SOURCE_IO_VIEW; SOURCE_CALL_WHNF]);;
let SOURCE_IO_CONST_FULL_EQUAL = prove
 (`!r env d c us. source_inferOnlyBody (source_ioView r) env d (EConst c us) = source_inferFullBody r env d (EConst c us)`,
  REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY]);;
let SOURCE_IO_LITERAL_FULL_EQUAL = prove
 (`!r env d l. source_inferOnlyBody (source_ioView r) env d (ELit l) = source_inferFullBody r env d (ELit l)`,
  REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY]);;
let SOURCE_IO_APP_SUCCESS = prove
 (`!r env d f a out. source_inferOnlyBody (source_ioView r) env d (EApp f a) = INR out ==>
    ?tf A B. source_call_inferio r env d f = INR tf /\ source_call_whnf r env d tf = INR (EForall A B) /\ out=source_inst1 a 0 B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_BODY; SOURCE_IO_VIEW_INFER;
    SOURCE_IO_VIEW_WHNF; SOURCE_BIND_INR; SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(X_CHOOSE_THEN `tf:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `tfw:kexpr` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM MP_TAC THEN MP_TAC(ISPEC `tfw:kexpr` (cases "kexpr")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BIND_INR; SOURCE_FAIL; injectivity "sum"; distinctness "sum"] THEN ASM_MESON_TAC[]);;
let SOURCE_IO_APP_BODY_SOUND = prove
 (`!S cval r env phi d f a out. SetTheory S /\
    (!e ty. source_call_inferio r env d e=INR ty ==> source_ioClaim S cval env phi d e ty) /\
    (!e ty. source_call_whnf r env d e=INR ty ==> source_redClaim S cval env phi d e ty) /\
    (!A B ty. source_call_whnf r env d (EForall A B)=INR ty ==> ty=EForall A B) /\
    source_inferOnlyBody (source_ioView r) env d (EApp f a)=INR out ==> source_ioClaim S cval env phi d (EApp f a) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`; `env:kenv`; `d:num`; `f:kexpr`; `a:kexpr`; `out:kexpr`] SOURCE_IO_APP_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tf:kexpr` (X_CHOOSE_THEN `A:kexpr` (X_CHOOSE_THEN `B:kexpr` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_IO_APPLICATION THEN MAP_EVERY EXISTS_TAC [`tf:kexpr`; `A:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_IO_PI_BODY_SOUND = prove
 (`!S cval r env phi d A B out. SetTheory S /\
    (!d e ty. source_call_inferio r env d e=INR ty ==> source_ioClaim S cval env phi d e ty) /\
    (!d e ty. source_call_whnf r env d e=INR ty ==> source_redClaim S cval env phi d e ty) /\
    (!d A B ty. source_call_whnf r env d (EForall A B)=INR ty ==> ty=EForall A B) /\
    source_inferOnlyBody (source_ioView r) env d (EForall A B)=INR out ==> source_ioClaim S cval env phi d (EForall A B) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`; `env:kenv`; `d:num`; `A:kexpr`; `B:kexpr`; `out:kexpr`] SOURCE_IO_PI_EXECUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:kexpr` (X_CHOOSE_THEN `u:klevel`
    (X_CHOOSE_THEN `t:kexpr` (X_CHOOSE_THEN `v:klevel` STRIP_ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_IO_PI THEN MAP_EVERY EXISTS_TAC [`s:kexpr`; `t:kexpr`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_IO_PROJ_SUCCESS = prove
 (`!r env d sn i sub out. source_inferOnlyBody(source_ioView r)env d(EProj sn i sub)=INR out ==>
   ?ty ty'. source_call_inferio r env d sub=INR ty /\ source_call_whnf r env d ty=INR ty' /\
     source_inferProjection env sn i sub ty'=INR out`,
  REWRITE_TAC[SOURCE_INFER_ONLY_BODY;SOURCE_INFER_BODY;SOURCE_IO_VIEW_INFER;SOURCE_IO_VIEW_WHNF;
    SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_IO_PROJ_BODY_SOUND = prove
 (`!S cval r env phi d sn i sub out.
    (!d a ty. source_call_inferio r env d a=INR ty ==> source_ioClaim S cval env phi d a ty) /\
    (!d a b. source_call_whnf r env d a=INR b ==> source_redClaim S cval env phi d a b) /\
    (!d A B ty. source_call_whnf r env d(EForall A B)=INR ty ==> ty=EForall A B) /\
    (!d sn i sub ty ty' T. source_inferProjection env sn i sub ty'=INR T /\
      source_ioClaim S cval env phi d sub ty /\ source_redClaim S cval env phi d ty ty' /\
      (!A B. ty=EForall A B ==> ty'=ty) ==> source_ioClaim S cval env phi d(EProj sn i sub)T) /\
    source_inferOnlyBody(source_ioView r)env d(EProj sn i sub)=INR out ==>
    source_ioClaim S cval env phi d(EProj sn i sub)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`r:source_calls`;`env:kenv`;`d:num`;`sn:kname`;`i:num`;`sub:kexpr`;`out:kexpr`]SOURCE_IO_PROJ_SUCCESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `ty':kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!A B. ty=EForall A B ==> ty'=ty` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o SPECL[`d:num`;`sn:kname`;`i:num`;`sub:kexpr`;`ty:kexpr`;`ty':kexpr`;`out:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_INFER_IO_BODY_SOUND = prove
 (`!e S cval r env phi d out. SetTheory S /\ GradedEnvModel S env cval /\
    (!c ci. Env_find env c=SOME ci ==> source_closedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci))) /\
    (!d a ty. source_call_inferio r env d a=INR ty ==> source_ioClaim S cval env phi d a ty) /\
    (!d a b. source_call_whnf r env d a=INR b ==> source_redClaim S cval env phi d a b) /\
    (!d A B ty. source_call_whnf r env d (EForall A B)=INR ty ==> ty=EForall A B) /\
    (!d sn i sub ty ty' T. source_inferProjection env sn i sub ty'=INR T /\
      source_ioClaim S cval env phi d sub ty /\ source_redClaim S cval env phi d ty ty' /\
     (!A B. ty=EForall A B ==> ty'=ty) ==>
      source_ioClaim S cval env phi d (EProj sn i sub) T) /\
    source_inferOnlyBody (source_ioView r) env d e=INR out ==> source_ioClaim S cval env phi d e out`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_BODY; SOURCE_FAIL; distinctness "sum"];
    REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_BODY] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[SOURCE_FAIL; injectivity "sum"; distinctness "sum"] THEN MESON_TAC[SOURCE_FULL_IO; SOURCE_FULL_FVAR];
    REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_BODY; injectivity "sum"] THEN MESON_TAC[SOURCE_FULL_IO; SOURCE_FULL_SORT];
    REWRITE_TAC[SOURCE_IO_CONST_FULL_EQUAL] THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FULL_IO THEN
      MATCH_MP_TAC SOURCE_INFER_CONST_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_IO_APP_BODY_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_BODY_IO_LAMBDA; SOURCE_IO_VIEW_INFER; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN MESON_TAC[SOURCE_IO_LAMBDA];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_IO_PI_BODY_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_BODY_IO_LET; SOURCE_IO_VIEW_INFER] THEN MESON_TAC[SOURCE_IO_LET];
    REWRITE_TAC[SOURCE_IO_LITERAL_FULL_EQUAL] THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FULL_IO THEN
      MATCH_MP_TAC SOURCE_INFER_LITERAL_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_IO_PROJ_BODY_SOUND THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[]]);;
let source_infer_io_sound_theorems = [
 "SOURCE_IO_PROJ_SUCCESS",SOURCE_IO_PROJ_SUCCESS;
 "SOURCE_IO_PROJ_BODY_SOUND",SOURCE_IO_PROJ_BODY_SOUND;
 "SOURCE_IO_VIEW_WHNF",SOURCE_IO_VIEW_WHNF;
 "SOURCE_IO_CONST_FULL_EQUAL",SOURCE_IO_CONST_FULL_EQUAL;
 "SOURCE_IO_LITERAL_FULL_EQUAL",SOURCE_IO_LITERAL_FULL_EQUAL;
 "SOURCE_IO_APP_SUCCESS",SOURCE_IO_APP_SUCCESS;
 "SOURCE_IO_APP_BODY_SOUND",SOURCE_IO_APP_BODY_SOUND;
 "SOURCE_IO_PI_BODY_SOUND",SOURCE_IO_PI_BODY_SOUND;
 "SOURCE_INFER_IO_BODY_SOUND",SOURCE_INFER_IO_BODY_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE INFER IO SOUND VERIFIED] %s\n%!" name) source_infer_io_sound_theorems;;
