(* Unconditional equality for the verified nested-lambda comparison path. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_frame;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Graded_kernel;;
open Source_claims;;
open Source_io;;
open Source_io_app;;
open Source_full;;
open Source_defeq;;
open Source_inference;;
let SOURCE_EQUAL_CLAIM = new_definition
 `source_equalClaim S cval env phi d a b <=> !Gamma rho.
    source_frame d a /\ source_frame d b /\ source_ctxOkS S cval env phi d Gamma a /\ source_ctxOkS S cval env phi d Gamma b /\
    GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d a rho /\ source_leavesGr S cval env phi d b rho /\
    GradedDenoted S cval env (source_readAt d a) phi rho /\ GradedDenoted S cval env (source_readAt d b) phi rho ==>
    interp S cval env (source_readAt d a) phi rho = interp S cval env (source_readAt d b) phi rho`;;
let SOURCE_EQUAL_AT = prove
 (`!S cval env phi d a b Gamma rho. source_equalClaim S cval env phi d a b /\
    source_frame d a /\ source_frame d b /\ source_ctxOkS S cval env phi d Gamma a /\ source_ctxOkS S cval env phi d Gamma b /\
    GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d a rho /\ source_leavesGr S cval env phi d b rho /\
    GradedDenoted S cval env (source_readAt d a) phi rho /\ GradedDenoted S cval env (source_readAt d b) phi rho ==>
    interp S cval env (source_readAt d a) phi rho = interp S cval env (source_readAt d b) phi rho`,
  REWRITE_TAC[SOURCE_EQUAL_CLAIM] THEN MESON_TAC[]);;
let SOURCE_EQUAL_DEFEQ = prove
 (`!S cval env phi d a b. source_equalClaim S cval env phi d a b ==> source_defeqClaim S cval env phi d a b`,
  REWRITE_TAC[SOURCE_EQUAL_CLAIM; SOURCE_DEFEQ_CLAIM] THEN MESON_TAC[]);;
let SOURCE_EQUAL_REFL = prove
 (`!S cval env phi d a. source_equalClaim S cval env phi d a a`, REWRITE_TAC[SOURCE_EQUAL_CLAIM]);;
let SOURCE_TYPED_EQUAL = prove
 (`!S cval env phi d a b ta tb. source_fullClaim S cval env phi d a ta /\ source_fullClaim S cval env phi d b tb /\
    source_defeqClaim S cval env phi d a b /\ source_defeqClaim S cval env phi d ta tb ==> source_equalClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_EQUAL_CLAIM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d ta /\ source_leavesSub ta a /\ source_frame d tb /\ source_leavesSub tb b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_CLAIM]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `a:kexpr`; `ta:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_AT) [SOURCE_GRADEDTY] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `b:kexpr`; `tb:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_AT) [SOURCE_GRADEDTY] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma ta /\ source_ctxOkS S cval env phi d Gamma tb /\
    source_leavesGr S cval env phi d ta rho /\ source_leavesGr S cval env phi d tb rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d ta) phi rho = interp S cval env (source_readAt d tb) phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `interp S cval env (source_readAt d tb) phi rho`] THEN
  REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]]);;

let SOURCE_EQUAL_LAMBDA = prove
 (`!S cval env phi d A1 B1 A2 B2. source_defeqClaim S cval env phi d A1 A2 /\
    source_equalClaim S cval env phi (SUC d) (source_inst1 (EFVar d A2) 0 B1) (source_inst1 (EFVar d A2) 0 B2) ==>
    source_equalClaim S cval env phi d (ELam A1 B1) (ELam A2 B2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_EQUAL_CLAIM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A1 /\ source_wscoped d B1 /\ source_bvarBound B1 <= 1 /\ source_leavesBounded B1 /\
    source_frame d A2 /\ source_wscoped d B2 /\ source_bvarBound B2 <= 1 /\ source_leavesBounded B2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_LAM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma A1 /\ source_ctxOkS S cval env phi d Gamma B1 /\
    source_ctxOkS S cval env phi d Gamma A2 /\ source_ctxOkS S cval env phi d Gamma B2 /\
    source_leavesGr S cval env phi d A1 rho /\ source_leavesGr S cval env phi d B1 rho /\
    source_leavesGr S cval env phi d A2 rho /\ source_leavesGr S cval env phi d B2 rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_LAM; SOURCE_LEAVES_GR_LAM]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE]
    (ASSUME `GradedDenoted S cval env (source_readAt d (ELam A1 B1)) phi rho`))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[GSYM SOURCE_READ_AT] (REWRITE_RULE[SOURCE_READ_AT; SOURCE_CLOSEN; GradedDenoted; GSYM ONE]
    (ASSUME `GradedDenoted S cval env (source_readAt d (ELam A2 B2)) phi rho`))) THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d A1) phi rho = interp S cval env (source_readAt d A2) phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `source_readAt (SUC d) (source_inst1 (EFVar d A2) 0 B1) = source_closeN d 1 B1 /\
    source_readAt (SUC d) (source_inst1 (EFVar d A2) 0 B2) = source_closeN d 1 B2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[SOURCE_READ_AT] THENL
     [MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`B1:kexpr`; `d:num`; `A2:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER));
      MATCH_MP_TAC (REWRITE_RULE[GSYM ONE] (ISPECL [`B2:kexpr`; `d:num`; `A2:kexpr`; `0`] SOURCE_CLOSE_OPEN_BINDER))] THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE; ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame (SUC d) (source_inst1 (EFVar d A2) 0 B1) /\ source_frame (SUC d) (source_inst1 (EFVar d A2) 0 B2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A2) Gamma) (source_inst1 (EFVar d A2) 0 B1) /\
    source_ctxOkS S cval env phi (SUC d) (CONS (source_readAt d A2) Gamma) (source_inst1 (EFVar d A2) 0 B2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_CTX_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN; interp; GSYM ONE] THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `GSat S cval env (CONS (source_readAt d A2) Gamma) phi (vpush x rho)` ASSUME_TAC THENL
   [REWRITE_TAC[GSAT_CONS] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A2) 0 B1) (vpush x rho) /\
    source_leavesGr S cval env phi (SUC d) (source_inst1 (EFVar d A2) 0 B2) (vpush x rho)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SOURCE_LEAVES_GR_OPEN THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `SUC d`;
    `source_inst1 (EFVar d A2) 0 B1`; `source_inst1 (EFVar d A2) 0 B2`; `CONS (source_readAt d A2) Gamma`; `vpush x (rho:num->V)`] SOURCE_EQUAL_AT) THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]);;
let source_mode_INDUCT,source_mode_RECURSION = define_type
 "source_mode = SourceVerified | SourceTrusted | SourceVerifiedEager | SourceTrustedEager";;
let SOURCE_VERIFIED_CHECKS = new_recursive_definition source_mode_RECURSION
 `(source_verifiedChecks SourceVerified <=> T) /\ (source_verifiedChecks SourceTrusted <=> F) /\
  (source_verifiedChecks SourceVerifiedEager <=> T) /\ (source_verifiedChecks SourceTrustedEager <=> F)`;;
let SOURCE_EAGER_MODE = new_recursive_definition source_mode_RECURSION
 `(source_eagerMode SourceVerified <=> F) /\ (source_eagerMode SourceTrusted <=> F) /\
  (source_eagerMode SourceVerifiedEager <=> T) /\ (source_eagerMode SourceTrustedEager <=> T)`;;
let SOURCE_TO_EAGER = new_recursive_definition source_mode_RECURSION
 `(source_toEager SourceVerified = SourceVerifiedEager) /\ (source_toEager SourceTrusted = SourceTrustedEager) /\
  (source_toEager SourceVerifiedEager = SourceVerifiedEager) /\ (source_toEager SourceTrustedEager = SourceTrustedEager)`;;
let SOURCE_LAMS_FUEL = new_definition `source_lamsFuel = 2 EXP 62`;;
let SOURCE_DEFEQ_LAMS_INNER = new_definition
 `source_defeqLamsInner mode r env depth b1 b2 =
    source_bind (source_call_defeq r env (SUC depth) b1 b2) (\ok.
      if ok then if source_verifiedChecks mode then
        source_bind (source_call_infer r env (SUC depth) b1) (\t1.
          source_bind (source_call_infer r env (SUC depth) b2) (\t2. source_call_defeq r env (SUC depth) t1 t2))
      else INR T else INR F)`;;
let SOURCE_DEFEQ_LAMS = new_recursive_definition num_RECURSION
 `(!mode r env d A1 b1 A2 b2. source_defeqLams mode r env 0 d A1 b1 A2 b2 =
    source_bind (source_call_defeq r env d A1 A2) (\ok. if ok then
      source_defeqLamsInner mode r env d (source_inst1 (EFVar d A2) 0 b1) (source_inst1 (EFVar d A2) 0 b2) else INR F)) /\
  (!fuel mode r env d A1 b1 A2 b2. source_defeqLams mode r env (SUC fuel) d A1 b1 A2 b2 =
    source_bind (source_call_defeq r env d A1 A2) (\ok. if ok then
      let ob1 = source_inst1 (EFVar d A2) 0 b1 in let ob2 = source_inst1 (EFVar d A2) 0 b2 in
      match ob1,ob2 with
      ELam C1 c1,ELam C2 c2 -> if ob1 = ob2 then INR T else source_defeqLams mode r env fuel (SUC d) C1 c1 C2 c2
      | _ -> source_defeqLamsInner mode r env d ob1 ob2
      else INR F))`;;
let SOURCE_BIND_SUCCESS = prove
 (`!p:source_error+A. !f:A->source_error+B. !y:B. source_bind p f = INR y <=> ?x. p = INR x /\ f x = INR y`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `p:source_error+A` (cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND; injectivity "sum"; distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_IF_FALSE_SPEC = prove
 (`!ok:bool. !r:source_error+bool. (if ok then r else INR F) = INR T <=> ok /\ r = INR T`,
  GEN_TAC THEN GEN_TAC THEN BOOL_CASES_TAC `ok:bool` THEN REWRITE_TAC[injectivity "sum"]);;
let SOURCE_BOOL_BIND_SUCCESS = prove
 (`!p:source_error+bool. !r:source_error+bool. source_bind p (\ok. if ok then r else INR F) = INR T <=> p = INR T /\ r = INR T`,
  REWRITE_TAC[SOURCE_BIND_SUCCESS; SOURCE_IF_FALSE_SPEC] THEN MESON_TAC[]);;
let SOURCE_LAMS_INNER_SUCCESS = prove
 (`!mode r env d b1 b2. source_verifiedChecks mode ==>
    (source_defeqLamsInner mode r env d b1 b2 = INR T <=>
      ?t1 t2. source_call_defeq r env (SUC d) b1 b2 = INR T /\ source_call_infer r env (SUC d) b1 = INR t1 /\
        source_call_infer r env (SUC d) b2 = INR t2 /\ source_call_defeq r env (SUC d) t1 t2 = INR T)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_DEFEQ_LAMS_INNER; SOURCE_BOOL_BIND_SUCCESS; SOURCE_BIND_SUCCESS] THEN MESON_TAC[]);;
let SOURCE_LAMS_INNER_SOUND = prove
 (`!S cval r env phi mode d b1 b2. source_verifiedChecks mode /\
    (!d a b. source_call_defeq r env d a b = INR T ==> source_defeqClaim S cval env phi d a b) /\
    (!d a ty. source_call_infer r env d a = INR ty ==> source_fullClaim S cval env phi d a ty) /\
    source_defeqLamsInner mode r env d b1 b2 = INR T ==> source_equalClaim S cval env phi (SUC d) b1 b2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?t1 t2. source_call_defeq r env (SUC d) b1 b2 = INR T /\ source_call_infer r env (SUC d) b1 = INR t1 /\
    source_call_infer r env (SUC d) b2 = INR t2 /\ source_call_defeq r env (SUC d) t1 t2 = INR T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LAMS_INNER_SUCCESS]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_TYPED_EQUAL THEN MAP_EVERY EXISTS_TAC [`t1:kexpr`; `t2:kexpr`] THEN ASM_MESON_TAC[]);;
let SOURCE_LAMS_STEP = new_definition
 `source_lamsStep recur inner ob1 ob2 = match ob1,ob2 with
    ELam A1 b1,ELam A2 b2 -> if ob1 = ob2 then INR T else recur A1 b1 A2 b2
    | _ -> inner ob1 ob2`;;
let SOURCE_LAMS_ZERO_SUCCESS = prove
 (`!mode r env d A1 b1 A2 b2. source_defeqLams mode r env 0 d A1 b1 A2 b2 = INR T <=>
    source_call_defeq r env d A1 A2 = INR T /\
    source_defeqLamsInner mode r env d (source_inst1 (EFVar d A2) 0 b1) (source_inst1 (EFVar d A2) 0 b2) = INR T`,
  REWRITE_TAC[SOURCE_DEFEQ_LAMS; SOURCE_BOOL_BIND_SUCCESS]);;
let SOURCE_LAMS_SUC_SUCCESS = prove
 (`!fuel mode r env d A1 b1 A2 b2. source_defeqLams mode r env (SUC fuel) d A1 b1 A2 b2 = INR T <=>
    source_call_defeq r env d A1 A2 = INR T /\
    source_lamsStep (source_defeqLams mode r env fuel (SUC d)) (source_defeqLamsInner mode r env d)
      (source_inst1 (EFVar d A2) 0 b1) (source_inst1 (EFVar d A2) 0 b2) = INR T`,
  REWRITE_TAC[SOURCE_DEFEQ_LAMS; SOURCE_BOOL_BIND_SUCCESS; SOURCE_LAMS_STEP; LET_DEF; LET_END_DEF]);;
let SOURCE_LAMS_STEP_SOUND = prove
 (`!S cval env phi d. !recur:kexpr->kexpr->kexpr->kexpr->source_error+bool. !inner:kexpr->kexpr->source_error+bool. !ob1 ob2.
    (!a b. inner a b = INR T ==> source_equalClaim S cval env phi d a b) /\
    (!A1 b1 A2 b2. recur A1 b1 A2 b2 = INR T ==> source_equalClaim S cval env phi d (ELam A1 b1) (ELam A2 b2)) /\
    source_lamsStep recur inner ob1 ob2 = INR T ==> source_equalClaim S cval env phi d ob1 ob2`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ob1:kexpr` (cases "kexpr")) THEN
  STRUCT_CASES_TAC(ISPEC `ob2:kexpr` (cases "kexpr")) THEN REWRITE_TAC[SOURCE_LAMS_STEP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN REPEAT STRIP_TAC THEN
  TRY(ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC SOURCE_EQUAL_REFL) THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN FAIL_TAC "remaining lambda step premise"));;
let () = Printf.printf "[SOURCE LAMBDA] SOURCE_LAMS_TELESCOPE_SOUND\n%!";;
let SOURCE_LAMS_TELESCOPE_SOUND = prove
 (`!fuel S cval r env phi mode d A1 b1 A2 b2. source_verifiedChecks mode /\
    (!d a b. source_call_defeq r env d a b = INR T ==> source_defeqClaim S cval env phi d a b) /\
    (!d a ty. source_call_infer r env d a = INR ty ==> source_fullClaim S cval env phi d a ty) /\
    source_defeqLams mode r env fuel d A1 b1 A2 b2 = INR T ==>
    source_equalClaim S cval env phi d (ELam A1 b1) (ELam A2 b2)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SOURCE_LAMS_ZERO_SUCCESS; SOURCE_LAMS_SUC_SUCCESS]) THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_EQUAL_LAMBDA THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `r:source_calls`; `env:kenv`; `phi:kname->num`; `mode:source_mode`; `d:num`;
      `source_inst1 (EFVar d A2) 0 b1`; `source_inst1 (EFVar d A2) 0 b2`] SOURCE_LAMS_INNER_SOUND) THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_LAMS_STEP_SOUND THEN MAP_EVERY EXISTS_TAC
     [`source_defeqLams mode r env fuel (SUC d)`; `source_defeqLamsInner mode r env d`] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:kexpr`; `y:kexpr`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `r:source_calls`; `env:kenv`; `phi:kname->num`; `mode:source_mode`; `d:num`;
        `x:kexpr`; `y:kexpr`] SOURCE_LAMS_INNER_SOUND) THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`C1:kexpr`; `c1:kexpr`; `C2:kexpr`; `c2:kexpr`] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun ih -> MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `r:source_calls`; `env:kenv`; `phi:kname->num`;
        `mode:source_mode`; `SUC d`; `C1:kexpr`; `c1:kexpr`; `C2:kexpr`; `c2:kexpr`] ih)) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

let source_lambda_theorems = [
  "SOURCE_EQUAL_AT",SOURCE_EQUAL_AT;
  "SOURCE_EQUAL_DEFEQ",SOURCE_EQUAL_DEFEQ;
  "SOURCE_EQUAL_REFL",SOURCE_EQUAL_REFL;
  "SOURCE_TYPED_EQUAL",SOURCE_TYPED_EQUAL;
  "SOURCE_EQUAL_LAMBDA",SOURCE_EQUAL_LAMBDA;
  "SOURCE_BIND_SUCCESS",SOURCE_BIND_SUCCESS;
  "SOURCE_IF_FALSE_SPEC",SOURCE_IF_FALSE_SPEC;
  "SOURCE_BOOL_BIND_SUCCESS",SOURCE_BOOL_BIND_SUCCESS;
  "SOURCE_LAMS_INNER_SUCCESS",SOURCE_LAMS_INNER_SUCCESS;
  "SOURCE_LAMS_INNER_SOUND",SOURCE_LAMS_INNER_SOUND;
  "SOURCE_LAMS_ZERO_SUCCESS",SOURCE_LAMS_ZERO_SUCCESS;
  "SOURCE_LAMS_SUC_SUCCESS",SOURCE_LAMS_SUC_SUCCESS;
  "SOURCE_LAMS_STEP_SOUND",SOURCE_LAMS_STEP_SOUND;
  "SOURCE_LAMS_TELESCOPE_SOUND",SOURCE_LAMS_TELESCOPE_SOUND;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE LAMBDA VERIFIED] %s\n%!" name) source_lambda_theorems;;
