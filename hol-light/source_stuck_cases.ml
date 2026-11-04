(* Semantic laws for the remaining source head comparisons. *)
open Con_leche;;
open Source_claims;;
open Source_defeq;;
open Source_quick;;
open Source_eta;;
open Source_literal_sound;;
open Source_defeq_body;;
open Source_certificate_sound;;
let SOURCE_BIND_AND_OR_SUCCESS = prove
 (`!p q fallback:source_error+bool.
    source_bind p (\b. if b then source_bind q (\c. if c then INR T else fallback) else fallback)=INR T ==>
    (p=INR T /\ q=INR T) \/ fallback=INR T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `x:bool` BOOL_CASES_AX) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_BIND_SUCCESS]) THEN ASM_MESON_TAC[]);;
let SOURCE_STUCK_ETA_LEFT_SOUND = prove
 (`!S cval mode r env phi d A body b.
    (source_etaCert mode r env d A body b=INR T ==> source_defeqClaim S cval env phi d (ELam A body) b) /\
    (source_stuckIrrel r env d (ELam A body) b=INR T ==> source_defeqClaim S cval env phi d (ELam A body) b) /\
    source_bind (source_etaCert mode r env d A body b) (\ok. if ok then INR T else source_stuckIrrel r env d (ELam A body) b)=INR T ==>
    source_defeqClaim S cval env phi d (ELam A body) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_bind (source_etaCert mode r env d A body b) (\ok. if ok then INR T else source_stuckIrrel r env d (ELam A body) b)=INR T` THEN
  DISCH_THEN(MP_TAC o MATCH_MP SOURCE_BIND_OR_SUCCESS) THEN ASM_MESON_TAC[]);;
let SOURCE_STUCK_ETA_RIGHT_SOUND = prove
 (`!S cval mode r env phi d a A body.
    (source_etaCert mode r env d A body a=INR T ==> source_defeqClaim S cval env phi d (ELam A body) a) /\
    (source_stuckIrrel r env d a (ELam A body)=INR T ==> source_defeqClaim S cval env phi d a (ELam A body)) /\
    source_bind (source_etaCert mode r env d A body a) (\ok. if ok then INR T else source_stuckIrrel r env d a (ELam A body))=INR T ==>
    source_defeqClaim S cval env phi d a (ELam A body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SOURCE_BIND_OR_SUCCESS) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_SYM THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;
let SOURCE_STUCK_APPLICATIONS_SOUND = prove
 (`!S cval r env phi d a b.
    SetTheory S /\
    (!d x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (source_stuckIrrel r env d a b=INR T ==> source_defeqClaim S cval env phi d a b) /\
    source_bind (source_call_defeq r env d (getAppFn a) (getAppFn b)) (\eh.
      if eh then source_bind (source_defEqList r env d (getAppArgs a) (getAppArgs b))
        (\es. if es then INR T else source_stuckIrrel r env d a b) else source_stuckIrrel r env d a b)=INR T ==>
    source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SOURCE_BIND_AND_OR_SUCCESS) THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `source_defeqClaim S cval env phi d (mkAppN (getAppFn a) (getAppArgs a)) (mkAppN (getAppFn b) (getAppArgs b))` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_APPSPINE_DEFEQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_LIST_CALLS THEN EXISTS_TAC `r:source_calls` THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    REWRITE_TAC[MKAPPN_GETAPP]]);;
let SOURCE_STUCK_STRING_LEFT_SOUND = prove
 (`!S cval r env phi d s b test.
    SetTheory S /\ GradedEnvModel S env cval /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (source_stuckIrrel r env d (ELit (LitStr s)) b=INR T ==> source_defeqClaim S cval env phi d (ELit (LitStr s)) b) /\
    (if test /\ source_strLitSupported env then source_call_defeq r env d (strLitToConstructor s) b
      else source_stuckIrrel r env d (ELit (LitStr s)) b)=INR T ==>
    source_defeqClaim S cval env phi d (ELit (LitStr s)) b`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_REDL THEN EXISTS_TAC `strLitToConstructor s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_STR_EXPANSION_CLAIM THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]; ASM_MESON_TAC[]]);;
let SOURCE_STUCK_STRING_RIGHT_SOUND = prove
 (`!S cval r env phi d s a test.
    SetTheory S /\ GradedEnvModel S env cval /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (source_stuckIrrel r env d a (ELit (LitStr s))=INR T ==> source_defeqClaim S cval env phi d a (ELit (LitStr s))) /\
    (if test /\ source_strLitSupported env then source_call_defeq r env d a (strLitToConstructor s)
      else source_stuckIrrel r env d a (ELit (LitStr s)))=INR T ==>
    source_defeqClaim S cval env phi d a (ELit (LitStr s))`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_REDR THEN EXISTS_TAC `strLitToConstructor s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_STR_EXPANSION_CLAIM THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]; ASM_MESON_TAC[]]);;
let SOURCE_STUCK_CONSTANT_SOUND = prove
 (`!S cval r env phi d c us vs.
    (source_stuckIrrel r env d (EConst c us) (EConst c vs)=INR T ==> source_defeqClaim S cval env phi d (EConst c us) (EConst c vs)) /\
    source_bind (source_liftFueled SourceUniverseMismatch (uc_equivList us vs))
      (\ok. if ok then INR T else source_stuckIrrel r env d (EConst c us) (EConst c vs))=INR T ==>
    source_defeqClaim S cval env phi d (EConst c us) (EConst c vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SOURCE_BIND_OR_SUCCESS) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_CONSTANT THEN ASM_MESON_TAC[SOURCE_LIFT_FUELED_TRUE]; ASM_MESON_TAC[]]);;
let source_stuck_cases_theorems = [
 "SOURCE_BIND_AND_OR_SUCCESS",SOURCE_BIND_AND_OR_SUCCESS;
 "SOURCE_STUCK_ETA_LEFT_SOUND",SOURCE_STUCK_ETA_LEFT_SOUND;
 "SOURCE_STUCK_ETA_RIGHT_SOUND",SOURCE_STUCK_ETA_RIGHT_SOUND;
 "SOURCE_STUCK_APPLICATIONS_SOUND",SOURCE_STUCK_APPLICATIONS_SOUND;
 "SOURCE_STUCK_STRING_LEFT_SOUND",SOURCE_STUCK_STRING_LEFT_SOUND;
 "SOURCE_STUCK_STRING_RIGHT_SOUND",SOURCE_STUCK_STRING_RIGHT_SOUND;
 "SOURCE_STUCK_CONSTANT_SOUND",SOURCE_STUCK_CONSTANT_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE STUCK CASES VERIFIED] %s\n%!" name) source_stuck_cases_theorems;;
