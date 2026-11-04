(* Exhaustive source stuck-head dispatch. Clause lemmas supply semantics;
   the final proof follows the actual nested pattern matching. *)
open Con_leche;;
open Source_claims;;
open Source_defeq;;
open Source_defeq_body;;
open Source_stuck_cases;;
open Source_eta;;
let source_stuck_match_case_tac : tactic = fun (asl,w as g) ->
  let tm = find_term (fun tm -> let h,args=strip_comb tm in
    is_const h && fst(dest_const h)="_MATCH" && length args=2) w in
  let scrutinee=hd(snd(strip_comb tm)) in
  let vars=frees scrutinee in
  let v = try find (fun v -> type_of v=`:kliteral`) vars with Failure _ ->
          try find (fun v -> type_of v=`:klevel list`) vars with Failure _ ->
          if is_var scrutinee then scrutinee else
          let app=find_term (fun t -> let h,args=strip_comb t in
            is_const h && fst(dest_const h)="EApp" && length args=2 && is_var(hd args)) scrutinee in
          hd(snd(strip_comb app)) in
  let ty=type_of v in
  let ct = if ty=`:kexpr` then cases "kexpr" else
           if ty=`:kliteral` then cases "kliteral" else list_CASES in
  STRUCT_CASES_TAC(ISPEC v ct) g;;
let source_stuck_cond_case_tac : tactic = fun (asl,w as g) ->
  let test,_=dest_cond(lhs(fst(dest_imp w))) in
  (ASM_CASES_TAC test THEN ASM_REWRITE_TAC[injectivity "sum"]) g;;
let SOURCE_STUCK_BODY_SOUND = prove
 (`!S cval mode r env phi d a b.
    SetTheory S /\ GradedEnvModel S env cval /\
    (!d x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!A body b. source_etaCert mode r env d A body b=INR T ==> source_defeqClaim S cval env phi d (ELam A body) b) /\
    (!x y. source_stuckIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_defeqStuck mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!A body b.
    source_bind (source_etaCert mode r env d A body b) (\ok. if ok then INR T else source_stuckIrrel r env d (ELam A body) b)=INR T ==>
    source_defeqClaim S cval env phi d (ELam A body) b` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STUCK_ETA_LEFT_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a A body.
    source_bind (source_etaCert mode r env d A body a) (\ok. if ok then INR T else source_stuckIrrel r env d a (ELam A body))=INR T ==>
    source_defeqClaim S cval env phi d a (ELam A body)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STUCK_ETA_RIGHT_SOUND THEN
    MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a b.
    source_bind (source_call_defeq r env d (getAppFn a) (getAppFn b)) (\eh.
      if eh then source_bind (source_defEqList r env d (getAppArgs a) (getAppArgs b))
        (\es. if es then INR T else source_stuckIrrel r env d a b) else source_stuckIrrel r env d a b)=INR T ==>
    source_defeqClaim S cval env phi d a b` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STUCK_APPLICATIONS_SOUND THEN
    EXISTS_TAC `r:source_calls` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!s b test.
    (if test /\ source_strLitSupported env then source_call_defeq r env d (strLitToConstructor s) b
      else source_stuckIrrel r env d (ELit (LitStr s)) b)=INR T ==>
    source_defeqClaim S cval env phi d (ELit (LitStr s)) b` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STUCK_STRING_LEFT_SOUND THEN
    MAP_EVERY EXISTS_TAC [`r:source_calls`;`test:bool`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!s a test.
    (if test /\ source_strLitSupported env then source_call_defeq r env d a (strLitToConstructor s)
      else source_stuckIrrel r env d a (ELit (LitStr s)))=INR T ==>
    source_defeqClaim S cval env phi d a (ELit (LitStr s))` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STUCK_STRING_RIGHT_SOUND THEN
    MAP_EVERY EXISTS_TAC [`r:source_calls`;`test:bool`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!c us vs.
    source_bind (source_liftFueled SourceUniverseMismatch (uc_equivList us vs))
      (\ok. if ok then INR T else source_stuckIrrel r env d (EConst c us) (EConst c vs))=INR T ==>
    source_defeqClaim S cval env phi d (EConst c us) (EConst c vs)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_STUCK_CONSTANT_SOUND THEN
    EXISTS_TAC `r:source_calls` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `source_defeqStuck mode r env d a b=INR T` THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr` (cases "kexpr")) THEN
  STRUCT_CASES_TAC(ISPEC `b:kexpr` (cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEFEQ_STUCK] THEN
  REPEAT(FIRST [FIRST_ASSUM MATCH_ACCEPT_TAC; MATCH_ACCEPT_TAC SOURCE_DEFEQ_FVAR;
    source_stuck_cond_case_tac; source_stuck_match_case_tac THEN ASM_REWRITE_TAC[]]));;
let SOURCE_STUCK_EXECUTION_SOUND = prove
 (`!S cval mode r env phi d a b.
    SetTheory S /\ GradedEnvModel S env cval /\ source_verifiedChecks mode /\
    (!d e ty. source_call_inferio r env d e=INR ty ==> source_ioClaim S cval env phi d e ty) /\
    (!d e ty. source_call_infer r env d e=INR ty ==> source_fullClaim S cval env phi d e ty) /\
    (!d x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    (!d x y. source_call_whnf r env d x=INR y ==> source_redClaim S cval env phi d x y) /\
    (!d x y. source_stuckIrrel r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_defeqStuck mode r env d a b=INR T ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_STUCK_BODY_SOUND THEN
  MAP_EVERY EXISTS_TAC [`mode:source_mode`;`r:source_calls`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_ETA_CERT_SOUND THEN
  MAP_EVERY EXISTS_TAC [`r:source_calls`;`mode:source_mode`] THEN ASM_REWRITE_TAC[]);;
let source_stuck_sound_theorems = ["SOURCE_STUCK_BODY_SOUND",SOURCE_STUCK_BODY_SOUND;
 "SOURCE_STUCK_EXECUTION_SOUND",SOURCE_STUCK_EXECUTION_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE STUCK SOUND VERIFIED] %s\n%!" name) source_stuck_sound_theorems;;
