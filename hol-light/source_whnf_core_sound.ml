(* Composition of the exact weak-head core with its recursive semantic
   hypotheses. Iota/projection capabilities are discharged at the actual knot. *)
open Con_leche;;
open Source_claims;;
open Source_reduction;;
open Source_projection;;
open Source_inference;;
open Source_lambda;;
open Source_whnf_core;;
let SOURCE_IOTA_RECURSE_SOUND = prove
 (`!S cval mode r env phi cheap d e out.
    (!a b. source_call_whnfcore r cheap env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_runIota mode r env d a = INR (SOME b) ==> source_redClaim S cval env phi d a b) /\
    source_bind (source_runIota mode r env d e)
      (\step. match step with SOME e' -> source_call_whnfcore r cheap env d e' | NONE -> INR e) = INR out ==>
    source_redClaim S cval env phi d e out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `x:kexpr option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `mid:kexpr` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[injectivity "sum"]) THEN
  ASM_MESON_TAC[SOURCE_RED_REFL; SOURCE_RED_TRANS]);;
let SOURCE_BETA_RECURSE_SOUND = prove
 (`!S cval r env phi cheap d A body a out. SetTheory S /\
    (!x y. source_call_whnfcore r cheap env d x = INR y ==> source_redClaim S cval env phi d x y) /\
    source_call_whnfcore r cheap env d (source_inst1 a 0 body) = INR out ==>
    source_redClaim S cval env phi d (EApp (ELam A body) a) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RED_TRANS THEN
  EXISTS_TAC `source_inst1 a 0 body` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RED_BETA THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]);;
let SOURCE_CORE_APP_NONLAM = prove
 (`!f mode r env cheap d a. ~(?A body. f=ELam A body) ==>
    source_whnfCoreApp mode r env cheap d f a = source_bind (source_runIota mode r env d (EApp f a))
      (\step. match step with SOME out -> source_call_whnfcore r cheap env d out | NONE -> INR (EApp f a))`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `f:kexpr` (cases "kexpr")) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_WHNF_CORE_APP; distinctness "kexpr"; injectivity "kexpr"] THEN MESON_TAC[]);;
let SOURCE_CORE_APP_SOUND = prove
 (`!f S cval mode r env phi cheap d a out. SetTheory S /\
    (!x y. source_call_whnfcore r cheap env d x = INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_runIota mode r env d x = INR (SOME y) ==> source_redClaim S cval env phi d x y) /\
    source_whnfCoreApp mode r env cheap d f a = INR out ==> source_redClaim S cval env phi d (EApp f a) out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `?A body. f=ELam A body` THENL
   [UNDISCH_TAC `?A body. f=ELam A body` THEN DISCH_THEN(X_CHOOSE_THEN `A:kexpr` (X_CHOOSE_THEN `body:kexpr` SUBST_ALL_TAC)) THEN
    MATCH_MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `r:source_calls`; `env:kenv`; `phi:kname->num`;
      `cheap:bool`; `d:num`; `A:kexpr`; `body:kexpr`; `a:kexpr`; `out:kexpr`] SOURCE_BETA_RECURSE_SOUND) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_WHNF_CORE_APP]) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `mode:source_mode`; `r:source_calls`; `env:kenv`; `phi:kname->num`;
      `cheap:bool`; `d:num`; `EApp f a`; `out:kexpr`] SOURCE_IOTA_RECURSE_SOUND) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `source_whnfCoreApp mode r env cheap d f a = INR out` THEN ASM_SIMP_TAC[SOURCE_CORE_APP_NONLAM]]);;
let SOURCE_CORE_PROJ_SOUND = prove
 (`!S cval mode r env phi cheap d sn i pe out. SetTheory S /\
    (!c a b. source_call_whnfcore r c env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_call_whnf r env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_reduceProjCore mode r env d sn i a = INR (SOME b) ==> source_redClaim S cval env phi d (EProj sn i a) b) /\
    source_whnfCoreBody mode r env cheap d (EProj sn i pe) = INR out ==> source_redClaim S cval env phi d (EProj sn i pe) out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_CORE_BODY; SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d pe x` ASSUME_TAC THENL
   [ASM_CASES_TAC `cheap:bool` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `x':kexpr option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `mid:kexpr` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[injectivity "sum"]) THEN
  ASM_MESON_TAC[SOURCE_RED_REFL; SOURCE_RED_TRANS; SOURCE_RED_PROJECTION]);;
let SOURCE_CORE_APPLICATION_BODY_SOUND = prove
 (`!S cval mode r env phi cheap d f a out. SetTheory S /\
    (!x y. source_call_whnfcore r cheap env d x = INR y ==> source_redClaim S cval env phi d x y) /\
    (!x y. source_runIota mode r env d x = INR (SOME y) ==> source_redClaim S cval env phi d x y) /\
    source_whnfCoreBody mode r env cheap d (EApp f a) = INR out ==>
    source_redClaim S cval env phi d (EApp f a) out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_CORE_BODY; SOURCE_BIND_SUCCESS] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `EApp x a` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RED_APPFN THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_CORE_APP_SOUND THEN MAP_EVERY EXISTS_TAC [`mode:source_mode`; `r:source_calls`; `cheap:bool`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CORE_LET_BODY_SOUND = prove
 (`!S cval mode r env phi cheap d A v b out.
    (!x y. source_call_whnfcore r cheap env d x = INR y ==> source_redClaim S cval env phi d x y) /\
    source_whnfCoreBody mode r env cheap d (ELet A v b) = INR out ==>
    source_redClaim S cval env phi d (ELet A v b) out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_CORE_BODY] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RED_TRANS THEN EXISTS_TAC `source_inst1 v 0 b` THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC SOURCE_RED_ZETA; ASM_MESON_TAC[]]);;
let SOURCE_CORE_BODY_SOUND = prove
 (`!e S cval mode r env phi cheap d out. SetTheory S /\
    (!c a b. source_call_whnfcore r c env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_call_whnf r env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    (!a b. source_runIota mode r env d a = INR (SOME b) ==> source_redClaim S cval env phi d a b) /\
    (!sn i a b. source_reduceProjCore mode r env d sn i a = INR (SOME b) ==> source_redClaim S cval env phi d (EProj sn i a) b) /\
    source_whnfCoreBody mode r env cheap d e = INR out ==> source_redClaim S cval env phi d e out`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_WHNF_CORE_BODY; SOURCE_FAIL; distinctness "sum"];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY; injectivity "sum"] THEN MESON_TAC[SOURCE_RED_REFL];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY; injectivity "sum"] THEN MESON_TAC[SOURCE_RED_REFL];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY; injectivity "sum"] THEN MESON_TAC[SOURCE_RED_REFL];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_CORE_APPLICATION_BODY_SOUND THEN
      MAP_EVERY EXISTS_TAC [`mode:source_mode`; `r:source_calls`; `cheap:bool`] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY; injectivity "sum"] THEN MESON_TAC[SOURCE_RED_REFL];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY; injectivity "sum"] THEN MESON_TAC[SOURCE_RED_REFL];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_CORE_LET_BODY_SOUND THEN
      MAP_EVERY EXISTS_TAC [`mode:source_mode`; `r:source_calls`; `cheap:bool`] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_WHNF_CORE_BODY; injectivity "sum"] THEN MESON_TAC[SOURCE_RED_REFL];
    STRIP_TAC THEN MATCH_MP_TAC SOURCE_CORE_PROJ_SOUND THEN
      MAP_EVERY EXISTS_TAC [`mode:source_mode`; `r:source_calls`; `cheap:bool`] THEN ASM_MESON_TAC[]]);;
let source_whnf_core_sound_theorems = [
 "SOURCE_IOTA_RECURSE_SOUND",SOURCE_IOTA_RECURSE_SOUND;
 "SOURCE_BETA_RECURSE_SOUND",SOURCE_BETA_RECURSE_SOUND;
 "SOURCE_CORE_APP_NONLAM",SOURCE_CORE_APP_NONLAM;
 "SOURCE_CORE_APP_SOUND",SOURCE_CORE_APP_SOUND;
 "SOURCE_CORE_PROJ_SOUND",SOURCE_CORE_PROJ_SOUND;
 "SOURCE_CORE_APPLICATION_BODY_SOUND",SOURCE_CORE_APPLICATION_BODY_SOUND;
 "SOURCE_CORE_LET_BODY_SOUND",SOURCE_CORE_LET_BODY_SOUND;
 "SOURCE_CORE_BODY_SOUND",SOURCE_CORE_BODY_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE WHNF CORE SOUND VERIFIED] %s\n%!" name) source_whnf_core_sound_theorems;;
