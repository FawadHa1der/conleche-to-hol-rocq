(* Actual offset comparison, including mixed literal/constructor forms. The
   capability follows the source partial environment: only denoted literals
   require the installed Nat signatures. *)
open Con_leche;;
open Source_claims;;
open Source_defeq;;
open Source_lambda;;
open Source_quick;;
open Source_literal_sound;;
open Source_defeq_body;;
open Source_stuck_sound;;
let SOURCE_OFFSET_NAT_EXPANSION = prove
 (`!S cval env phi d n. SetTheory S /\ GradedEnvModel S env cval /\
    (natLit_wf env ==> source_natLitSupported env) ==>
    source_redClaim S cval env phi d (ELit (LitNat n)) (natLitToConstructor n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `natLit_wf env` THENL
   [MATCH_MP_TAC SOURCE_NAT_EXPANSION_CLAIM THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLOSED_GRED_CLAIM THEN REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_NAT_CTOR_CLOSED] THEN
  GEN_TAC THEN REWRITE_TAC[GRedSem; GradedDenoted; WellDenoted_lit] THEN ASM_REWRITE_TAC[]);;
let SOURCE_OFFSET_ZERO_REDUCTION = prove
 (`!S cval env phi d e. SetTheory S /\ GradedEnvModel S env cval /\
    (natLit_wf env ==> source_natLitSupported env) /\ source_isNatZero e ==>
    source_redClaim S cval env phi d e (EConst natZeroName [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IS_NAT_ZERO] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`0`] SOURCE_OFFSET_NAT_EXPANSION) THEN
    ASM_REWRITE_TAC[natLitToConstructor]; ASM_REWRITE_TAC[SOURCE_RED_REFL]]);;
let SOURCE_NAT_PRE_POS = prove
 (`!n. ~(n=0) ==> SUC (PRE n)=n`, INDUCT_TAC THEN REWRITE_TAC[PRE; NOT_SUC]);;
let SOURCE_NAT_PRED_SHAPE = prove
 (`!e x. source_natPred e=SOME x ==>
    (?n. e=ELit (LitNat (SUC n)) /\ x=ELit (LitNat n)) \/ e=EApp (EConst natSuccName []) x`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr` (cases "kexpr")) THEN GEN_TAC THEN
  REWRITE_TAC[SOURCE_NAT_PRED; distinctness "option"; injectivity "option"] THEN
  REPEAT(source_stuck_match_case_tac THEN REWRITE_TAC[distinctness "option"; injectivity "option"]) THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"; injectivity "option"]) THEN
  ASM_MESON_TAC[SOURCE_NAT_PRE_POS]);;
let SOURCE_OFFSET_PRED_REDUCTION = prove
 (`!S cval env phi d e x. SetTheory S /\ GradedEnvModel S env cval /\
    (natLit_wf env ==> source_natLitSupported env) /\ source_natPred e=SOME x ==>
    source_redClaim S cval env phi d e (EApp (EConst natSuccName []) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`e:kexpr`;`x:kexpr`] SOURCE_NAT_PRED_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) SUBST1_TAC) THENL
   [MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;`SUC n`] SOURCE_OFFSET_NAT_EXPANSION) THEN
    ASM_REWRITE_TAC[natLitToConstructor]; REWRITE_TAC[SOURCE_RED_REFL]]);;
let SOURCE_OFFSET_SUCCESS = prove
 (`!r env d a b. source_defeqOffset r env d a b=INR (SOME T) ==>
    (source_isNatZero a /\ source_isNatZero b) \/
    (?x y. source_natPred a=SOME x /\ source_natPred b=SOME y /\ source_call_defeq r env d x y=INR T)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_OFFSET] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN COND_CASES_TAC THEN REWRITE_TAC[injectivity "sum"; distinctness "option"] THEN
  MP_TAC(ISPEC `source_natPred a` (cases "option")) THEN STRIP_TAC THEN
  MP_TAC(ISPEC `source_natPred b` (cases "option")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BIND_SOME_TRUE; injectivity "sum"; distinctness "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_OFFSET_SOUND = prove
 (`!S cval r env phi d a b. SetTheory S /\ GradedEnvModel S env cval /\
    (natLit_wf env ==> source_natLitSupported env) /\
    (!x y. source_call_defeq r env d x y=INR T ==> source_defeqClaim S cval env phi d x y) /\
    source_defeqOffset r env d a b=INR (SOME T) ==> source_defeqClaim S cval env phi d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`d:num`;`a:kexpr`;`b:kexpr`] SOURCE_OFFSET_SUCCESS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `x:kexpr` (X_CHOOSE_THEN `y:kexpr` STRIP_ASSUME_TAC))) THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_REDL THEN EXISTS_TAC `EConst natZeroName []` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_OFFSET_ZERO_REDUCTION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_DEFEQ_REDR THEN EXISTS_TAC `EConst natZeroName []` THEN
    ASM_REWRITE_TAC[SOURCE_DEFEQ_REFL] THEN MATCH_MP_TAC SOURCE_OFFSET_ZERO_REDUCTION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_DEFEQ_REDL THEN EXISTS_TAC `EApp (EConst natSuccName []) x` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_OFFSET_PRED_REDUCTION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_DEFEQ_REDR THEN EXISTS_TAC `EApp (EConst natSuccName []) y` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_OFFSET_PRED_REDUCTION THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_DEFEQ_APPLICATION THEN ASM_REWRITE_TAC[SOURCE_DEFEQ_REFL] THEN ASM_MESON_TAC[]]]);;
let source_offset_sound_theorems = [
 "SOURCE_OFFSET_NAT_EXPANSION",SOURCE_OFFSET_NAT_EXPANSION;
 "SOURCE_OFFSET_ZERO_REDUCTION",SOURCE_OFFSET_ZERO_REDUCTION;
 "SOURCE_NAT_PRE_POS",SOURCE_NAT_PRE_POS;
 "SOURCE_NAT_PRED_SHAPE",SOURCE_NAT_PRED_SHAPE;
 "SOURCE_OFFSET_PRED_REDUCTION",SOURCE_OFFSET_PRED_REDUCTION;
 "SOURCE_OFFSET_SUCCESS",SOURCE_OFFSET_SUCCESS;
 "SOURCE_OFFSET_SOUND",SOURCE_OFFSET_SOUND];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE OFFSET SOUND VERIFIED] %s\n%!" name) source_offset_sound_theorems;;
