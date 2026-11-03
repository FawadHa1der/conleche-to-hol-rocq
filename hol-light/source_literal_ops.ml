(* Exact source literal preparation for recursor and projection majors. *)
open Con_leche;;
open Source_literals;;
open Source_claims;;
open Source_inference;;
open Source_literal_sound;;
let SOURCE_LIT_TO_CTOR_IF_NAT = new_definition
 `source_litToCtorIfNat env e = match e with
    ELit (LitNat n) -> if source_natLitSupported env then natLitToConstructor n else e | _ -> e`;;
let SOURCE_RAW_NAT_LIT = new_definition
 `source_rawNatLit e = match e with ELit (LitNat n) -> SOME n
    | EConst c [] -> if c = natZeroName then SOME 0 else NONE | _ -> NONE`;;
let SOURCE_IS_STR_LIT = new_definition
 `source_isStrLit e <=> match e with ELit (LitStr s) -> T | _ -> F`;;
let SOURCE_MAJOR_LITERAL = new_recursive_definition literal_RECURSION
 `(!r env d n. source_majorLiteral r env d (LitNat n) = INR (source_litToCtorIfNat env (ELit (LitNat n)))) /\
  (!r env d s. source_majorLiteral r env d (LitStr s) =
    if source_strLitSupported env then source_call_whnf r env d (strLitToConstructor s) else INR (ELit (LitStr s)))`;;
let SOURCE_LIT_MAJOR_TO_CTOR = new_definition
 `source_litMajorToCtor r env d e = match e with ELit l -> source_majorLiteral r env d l | _ -> INR e`;;
let SOURCE_PROJ_LIT_TO_CTOR = new_definition
 `source_projLitToCtor r env d e = match e with ELit (LitStr s) ->
    if source_strLitSupported env then source_call_whnf r env d (strLitToConstructor s) else INR e | _ -> INR e`;;
let SOURCE_LIT_MAJOR_NAT = prove
 (`!r env d n. source_litMajorToCtor r env d (ELit (LitNat n)) =
    INR (if source_natLitSupported env then natLitToConstructor n else ELit (LitNat n))`,
  REWRITE_TAC[SOURCE_LIT_MAJOR_TO_CTOR; SOURCE_MAJOR_LITERAL; SOURCE_LIT_TO_CTOR_IF_NAT]);;
let SOURCE_LIT_MAJOR_STR = prove
 (`!r env d s. source_litMajorToCtor r env d (ELit (LitStr s)) =
    if source_strLitSupported env then source_call_whnf r env d (strLitToConstructor s) else INR (ELit (LitStr s))`,
  REWRITE_TAC[SOURCE_LIT_MAJOR_TO_CTOR; SOURCE_MAJOR_LITERAL]);;
let SOURCE_PROJ_NAT_UNCHANGED = prove
 (`!r env d n. source_projLitToCtor r env d (ELit (LitNat n)) = INR (ELit (LitNat n))`,
  REWRITE_TAC[SOURCE_PROJ_LIT_TO_CTOR]);;
let SOURCE_RAW_NAT_ZERO = prove
 (`source_rawNatLit (EConst natZeroName []) = SOME 0`, REWRITE_TAC[SOURCE_RAW_NAT_LIT]);;
let SOURCE_MAJOR_LITERAL_SOUND = prove
 (`!l S cval r env phi d e'. SetTheory S /\ GradedEnvModel S env cval /\
    (!a b. source_call_whnf r env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    source_majorLiteral r env d l = INR e' ==> source_redClaim S cval env phi d (ELit l) e'`,
  MATCH_MP_TAC literal_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MAJOR_LITERAL; SOURCE_LIT_TO_CTOR_IF_NAT] THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN ASM_MESON_TAC[SOURCE_NAT_EXPANSION_CLAIM; SOURCE_RED_REFL];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN ASM_MESON_TAC[SOURCE_STR_EXPANSION_CLAIM; SOURCE_RED_REFL; SOURCE_RED_TRANS]]);;
let SOURCE_LIT_MAJOR_SOUND = prove
 (`!e S cval r env phi d e'. SetTheory S /\ GradedEnvModel S env cval /\
    (!a b. source_call_whnf r env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    source_litMajorToCtor r env d e = INR e' ==> source_redClaim S cval env phi d e e'`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_LIT_MAJOR_TO_CTOR; injectivity "sum"] THEN MESON_TAC[SOURCE_MAJOR_LITERAL_SOUND; SOURCE_RED_REFL]);;
let SOURCE_PROJ_LITERAL_SOUND = prove
 (`!l S cval r env phi d e'. SetTheory S /\ GradedEnvModel S env cval /\
    (!a b. source_call_whnf r env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    source_projLitToCtor r env d (ELit l) = INR e' ==> source_redClaim S cval env phi d (ELit l) e'`,
  MATCH_MP_TAC literal_INDUCT THEN CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROJ_LIT_TO_CTOR; injectivity "sum"] THENL
   [MESON_TAC[SOURCE_RED_REFL];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN ASM_MESON_TAC[SOURCE_STR_EXPANSION_CLAIM; SOURCE_RED_REFL; SOURCE_RED_TRANS]]);;
let SOURCE_PROJ_LIT_SOUND = prove
 (`!e S cval r env phi d e'. SetTheory S /\ GradedEnvModel S env cval /\
    (!a b. source_call_whnf r env d a = INR b ==> source_redClaim S cval env phi d a b) /\
    source_projLitToCtor r env d e = INR e' ==> source_redClaim S cval env phi d e e'`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  TRY(MATCH_ACCEPT_TAC SOURCE_PROJ_LITERAL_SOUND) THEN
  REWRITE_TAC[SOURCE_PROJ_LIT_TO_CTOR; injectivity "sum"] THEN MESON_TAC[SOURCE_PROJ_LITERAL_SOUND; SOURCE_RED_REFL]);;

let source_literal_ops_theorems = [
  "SOURCE_LIT_MAJOR_NAT",SOURCE_LIT_MAJOR_NAT;
  "SOURCE_LIT_MAJOR_STR",SOURCE_LIT_MAJOR_STR;
  "SOURCE_PROJ_NAT_UNCHANGED",SOURCE_PROJ_NAT_UNCHANGED;
  "SOURCE_RAW_NAT_ZERO",SOURCE_RAW_NAT_ZERO;
  "SOURCE_MAJOR_LITERAL_SOUND",SOURCE_MAJOR_LITERAL_SOUND;
  "SOURCE_LIT_MAJOR_SOUND",SOURCE_LIT_MAJOR_SOUND;
  "SOURCE_PROJ_LITERAL_SOUND",SOURCE_PROJ_LITERAL_SOUND;
  "SOURCE_PROJ_LIT_SOUND",SOURCE_PROJ_LIT_SOUND;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE LITERAL OPS VERIFIED] %s\n%!" name) source_literal_ops_theorems;;
