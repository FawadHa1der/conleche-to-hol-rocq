(* The exact source literal guards supply actual stored type signatures.
   Literal typing is constructed from graded constant/application rules. *)
open Con_leche;;
open Source_syntax;;
open Source_literals;;
open Spine_model;;
open Graded_context;;
open Graded_kernel;;
open Source_context;;
open Source_claims;;
open Source_constants;;
open Source_inference;;
let SOURCE_MONO_DECL = new_definition
 `source_monoDecl env c ty <=> ?ci. Env_find env c = SOME ci /\ cv_lparams (toConstantVal ci) = [] /\ cv_type (toConstantVal ci) = ty`;;
let SOURCE_POLY_DECL = new_definition
 `source_polyDecl env c ty <=> ?ci p. Env_find env c = SOME ci /\ cv_lparams (toConstantVal ci) = [p] /\ cv_type (toConstantVal ci) = ty p`;;
let SOURCE_MONO_GUARD = prove
 (`!env c ty. source_optGuard (source_monoConstType ty) (Env_find env c) ==> source_monoDecl env c ty`,
  REWRITE_TAC[SOURCE_OPT_GUARD_SPEC; SOURCE_MONO_CONST_SPEC; SOURCE_MONO_DECL]);;
let SOURCE_POLY_GUARD = prove
 (`!env c ty. source_optGuard (source_oneLevelType ty) (Env_find env c) ==> source_polyDecl env c ty`,
  REWRITE_TAC[SOURCE_OPT_GUARD_SPEC; SOURCE_ONE_LEVEL_SPEC; SOURCE_POLY_DECL] THEN MESON_TAC[]);;
let SOURCE_NAT_GUARD = prove
 (`!env. source_natLitSupported env ==>
    source_monoDecl env natName (ESort (LSucc LZero)) /\
    source_monoDecl env natZeroName (EConst natName []) /\
    source_monoDecl env natSuccName (EForall (EConst natName []) (EConst natName []))`,
  REWRITE_TAC[SOURCE_NAT_SUPPORTED; SOURCE_OPT_GUARD_SPEC; SOURCE_NAT_IND_SPEC; SOURCE_NAT_ZERO_SPEC; SOURCE_NAT_SUCC_SPEC;
    SOURCE_MONO_TYPE; SOURCE_MONO_DECL] THEN MESON_TAC[toConstantVal]);;
let SOURCE_STR_GUARD = prove
 (`!env. source_strLitSupported env ==> source_natLitSupported env /\
    source_monoDecl env source_stringName (ESort (LSucc LZero)) /\
    source_monoDecl env stringOfListName source_stringOfListType /\
    source_polyDecl env listName source_listType /\ source_polyDecl env listNilName source_listNilType /\
    source_polyDecl env listConsName source_listConsType /\
    source_monoDecl env charName (ESort (LSucc LZero)) /\ source_monoDecl env charOfNatName source_charOfNatType`,
  REWRITE_TAC[SOURCE_STR_SUPPORTED] THEN MESON_TAC[SOURCE_MONO_GUARD; SOURCE_POLY_GUARD]);;
let SOURCE_GINFER_MONO = prove
 (`!S cval env Gamma c ty. GradedEnvModel S env cval /\ source_monoDecl env c ty /\ instL [] [] ty = ty ==>
    GInferSem S cval env Gamma (EConst c []) ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_MONO_DECL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `c:kname`; `[]:klevel list`; `ci:constant_info`] GINFER_CONST_SOUND) THEN
  ASM_REWRITE_TAC[LENGTH]);;
let SOURCE_GINFER_APPLY = prove
 (`!S cval env Gamma f a A B. SetTheory S /\ GInferSem S cval env Gamma f (EForall A B) /\ GInferSem S cval env Gamma a A ==>
    GInferSem S cval env Gamma (EApp f a) (inst0 B a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
    `f:kexpr`; `a:kexpr`; `EForall A B`; `A:kexpr`; `B:kexpr`; `A:kexpr`] GINFER_APP_SOUND) THEN
  ASM_REWRITE_TAC[GRED_REFL_SOUND; GDEFEQ_REFL_SOUND]);;
let () = Printf.printf "[SOURCE LITERAL SOUND] SOURCE_NAT_CTOR_GINFER\n%!";;
let SOURCE_NAT_CTOR_GINFER = prove
 (`!n S cval env Gamma. SetTheory S /\ GradedEnvModel S env cval /\ source_natLitSupported env ==>
    GInferSem S cval env Gamma (natLitToConstructor n) (EConst natName [])`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_monoDecl env natZeroName (EConst natName []) /\
    source_monoDecl env natSuccName (EForall (EConst natName []) (EConst natName []))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_GUARD]; ALL_TAC; ASM_MESON_TAC[SOURCE_NAT_GUARD]; ALL_TAC] THENL
   [REWRITE_TAC[natLitToConstructor] THEN MATCH_MP_TAC SOURCE_GINFER_MONO THEN
    ASM_REWRITE_TAC[instL; MAP];
    SUBGOAL_THEN `GInferSem S cval env Gamma (EConst natSuccName []) (EForall (EConst natName []) (EConst natName []))` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[instL; MAP]; ALL_TAC] THEN
    SUBGOAL_THEN `GInferSem S cval env Gamma (ELit (LitNat n)) (EConst natName [])` ASSUME_TAC THENL
     [MATCH_MP_TAC GINFER_LITNAT_SOUND THEN ASM_MESON_TAC[SOURCE_NAT_SUPPORTED_WF]; ALL_TAC] THEN
    MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
      `EConst natSuccName []`; `ELit (LitNat n)`; `EConst natName []`; `EConst natName []`] SOURCE_GINFER_APPLY) THEN
    ASM_REWRITE_TAC[natLitToConstructor; inst0; inst; MAP]]);;
let SOURCE_NAT_GINFER = prove
 (`!S cval env Gamma n. SetTheory S /\ GradedEnvModel S env cval /\ source_natLitSupported env ==>
    GInferSem S cval env Gamma (ELit (LitNat n)) (EConst natName [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC GINFER_LITNAT_SOUND THEN
  ASM_MESON_TAC[SOURCE_NAT_SUPPORTED_WF; SOURCE_NAT_CTOR_GINFER]);;
let SOURCE_CLOSED_GINFER_FULL = prove
 (`!S cval env phi d e ty. source_fvarRange e = 0 /\ source_fvarRange ty = 0 /\ source_bvarBound ty = 0 /\
    (!Gamma. GInferSem S cval env Gamma e ty) ==> source_fullClaim S cval env phi d e ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FULL_CLAIM] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; SOURCE_ZERO_RANGE_LEAVES; MEM]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_READ_AT; SOURCE_CLOSE_NO_FVARS; SOURCE_GRADEDTY] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
    `e:kexpr`; `ty:kexpr`; `phi:kname->num`; `rho:num->V`] GINFER_AT) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let SOURCE_NAT_FULL_CLAIM = prove
 (`!S cval env phi d n. SetTheory S /\ GradedEnvModel S env cval /\ source_natLitSupported env ==>
    source_fullClaim S cval env phi d (ELit (LitNat n)) (EConst natName [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_GINFER_FULL THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND] THEN ASM_MESON_TAC[SOURCE_NAT_GINFER]);;
let SOURCE_BODY_NAT_CLAIM = prove
 (`!S cval full r env phi d n. SetTheory S /\ GradedEnvModel S env cval /\ source_natLitSupported env ==>
    source_inferBody full r env d (ELit (LitNat n)) = INR (EConst natName []) /\
    source_fullClaim S cval env phi d (ELit (LitNat n)) (EConst natName [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_BODY] THEN
  MATCH_MP_TAC SOURCE_NAT_FULL_CLAIM THEN ASM_REWRITE_TAC[]);;
let SOURCE_CHAR_LIST_TYPE = new_definition
 `source_charListType = EApp (EConst listName [LZero]) (EConst charName [])`;;
let SOURCE_CHAR_NIL_TYPE = new_definition
 `source_charNilType = EForall (ESort (LSucc LZero)) (EApp (EConst listName [LZero]) (EBVar 0))`;;
let SOURCE_CHAR_CONS_TYPE = new_definition
 `source_charConsType = EForall (ESort (LSucc LZero))
    (EForall (EBVar 0) (EForall (EApp (EConst listName [LZero]) (EBVar 1))
      (EApp (EConst listName [LZero]) (EBVar 2))))`;;
let SOURCE_NIL_TYPE_INST = prove
 (`!p. instL [p] [LZero] (source_listNilType p) = source_charNilType`,
  REWRITE_TAC[SOURCE_LIST_NIL_TYPE; SOURCE_CHAR_NIL_TYPE; instL; MAP; LEVEL_SUBST; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD]);;
let SOURCE_CONS_TYPE_INST = prove
 (`!p. instL [p] [LZero] (source_listConsType p) = source_charConsType`,
  REWRITE_TAC[SOURCE_LIST_CONS_TYPE; SOURCE_CHAR_CONS_TYPE; instL; MAP; LEVEL_SUBST; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD]);;
let SOURCE_GINFER_POLY_ZERO = prove
 (`!S cval env Gamma c ty T. GradedEnvModel S env cval /\ source_polyDecl env c ty /\
    (!p. instL [p] [LZero] (ty p) = T) ==> GInferSem S cval env Gamma (EConst c [LZero]) T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POLY_DECL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
    `c:kname`; `[LZero]`; `ci:constant_info`] GINFER_CONST_SOUND) THEN
  ASM_REWRITE_TAC[LENGTH]);;
let literal_use th rews = ASSUM_LIST(fun hs -> STRIP_ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (SIMP_RULE (hs @ rews) th)));;
let () = Printf.printf "[SOURCE LITERAL SOUND] SOURCE_CHAR_LIST_GINFER\n%!";;
let SOURCE_CHAR_LIST_GINFER = prove
 (`!cs S cval env Gamma. SetTheory S /\ GradedEnvModel S env cval /\ source_strLitSupported env ==>
    GInferSem S cval env Gamma (charListToConstructor cs) source_charListType`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_natLitSupported env /\ source_polyDecl env listNilName source_listNilType /\
    source_polyDecl env listConsName source_listConsType /\
    source_monoDecl env charName (ESort (LSucc LZero)) /\ source_monoDecl env charOfNatName source_charOfNatType`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_STR_GUARD]; ALL_TAC; ASM_MESON_TAC[SOURCE_STR_GUARD]; ALL_TAC] THEN
  SUBGOAL_THEN `GInferSem S cval env Gamma (EConst charName []) (ESort (LSucc LZero))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[instL; LEVEL_SUBST]; ALL_TAC;
    MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[instL; LEVEL_SUBST]; ALL_TAC] THENL
   [SUBGOAL_THEN `GInferSem S cval env Gamma (EConst listNilName [LZero]) source_charNilType` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_GINFER_POLY_ZERO THEN EXISTS_TAC `source_listNilType` THEN ASM_REWRITE_TAC[SOURCE_NIL_TYPE_INST]; ALL_TAC] THEN
    MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
      `EConst listNilName [LZero]`; `EConst charName []`; `ESort (LSucc LZero)`; `EApp (EConst listName [LZero]) (EBVar 0)`] SOURCE_GINFER_APPLY) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_CHAR_NIL_TYPE; charListToConstructor; SOURCE_CHAR_LIST_TYPE; inst0; inst; liftN; MAP; ADD_CLAUSES; LE_0] THEN CONV_TAC NUM_REDUCE_CONV;
    SUBGOAL_THEN `GInferSem S cval env Gamma (EConst listConsName [LZero]) source_charConsType` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_GINFER_POLY_ZERO THEN EXISTS_TAC `source_listConsType` THEN ASM_REWRITE_TAC[SOURCE_CONS_TYPE_INST]; ALL_TAC] THEN
    SUBGOAL_THEN `GInferSem S cval env Gamma (EConst charOfNatName []) source_charOfNatType` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[SOURCE_CHAR_OF_NAT_TYPE; instL; MAP]; ALL_TAC] THEN
    SUBGOAL_THEN `GInferSem S cval env Gamma (ELit (LitNat h)) (EConst natName [])` ASSUME_TAC THENL
     [MATCH_MP_TAC SOURCE_NAT_GINFER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    literal_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
      `EConst charOfNatName []`; `ELit (LitNat h)`; `EConst natName []`; `EConst charName []`] SOURCE_GINFER_APPLY)
      [GSYM SOURCE_CHAR_OF_NAT_TYPE; inst0; inst; MAP] THEN
    literal_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
      `EConst listConsName [LZero]`; `EConst charName []`; `ESort (LSucc LZero)`;
      `EForall (EBVar 0) (EForall (EApp (EConst listName [LZero]) (EBVar 1)) (EApp (EConst listName [LZero]) (EBVar 2)))`] SOURCE_GINFER_APPLY)
      [GSYM SOURCE_CHAR_CONS_TYPE; inst0; inst; liftN; MAP; ADD_CLAUSES; LE_0; GSYM ONE] THEN
    literal_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
      `EApp (EConst listConsName [LZero]) (EConst charName [])`;
      `EApp (EConst charOfNatName []) (ELit (LitNat h))`; `EConst charName []`;
      `EForall source_charListType source_charListType`] SOURCE_GINFER_APPLY)
      [SOURCE_CHAR_LIST_TYPE; inst0; inst; liftN; MAP; ADD_CLAUSES; LE_0; GSYM ONE] THEN
    MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
      `EApp (EApp (EConst listConsName [LZero]) (EConst charName [])) (EApp (EConst charOfNatName []) (ELit (LitNat h)))`;
      `charListToConstructor t`; `source_charListType`; `source_charListType`] SOURCE_GINFER_APPLY) THEN
    ASM_SIMP_TAC[SOURCE_CHAR_LIST_TYPE; inst0; inst; MAP; charListToConstructor]]);;
let () = Printf.printf "[SOURCE LITERAL SOUND] SOURCE_STR_CTOR_GINFER\n%!";;
let SOURCE_STR_CTOR_GINFER = prove
 (`!S cval env Gamma s. SetTheory S /\ GradedEnvModel S env cval /\ source_strLitSupported env ==>
    GInferSem S cval env Gamma (strLitToConstructor s) (EConst source_stringName [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_monoDecl env stringOfListName source_stringOfListType` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STR_GUARD]; ALL_TAC] THEN
  SUBGOAL_THEN `GInferSem S cval env Gamma (EConst stringOfListName []) source_stringOfListType` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GINFER_MONO THEN ASM_REWRITE_TAC[SOURCE_STRING_OF_LIST_TYPE; instL; MAP; LEVEL_SUBST]; ALL_TAC] THEN
  SUBGOAL_THEN `GInferSem S cval env Gamma (charListToConstructor s) source_charListType` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHAR_LIST_GINFER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
    `EConst stringOfListName []`; `charListToConstructor s`; `source_charListType`; `EConst source_stringName []`] SOURCE_GINFER_APPLY) THEN
  ASM_REWRITE_TAC[strLitToConstructor; SOURCE_CHAR_LIST_TYPE; GSYM SOURCE_STRING_OF_LIST_TYPE; inst0; inst; MAP]);;
let SOURCE_STR_GINFER = prove
 (`!S cval env Gamma s. SetTheory S /\ GradedEnvModel S env cval /\ source_strLitSupported env ==>
    GInferSem S cval env Gamma (ELit (LitStr s)) (EConst source_stringName [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC GINFER_LITSTR_SOUND THEN
  ASM_MESON_TAC[SOURCE_STR_SUPPORTED_WF; SOURCE_STR_CTOR_GINFER]);;
let SOURCE_STR_FULL_CLAIM = prove
 (`!S cval env phi d s. SetTheory S /\ GradedEnvModel S env cval /\ source_strLitSupported env ==>
    source_fullClaim S cval env phi d (ELit (LitStr s)) (EConst source_stringName [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_GINFER_FULL THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_BVARBOUND] THEN ASM_MESON_TAC[SOURCE_STR_GINFER]);;
let SOURCE_BODY_STR_CLAIM = prove
 (`!S cval full r env phi d s. SetTheory S /\ GradedEnvModel S env cval /\ source_strLitSupported env ==>
    source_inferBody full r env d (ELit (LitStr s)) = INR (EConst source_stringName []) /\
    source_fullClaim S cval env phi d (ELit (LitStr s)) (EConst source_stringName [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_BODY] THEN
  MATCH_MP_TAC SOURCE_STR_FULL_CLAIM THEN ASM_REWRITE_TAC[]);;
let SOURCE_NAT_CTOR_CLOSED = prove
 (`!n. source_fvarRange (natLitToConstructor n) = 0 /\ source_bvarBound (natLitToConstructor n) = 0`,
  INDUCT_TAC THEN REWRITE_TAC[natLitToConstructor; SOURCE_FVARRANGE; SOURCE_BVARBOUND; MAX; LE_REFL]);;
let SOURCE_CHAR_LIST_CLOSED = prove
 (`!cs. source_fvarRange (charListToConstructor cs) = 0 /\ source_bvarBound (charListToConstructor cs) = 0`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[charListToConstructor; SOURCE_FVARRANGE; SOURCE_BVARBOUND; MAX; LE_REFL]);;
let SOURCE_STR_CTOR_CLOSED = prove
 (`!cs. source_fvarRange (strLitToConstructor cs) = 0 /\ source_bvarBound (strLitToConstructor cs) = 0`,
  REWRITE_TAC[strLitToConstructor; SOURCE_FVARRANGE; SOURCE_BVARBOUND; SOURCE_CHAR_LIST_CLOSED; MAX; LE_REFL]);;
let SOURCE_CLOSED_GRED_CLAIM = prove
 (`!S cval env phi d e e'. source_fvarRange e = 0 /\ source_fvarRange e' = 0 /\ source_bvarBound e' = 0 /\
    (!Gamma. GRedSem S cval env Gamma e e') ==> source_redClaim S cval env phi d e e'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SOURCE_LEAVES_SUB; SOURCE_ZERO_RANGE_LEAVES; MEM]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ASM_SIMP_TAC[SOURCE_READ_AT; SOURCE_CLOSE_NO_FVARS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
    `e:kexpr`; `e':kexpr`; `phi:kname->num`; `rho:num->V`] GRED_AT) THEN ASM_REWRITE_TAC[]);;
let SOURCE_NAT_EXPANSION_CLAIM = prove
 (`!S cval env phi d n. SetTheory S /\ GradedEnvModel S env cval /\ source_natLitSupported env ==>
    source_redClaim S cval env phi d (ELit (LitNat n)) (natLitToConstructor n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_GRED_CLAIM THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_NAT_CTOR_CLOSED] THEN GEN_TAC THEN
  MATCH_MP_TAC GRED_NATLIT_SOUND THEN EXISTS_TAC `EConst natName []` THEN
  MATCH_MP_TAC SOURCE_NAT_CTOR_GINFER THEN ASM_REWRITE_TAC[]);;
let SOURCE_STR_EXPANSION_CLAIM = prove
 (`!S cval env phi d cs. SetTheory S /\ GradedEnvModel S env cval /\ source_strLitSupported env ==>
    source_redClaim S cval env phi d (ELit (LitStr cs)) (strLitToConstructor cs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLOSED_GRED_CLAIM THEN
  REWRITE_TAC[SOURCE_FVARRANGE; SOURCE_STR_CTOR_CLOSED] THEN GEN_TAC THEN
  MATCH_MP_TAC GRED_STRLIT_SOUND THEN EXISTS_TAC `EConst source_stringName []` THEN
  MATCH_MP_TAC SOURCE_STR_CTOR_GINFER THEN ASM_REWRITE_TAC[]);;

let source_literal_sound_theorems = [
  "SOURCE_MONO_GUARD",SOURCE_MONO_GUARD;
  "SOURCE_POLY_GUARD",SOURCE_POLY_GUARD;
  "SOURCE_NAT_GUARD",SOURCE_NAT_GUARD;
  "SOURCE_STR_GUARD",SOURCE_STR_GUARD;
  "SOURCE_GINFER_MONO",SOURCE_GINFER_MONO;
  "SOURCE_GINFER_APPLY",SOURCE_GINFER_APPLY;
  "SOURCE_NAT_CTOR_GINFER",SOURCE_NAT_CTOR_GINFER;
  "SOURCE_NAT_GINFER",SOURCE_NAT_GINFER;
  "SOURCE_CLOSED_GINFER_FULL",SOURCE_CLOSED_GINFER_FULL;
  "SOURCE_NAT_FULL_CLAIM",SOURCE_NAT_FULL_CLAIM;
  "SOURCE_BODY_NAT_CLAIM",SOURCE_BODY_NAT_CLAIM;
  "SOURCE_NIL_TYPE_INST",SOURCE_NIL_TYPE_INST;
  "SOURCE_CONS_TYPE_INST",SOURCE_CONS_TYPE_INST;
  "SOURCE_GINFER_POLY_ZERO",SOURCE_GINFER_POLY_ZERO;
  "SOURCE_CHAR_LIST_GINFER",SOURCE_CHAR_LIST_GINFER;
  "SOURCE_STR_CTOR_GINFER",SOURCE_STR_CTOR_GINFER;
  "SOURCE_STR_GINFER",SOURCE_STR_GINFER;
  "SOURCE_STR_FULL_CLAIM",SOURCE_STR_FULL_CLAIM;
  "SOURCE_BODY_STR_CLAIM",SOURCE_BODY_STR_CLAIM;
  "SOURCE_NAT_CTOR_CLOSED",SOURCE_NAT_CTOR_CLOSED;
  "SOURCE_CHAR_LIST_CLOSED",SOURCE_CHAR_LIST_CLOSED;
  "SOURCE_STR_CTOR_CLOSED",SOURCE_STR_CTOR_CLOSED;
  "SOURCE_CLOSED_GRED_CLAIM",SOURCE_CLOSED_GRED_CLAIM;
  "SOURCE_NAT_EXPANSION_CLAIM",SOURCE_NAT_EXPANSION_CLAIM;
  "SOURCE_STR_EXPANSION_CLAIM",SOURCE_STR_EXPANSION_CLAIM;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE LITERAL SOUND VERIFIED] %s\n%!" name) source_literal_sound_theorems;;
