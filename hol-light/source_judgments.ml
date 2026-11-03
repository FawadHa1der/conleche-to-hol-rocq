(* Source rule shapes, parameterized by the universe decision procedures.
   The supplied procedures must have the stated soundness laws; their complete
   option-valued implementation is a separate dependency. *)
open Con_leche;;
open Spine_model;;
open Graded_context;;
open Graded_kernel;;
open Graded_eta;;
let SourceUniverseSound = new_definition
 `SourceUniverseSound ueq ueqs <=>
    (!u v phi. ueq u v ==> Level_eval phi u = Level_eval phi v) /\
    (!us vs ks phi n. ueqs us vs ==> Level_substFn phi ks us n = Level_substFn phi ks vs n)`;;
let SOURCE_UNIVERSE_ZERO = prove
 (`!ueq ueqs u. SourceUniverseSound ueq ueqs /\ ueq u LZero ==> Level_isEquiv u LZero`,
  REWRITE_TAC[SourceUniverseSound; LEVEL_ZERO_TEST_EXACT] THEN MESON_TAC[LEVEL_EVAL]);;
let SOURCE_GDEFEQ_SORT = prove
 (`!ueq ueqs S cval env Gamma u v. SourceUniverseSound ueq ueqs /\ ueq u v ==>
    GDefEqSem S cval env Gamma (ESort u) (ESort v)`,
  REWRITE_TAC[SourceUniverseSound; GDefEqSem; interp] THEN MESON_TAC[]);;
let SOURCE_GDEFEQ_CONST = prove
 (`!ueq ueqs S cval env Gamma c us vs. SourceUniverseSound ueq ueqs /\ ueqs us vs ==>
    GDefEqSem S cval env Gamma (EConst c us) (EConst c vs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SourceUniverseSound] THEN STRIP_TAC THEN REWRITE_TAC[GDefEqSem; interp] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]);;
let SOURCE_KERNEL_RULES,SOURCE_KERNEL_INDUCT,SOURCE_KERNEL_CASES = new_inductive_definition
 `(!ueq:klevel->klevel->bool. !ueqs:(klevel list)->(klevel list)->bool. !env Gamma e. SourceRed ueq ueqs env Gamma e e) /\
  (!ueq ueqs env Gamma e1 e2 e3. SourceRed ueq ueqs env Gamma e1 e2 /\ SourceRed ueq ueqs env Gamma e2 e3
    ==> SourceRed ueq ueqs env Gamma e1 e3) /\
  (!ueq ueqs env Gamma f f' a. SourceRed ueq ueqs env Gamma f f' ==> SourceRed ueq ueqs env Gamma (EApp f a) (EApp f' a)) /\
  (!ueq ueqs env Gamma A b a. SourceRed ueq ueqs env Gamma (EApp (ELam A b) a) (inst0 b a)) /\
  (!ueq ueqs env Gamma ty v b. SourceRed ueq ueqs env Gamma (ELet ty v b) (inst0 b v)) /\
  (!ueq ueqs env Gamma c ls ci v. Env_find env c = SOME ci /\ const_value ci = SOME v /\ LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
    ==> SourceRed ueq ueqs env Gamma (EConst c ls) (instL (cv_lparams (toConstantVal ci)) ls v)) /\
  (!ueq ueqs env Gamma n ty. SourceInfer ueq ueqs env Gamma (natLitToConstructor n) ty
    ==> SourceRed ueq ueqs env Gamma (ELit (LitNat n)) (natLitToConstructor n)) /\
  (!ueq ueqs env Gamma s ty. SourceInfer ueq ueqs env Gamma (strLitToConstructor s) ty
    ==> SourceRed ueq ueqs env Gamma (ELit (LitStr s)) (strLitToConstructor s)) /\
  (!ueq ueqs env Gamma e. SourceDefEq ueq ueqs env Gamma e e) /\
  (!ueq ueqs env Gamma a b. SourceDefEq ueq ueqs env Gamma a b ==> SourceDefEq ueq ueqs env Gamma b a) /\
  (!ueq ueqs env Gamma a a' b. SourceRed ueq ueqs env Gamma a a' /\ SourceDefEq ueq ueqs env Gamma a' b ==> SourceDefEq ueq ueqs env Gamma a b) /\
  (!ueq ueqs env Gamma u v. ueq u v ==> SourceDefEq ueq ueqs env Gamma (ESort u) (ESort v)) /\
  (!ueq ueqs env Gamma c us vs. ueqs us vs ==> SourceDefEq ueq ueqs env Gamma (EConst c us) (EConst c vs)) /\
  (!ueq ueqs env Gamma f1 a1 f2 a2. SourceDefEq ueq ueqs env Gamma f1 f2 /\ SourceDefEq ueq ueqs env Gamma a1 a2
    ==> SourceDefEq ueq ueqs env Gamma (EApp f1 a1) (EApp f2 a2)) /\
  (!ueq ueqs env Gamma f1 a1 f2 a2 tf dom cod. SourceDefEq ueq ueqs env Gamma f1 f2 /\ SourceInfer ueq ueqs env Gamma f1 tf /\
    SourceRed ueq ueqs env Gamma tf (EForall dom cod) /\ SourceDefEqIn ueq ueqs env Gamma dom a1 a2
    ==> SourceDefEq ueq ueqs env Gamma (EApp f1 a1) (EApp f2 a2)) /\
  (!ueq ueqs env Gamma A1 B1 A2 B2. SourceDefEq ueq ueqs env Gamma A1 A2 /\ SourceDefEq ueq ueqs env (CONS A2 Gamma) B1 B2
    ==> SourceDefEq ueq ueqs env Gamma (EForall A1 B1) (EForall A2 B2)) /\
  (!ueq ueqs env Gamma A1 b1 A2 b2 t1 t2. SourceDefEq ueq ueqs env Gamma A1 A2 /\ SourceDefEq ueq ueqs env (CONS A2 Gamma) b1 b2 /\
    SourceInfer ueq ueqs env (CONS A2 Gamma) b1 t1 /\ SourceInfer ueq ueqs env (CONS A2 Gamma) b2 t2 /\ SourceDefEq ueq ueqs env (CONS A2 Gamma) t1 t2
    ==> SourceDefEq ueq ueqs env Gamma (ELam A1 b1) (ELam A2 b2)) /\
  (!ueq ueqs env Gamma A1 b1 A2 b2 s u. SourceDefEq ueq ueqs env Gamma A1 A2 /\ SourceDefEq ueq ueqs env (CONS A2 Gamma) b1 b2 /\
    SourceInfer ueq ueqs env Gamma A2 s /\ SourceRed ueq ueqs env Gamma s (ESort u) /\ ueq u LZero
    ==> SourceDefEq ueq ueqs env Gamma (ELam A1 b1) (ELam A2 b2)) /\
  (!ueq ueqs env Gamma A1 b1 A2 b2. SourceDefEq ueq ueqs env Gamma A1 A2 /\ SourceDefEq ueq ueqs env (CONS A2 Gamma) b1 b2 /\ ~(usesVar 0 b1) /\ ~(usesVar 0 b2)
    ==> SourceDefEq ueq ueqs env Gamma (ELam A1 b1) (ELam A2 b2)) /\
  (!ueq ueqs env Gamma A1 b1 b tb A2 B t1. SourceInfer ueq ueqs env Gamma b tb /\ SourceRed ueq ueqs env Gamma tb (EForall A2 B) /\
    SourceDefEq ueq ueqs env Gamma A2 A1 /\ SourceDefEq ueq ueqs env (CONS A1 Gamma) b1 (EApp (liftN 1 0 b) (EBVar 0)) /\
    SourceInfer ueq ueqs env (CONS A1 Gamma) b1 t1 /\ SourceDefEq ueq ueqs env (CONS A1 Gamma) t1 B
    ==> SourceDefEq ueq ueqs env Gamma (ELam A1 b1) b) /\
  (!ueq ueqs env Gamma A1 b1 b tb A2 B s u. SourceInfer ueq ueqs env Gamma b tb /\ SourceRed ueq ueqs env Gamma tb (EForall A2 B) /\
    SourceDefEq ueq ueqs env Gamma A2 A1 /\ SourceDefEq ueq ueqs env (CONS A1 Gamma) b1 (EApp (liftN 1 0 b) (EBVar 0)) /\
    SourceInfer ueq ueqs env Gamma A1 s /\ SourceRed ueq ueqs env Gamma s (ESort u) /\ ueq u LZero
    ==> SourceDefEq ueq ueqs env Gamma (ELam A1 b1) b) /\
  (!ueq ueqs env Gamma a ta tta b u. SourceInfer ueq ueqs env Gamma a ta /\ SourceInfer ueq ueqs env Gamma ta tta /\
    SourceRed ueq ueqs env Gamma tta (ESort u) /\ ueq u LZero ==> SourceDefEq ueq ueqs env Gamma a b) /\
  (!ueq ueqs env Gamma ty a b. SourceDefEq ueq ueqs env Gamma a b ==> SourceDefEqIn ueq ueqs env Gamma ty a b) /\
  (!ueq ueqs env Gamma ty a b. SourceDefEqIn ueq ueqs env Gamma ty a b ==> SourceDefEqIn ueq ueqs env Gamma ty b a) /\
  (!ueq ueqs env Gamma ty D E A1 b1 A2 b2. SourceRed ueq ueqs env Gamma ty (EForall D E) /\ SourceDefEqIn ueq ueqs env (CONS A2 Gamma) E b1 b2
    ==> SourceDefEqIn ueq ueqs env Gamma ty (ELam A1 b1) (ELam A2 b2)) /\
  (!ueq ueqs env Gamma ty D E A1 b1 b. SourceRed ueq ueqs env Gamma ty (EForall D E) /\ SourceDefEqIn ueq ueqs env (CONS A1 Gamma) E b1 (EApp (liftN 1 0 b) (EBVar 0))
    ==> SourceDefEqIn ueq ueqs env Gamma ty (ELam A1 b1) b) /\
  (!ueq ueqs env Gamma i A. ctx_lookup Gamma i = SOME A ==> SourceInfer ueq ueqs env Gamma (EBVar i) (liftN (SUC i) 0 A)) /\
  (!ueq ueqs env Gamma u. SourceInfer ueq ueqs env Gamma (ESort u) (ESort (LSucc u))) /\
  (!ueq ueqs env Gamma c ls ci. Env_find env c = SOME ci /\ LENGTH ls = LENGTH (cv_lparams (toConstantVal ci))
    ==> SourceInfer ueq ueqs env Gamma (EConst c ls) (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci)))) /\
  (!ueq ueqs env Gamma f a tf A B ta. SourceInfer ueq ueqs env Gamma f tf /\ SourceRed ueq ueqs env Gamma tf (EForall A B) /\
    SourceInfer ueq ueqs env Gamma a ta /\ SourceDefEq ueq ueqs env Gamma ta A ==> SourceInfer ueq ueqs env Gamma (EApp f a) (inst0 B a)) /\
  (!ueq ueqs env Gamma A b s bt u. SourceInfer ueq ueqs env Gamma A s /\ SourceRed ueq ueqs env Gamma s (ESort u) /\ SourceInfer ueq ueqs env (CONS A Gamma) b bt
    ==> SourceInfer ueq ueqs env Gamma (ELam A b) (EForall A bt)) /\
  (!ueq ueqs env Gamma A B s t u v. SourceInfer ueq ueqs env Gamma A s /\ SourceRed ueq ueqs env Gamma s (ESort u) /\
    SourceInfer ueq ueqs env (CONS A Gamma) B t /\ SourceRed ueq ueqs env (CONS A Gamma) t (ESort v)
    ==> SourceInfer ueq ueqs env Gamma (EForall A B) (ESort (LIMax u v))) /\
  (!ueq ueqs env Gamma ty v b s tv B u. SourceInfer ueq ueqs env Gamma ty s /\ SourceRed ueq ueqs env Gamma s (ESort u) /\
    SourceInfer ueq ueqs env Gamma v tv /\ SourceDefEq ueq ueqs env Gamma tv ty /\ SourceInfer ueq ueqs env Gamma (inst0 b v) B
    ==> SourceInfer ueq ueqs env Gamma (ELet ty v b) B) /\
  (!ueq ueqs env Gamma n ty. natLit_wf env /\ SourceInfer ueq ueqs env Gamma (natLitToConstructor n) ty ==> SourceInfer ueq ueqs env Gamma (ELit (LitNat n)) ty) /\
  (!ueq ueqs env Gamma s ty. strLit_wf env /\ SourceInfer ueq ueqs env Gamma (strLitToConstructor s) ty ==> SourceInfer ueq ueqs env Gamma (ELit (LitStr s)) ty)`;;

let () = Printf.printf "[SOURCE JUDGMENTS] SOURCE_KERNEL_SOUND\n%!";;
let SOURCE_KERNEL_SOUND = prove
 (`(!ueq ueqs env Gamma e e'. SourceRed ueq ueqs env Gamma e e' ==>
     !S cval. SetTheory S /\ GradedEnvModel S env cval /\ SourceUniverseSound ueq ueqs ==> GRedSem S cval env Gamma e e') /\
   (!ueq ueqs env Gamma a b. SourceDefEq ueq ueqs env Gamma a b ==>
     !S cval. SetTheory S /\ GradedEnvModel S env cval /\ SourceUniverseSound ueq ueqs ==> GDefEqSem S cval env Gamma a b) /\
   (!ueq ueqs env Gamma ty a b. SourceDefEqIn ueq ueqs env Gamma ty a b ==>
     !S cval. SetTheory S /\ GradedEnvModel S env cval /\ SourceUniverseSound ueq ueqs ==> GDefEqInSem S cval env Gamma ty a b) /\
   (!ueq ueqs env Gamma e ty. SourceInfer ueq ueqs env Gamma e ty ==>
     !S cval. SetTheory S /\ GradedEnvModel S env cval /\ SourceUniverseSound ueq ueqs ==> GInferSem S cval env Gamma e ty)`,
  MATCH_MP_TAC SOURCE_KERNEL_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
  [MESON_TAC[GRED_REFL_SOUND];
   MESON_TAC[GRED_TRANS_SOUND];
   MESON_TAC[GRED_APPFN_SOUND];
   MESON_TAC[GRED_BETA_SOUND];
   MESON_TAC[GRED_ZETA_SOUND];
   MESON_TAC[GRED_DELTA_SOUND];
   MESON_TAC[GRED_NATLIT_SOUND];
   MESON_TAC[GRED_STRLIT_SOUND];
   MESON_TAC[GDEFEQ_REFL_SOUND];
   MESON_TAC[GDEFEQ_SYMM_SOUND];
   MESON_TAC[GDEFEQ_REDL_SOUND];
   MESON_TAC[SOURCE_GDEFEQ_SORT];
   MESON_TAC[SOURCE_GDEFEQ_CONST];
   MESON_TAC[GDEFEQ_APP_SOUND];
   MESON_TAC[GDEFEQ_APPIN_SOUND];
   MESON_TAC[GDEFEQ_PI_SOUND];
   MESON_TAC[GDEFEQ_LAM_SOUND];
   MESON_TAC[GDEFEQ_LAMPROP_SOUND; SOURCE_UNIVERSE_ZERO];
   MESON_TAC[GDEFEQ_LAMCONST_SOUND];
   MESON_TAC[GDEFEQ_ETA_SOUND];
   MESON_TAC[GDEFEQ_ETAPROP_SOUND; SOURCE_UNIVERSE_ZERO];
   MESON_TAC[GDEFEQ_PROOFIRREL_SOUND; SOURCE_UNIVERSE_ZERO];
   MESON_TAC[GDEFEQIN_OF_SOUND];
   MESON_TAC[GDEFEQIN_SYMM_SOUND];
   MESON_TAC[GDEFEQIN_LAM_SOUND];
   MESON_TAC[GDEFEQIN_ETA_SOUND];
   MESON_TAC[GINFER_BVAR_SOUND];
   MESON_TAC[GINFER_SORT_SOUND];
   MESON_TAC[GINFER_CONST_SOUND];
   MESON_TAC[GINFER_APP_SOUND];
   MESON_TAC[GINFER_LAM_SOUND];
   MESON_TAC[GINFER_PI_SOUND];
   MESON_TAC[GINFER_LETE_SOUND];
   MESON_TAC[GINFER_LITNAT_SOUND];
   MESON_TAC[GINFER_LITSTR_SOUND]]);;

let SOURCE_RED_SOUND = CONJUNCT1 SOURCE_KERNEL_SOUND;;
let SOURCE_DEFEQ_SOUND = CONJUNCT1 (CONJUNCT2 SOURCE_KERNEL_SOUND);;
let SOURCE_DEFEQIN_SOUND = CONJUNCT1 (CONJUNCT2 (CONJUNCT2 SOURCE_KERNEL_SOUND));;
let SOURCE_INFER_SOUND = CONJUNCT2 (CONJUNCT2 (CONJUNCT2 SOURCE_KERNEL_SOUND));;
let source_judgment_theorems = [
  "SOURCE_UNIVERSE_ZERO",SOURCE_UNIVERSE_ZERO;
  "SOURCE_GDEFEQ_SORT",SOURCE_GDEFEQ_SORT;
  "SOURCE_GDEFEQ_CONST",SOURCE_GDEFEQ_CONST;
  "SOURCE_KERNEL_RULES",SOURCE_KERNEL_RULES;
  "SOURCE_KERNEL_INDUCT",SOURCE_KERNEL_INDUCT;
  "SOURCE_KERNEL_CASES",SOURCE_KERNEL_CASES;
  "SOURCE_KERNEL_SOUND",SOURCE_KERNEL_SOUND;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE JUDGMENTS VERIFIED] %s\n%!" name) source_judgment_theorems;;
