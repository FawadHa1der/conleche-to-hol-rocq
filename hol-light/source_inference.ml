(* Complete pinned inference bodies, parametrized by the mutual core calls.
   Error sites retain guard provenance; presentation strings are separate.
   The executable recursion knot and its global invariants remain separate. *)
open Con_leche;;
open Level_compare;;
open Source_syntax;;
open Source_list_inst;;
open Source_literals;;
open Source_claims;;
open Source_parameters;;
open Source_constants;;
open Source_io;;
open Source_io_app;;
open Source_io_let;;
let source_error_kind_INDUCT,source_error_kind_RECURSION = define_type
 "source_error_kind = SourceInvalid | SourceUnsupported | SourceInternal | SourceExhausted";;
let source_error_site_INDUCT,source_error_site_RECURSION = define_type
 "source_error_site = SourceDuplicateName | SourceReservedName | SourceDuplicateLevels | SourceLooseVariable
   | SourceFreeVariable | SourceUndeclaredLevel | SourceUnresolvedConstant | SourceFormerTelescope
   | SourceFormerSort | SourceDomainIndex | SourceParameterMismatch | SourceUniverseMismatch | SourceNoFormer
   | SourceFieldIndex | SourceFieldUniverse | SourceLargePropElimination | SourceCtorTelescope
   | SourceCtorReturn | SourceCtorOpenReturn | SourceFieldResolution | SourceIndexResolution
   | SourceNonValidOccurrence | SourceNegativeOccurrence | SourcePositivityFuel | SourceMissingContainer
   | SourceContainerLevels | SourceContainerParameters | SourceContainerSort | SourceContainerIndex
   | SourceDependentRecursiveField | SourceActiveContainer | SourceContainerLocalVariable | SourceContainerArity
   | SourceMissingHole | SourceUniformOccurrence | SourceCoreReductionUnsupported | SourceNativeNatUnsupported | SourceCoreWhnfLoopFuel";;
let source_error_INDUCT,source_error_RECURSION = define_type
 "source_error = MK_source_error source_error_kind source_error_site";;
let SOURCE_BIND = new_definition
 `source_bind (r:source_error+A) (f:A->source_error+B) = match r with INL e -> INL e | INR a -> f a`;;
let SOURCE_FAIL = new_definition `source_fail kind site = (INL (MK_source_error kind site):source_error+A)`;;
let SOURCE_GUARD = new_definition
 `source_guard b kind site = if b then (INR T:source_error+bool) else source_fail kind site`;;
let source_calls_INDUCT,source_calls_RECURSION = define_type
 "source_calls = MK_source_calls
   (bool->kenv->num->kexpr->(source_error+kexpr))
   (kenv->num->kexpr->(source_error+kexpr))
   (kenv->num->kexpr->(source_error+kexpr))
   (kenv->num->kexpr->kexpr->(source_error+bool))
   (kenv->num->kexpr->kexpr->(source_error+bool))
   (kenv->num->kexpr->(source_error+kexpr))";;
let SOURCE_CALL_WHNFCORE = new_recursive_definition source_calls_RECURSION
 `!wc w i d de io. source_call_whnfcore (MK_source_calls wc w i d de io) = wc`;;
let SOURCE_CALL_WHNF = new_recursive_definition source_calls_RECURSION
 `!wc w i d de io. source_call_whnf (MK_source_calls wc w i d de io) = w`;;
let SOURCE_CALL_INFER = new_recursive_definition source_calls_RECURSION
 `!wc w i d de io. source_call_infer (MK_source_calls wc w i d de io) = i`;;
let SOURCE_CALL_DEFEQ = new_recursive_definition source_calls_RECURSION
 `!wc w i d de io. source_call_defeq (MK_source_calls wc w i d de io) = d`;;
let SOURCE_CALL_DEFEQE = new_recursive_definition source_calls_RECURSION
 `!wc w i d de io. source_call_defeqe (MK_source_calls wc w i d de io) = de`;;
let SOURCE_CALL_INFERIO = new_recursive_definition source_calls_RECURSION
 `!wc w i d de io. source_call_inferio (MK_source_calls wc w i d de io) = io`;;
let SOURCE_IO_VIEW = new_definition
 `source_ioView r = MK_source_calls (source_call_whnfcore r) (source_call_whnf r) (source_call_inferio r)
   (source_call_defeq r) (source_call_defeqe r) (source_call_inferio r)`;;
let SOURCE_ENSURE_SORT = new_definition
 `source_ensureSort r env depth e = source_bind (source_call_whnf r env depth e)
    (\e'. match e' with ESort u -> INR u | _ -> source_fail SourceInvalid SourceFormerSort)`;;
let SOURCE_EAGER_NAME = new_definition `source_eagerReduceName = NStr NAnon [101;97;103;101;114;82;101;100;117;99;101]`;;
let SOURCE_SORRY_NAME = new_definition `source_sorryAxName = NStr NAnon [115;111;114;114;121;65;120]`;;
let SOURCE_IS_EAGER = new_definition
 `source_isEagerReduce e <=> match e with EApp (EApp (EConst c us) t) a -> c = source_eagerReduceName | _ -> F`;;
let SOURCE_DEFEQ_ARG = new_definition
 `source_defeqArg r env depth a ta ty = if source_isEagerReduce a then source_call_defeqe r env depth ta ty else source_call_defeq r env depth ta ty`;;
let SOURCE_UNKNOWN_CONST = new_definition
 `source_unknownConst n = if n = source_sorryAxName then (source_fail SourceUnsupported SourceUnresolvedConstant:source_error+kexpr)
    else source_fail SourceInvalid SourceUnresolvedConstant`;;
let SOURCE_PE_LEVELPARAMS = new_recursive_definition proj_entry_RECURSION
 `!s idx lps np ctor nf body fs ss. source_pe_levelparams (MK_proj_entry s idx lps np ctor nf body fs ss) = lps`;;
let SOURCE_PE_NUMPARAMS = new_recursive_definition proj_entry_RECURSION
 `!s idx lps np ctor nf body fs ss. source_pe_numparams (MK_proj_entry s idx lps np ctor nf body fs ss) = np`;;
let SOURCE_PE_CTOR = new_recursive_definition proj_entry_RECURSION
 `!s idx lps np ctor nf body fs ss. source_pe_ctor (MK_proj_entry s idx lps np ctor nf body fs ss) = ctor`;;
let SOURCE_PE_NUMFIELDS = new_recursive_definition proj_entry_RECURSION
 `!s idx lps np ctor nf body fs ss. source_pe_numfields (MK_proj_entry s idx lps np ctor nf body fs ss) = nf`;;
let SOURCE_PE_BODY = new_recursive_definition proj_entry_RECURSION
 `!s idx lps np ctor nf body fs ss. source_pe_body (MK_proj_entry s idx lps np ctor nf body fs ss) = body`;;
let SOURCE_PE_FIELDSORT = new_recursive_definition proj_entry_RECURSION
 `!s idx lps np ctor nf body fs ss. source_pe_fieldsort (MK_proj_entry s idx lps np ctor nf body fs ss) = fs`;;
let SOURCE_PE_STRUCTSORT = new_recursive_definition proj_entry_RECURSION
 `!s idx lps np ctor nf body fs ss. source_pe_structsort (MK_proj_entry s idx lps np ctor nf body fs ss) = ss`;;
let SOURCE_ENTRY_FIRE_OK = new_definition
 `source_entryFireOk entry us <=> ~(uc_equiv (source_pe_structsort entry) LZero = SOME T) \/
    uc_equiv (uc_subst (source_pe_levelparams entry) us (source_pe_fieldsort entry)) LZero = SOME T`;;
let SOURCE_TYPE_AT = new_definition
 `source_typeAt entry us targs pe = source_instantiateList (CONS pe (REVERSE targs))
    (source_instantiateLevels (source_pe_levelparams entry) us (source_pe_body entry)) 0`;;
let SOURCE_INFER_PROJECTION = new_definition
 `source_inferProjection env sn i pe te = match getAppFn te with
   EConst cn us -> (match Env_findProj env cn i with
    NONE -> source_fail SourceUnsupported SourceMissingContainer
    | SOME entry -> if cn = sn /\ LENGTH (getAppArgs te) = source_pe_numparams entry /\
        LENGTH us = LENGTH (source_pe_levelparams entry) then
        source_bind (source_guard (source_entryFireOk entry us) SourceInvalid SourceLargePropElimination)
          (\ignored. INR (source_typeAt entry us (getAppArgs te) pe))
      else source_fail SourceUnsupported SourceMissingContainer)
   | _ -> source_fail SourceUnsupported SourceMissingContainer`;;
let SOURCE_INFER_BODY = new_recursive_definition expr_RECURSION
 `(!full r env depth i. source_inferBody full r env depth (EBVar i) = source_fail SourceUnsupported SourceCoreReductionUnsupported) /\
  (!full r env depth i ty. source_inferBody full r env depth (EFVar i ty) = if i < depth then INR ty else source_fail SourceInvalid SourceFreeVariable) /\
  (!full r env depth u. source_inferBody full r env depth (ESort u) = INR (ESort (LSucc u))) /\
  (!full r env depth c us. source_inferBody full r env depth (EConst c us) = match Env_find env c with
    NONE -> source_unknownConst c | SOME ci ->
      source_bind (source_guard (LENGTH us = LENGTH (cv_lparams (toConstantVal ci))) SourceInvalid SourceContainerLevels)
        (\ignored. INR (source_instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci))))) /\
  (!full r env depth f a. source_inferBody full r env depth (EApp f a) =
    source_bind (source_call_infer r env depth f) (\tf.
      source_bind (source_call_whnf r env depth tf) (\tf'. match tf' with
        EForall ty b -> source_bind
          (if full then source_bind (source_call_infer r env depth a) (\ta.
             source_bind (source_defeqArg r env depth a ta ty) (\eq. source_guard eq SourceInvalid SourceParameterMismatch))
           else INR T) (\ignored. INR (source_inst1 a 0 b))
        | _ -> source_fail SourceInvalid SourceFormerTelescope))) /\
  (!full r env depth ty b. source_inferBody full r env depth (ELam ty b) =
    source_bind (if full then source_bind (source_call_infer r env depth ty) (\tyType.
      source_bind (source_ensureSort r env depth tyType) (\ignored. INR T)) else INR T) (\ignored.
      source_bind (source_call_infer r env (SUC depth) (source_inst1 (EFVar depth ty) 0 b))
        (\bt. INR (EForall ty (source_abstract1 depth 0 bt))))) /\
  (!full r env depth ty b. source_inferBody full r env depth (EForall ty b) =
    source_bind (source_call_infer r env depth ty) (\tyType.
      source_bind (source_ensureSort r env depth tyType) (\u.
        source_bind (source_call_infer r env (SUC depth) (source_inst1 (EFVar depth ty) 0 b)) (\bt.
          source_bind (source_ensureSort r env (SUC depth) bt) (\v. INR (ESort (LIMax u v))))))) /\
  (!full r env depth ty v b. source_inferBody full r env depth (ELet ty v b) =
    source_bind (if full then source_bind (source_call_infer r env depth ty) (\tyType.
      source_bind (source_ensureSort r env depth tyType) (\ignored.
        source_bind (source_call_infer r env depth v) (\tv.
          source_bind (source_call_defeq r env depth tv ty) (\eq. source_guard eq SourceInvalid SourceParameterMismatch)))) else INR T)
      (\ignored. source_call_infer r env depth (source_inst1 v 0 b))) /\
  (!full r env depth l. source_inferBody full r env depth (ELit l) = match l with
    LitNat n -> if source_natLitSupported env then INR (EConst natName []) else source_fail SourceInvalid SourceUnresolvedConstant
    | LitStr s -> if source_strLitSupported env then INR (EConst source_stringName []) else source_fail SourceUnsupported SourceUnresolvedConstant) /\
  (!full r env depth sn i pe. source_inferBody full r env depth (EProj sn i pe) =
    source_bind (source_call_infer r env depth pe) (\te.
      source_bind (source_call_whnf r env depth te) (\te'. source_inferProjection env sn i pe te')))`;;
let SOURCE_INFER_FULL_BODY = new_definition `source_inferFullBody r env depth e = source_inferBody T r env depth e`;;
let SOURCE_INFER_ONLY_BODY = new_definition `source_inferOnlyBody r env depth e = source_inferBody F r env depth e`;;
let SOURCE_BIND_INR = prove (`!x f. source_bind (INR x:source_error+A) f = f x`, REWRITE_TAC[SOURCE_BIND]);;
let SOURCE_BIND_INL = prove (`!e f. source_bind (INL e:source_error+A) f = INL e`, REWRITE_TAC[SOURCE_BIND]);;
let SOURCE_IO_VIEW_INFER = prove
 (`!r. source_call_infer (source_ioView r) = source_call_inferio r /\ source_call_inferio (source_ioView r) = source_call_inferio r`,
  REWRITE_TAC[SOURCE_IO_VIEW; SOURCE_CALL_INFER; SOURCE_CALL_INFERIO]);;
let SOURCE_IO_VIEW_IDEMPOTENT = prove
 (`!r. source_ioView (source_ioView r) = source_ioView r`,
  REWRITE_TAC[SOURCE_IO_VIEW; SOURCE_CALL_WHNFCORE; SOURCE_CALL_WHNF; SOURCE_CALL_INFER; SOURCE_CALL_DEFEQ; SOURCE_CALL_DEFEQE; SOURCE_CALL_INFERIO]);;
let SOURCE_BODY_IO_LAMBDA = prove
 (`!r env d A body. source_inferOnlyBody r env d (ELam A body) =
    source_bind (source_call_infer r env (SUC d) (source_inst1 (EFVar d A) 0 body))
      (\ty. INR (EForall A (source_abstract1 d 0 ty)))`,
  REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_BODY; SOURCE_BIND_INR]);;
let SOURCE_BODY_IO_LET = prove
 (`!r env d A v body. source_inferOnlyBody r env d (ELet A v body) = source_call_infer r env d (source_inst1 v 0 body)`,
  REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_BODY; SOURCE_BIND_INR]);;
let SOURCE_BODY_IO_APPLICATION = prove
 (`!r env d f a tf A B. source_call_infer r env d f = INR tf /\ source_call_whnf r env d tf = INR (EForall A B) ==>
    source_inferOnlyBody r env d (EApp f a) = INR (source_inst1 a 0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_ONLY_BODY; SOURCE_INFER_BODY; SOURCE_BIND_INR]);;
let SOURCE_BODY_FULL_APPLICATION = prove
 (`!r env d f a tf A B ta. source_call_infer r env d f = INR tf /\ source_call_whnf r env d tf = INR (EForall A B) /\
    source_call_infer r env d a = INR ta /\ source_defeqArg r env d a ta A = INR T ==>
    source_inferFullBody r env d (EApp f a) = INR (source_inst1 a 0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; SOURCE_BIND_INR; SOURCE_GUARD]);;
let SOURCE_BODY_FULL_APPLICATION_REJECTS = prove
 (`!r env d f a tf A B ta. source_call_infer r env d f = INR tf /\ source_call_whnf r env d tf = INR (EForall A B) /\
    source_call_infer r env d a = INR ta /\ source_defeqArg r env d a ta A = INR F ==>
    source_inferFullBody r env d (EApp f a) = source_fail SourceInvalid SourceParameterMismatch`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_FULL_BODY; SOURCE_INFER_BODY; SOURCE_BIND_INR; SOURCE_GUARD; SOURCE_FAIL; SOURCE_BIND_INL]);;
let SOURCE_BODY_FVAR = prove
 (`!full r env d i ty. source_inferBody full r env d (EFVar i ty) = if i < d then INR ty else source_fail SourceInvalid SourceFreeVariable`,
  REWRITE_TAC[SOURCE_INFER_BODY]);;
let SOURCE_BODY_CONST = prove
 (`!full r env d c us ci. Env_find env c = SOME ci /\ LENGTH us = LENGTH (cv_lparams (toConstantVal ci)) ==>
    source_inferBody full r env d (EConst c us) = INR (source_instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_INFER_BODY; SOURCE_GUARD; SOURCE_BIND_INR]);;
let SOURCE_BODY_PROJECTION = prove
 (`!env sn i pe te cn us entry. getAppFn te = EConst cn us /\ Env_findProj env cn i = SOME entry /\ cn = sn /\
    LENGTH (getAppArgs te) = source_pe_numparams entry /\ LENGTH us = LENGTH (source_pe_levelparams entry) /\ source_entryFireOk entry us ==>
    source_inferProjection env sn i pe te = INR (source_typeAt entry us (getAppArgs te) pe)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(cn:kname) = sn` THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INFER_PROJECTION; SOURCE_GUARD; SOURCE_BIND_INR]);;
let SOURCE_BODY_LAMBDA_CLAIM = prove
 (`!S cval r env phi d A body ty. SetTheory S /\
    source_call_infer r env (SUC d) (source_inst1 (EFVar d A) 0 body) = INR ty /\
    source_ioClaim S cval env phi (SUC d) (source_inst1 (EFVar d A) 0 body) ty ==>
    source_inferOnlyBody r env d (ELam A body) = INR (EForall A (source_abstract1 d 0 ty)) /\
    source_ioClaim S cval env phi d (ELam A body) (EForall A (source_abstract1 d 0 ty))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_BODY_IO_LAMBDA; SOURCE_BIND_INR] THEN
  MATCH_MP_TAC SOURCE_IO_LAMBDA THEN ASM_REWRITE_TAC[]);;
let SOURCE_BODY_LET_CLAIM = prove
 (`!S cval r env phi d A v body ty. source_call_infer r env d (source_inst1 v 0 body) = INR ty /\
    source_ioClaim S cval env phi d (source_inst1 v 0 body) ty ==>
    source_inferOnlyBody r env d (ELet A v body) = INR ty /\ source_ioClaim S cval env phi d (ELet A v body) ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_BODY_IO_LET] THEN MATCH_MP_TAC SOURCE_IO_LET THEN ASM_REWRITE_TAC[]);;
let SOURCE_EAGER_ARGUMENT = prove
 (`!r env depth us ty a ta A. source_defeqArg r env depth (EApp (EApp (EConst source_eagerReduceName us) ty) a) ta A =
    source_call_defeqe r env depth ta A`,
  REWRITE_TAC[SOURCE_DEFEQ_ARG; SOURCE_IS_EAGER]);;
let SOURCE_UNKNOWN_SORRY = prove
 (`source_unknownConst source_sorryAxName = source_fail SourceUnsupported SourceUnresolvedConstant`, REWRITE_TAC[SOURCE_UNKNOWN_CONST]);;
let SOURCE_BODY_SORT_CLAIM = prove
 (`!S cval full r env phi d u. SetTheory S ==>
    source_inferBody full r env d (ESort u) = INR (ESort (LSucc u)) /\ source_fullClaim S cval env phi d (ESort u) (ESort (LSucc u))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INFER_BODY] THEN
  MATCH_MP_TAC SOURCE_FULL_SORT THEN ASM_REWRITE_TAC[]);;
let SOURCE_BODY_FVAR_CLAIM = prove
 (`!S cval full r env phi d i ty. source_frame d (EFVar i ty) ==>
    source_inferBody full r env d (EFVar i ty) = INR ty /\ source_fullClaim S cval env phi d (EFVar i ty) ty`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN `i < d` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME; SOURCE_WSCOPED]; ASM_REWRITE_TAC[SOURCE_INFER_BODY; SOURCE_FULL_FVAR]]);;
let SOURCE_BODY_CONST_CLAIM = prove
 (`!S cval full r env phi d c us ci. GradedEnvModel S env cval /\ Env_find env c = SOME ci /\
    LENGTH us = LENGTH (cv_lparams (toConstantVal ci)) /\
    source_closedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci)) ==>
    source_inferBody full r env d (EConst c us) = INR (source_instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci))) /\
    source_fullClaim S cval env phi d (EConst c us) (source_instantiateLevels (cv_lparams (toConstantVal ci)) us (cv_type (toConstantVal ci)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_BODY_CONST THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_CONSTANT_INFER THEN ASM_REWRITE_TAC[]]);;
let SOURCE_BODY_APPLICATION_CLAIM = prove
 (`!S cval r env phi d f a tf A B. SetTheory S /\ source_call_infer r env d f = INR tf /\
    source_call_whnf r env d tf = INR (EForall A B) /\ source_ioClaim S cval env phi d f tf /\
    source_redClaim S cval env phi d tf (EForall A B) /\ (!X Y. tf = EForall X Y ==> EForall A B = tf) ==>
    source_inferOnlyBody r env d (EApp f a) = INR (source_inst1 a 0 B) /\ source_ioClaim S cval env phi d (EApp f a) (source_inst1 a 0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_BODY_IO_APPLICATION THEN MAP_EVERY EXISTS_TAC [`tf:kexpr`; `A:kexpr`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_IO_APPLICATION THEN MAP_EVERY EXISTS_TAC [`tf:kexpr`; `A:kexpr`] THEN ASM_REWRITE_TAC[]]);;
let source_inference_theorems = [
  "SOURCE_BIND_INR",SOURCE_BIND_INR;
  "SOURCE_BIND_INL",SOURCE_BIND_INL;
  "SOURCE_IO_VIEW_INFER",SOURCE_IO_VIEW_INFER;
  "SOURCE_IO_VIEW_IDEMPOTENT",SOURCE_IO_VIEW_IDEMPOTENT;
  "SOURCE_BODY_IO_LAMBDA",SOURCE_BODY_IO_LAMBDA;
  "SOURCE_BODY_IO_LET",SOURCE_BODY_IO_LET;
  "SOURCE_BODY_IO_APPLICATION",SOURCE_BODY_IO_APPLICATION;
  "SOURCE_BODY_FULL_APPLICATION",SOURCE_BODY_FULL_APPLICATION;
  "SOURCE_BODY_FULL_APPLICATION_REJECTS",SOURCE_BODY_FULL_APPLICATION_REJECTS;
  "SOURCE_BODY_FVAR",SOURCE_BODY_FVAR;
  "SOURCE_BODY_CONST",SOURCE_BODY_CONST;
  "SOURCE_BODY_PROJECTION",SOURCE_BODY_PROJECTION;
  "SOURCE_BODY_LAMBDA_CLAIM",SOURCE_BODY_LAMBDA_CLAIM;
  "SOURCE_BODY_LET_CLAIM",SOURCE_BODY_LET_CLAIM;
  "SOURCE_EAGER_ARGUMENT",SOURCE_EAGER_ARGUMENT;
  "SOURCE_UNKNOWN_SORRY",SOURCE_UNKNOWN_SORRY;
  "SOURCE_BODY_SORT_CLAIM",SOURCE_BODY_SORT_CLAIM;
  "SOURCE_BODY_FVAR_CLAIM",SOURCE_BODY_FVAR_CLAIM;
  "SOURCE_BODY_CONST_CLAIM",SOURCE_BODY_CONST_CLAIM;
  "SOURCE_BODY_APPLICATION_CLAIM",SOURCE_BODY_APPLICATION_CLAIM;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[SOURCE INFERENCE VERIFIED] %s\n%!" name) source_inference_theorems;;
