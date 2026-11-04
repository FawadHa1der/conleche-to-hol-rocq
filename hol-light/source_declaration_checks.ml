(* Pure common/value declaration stages from CheckerBase.lean and Checker.lean.
   Presentation strings are abstracted; guard order and error kinds are kept. *)
open Con_leche;;
open Source_syntax;;
open Source_parameters;;
open Source_constants;;
open Source_literals;;
open Source_inference;;
open Source_quick;;
open Source_major;;
open Source_defeq_body;;
let SOURCE_NAME_NODUP = new_recursive_definition list_RECURSION
 `(source_nameNodup ([]:kname list) <=> T) /\
  (!n ns. source_nameNodup (CONS n ns) <=> ~(MEM n ns) /\ source_nameNodup ns)`;;
let SOURCE_RESOLVED = new_definition `source_resolved env n <=> ~(Env_find env n=NONE)`;;
let SOURCE_LITERAL_NAMES = new_recursive_definition literal_RECURSION
 `(!n. source_literalNames (LitNat n)=[natName;natZeroName;natSuccName]) /\
  (!s. source_literalNames (LitStr s)=[natName;natZeroName;natSuccName;source_stringName;stringOfListName;
    listName;listNilName;listConsName;charName;charOfNatName])`;;
let SOURCE_CONSTS_RESOLVE = new_recursive_definition expr_RECURSION
 `(!env i. source_constsResolve env (EBVar i) <=> T) /\
  (!env i ty. source_constsResolve env (EFVar i ty) <=> source_constsResolve env ty) /\
  (!env u. source_constsResolve env (ESort u) <=> T) /\
  (!env c us. source_constsResolve env (EConst c us) <=> source_resolved env c) /\
  (!env f a. source_constsResolve env (EApp f a) <=> source_constsResolve env f /\ source_constsResolve env a) /\
  (!env A b. source_constsResolve env (ELam A b) <=> source_constsResolve env A /\ source_constsResolve env b) /\
  (!env A B. source_constsResolve env (EForall A B) <=> source_constsResolve env A /\ source_constsResolve env B) /\
  (!env A v b. source_constsResolve env (ELet A v b) <=> source_constsResolve env A /\ source_constsResolve env v /\ source_constsResolve env b) /\
  (!env l. source_constsResolve env (ELit l) <=> ALL (source_resolved env) (source_literalNames l)) /\
  (!env sn i e. source_constsResolve env (EProj sn i e) <=> source_resolved env sn /\ source_constsResolve env e)`;;
let SOURCE_STR_LITERAL = new_recursive_definition literal_RECURSION
 `(!n. source_strLiteral (LitNat n) <=> F) /\ (!s. source_strLiteral (LitStr s) <=> T)`;;
let SOURCE_HAS_STR_LIT = new_recursive_definition expr_RECURSION
 `(!i. source_hasStrLit (EBVar i) <=> F) /\
  (!i ty. source_hasStrLit (EFVar i ty) <=> source_hasStrLit ty) /\
  (!u. source_hasStrLit (ESort u) <=> F) /\ (!c us. source_hasStrLit (EConst c us) <=> F) /\
  (!f a. source_hasStrLit (EApp f a) <=> source_hasStrLit f \/ source_hasStrLit a) /\
  (!A b. source_hasStrLit (ELam A b) <=> source_hasStrLit A \/ source_hasStrLit b) /\
  (!A B. source_hasStrLit (EForall A B) <=> source_hasStrLit A \/ source_hasStrLit B) /\
  (!A v b. source_hasStrLit (ELet A v b) <=> source_hasStrLit A \/ source_hasStrLit v \/ source_hasStrLit b) /\
  (!l. source_hasStrLit (ELit l) <=> source_strLiteral l) /\
  (!sn i e. source_hasStrLit (EProj sn i e) <=> source_hasStrLit e)`;;
let SOURCE_MENTIONS_CONST = new_recursive_definition expr_RECURSION
 `(!n i. source_mentionsConst n (EBVar i) <=> F) /\
  (!n i ty. source_mentionsConst n (EFVar i ty) <=> source_mentionsConst n ty) /\
  (!n u. source_mentionsConst n (ESort u) <=> F) /\
  (!n c us. source_mentionsConst n (EConst c us) <=> c=n) /\
  (!n f a. source_mentionsConst n (EApp f a) <=> source_mentionsConst n f \/ source_mentionsConst n a) /\
  (!n A b. source_mentionsConst n (ELam A b) <=> source_mentionsConst n A \/ source_mentionsConst n b) /\
  (!n A B. source_mentionsConst n (EForall A B) <=> source_mentionsConst n A \/ source_mentionsConst n B) /\
  (!n A v b. source_mentionsConst n (ELet A v b) <=> source_mentionsConst n A \/ source_mentionsConst n v \/ source_mentionsConst n b) /\
  (!n l. source_mentionsConst n (ELit l) <=> F) /\
  (!n sn i e. source_mentionsConst n (EProj sn i e) <=> sn=n \/ source_mentionsConst n e)`;;
let SOURCE_UNRESOLVED_KIND = new_definition
 `source_unresolvedKind env e = if (~source_strLitSupported env /\ source_hasStrLit e) \/ source_mentionsConst source_sorryAxName e
    then SourceUnsupported else SourceInvalid`;;
let SOURCE_CHECK_CONSTANT = new_definition
 `source_checkConstantVal r env cv =
    source_bind (source_guard (Env_find env (cv_name cv)=NONE) SourceInvalid SourceDuplicateName) (\unused.
    source_bind (source_guard (~MEM (cv_name cv) source_reservedBasisNames) SourceInvalid SourceReservedName) (\unused.
    source_bind (source_guard (source_nameNodup (cv_lparams cv)) SourceInvalid SourceDuplicateLevels) (\unused.
    source_bind (source_guard (source_bvarBound (cv_type cv)=0) SourceInvalid SourceLooseVariable) (\unused.
    source_bind (source_guard (~source_hasFvar (cv_type cv)) SourceInvalid SourceFreeVariable) (\unused.
    source_bind (source_guard (source_exprParams (cv_lparams cv) (cv_type cv)) SourceInvalid SourceUndeclaredLevel) (\unused.
    source_bind (source_guard (source_constsResolve env (cv_type cv)) (source_unresolvedKind env (cv_type cv)) SourceUnresolvedConstant) (\unused.
    source_bind (source_call_infer r env 0 (cv_type cv)) (\st.
    source_bind (source_ensureSort r env 0 st) (\u. INR T)))))))))`;;
let SOURCE_CHECK_VALUE = new_definition
 `source_checkValue r env cv value =
    source_bind (source_guard (source_bvarBound value=0) SourceInvalid SourceLooseVariable) (\unused.
    source_bind (source_guard (~source_hasFvar value) SourceInvalid SourceFreeVariable) (\unused.
    source_bind (source_guard (source_exprParams (cv_lparams cv) value) SourceInvalid SourceUndeclaredLevel) (\unused.
    source_bind (source_guard (source_constsResolve env value) (source_unresolvedKind env value) SourceUnresolvedConstant) (\unused.
    source_bind (source_call_infer r env 0 value) (\ty.
    source_bind (source_call_defeq r env 0 ty (cv_type cv)) (\ok. source_guard ok SourceInvalid SourceCoreReductionUnsupported))))))`;;
let SOURCE_CHECK_DEFN_VALUE = new_definition
 `source_checkDefnVal r env cv value hint = source_bind (source_checkValue r env cv value)
    (\unused. INR (MK_env (CONS (CIDefn cv value hint) (env_consts env)) (env_tables env)))`;;
let SOURCE_CHECK_OPAQUE_VALUE = new_definition
 `source_checkOpaqueVal r env cv value = source_bind (source_checkValue r env cv value)
    (\unused. INR (MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env)))`;;
let SOURCE_CHECK_THEOREM_VALUE = new_definition
 `source_checkThmVal r env cv value = source_bind (source_call_infer r env 0 (cv_type cv)) (\st.
    source_bind (source_ensureSort r env 0 st) (\u.
    source_bind (source_liftFueled SourceUniverseMismatch (uc_equiv u LZero)) (\ok.
    source_bind (source_guard ok SourceInvalid SourceUniverseMismatch) (\unused.
    source_bind (source_checkValue r env cv value)
      (\unused. INR (MK_env (CONS (CIThm cv) (env_consts env)) (env_tables env)))))))`;;
let SOURCE_GUARD_RUN = prove
 (`!b k site x. source_guard b k site=INR x <=> b /\ x=T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GUARD] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FAIL; distinctness "sum"; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CHECK_CONSTANT_RUN = prove
 (`!r env cv. source_checkConstantVal r env cv=INR T <=>
    Env_find env (cv_name cv)=NONE /\ ~MEM (cv_name cv) source_reservedBasisNames /\ source_nameNodup (cv_lparams cv) /\
    source_bvarBound (cv_type cv)=0 /\ ~source_hasFvar (cv_type cv) /\ source_exprParams (cv_lparams cv) (cv_type cv) /\
    source_constsResolve env (cv_type cv) /\
    ?st u. source_call_infer r env 0 (cv_type cv)=INR st /\ source_ensureSort r env 0 st=INR u`,
  REWRITE_TAC[SOURCE_CHECK_CONSTANT; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN; injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_CHECK_CONSTANT_SCOPE = prove
 (`!r env cv. source_checkConstantVal r env cv=INR T ==> source_closedWithParams (cv_lparams cv) (cv_type cv)`,
  REWRITE_TAC[SOURCE_CHECK_CONSTANT_RUN; SOURCE_CLOSED_WITH_PARAMS; SOURCE_HAS_FVAR] THEN MESON_TAC[]);;
let SOURCE_CHECK_VALUE_RUN = prove
 (`!r env cv value. source_checkValue r env cv value=INR T <=>
    source_bvarBound value=0 /\ ~source_hasFvar value /\ source_exprParams (cv_lparams cv) value /\ source_constsResolve env value /\
    ?ty. source_call_infer r env 0 value=INR ty /\ source_call_defeq r env 0 ty (cv_type cv)=INR T`,
  REWRITE_TAC[SOURCE_CHECK_VALUE; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let SOURCE_CHECK_VALUE_SCOPE = prove
 (`!r env cv value. source_checkValue r env cv value=INR T ==> source_closedWithParams (cv_lparams cv) value`,
  REWRITE_TAC[SOURCE_CHECK_VALUE_RUN; SOURCE_CLOSED_WITH_PARAMS; SOURCE_HAS_FVAR] THEN MESON_TAC[]);;
let SOURCE_CHECK_VALUE_UNIT = prove
 (`!r env cv value x. source_checkValue r env cv value=INR x ==> x=T`,
  REWRITE_TAC[SOURCE_CHECK_VALUE; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN] THEN MESON_TAC[]);;
let SOURCE_CHECK_DEFN_RUN = prove
 (`!r env cv value hint out. source_checkDefnVal r env cv value hint=INR out <=>
    source_checkValue r env cv value=INR T /\ out=MK_env (CONS (CIDefn cv value hint) (env_consts env)) (env_tables env)`,
  REWRITE_TAC[SOURCE_CHECK_DEFN_VALUE; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN MESON_TAC[SOURCE_CHECK_VALUE_UNIT]);;
let SOURCE_CHECK_OPAQUE_RUN = prove
 (`!r env cv value out. source_checkOpaqueVal r env cv value=INR out <=>
    source_checkValue r env cv value=INR T /\ out=MK_env (CONS (CIAxiom cv) (env_consts env)) (env_tables env)`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_VALUE; SOURCE_BIND_SUCCESS; injectivity "sum"] THEN MESON_TAC[SOURCE_CHECK_VALUE_UNIT]);;
let SOURCE_CHECK_THEOREM_RUN = prove
 (`!r env cv value out. source_checkThmVal r env cv value=INR out <=>
    source_checkValue r env cv value=INR T /\ out=MK_env (CONS (CIThm cv) (env_consts env)) (env_tables env) /\
    ?st u. source_call_infer r env 0 (cv_type cv)=INR st /\ source_ensureSort r env 0 st=INR u /\ uc_equiv u LZero=SOME T`,
  REWRITE_TAC[SOURCE_CHECK_THEOREM_VALUE; SOURCE_BIND_SUCCESS; SOURCE_GUARD_RUN; injectivity "sum"] THEN
  MESON_TAC[SOURCE_CHECK_VALUE_UNIT; SOURCE_LIFT_FUELED_TRUE]);;
let SOURCE_UNRESOLVED_STRING_DECLINES = prove
 (`!env e. ~source_strLitSupported env /\ source_hasStrLit e ==> source_unresolvedKind env e=SourceUnsupported`,
  SIMP_TAC[SOURCE_UNRESOLVED_KIND]);;
let SOURCE_UNRESOLVED_SORRY_DECLINES = prove
 (`!env e. source_mentionsConst source_sorryAxName e ==> source_unresolvedKind env e=SourceUnsupported`,
  SIMP_TAC[SOURCE_UNRESOLVED_KIND]);;
let SOURCE_UNRESOLVED_OTHER_REJECTS = prove
 (`!env e. (source_strLitSupported env \/ ~source_hasStrLit e) /\ ~source_mentionsConst source_sorryAxName e ==>
    source_unresolvedKind env e=SourceInvalid`,
  REWRITE_TAC[SOURCE_UNRESOLVED_KIND] THEN MESON_TAC[]);;
let SOURCE_DUPLICATE_BEFORE_RESERVED = prove
 (`!r env cv. ~(Env_find env (cv_name cv)=NONE) ==>
    source_checkConstantVal r env cv=source_fail SourceInvalid SourceDuplicateName`,
  SIMP_TAC[SOURCE_CHECK_CONSTANT; SOURCE_GUARD; SOURCE_FAIL; SOURCE_BIND_INL]);;
let SOURCE_RESERVED_BEFORE_TYPE = prove
 (`!r env cv. Env_find env (cv_name cv)=NONE /\ MEM (cv_name cv) source_reservedBasisNames ==>
    source_checkConstantVal r env cv=source_fail SourceInvalid SourceReservedName`,
  SIMP_TAC[SOURCE_CHECK_CONSTANT; SOURCE_GUARD; SOURCE_FAIL; SOURCE_BIND_INL; SOURCE_BIND_INR]);;
let SOURCE_VALUE_STRING_DECLINE = prove
 (`!r env cv cs. ~source_strLitSupported env /\ ~source_constsResolve env (ELit (LitStr cs)) ==>
    source_checkValue r env cv (ELit (LitStr cs))=source_fail SourceUnsupported SourceUnresolvedConstant`,
  SIMP_TAC[SOURCE_CHECK_VALUE; SOURCE_BVARBOUND; SOURCE_HAS_FVAR; SOURCE_FVARRANGE; SOURCE_EXPR_PARAMS;
    SOURCE_GUARD; SOURCE_BIND_INR; SOURCE_BIND_INL; SOURCE_UNRESOLVED_KIND; SOURCE_HAS_STR_LIT; SOURCE_STR_LITERAL; SOURCE_FAIL]);;
let SOURCE_VALUE_SORRY_DECLINE = prove
 (`!r env cv. Env_find env source_sorryAxName=NONE ==>
    source_checkValue r env cv (EConst source_sorryAxName [])=source_fail SourceUnsupported SourceUnresolvedConstant`,
  SIMP_TAC[SOURCE_CHECK_VALUE; SOURCE_BVARBOUND; SOURCE_HAS_FVAR; SOURCE_FVARRANGE; SOURCE_EXPR_PARAMS; ALL;
    SOURCE_CONSTS_RESOLVE; SOURCE_RESOLVED; SOURCE_GUARD; SOURCE_BIND_INR; SOURCE_BIND_INL; SOURCE_UNRESOLVED_KIND;
    SOURCE_HAS_STR_LIT; SOURCE_MENTIONS_CONST; SOURCE_FAIL]);;
let SOURCE_VALUE_UNKNOWN_REJECT = prove
 (`!r env cv c. Env_find env c=NONE /\ ~(c=source_sorryAxName) ==>
    source_checkValue r env cv (EConst c [])=source_fail SourceInvalid SourceUnresolvedConstant`,
  SIMP_TAC[SOURCE_CHECK_VALUE; SOURCE_BVARBOUND; SOURCE_HAS_FVAR; SOURCE_FVARRANGE; SOURCE_EXPR_PARAMS; ALL;
    SOURCE_CONSTS_RESOLVE; SOURCE_RESOLVED; SOURCE_GUARD; SOURCE_BIND_INR; SOURCE_BIND_INL; SOURCE_UNRESOLVED_KIND;
    SOURCE_HAS_STR_LIT; SOURCE_MENTIONS_CONST; SOURCE_FAIL]);;
let source_declaration_checks_theorems = [
 "SOURCE_VALUE_STRING_DECLINE",SOURCE_VALUE_STRING_DECLINE;
 "SOURCE_VALUE_SORRY_DECLINE",SOURCE_VALUE_SORRY_DECLINE;
 "SOURCE_VALUE_UNKNOWN_REJECT",SOURCE_VALUE_UNKNOWN_REJECT;
 "SOURCE_GUARD_RUN",SOURCE_GUARD_RUN;
 "SOURCE_CHECK_CONSTANT_RUN",SOURCE_CHECK_CONSTANT_RUN;
 "SOURCE_CHECK_CONSTANT_SCOPE",SOURCE_CHECK_CONSTANT_SCOPE;
 "SOURCE_CHECK_VALUE_RUN",SOURCE_CHECK_VALUE_RUN;
 "SOURCE_CHECK_VALUE_SCOPE",SOURCE_CHECK_VALUE_SCOPE;
 "SOURCE_CHECK_VALUE_UNIT",SOURCE_CHECK_VALUE_UNIT;
 "SOURCE_CHECK_DEFN_RUN",SOURCE_CHECK_DEFN_RUN;
 "SOURCE_CHECK_OPAQUE_RUN",SOURCE_CHECK_OPAQUE_RUN;
 "SOURCE_CHECK_THEOREM_RUN",SOURCE_CHECK_THEOREM_RUN;
 "SOURCE_UNRESOLVED_STRING_DECLINES",SOURCE_UNRESOLVED_STRING_DECLINES;
 "SOURCE_UNRESOLVED_SORRY_DECLINES",SOURCE_UNRESOLVED_SORRY_DECLINES;
 "SOURCE_UNRESOLVED_OTHER_REJECTS",SOURCE_UNRESOLVED_OTHER_REJECTS;
 "SOURCE_DUPLICATE_BEFORE_RESERVED",SOURCE_DUPLICATE_BEFORE_RESERVED;
 "SOURCE_RESERVED_BEFORE_TYPE",SOURCE_RESERVED_BEFORE_TYPE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE DECLARATION CHECKS VERIFIED] %s\n%!" name) source_declaration_checks_theorems;;
