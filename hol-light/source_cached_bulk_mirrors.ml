(* Pure bulk mirrors of CoreC's loops, at the existing source_calls
   record. These are intermediate operations, not replacements for the
   chained pure checker. The later identification must produce a run
   of that original checker, at some independently constructed fuel. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_list_inst;;
open Source_abstract_range;;
let SOURCE_BULK_LAMS_REBUILD = new_recursive_definition list_RECURSION
 `(!d j cur. source_bulkLamsRebuild [] d j cur=cur) /\
  (!ty rest d j cur. source_bulkLamsRebuild(CONS ty rest)d j cur=
   source_bulkLamsRebuild rest d(j-1)(EForall(source_abstractRange d j 0 ty)cur))`;;
let SOURCE_BULK_PIS_REBUILD = new_recursive_definition list_RECURSION
 `(!v. source_bulkPisRebuild [] v=v) /\
  (!u rest v. source_bulkPisRebuild(CONS u rest)v=source_bulkPisRebuild rest(LIMax u v))`;;
let SOURCE_BULK_LAMS_LEAF = new_definition
 `source_bulkLamsLeaf r env d t k fvs stack=
   source_bind(source_call_infer r env(d+k)(source_instantiateList fvs t 0))(\bt.
    INR(source_bulkLamsRebuild stack d(k-1)(source_abstractRange d k 0 bt)))`;;
let SOURCE_BULK_PIS_LEAF = new_definition
 `source_bulkPisLeaf r env d t k fvs stack=
   source_bind(source_call_infer r env(d+k)(source_instantiateList fvs t 0))(\bt.
    source_bind(source_call_whnf r env(d+k)bt)(\wbt.
     match wbt with ESort v -> INR(ESort(source_bulkPisRebuild stack v))
     | _ -> source_fail SourceInvalid SourceFormerSort))`;;
let SOURCE_BULK_LAMS_LOOP = new_recursive_definition num_RECURSION
 `(!r env d t k fvs stack. source_bulkLamsLoop 0 r env d t k fvs stack=
    source_bulkLamsLeaf r env d t k fvs stack) /\
  (!fuel r env d t k fvs stack. source_bulkLamsLoop(SUC fuel)r env d t k fvs stack=
    match t with ELam ty body ->
     let openedTy=source_instantiateList fvs ty 0 in
     source_bind(source_call_infer r env(d+k)openedTy)(\tty.
      source_bind(source_call_whnf r env(d+k)tty)(\wtty.
       match wtty with ESort u -> source_bulkLamsLoop fuel r env d body(SUC k)
        (CONS(EFVar(d+k)openedTy)fvs)(CONS openedTy stack)
       | _ -> source_fail SourceInvalid SourceFormerSort))
    | _ -> source_bulkLamsLeaf r env d t k fvs stack)`;;
let SOURCE_BULK_PIS_LOOP = new_recursive_definition num_RECURSION
 `(!r env d t k fvs stack. source_bulkPisLoop 0 r env d t k fvs stack=
    source_bulkPisLeaf r env d t k fvs stack) /\
  (!fuel r env d t k fvs stack. source_bulkPisLoop(SUC fuel)r env d t k fvs stack=
    match t with EForall ty body ->
     let openedTy=source_instantiateList fvs ty 0 in
     source_bind(source_call_infer r env(d+k)openedTy)(\tty.
      source_bind(source_call_whnf r env(d+k)tty)(\wtty.
       match wtty with ESort u -> source_bulkPisLoop fuel r env d body(SUC k)
        (CONS(EFVar(d+k)openedTy)fvs)(CONS u stack)
       | _ -> source_fail SourceInvalid SourceFormerSort))
    | _ -> source_bulkPisLeaf r env d t k fvs stack)`;;
let SOURCE_BULK_SPINE = new_recursive_definition list_RECURSION
 `(!full r env depth ty accumulated. source_bulkSpine full [] r env depth ty accumulated=
    INR(source_instantiateList accumulated ty 0)) /\
  (!full a rest r env depth ty accumulated.
    source_bulkSpine full(CONS a rest)r env depth ty accumulated=
     match ty with EForall dom body ->
      source_bind
       (if full then source_bind(source_call_infer r env depth a)(\ta.
         source_bind(source_defeqArg r env depth a ta(source_instantiateList accumulated dom 0))(\eq.
          source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)(\unused.
       source_bulkSpine full rest r env depth body(CONS a accumulated))
     | _ -> source_bind(source_call_whnf r env depth(source_instantiateList accumulated ty 0))(\w.
       match w with EForall dom body ->
        source_bind
         (if full then source_bind(source_call_infer r env depth a)(\ta.
           source_bind(source_defeqArg r env depth a ta dom)(\eq.
            source_guard eq SourceInvalid SourceParameterMismatch)) else INR T)(\unused.
         source_bulkSpine full rest r env depth body[a])
       | _ -> source_fail SourceInvalid SourceFormerTelescope))`;;
let SOURCE_BULK_LAMS_LEAF_RUN = prove
 (`!r env d t k fvs stack value.
   source_bulkLamsLeaf r env d t k fvs stack=INR value <=>
   ?bt. source_call_infer r env(d+k)(source_instantiateList fvs t 0)=INR bt /\
    value=source_bulkLamsRebuild stack d(k-1)(source_abstractRange d k 0 bt)`,
  REWRITE_TAC[SOURCE_BULK_LAMS_LEAF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN MESON_TAC[]);;
let SOURCE_BULK_PIS_LEAF_RUN = prove
 (`!r env d t k fvs stack value.
   source_bulkPisLeaf r env d t k fvs stack=INR value <=>
   ?bt v. source_call_infer r env(d+k)(source_instantiateList fvs t 0)=INR bt /\
    source_call_whnf r env(d+k)bt=INR(ESort v) /\ value=ESort(source_bulkPisRebuild stack v)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[SOURCE_BULK_PIS_LEAF;SOURCE_BIND_SUCCESS] THEN
    DISCH_THEN(X_CHOOSE_THEN `bt:kexpr` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC))) THEN
    STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `w:kexpr`(cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FAIL;distinctness "sum";injectivity "sum"]) THEN
    ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_BULK_PIS_LEAF;SOURCE_BIND_INR]]);;
let source_cached_bulk_mirrors_theorems=[
 "SOURCE_BULK_LAMS_LEAF_RUN",SOURCE_BULK_LAMS_LEAF_RUN;
 "SOURCE_BULK_PIS_LEAF_RUN",SOURCE_BULK_PIS_LEAF_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED BULK MIRRORS VERIFIED] %s\n%!" name)source_cached_bulk_mirrors_theorems;;
