(* Complete record reconstruction from Scan.scan_record, retaining all
   declaration metadata until the corresponding upstream validation. *)
let full_failure_INDUCT, full_failure_RECURSION = define_type
  "full_failure = FullUndefined num num | FullRebound num num
                | FullInvalid num | FullDeclined num | FullUnknownQuot (num list)
                | FullBadString | FullScanError num (num list)";;
let full_bind = new_definition
  `full_bind (r:full_failure+A) f = match r with INL e -> INL e | INR a -> f a`;;
let full_mapM = new_recursive_definition list_RECURSION
  `(!f. full_mapM f [] = INR []) /\
   (!f x xs. full_mapM f (CONS x xs) = full_bind (f x) (\y.
      full_bind (full_mapM f xs) (\ys. INR (CONS y ys))))`;;
let full_lookup = new_definition
  `full_lookup kind table i = match table_get table i with
    SOME x -> INR x | NONE -> INL (FullUndefined kind i)`;;
let full_name = new_definition `full_name st = full_lookup sk_in (st_names st)`;;
let full_level = new_definition `full_level st = full_lookup sk_il (st_levels st)`;;
let full_expr = new_definition `full_expr st = full_lookup sk_ie (st_exprs st)`;;
let full_fields = new_definition
  `full_fields value = match value with ScanObject fs -> fs | _ -> []`;;
let full_get = new_definition `full_get k value = scan_lookup (full_fields value) k`;;
let full_nat = new_definition `full_nat v = match v with ScanNat n -> n | _ -> 0`;;
let full_string = new_definition `full_string v = match v with ScanStr s -> s | _ -> []`;;
let full_list = new_definition `full_list v = match v with ScanList xs -> xs | _ -> []`;;
let full_num = new_definition
  `full_num k value = match full_get k value with SOME v -> full_nat v | NONE -> 0`;;
let full_str = new_definition
  `full_str k value = match full_get k value with SOME v -> full_string v | NONE -> []`;;
let full_array = new_definition
  `full_array k value = match full_get k value with SOME v -> full_list v | NONE -> []`;;
let full_nums = new_definition `full_nums k value = MAP full_nat (full_array k value)`;;
let full_bool = new_definition
  `full_bool k value <=> full_get k value = SOME (ScanBool T)`;;
let full_nameOf = new_definition
  `full_nameOf st tag value = full_bind (full_name st (full_num sk_pre value)) (\p.
    INR (if tag = sk_str then NStr p (full_str sk_str value) else NNum p (full_num sk_i value)))`;;
let full_levelOf = new_definition
  `full_levelOf st tag value = if tag = sk_succ then
     full_bind (full_level st (full_nat value)) (\u. INR (LSucc u))
   else if tag = sk_param then full_bind (full_name st (full_nat value)) (\n. INR (LParam n))
   else let us = MAP full_nat (full_list value) in
     full_bind (full_level st (HD us)) (\a.
       full_bind (full_level st (HD (TL us))) (\b.
         INR (if tag = sk_max then LMax a b else LIMax a b)))`;;
let full_exprOf = new_definition
  `full_exprOf st tag value =
   if tag = sk_bvar then INR (EBVar (full_nat value)) else
   if tag = sk_sort then full_bind (full_level st (full_nat value)) (\u. INR (ESort u)) else
   if tag = sk_const then full_bind (full_name st (full_num sk_name value)) (\n.
     full_bind (full_mapM (full_level st) (full_nums sk_us value)) (\us. INR (EConst n us))) else
   if tag = sk_app then full_bind (full_expr st (full_num sk_fn value)) (\f.
     full_bind (full_expr st (full_num sk_arg value)) (\a. INR (EApp f a))) else
   if tag = sk_lam \/ tag = sk_forallE then full_bind (full_expr st (full_num sk_type value)) (\t.
     full_bind (full_expr st (full_num sk_body value)) (\b. INR (if tag = sk_lam then ELam t b else EForall t b))) else
   if tag = sk_letE then full_bind (full_expr st (full_num sk_type value)) (\t.
     full_bind (full_expr st (full_num sk_value value)) (\v.
       full_bind (full_expr st (full_num sk_body value)) (\b. INR (ELet t v b)))) else
   if tag = sk_proj then full_bind (full_name st (full_num sk_typeName value)) (\n.
     full_bind (full_expr st (full_num sk_struct value)) (\s. INR (EProj n (full_num sk_idx value) s))) else
   if tag = sk_natVal then INR (ELit (LitNat (full_nat value))) else
     match scan_utf8 (full_string value) with
     | ScanOK cs rest -> INR (ELit (LitStr cs)) | ScanError t r -> INL FullBadString`;;
let full_cvOf = new_definition
  `full_cvOf st value = full_bind (full_name st (full_num sk_name value)) (\n.
    full_bind (full_expr st (full_num sk_type value)) (\t.
      full_bind (full_mapM (full_name st) (full_nums sk_levelParams value)) (\ps.
        INR (MK_constant_val n ps t))))`;;
let full_ruleOf = new_definition
  `full_ruleOf st value = full_bind (full_name st (full_num sk_ctor value)) (\n.
    full_bind (full_expr st (full_num sk_rhs value)) (\rhs.
      INR (MK_rec_rule n (full_num sk_nfields value) rhs)))`;;
let full_piLen = new_recursive_definition expr_RECURSION
  `(!i. full_piLen (EBVar i) = 0) /\
   (!i t. full_piLen (EFVar i t) = 0) /\
   (!u. full_piLen (ESort u) = 0) /\
   (!n us. full_piLen (EConst n us) = 0) /\
   (!f a. full_piLen (EApp f a) = 0) /\
   (!t b. full_piLen (ELam t b) = 0) /\
   (!t b. full_piLen (EForall t b) = SUC (full_piLen b)) /\
   (!t v b. full_piLen (ELet t v b) = 0) /\
   (!lit. full_piLen (ELit lit) = 0) /\
   (!n i s. full_piLen (EProj n i s) = 0)`;;
let full_piResult = new_recursive_definition expr_RECURSION
  `(!i. full_piResult (EBVar i) = EBVar i) /\
   (!i t. full_piResult (EFVar i t) = EFVar i t) /\
   (!u. full_piResult (ESort u) = ESort u) /\
   (!n us. full_piResult (EConst n us) = EConst n us) /\
   (!f a. full_piResult (EApp f a) = EApp f a) /\
   (!t b. full_piResult (ELam t b) = ELam t b) /\
   (!t b. full_piResult (EForall t b) = full_piResult b) /\
   (!t v b. full_piResult (ELet t v b) = ELet t v b) /\
   (!lit. full_piResult (ELit lit) = ELit lit) /\
   (!n i s. full_piResult (EProj n i s) = EProj n i s)`;;
let full_piSortLen = new_recursive_definition expr_RECURSION
  `(!i. full_piSortLen (EBVar i) = NONE) /\
   (!i t. full_piSortLen (EFVar i t) = NONE) /\
   (!u. full_piSortLen (ESort u) = SOME 0) /\
   (!n us. full_piSortLen (EConst n us) = NONE) /\
   (!f a. full_piSortLen (EApp f a) = NONE) /\
   (!t b. full_piSortLen (ELam t b) = NONE) /\
   (!t b. full_piSortLen (EForall t b) = (match full_piSortLen b with NONE -> NONE | SOME n -> SOME (SUC n))) /\
   (!t v b. full_piSortLen (ELet t v b) = NONE) /\
   (!lit. full_piSortLen (ELit lit) = NONE) /\
   (!n i s. full_piSortLen (EProj n i s) = NONE)`;;
let full_lastCtor = new_recursive_definition list_RECURSION
  `(!n cs. full_lastCtor [] n cs = NONE) /\
   (!h ns n cs. full_lastCtor (CONS h ns) n cs = match cs with [] -> NONE
     | CONS c rest -> match full_lastCtor ns n rest with
       SOME found -> SOME found | NONE -> if n = h then SOME c else NONE)`;;
let full_orderType = new_recursive_definition list_RECURSION
  `(!st params allNames allCtors owner j. full_orderType [] st params allNames allCtors owner j = INR []) /\
   (!n ns st params allNames allCtors owner j.
    full_orderType (CONS n ns) st params allNames allCtors owner j =
    match full_lastCtor allNames n allCtors with NONE -> INL (FullInvalid 2)
    | SOME c -> full_bind
      (match full_get sk_cidx c with NONE -> INR one | SOME ci ->
        if full_nat ci = j then INR one else INL (FullInvalid 3)) (\unused.
      full_bind
      (match full_get sk_induct c with NONE -> INR one | SOME iw ->
        full_bind (full_name st (full_nat iw)) (\iwn.
          if iwn = owner then INR one else INL (FullInvalid 4))) (\unused'.
      full_bind (full_expr st (full_num sk_type c)) (\cty.
        if params + full_num sk_numFields c = full_piLen cty then
          full_bind (full_orderType ns st params allNames allCtors owner (SUC j)) (\rest. INR (CONS c rest))
        else INL (FullInvalid 5)))))`;;
let full_orderCtors = new_recursive_definition list_RECURSION
  `(!st params allNames allCtors listed. full_orderCtors [] st params allNames allCtors listed = INR []) /\
   (!owner owners st params allNames allCtors listed.
    full_orderCtors (CONS owner owners) st params allNames allCtors listed = match listed with [] -> INR []
    | CONS ns nss -> full_bind (full_orderType ns st params allNames allCtors owner 0) (\cs.
      full_bind (full_orderCtors owners st params allNames allCtors nss) (\rest. INR (APPEND cs rest))))`;;
let full_validateIndices = new_recursive_definition list_RECURSION
  `(!owner params indices types. full_validateIndices [] owner params indices types = INR one) /\
   (!n ns owner params indices types.
    full_validateIndices (CONS n ns) owner params indices types = match types with [] -> INR one
    | CONS t ts -> full_bind
      (if n = owner then (match full_piSortLen t with NONE -> INR one | SOME k ->
         if params+indices = k then INR one else INL (FullInvalid 10)) else INR one)
      (\unused. full_validateIndices ns owner params indices ts))`;;
let full_kExpected = new_definition
  `full_kExpected types listed ctors = match types,listed,ctors with
  | [t],[[n]],[c] -> (match full_piResult t with
      ESort u -> SOME (full_num sk_numFields c = 0 /\ Level_isEquiv u LZero) | _ -> NONE)
  | _ -> SOME F`;;
let full_validateRec = new_definition
  `full_validateRec st params ntypes nctors kE tyNames tyTypes r =
    full_bind (full_name st (full_num sk_name r)) (\rn.
    if ~(full_num sk_numParams r = params) then INL (FullInvalid 6) else
    if ~(full_num sk_numMotives r = ntypes) then INL (FullInvalid 7) else
    if ~(full_num sk_numMinors r = nctors) then INL (FullInvalid 8) else
    full_bind (match kE with NONE -> INR one | SOME expected ->
      if full_bool sk_k r = expected then INR one else INL (FullInvalid 9)) (\unused.
    match rn with NStr owner s -> if s = [114;101;99] then
      full_validateIndices tyNames owner params (full_num sk_numIndices r) tyTypes else INR one
    | _ -> INR one))`;;
let full_nodup = new_recursive_definition list_RECURSION
  `(full_nodup [] <=> T) /\
   (!h t. full_nodup (CONS h t) <=> ~(MEM h t) /\ full_nodup t)`;;
let full_flat = new_recursive_definition list_RECURSION
  `(full_flat [] = []) /\
   (!h t. full_flat (CONS h t) = APPEND h (full_flat t))`;;
let full_validateInd = new_definition
  `full_validateInd st tys cts rcs =
    if EX (full_bool sk_isUnsafe) tys then INL (FullDeclined 2) else
    let params = if tys = [] then 0 else full_num sk_numParams (HD tys) in
    if ~(ALL (\t. full_num sk_numParams t = params) tys) then INL (FullDeclined 4) else
    full_bind (full_mapM (\t. full_name st (full_num sk_name t)) tys) (\tyNames.
    full_bind (full_mapM (\t. full_expr st (full_num sk_type t)) tys) (\tyTypes.
    full_bind (full_mapM (\t. full_mapM (full_name st) (full_nums sk_ctors t)) tys) (\listed.
    full_bind (full_mapM (\c. full_name st (full_num sk_name c)) cts) (\ctorNames.
    let flat = full_flat listed in
    if ~full_nodup flat then INL (FullInvalid 0) else
    if ~(LENGTH flat = LENGTH cts) then INL (FullInvalid 1) else
    full_bind (full_orderCtors tyNames st params ctorNames cts listed) (\ordered.
    let nested = EX (\t. ~(full_num sk_numNested t = 0)) tys in
    full_bind (full_mapM (full_validateRec st params (LENGTH tys) (LENGTH ordered)
       (full_kExpected tyTypes listed ordered) tyNames tyTypes) (if nested then [] else rcs))
      (\unused. INR (ordered,params)))))))`;;
let full_indBlockOf = new_definition
  `full_indBlockOf st tys cts rcs params =
    full_bind (full_mapM (\t. full_bind (full_cvOf st t) (\cv. INR (CIInd cv))) tys) (\types.
    full_bind (full_mapM (\c. full_bind (full_cvOf st c) (\cv.
      INR (CICtor cv (full_num sk_numParams c) (full_num sk_numFields c)))) cts) (\ctors.
    full_bind (full_mapM (\r.
      full_bind (full_mapM (full_ruleOf st) (full_array sk_rules r)) (\rules.
      full_bind (full_cvOf st r) (\cv.
      INR (CIRec cv
        (full_num sk_numParams r + full_num sk_numMotives r + full_num sk_numMinors r + full_num sk_numIndices r)
        (full_num sk_numParams r + full_num sk_numMotives r + full_num sk_numMinors r) rules)))) rcs) (\recs.
    INR (DeclInd (APPEND types (APPEND ctors recs)) params))))`;;
let full_hint = new_definition
  `full_hint value = match full_get sk_hints value with
    NONE -> HintRegular 0 | SOME h -> match h with
      ScanNat n -> HintRegular n | ScanStr s -> if s = [97;98;98;114;101;118] then HintAbbrev else HintOpaque
      | _ -> HintRegular 0`;;
let full_declOf = new_definition
  `full_declOf st tag value = if tag = sk_inductive then
    let tys = full_array sk_types value in
    let cts = full_array sk_ctors value in
    let rcs = full_array sk_recs value in
    full_bind (full_validateInd st tys cts rcs) (\ordered.
      full_indBlockOf st tys (FST ordered) rcs (SND ordered))
    else full_bind (full_cvOf st value) (\cv.
      if tag = sk_axiom then if full_bool sk_isUnsafe value then INL (FullDeclined 0) else INR (DeclAxiom cv)
      else if tag = sk_def then if full_str sk_safety value = [115;97;102;101] then
        full_bind (full_expr st (full_num sk_value value)) (\v. INR (DeclDefn cv v (full_hint value)))
        else INL (FullDeclined 3)
      else if tag = sk_thm then full_bind (full_expr st (full_num sk_value value)) (\v. INR (DeclThm cv v))
      else if tag = sk_opaque then if full_bool sk_isUnsafe value then INL (FullDeclined 1) else
        full_bind (full_expr st (full_num sk_value value)) (\v. INR (DeclOpaque cv v))
      else let kind = full_str sk_kind value in
        if kind = [116;121;112;101] then INR (DeclQuot QType cv) else
        if kind = [99;116;111;114] then INR (DeclQuot QCtor cv) else
        if kind = [108;105;102;116] then INR (DeclQuot QLift cv) else
        if kind = [105;110;100] then INR (DeclQuot QInd cv) else INL (FullUnknownQuot kind))`;;
let full_fresh = new_definition
  `full_fresh kind table i = if table_bound table i then INL (FullRebound kind i) else INR one`;;
let full_applyLine = new_definition
  `full_applyLine st record = match record with
  | FullIndexed kind i tag value -> if kind = sk_in then
    full_bind (full_nameOf st tag value) (\n.
    full_bind (full_fresh sk_in (st_names st) i) (\unused.
      INR (MK_state_d (CONS (i,n) (st_names st)) (st_levels st) (st_exprs st) (st_decls st))))
    else if kind = sk_il then full_bind (full_fresh sk_il (st_levels st) i) (\unused.
    full_bind (full_levelOf st tag value) (\u.
      INR (MK_state_d (st_names st) (CONS (i,u) (st_levels st)) (st_exprs st) (st_decls st))))
    else full_bind (full_fresh sk_ie (st_exprs st) i) (\unused.
    full_bind (full_exprOf st tag value) (\e.
      INR (MK_state_d (st_names st) (st_levels st) (CONS (i,e) (st_exprs st)) (st_decls st))))
  | FullDeclaration tag value -> full_bind (full_declOf st tag value) (\d.
      INR (MK_state_d (st_names st) (st_levels st) (st_exprs st) (APPEND (st_decls st) [d])))
  | FullHeader -> INR st | FullBlank -> INR st`;;
let full_parseLines = new_recursive_definition list_RECURSION
  `(!st. full_parseLines [] st = INR st) /\
   (!line rest st. full_parseLines (CONS line rest) st = match scan_record line with
     ScanError tag suffix -> INL (FullScanError tag suffix)
     | ScanOK record unread -> full_bind (full_applyLine st record) (\next. full_parseLines rest next))`;;
let full_parseChunks = new_definition
  `full_parseChunks chunks = full_parseLines (splitLines (concatBytes chunks)) StateD_init`;;
let full_pipeline_failure_INDUCT, full_pipeline_failure_RECURSION = define_type
  "full_pipeline_failure = FullFrontendFailure full_failure | FullCheckerFailure kernel_error";;
let full_runPipeline = new_definition
  `full_runPipeline chunks = match builtinPreludeE with
    INL err -> INL (FullCheckerFailure err)
    | INR (prelude,pins) -> match full_parseChunks chunks with
      INL err -> INL (FullFrontendFailure err)
      | INR st -> match preparePrelude prelude (st_decls st) with
        INL err -> INL (FullCheckerFailure err)
        | INR all -> match checkDecls ModeVerified pins all with
          INL err -> INL (FullCheckerFailure err) | INR env -> INR env`;;
let () = Printf.printf "[FULL FRONTEND] proving FULL_CV_FIELD_SWAP\n%!";;
let FULL_CV_FIELD_SWAP = prove
 (`!st a b x y rest. ~(a = b) ==>
    full_cvOf st (ScanObject (CONS (a,x) (CONS (b,y) rest))) =
    full_cvOf st (ScanObject (CONS (b,y) (CONS (a,x) rest)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[full_cvOf; full_num; full_nums; full_array; full_get; full_fields] THEN
  ASM_SIMP_TAC[SCAN_LOOKUP_SWAP]);;
let () = Printf.printf "[FULL FRONTEND] proving FULL_BIND_EQ\n%!";;
let FULL_BIND_EQ = prove
 (`!r f b. full_bind (r:full_failure+A) f = INR (b:B) <=>
    ?a. r = INR a /\ f a = INR b`,
  REPEAT GEN_TAC THEN MP_TAC(ISPEC `r:full_failure+A` (cases "sum")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[full_bind; distinctness "sum"; injectivity "sum"] THEN MESON_TAC[]);;
let () = Printf.printf "[FULL FRONTEND] proving FULL_MAPM_LENGTH\n%!";;
let FULL_MAPM_LENGTH = prove
 (`!xs f ys. full_mapM (f:A->full_failure+B) xs = INR ys ==> LENGTH ys = LENGTH xs`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[full_mapM; injectivity "sum"] THEN
    DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC[LENGTH];
    REPEAT GEN_TAC THEN REWRITE_TAC[full_mapM; FULL_BIND_EQ; injectivity "sum"] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `zs:B list` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))))) THEN
    REWRITE_TAC[LENGTH; SUC_INJ] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `f:A->full_failure+B` THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[FULL FRONTEND] proving FULL_PIPELINE_MODEL_EXISTS\n%!";;
let FULL_PIPELINE_MODEL_EXISTS = prove
 (`!C chunks env. SetTheoryCore (C:V set_core) /\ full_runPipeline chunks = INR env
     ==> Model (ST_ops C) env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[full_runPipeline; builtinPreludeE] THEN
  MP_TAC (ISPEC `full_parseChunks chunks` (cases "sum")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `err:full_failure` SUBST1_TAC)
    (X_CHOOSE_THEN `st:state_d` SUBST1_TAC)) THEN REWRITE_TAC[distinctness "sum"] THEN
  MP_TAC (ISPEC `preparePrelude builtinPreludeDecls (st_decls st)` (cases "sum")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `err:kernel_error` SUBST1_TAC)
    (X_CHOOSE_THEN `ds:kdeclaration list` SUBST1_TAC)) THEN REWRITE_TAC[distinctness "sum"] THEN
  MP_TAC (ISPEC `checkDecls ModeVerified (MK_pin_set 0 (ESort LZero) (ESort LZero)) ds` (cases "sum")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `err:kernel_error` SUBST1_TAC)
    (X_CHOOSE_THEN `out:kenv` (fun th -> ASSUME_TAC th THEN SUBST1_TAC th))) THEN
  REWRITE_TAC[distinctness "sum"; injectivity "sum"] THEN STRIP_TAC THEN
  ASM_MESON_TAC[MODEL_EXISTS_FROM_CORE]);;
let () = Printf.printf "[FULL FRONTEND] proving FULL_APPLYLINE_KEEPS\n%!";;
let FULL_KEEP_UPDATE_TAC =
  REWRITE_TAC[injectivity "sum"] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[KEEPS_DEF; st_names; st_exprs; st_decls; MEM_APPEND] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY (MATCH_MP_TAC TABLE_GET_INSERT_KEEP THEN ASM_REWRITE_TAC[]);;
let FULL_APPLYLINE_KEEPS = prove
 (`!record st st'. full_applyLine st record = INR st' ==> Keeps st st'`,
  MATCH_MP_TAC full_line_INDUCT THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`kind:num`;`i:num`;`tag:num`;`value:scan_value`;`st:state_d`;`st':state_d`] THEN
    REWRITE_TAC[full_applyLine] THEN COND_CASES_TAC THENL
     [SUM_CASES_TAC `full_nameOf st tag value` THEN ASM_REWRITE_TAC[full_bind; full_fresh; distinctness "sum"] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[full_bind; distinctness "sum"] THEN FULL_KEEP_UPDATE_TAC;
      COND_CASES_TAC THENL
       [REWRITE_TAC[full_fresh] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[full_bind; distinctness "sum"] THEN
        SUM_CASES_TAC `full_levelOf st tag value` THEN ASM_REWRITE_TAC[full_bind; distinctness "sum"] THEN FULL_KEEP_UPDATE_TAC;
        REWRITE_TAC[full_fresh] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[full_bind; distinctness "sum"] THEN
        SUM_CASES_TAC `full_exprOf st tag value` THEN ASM_REWRITE_TAC[full_bind; distinctness "sum"] THEN FULL_KEEP_UPDATE_TAC]];
    MAP_EVERY X_GEN_TAC [`tag:num`;`value:scan_value`;`st:state_d`;`st':state_d`] THEN
    REWRITE_TAC[full_applyLine] THEN SUM_CASES_TAC `full_declOf st tag value` THEN
    ASM_REWRITE_TAC[full_bind; distinctness "sum"] THEN FULL_KEEP_UPDATE_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[full_applyLine] THEN FULL_KEEP_UPDATE_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[full_applyLine] THEN FULL_KEEP_UPDATE_TAC]);;
let () = Printf.printf "[FULL FRONTEND] proving FULL_BIND_ASSOC\n%!";;
let FULL_BIND_ASSOC = prove
 (`!r f g. full_bind (full_bind (r:full_failure+A) f) g = full_bind r (\x. full_bind (f x) g)`,
  REPEAT GEN_TAC THEN MP_TAC (ISPEC `r:full_failure+A` (cases "sum")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[full_bind]);;
let () = Printf.printf "[FULL FRONTEND] proving FULL_PARSELINES_APPEND\n%!";;
let FULL_PARSELINES_APPEND = prove
 (`!before after st. full_parseLines (APPEND before after) st =
    full_bind (full_parseLines before st) (\mid. full_parseLines after mid)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND; full_parseLines; full_bind];
    REPEAT GEN_TAC THEN REWRITE_TAC[APPEND; full_parseLines] THEN
    MP_TAC (ISPEC `scan_record (h:num list)` (cases "scan_result")) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[GSYM FULL_BIND_ASSOC] THEN REWRITE_TAC[full_bind]]);;
let () = Printf.printf "[FULL FRONTEND] proving FULL_PARSELINES_KEEPS\n%!";;
let FULL_PARSELINES_KEEPS = prove
 (`!lines st final. full_parseLines lines st = INR final ==> Keeps st final`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[full_parseLines] THENL
   [REWRITE_TAC[injectivity "sum"] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC[KEEPS_REFL];
    MP_TAC (ISPEC `scan_record (h:num list)` (cases "scan_result")) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[FULL_BIND_EQ; distinctness "sum"] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[FULL_APPLYLINE_KEEPS; KEEPS_TRANS]]);;
let () = Printf.printf "[FULL FRONTEND] proving FULL_NO_FALSE_PARSED\n%!";;
let FULL_NO_FALSE_PARSED = prove
 (`!C chunks st n ls v. SetTheoryCore (C:V set_core) /\
    full_parseChunks chunks = INR st /\
    MEM (DeclThm (MK_constant_val n ls (EConst falseName [])) v) (st_decls st)
    ==> ?err. full_runPipeline chunks = INL err`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[full_runPipeline; builtinPreludeE] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC (ISPEC `preparePrelude builtinPreludeDecls (st_decls st)` (cases "sum")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `err:kernel_error` ASSUME_TAC)
    (X_CHOOSE_THEN `ds:kdeclaration list` (fun th -> ASSUME_TAC th THEN SUBST1_TAC th))) THENL
   [EXISTS_TAC `FullCheckerFailure err` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC (ISPEC `checkDecls ModeVerified (MK_pin_set 0 (ESort LZero) (ESort LZero)) ds` (cases "sum")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `err:kernel_error` ASSUME_TAC)
    (X_CHOOSE_THEN `env:kenv` ASSUME_TAC)) THENL
   [EXISTS_TAC `FullCheckerFailure err` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (DeclThm (MK_constant_val n ls (EConst falseName [])) v) ds` ASSUME_TAC THENL
   [MATCH_MP_TAC MEM_PREPAREPRELUDE THEN EXISTS_TAC `builtinPreludeDecls:kdeclaration list` THEN
    EXISTS_TAC `st_decls st` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC (ISPECL [`ST_ops (C:V set_core)`;`MK_pin_set 0 (ESort LZero) (ESort LZero)`;
    `ds:kdeclaration list`;`env:kenv`;`n:kname`;`ls:kname list`;`v:kexpr`] NO_FALSE_THEOREM_ACCEPTED) THEN
  ASM_SIMP_TAC[ST_FROM_CORE]);;
let () =
  assert (List.length (axioms()) = 3);
  List.iter (fun (name,th) -> assert (hyp th = []);
    Printf.printf "[FULL FRONTEND] %s: %s\n%!" name (string_of_thm th))
   ["MODEL_EXISTS",FULL_PIPELINE_MODEL_EXISTS;
    "APPLYLINE_KEEPS",FULL_APPLYLINE_KEEPS;
    "PARSELINES_KEEPS",FULL_PARSELINES_KEEPS;
    "NO_FALSE_PARSED",FULL_NO_FALSE_PARSED];;
