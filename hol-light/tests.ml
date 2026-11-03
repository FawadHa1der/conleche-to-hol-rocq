(* ========================================================================= *)
(* tests.ml: Executable Test Suite for the HOL Light Port of ConLeche        *)
(*                                                                           *)
(* Proves and prints concrete test cases across every layer of the port:     *)
(*   1. Syntactic universe level simplification & equivalence                *)
(*   2. Application spine decomposition (`mkAppN`, `getAppFn`, `getAppArgs`) *)
(*   3. Multi-digit decimal ASCII `natToAscii` / `parseNat` & `stripPrefix`  *)
(*   4. Multi-digit `lean4export` NDJSON `scanLine`                          *)
(*   5. Valid declaration stream acceptance (`checkDecls`) & `MODEL_EXISTS`  *)
(*   6. End-to-end `False` theorem rejection (`NO_FALSE_DECLARATION`)        *)
(* ========================================================================= *)

(* 1. Syntactic Universe Level Normalization & Equivalence Tests *)
let TEST_LEVEL_ISEQUIV = prove
 (`Level_isEquiv (LMax LZero (LSucc (LParam uParamName))) (LSucc (LParam uParamName)) /\
   Level_isEquiv (LIMax (LParam uParamName) LZero) LZero /\
   Level_isEquivList [LMax LZero LZero; LIMax (LParam uParamName) LZero] [LZero; LZero]`,
  REWRITE_TAC[LEVEL_ISEQUIV; LEVEL_SIMPLIFY; LEVEL_COMBINING;
              LEVEL_ISEQUIVLIST; LEVEL_ISEQUIVLIST_HEAD]);;

(* 2. Application Spine Decomposition & Round-Trip Tests *)
let TEST_SPINE_ROUNDTRIP = prove
 (`getAppFn (EApp (EApp (EConst eqName [LZero]) (EBVar 0)) (EBVar 1)) = EConst eqName [LZero] /\
   getAppArgs (EApp (EApp (EConst eqName [LZero]) (EBVar 0)) (EBVar 1)) = [EBVar 0; EBVar 1] /\
   mkAppN (EConst eqName [LZero]) [EBVar 0; EBVar 1] =
   EApp (EApp (EConst eqName [LZero]) (EBVar 0)) (EBVar 1)`,
  REWRITE_TAC[getAppFn; getAppArgs; APPEND; mkAppN]);;

(* 3. Multi-Digit Decimal ASCII Rendering & Parsing Tests *)
let TEST_NATTOASCII_MULTIDIGIT = prove
 (`natToAscii 0 = [48] /\
   digitsVal (natToAscii 42) = 42 /\
   digitsVal (natToAscii 1337) = 1337 /\
   stripPrefixNat tpl_in (APPEND tpl_in (APPEND (natToAscii 1337) tpl_strFalse)) =
   SOME (1337, tpl_strFalse)`,
  REWRITE_TAC[DIGITSVAL_NATTOASCII] THEN
  SIMP_TAC[STRIPPREFIXNAT_APPEND; STARTSWITHNONDIGIT_TPLS] THEN
  REWRITE_TAC[natToAscii; toRevDigits; REVERSE; APPEND; MAP; ADD_CLAUSES]);;

(* 4. Multi-Digit `lean4export` NDJSON `scanLine` Tests *)
let TEST_SCANLINE_MULTIDIGIT = prove
 (`scanLine (line_nameFalse 123) = INR (LRNameStr 123 0 [70; 97; 108; 115; 101]) /\
   scanLine (line_constFalse 456 123) = INR (LRExpr 456 (ERConst 123 [])) /\
   scanLine (line_nameThm 789 999) = INR (LRNameStr 789 0 (natToAscii 999)) /\
   scanLine (line_thm 789 456 321) = INR (LRDecl (DRThm 789 456 321))`,
  REWRITE_TAC[SCANLINE_NAMEFALSE; SCANLINE_CONSTFALSE;
              SCANLINE_NAMETHM; SCANLINE_THM]);;

(* 5. Valid Declaration Stream Acceptance & Model Existence Tests *)
let TEST_VALID_DECL_ACCEPTED = prove
 (`checkDecls ModeVerified (MK_pin_set 0 (ESort LZero) (ESort LZero))
     [DeclBasis BasisFalse; DeclBasis BasisEmpty; DeclBasis BasisEq; DeclBasis BasisNat; DeclBasis BasisQuot] =
   INR (MK_env [q_soundRaw; q_indRaw; q_liftRaw; q_mkRaw; q_raw; n_recRaw; n_succRaw; n_zeroRaw; n_natRaw; e_recRaw; e_reflRaw; eqCI; z_emptyRec; emptyCI; z_falseRec; falseCI] [])`,
  REWRITE_TAC[checkDecls; pin_div; pin_mod; is_sort_expr; installAll; installDeclStep;
              installDeclBody; installBasisKind; checkPendingList; checkPending;
              checkDecl; checkDeclBody; checkBasisKind; verifiedChecks;
              ENV_EMPTY; ENV_FIND; find_const;
              ci_name; toConstantVal; cv_name; falseCI; emptyCI; natCI; quotCI;
              q_installedEnv; q_indEnv; q_liftEnv; q_mkEnv; q_formerEnv;
              q_raw; q_mkRaw; q_liftRaw; q_indRaw; q_soundRaw;
              e_installedEnv; e_reflEnv; e_eqEnv; e_recRaw; e_reflRaw; eqCI;
              z_falseInstalled; z_emptyInstalled; z_falseEnv; z_emptyEnv; z_falseRec; z_emptyRec; z_recRaw;
              n_installedEnv; n_succEnv; n_zeroEnv; n_natEnv; n_add;
              n_natRaw; n_zeroRaw; n_succRaw; n_recRaw;
              eqReflName; eqRecName; eqName; falseName; emptyName; falseRecName; emptyRecName; natName; natZeroName; natSuccName; natRecName; quotMkName; quotLiftName; quotIndName; quotSoundName; quotName;
              injectivity "kname"; injectivity "list"; distinctness "list"; distinctness "kname";
              injectivity "sum"; distinctness "sum";
              injectivity "option"; distinctness "option";
              ARITH_EQ; env_consts; env_tables; sum_bind; FST; SND; is_some]);;

let TEST_VALID_DECL_HAS_MODEL = prove
 (`!S. SetTheory S
       ==> Model S (MK_env [q_soundRaw; q_indRaw; q_liftRaw; q_mkRaw; q_raw; n_recRaw; n_succRaw; n_zeroRaw; n_natRaw; e_recRaw; e_reflRaw; eqCI; z_emptyRec; emptyCI; z_falseRec; falseCI] [])`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MODEL_EXISTS THEN
  MAP_EVERY EXISTS_TAC
    [`MK_pin_set 0 (ESort LZero) (ESort LZero)`;
     `[DeclBasis BasisFalse; DeclBasis BasisEmpty; DeclBasis BasisEq; DeclBasis BasisNat; DeclBasis BasisQuot]`] THEN
  ASM_REWRITE_TAC[TEST_VALID_DECL_ACCEPTED]);;

(* The exact Eq record is required before the quotient block. *)
let TEST_QUOT_REQUIRES_EQ = prove
 (`checkBasisKind BasisQuot Env_empty = INL ErrUnsupported`,
  REWRITE_TAC[checkBasisKind; ENV_EMPTY; ENV_FIND; env_consts; find_const; distinctness "option"]);;
let TEST_QUOT_REJECTS_UNPINNED_EQ = prove
 (`checkBasisKind BasisQuot (MK_env [CIInd (MK_constant_val eqName [uParamName] eqType)] []) = INL ErrUnsupported`,
  REWRITE_TAC[checkBasisKind; ENV_FIND; env_consts; find_const; ci_name; toConstantVal; cv_name;
    CIInd; eqCI; defaultIndCaps; injectivity "option"; injectivity "constant_info";
    injectivity "ind_caps"; injectivity "constant_val"]);;

(* 6. End-to-End `False` Theorem Rejection Test on Multi-Digit Export Chunks *)
let sampleFalseExportChunks = new_definition
  `sampleFalseExportChunks v =
     [APPEND (line_nameFalse 12)
       (CONS 10
         (APPEND (line_constFalse 34 12)
           (CONS 10
             (APPEND (line_nameThm 56 90)
               (CONS 10
                 (APPEND (line_thm 56 34 v) [10]))))))]`;;

let TEST_FALSE_EXPORT_REJECTED = prove
 (`!S v. SetTheory S ==> ?e. runPipeline (sampleFalseExportChunks v) = INL e`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NO_FALSE_DECLARATION THEN
  EXISTS_TAC `S:st_ops` THEN ASM_REWRITE_TAC[jsonWithTheoremFalse; sampleFalseExportChunks] THEN
  MAP_EVERY EXISTS_TAC
    [`[]:(num list) list`; `[]:(num list) list`;
     `[]:(num list) list`; `[]:(num list) list`;
     `[]:num list`; `12`; `34`; `56`; `v:num`; `90`] THEN
  REWRITE_TAC[allNoNewline; concatBytes; joinLines; APPEND_NIL; GSYM APPEND_ASSOC; APPEND]);;

(* Regression: strings retain their bytes, including leading zeros. *)
let TEST_NAME_COMPONENTS_DISTINCT = prove
 (`~(falseName = NStr NAnon [49]) /\
   ~(NStr NAnon [48;49] = NStr NAnon [49]) /\
   ~(NNum NAnon 1 = NStr NAnon [49])`,
  REWRITE_TAC[falseName; injectivity "kname"; distinctness "kname";
              injectivity "list"; distinctness "list"; ARITH_EQ]);;

let TEST_NAME_DIGIT_FACTS = prove
 (`isDigit 48 /\ isDigit 49 /\ ~(isDigit 34) /\ ~(isDigit 44)`,
  REWRITE_TAC[isDigit] THEN CONV_TAC NUM_REDUCE_CONV);;

let TEST_NAME_ZERO_DIGITS = prove
 (`takeDigits (APPEND [48;49] tpl_quoteClose) = ([48;49],tpl_quoteClose)`,
  MATCH_MP_TAC TAKEDIGITS_STARTSWITHNONDIGIT THEN
  REWRITE_TAC[allDigits; TEST_NAME_DIGIT_FACTS; STARTSWITHNONDIGIT_TPLS]);;

let TEST_NAME_ZERO_PREFIX = prove
 (`stripPrefixNat tpl_strPre0 (APPEND tpl_strPre0 (APPEND [48;49] tpl_quoteClose)) =
   SOME (1,tpl_quoteClose)`,
  REWRITE_TAC[stripPrefixNat; STRIPPREFIX_APPEND; is_some; dest_some; parseNat;
    TEST_NAME_ZERO_DIGITS; FST; SND; distinctness "list"; digitsVal; digitsVal_go] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let TEST_NAME_LEADING_ZERO_PRESERVED = prove
 (`scanLine (APPEND tpl_in (APPEND (natToAscii 1)
     (APPEND tpl_strPre0 (APPEND [48;49] tpl_quoteClose)))) =
   INR (LRNameStr 1 0 [48;49])`,
  SIMP_TAC[scanLine; STRIPPREFIXNAT_APPEND; STARTSWITHNONDIGIT_APPEND;
    STARTSWITHNONDIGIT_TPLS; TEST_NAME_ZERO_PREFIX; STRIPPREFIX_APPEND;
    TEST_NAME_ZERO_DIGITS; FST; SND; is_some; dest_some; LET_DEF; LET_END_DEF]);;

let () =
  Printf.printf "\n==================================================================\n";
  Printf.printf "ConLeche HOL Light Executable Test Suite Complete\n";
  List.iter (fun (name, th) ->
    Printf.printf "\n[TEST PASSED] %s:\n  %s\n" name (string_of_thm th))
    [("TEST_NAME_COMPONENTS_DISTINCT", TEST_NAME_COMPONENTS_DISTINCT);
     ("TEST_NAME_LEADING_ZERO_PRESERVED", TEST_NAME_LEADING_ZERO_PRESERVED);
     ("TEST_LEVEL_ISEQUIV", TEST_LEVEL_ISEQUIV);
     ("TEST_SPINE_ROUNDTRIP", TEST_SPINE_ROUNDTRIP);
     ("TEST_NATTOASCII_MULTIDIGIT", TEST_NATTOASCII_MULTIDIGIT);
     ("TEST_SCANLINE_MULTIDIGIT", TEST_SCANLINE_MULTIDIGIT);
     ("TEST_VALID_DECL_ACCEPTED", TEST_VALID_DECL_ACCEPTED);
     ("TEST_VALID_DECL_HAS_MODEL", TEST_VALID_DECL_HAS_MODEL);
     ("TEST_QUOT_REQUIRES_EQ", TEST_QUOT_REQUIRES_EQ);
     ("TEST_QUOT_REJECTS_UNPINNED_EQ", TEST_QUOT_REJECTS_UNPINNED_EQ);
     ("TEST_FALSE_EXPORT_REJECTED", TEST_FALSE_EXPORT_REJECTED)];
  Printf.printf "==================================================================\n%!";;
