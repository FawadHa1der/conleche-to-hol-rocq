(* Pinned source lazy delta loops and complete equality body. The concrete
   mutual recursion is tied in source_knot; semantic closure is separate. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_eta;;
open Source_native;;
open Source_delta;;
open Source_whnf_core;;
open Source_certificates;;
let SOURCE_HAS_FVAR = new_definition `source_hasFvar e <=> ~(source_fvarRange e=0)`;;
let SOURCE_HAS_FVAR_CLAUSES = prove
 (`(!i. ~source_hasFvar (EBVar i)) /\ (!i ty. source_hasFvar (EFVar i ty)) /\
   (!u. ~source_hasFvar (ESort u)) /\ (!c us. ~source_hasFvar (EConst c us)) /\
   (!f a. source_hasFvar (EApp f a) <=> source_hasFvar f \/ source_hasFvar a) /\
   (!A b. source_hasFvar (ELam A b) <=> source_hasFvar A \/ source_hasFvar b) /\
   (!A b. source_hasFvar (EForall A b) <=> source_hasFvar A \/ source_hasFvar b) /\
   (!A v b. source_hasFvar (ELet A v b) <=> source_hasFvar A \/ source_hasFvar v \/ source_hasFvar b) /\
   (!l. ~source_hasFvar (ELit l)) /\ (!sn i e. source_hasFvar (EProj sn i e) <=> source_hasFvar e)`,
  REWRITE_TAC[SOURCE_HAS_FVAR; SOURCE_FVARRANGE; LEVEL_MAX_ZERO; NOT_SUC] THEN MESON_TAC[]);;
let SOURCE_IS_BOOL_TRUE = new_definition
 `source_isBoolTrue e <=> e = EConst source_boolTrueName []`;;
let SOURCE_BOOL_TRUE_SHORTCUT = new_definition
 `source_boolTrueShortcut r env d a = source_bind (source_call_whnf r env d a) (\w. INR (source_isBoolTrue w))`;;
let SOURCE_IS_NAT_ZERO = new_definition
 `source_isNatZero e <=> e = ELit (LitNat 0) \/ e = EConst natZeroName []`;;
let SOURCE_IS_LIT = new_definition `source_isLit e <=> ?l. e = ELit l`;;
let SOURCE_NAT_PRED = new_definition
 `source_natPred e = match e with ELit (LitNat n) -> if n=0 then NONE else SOME (ELit (LitNat (PRE n)))
    | EApp (EConst c []) x -> if c=natSuccName then SOME x else NONE | _ -> NONE`;;
let SOURCE_DEFEQ_OFFSET = new_definition
 `source_defeqOffset r env d a b = if source_isNatZero a /\ source_isNatZero b then INR (SOME T) else
    if source_isLit a /\ source_isLit b then INR NONE else match source_natPred a,source_natPred b with
      SOME x,SOME y -> source_bind (source_call_defeq r env d x y) (\ok. INR (SOME ok)) | _ -> INR NONE`;;
let SOURCE_HEAD_IS_PROJ = new_definition
 `source_headIsProj e <=> match getAppFn e with EProj sn i sub -> T | _ -> F`;;
let SOURCE_TRY_UNFOLD_PROJ_APP = new_definition
 `source_tryUnfoldProjApp r env d e = if source_headIsProj e then
    source_bind (source_call_whnfcore r F env d e) (\e'. INR (if e'=e then NONE else SOME e')) else INR NONE`;;
let source_delta_step_INDUCT,source_delta_step_RECURSION = define_type
 "source_delta_step = SourceDeltaCont kexpr kexpr | SourceDeltaEq | SourceDeltaDiff | SourceDeltaUnknown";;
let SOURCE_DELTA_QUICK = new_definition
 `source_deltaQuick mode r env d a b = source_bind (source_quickDefEq mode r env d a b)
    (\q. INR (match q with SOME T -> SourceDeltaEq | SOME F -> SourceDeltaDiff | NONE -> SourceDeltaCont a b))`;;
let SOURCE_HINT_LT = new_definition
 `source_hintLt a b <=> match a,b with
    _,HintOpaque -> F | HintAbbrev,_ -> F | HintOpaque,_ -> T | _,HintAbbrev -> T | HintRegular h,HintRegular k -> h<k`;;
let SOURCE_SAME_REGULAR = new_definition
 `source_sameRegular a b <=> match a,b with HintRegular h,HintRegular k -> h=k | _ -> F`;;
let SOURCE_DELTA_LEFT = new_definition
 `source_deltaLeft mode r env d a b = match source_unfoldDefinition env a with SOME a2 ->
    source_bind (source_call_whnfcore r T env d a2) (\a3. source_deltaQuick mode r env d a3 b) | NONE -> INR SourceDeltaUnknown`;;
let SOURCE_DELTA_RIGHT = new_definition
 `source_deltaRight mode r env d a b = match source_unfoldDefinition env b with SOME b2 ->
    source_bind (source_call_whnfcore r T env d b2) (\b3. source_deltaQuick mode r env d a b3) | NONE -> INR SourceDeltaUnknown`;;
let SOURCE_DELTA_BOTH = new_definition
 `source_deltaBoth mode r env d a b = match source_unfoldDefinition env a,source_unfoldDefinition env b with SOME a2,SOME b2 ->
    source_bind (source_call_whnfcore r T env d a2) (\a3.
      source_bind (source_call_whnfcore r T env d b2) (\b3. source_deltaQuick mode r env d a3 b3)) | _ -> INR SourceDeltaUnknown`;;
let SOURCE_LAZY_DELTA_STEP = new_definition
 `source_lazyDeltaStep mode r env d a b =
    if source_unfoldableHead env a then if source_unfoldableHead env b then
      let ha=source_headHint env a in let hb=source_headHint env b in
      if source_hintLt hb ha then source_deltaLeft mode r env d a b else
      if source_hintLt ha hb then source_deltaRight mode r env d a b else
      source_bind (if source_sameRegular ha hb /\ source_sameConstHeads a b then source_defeqSpine r env d a b else INR F)
        (\same. if same then INR SourceDeltaEq else source_deltaBoth mode r env d a b)
    else source_bind (source_tryUnfoldProjApp r env d b) (\bp. match bp with
      SOME b2 -> source_deltaQuick mode r env d a b2 | NONE -> source_deltaLeft mode r env d a b)
    else if source_unfoldableHead env b then source_bind (source_tryUnfoldProjApp r env d a) (\ap. match ap with
      SOME a2 -> source_deltaQuick mode r env d a2 b | NONE -> source_deltaRight mode r env d a b)
    else INR SourceDeltaUnknown`;;
let source_lazy_result_INDUCT,source_lazy_result_RECURSION = define_type
 "source_lazy_result = SourceLazyVerdict bool | SourceLazyStuck kexpr kexpr";;
let SOURCE_DEFEQ_LOOP_FUEL = new_definition `source_defeqLoopFuel = 2 EXP 62`;;
let SOURCE_LAZY_DELTA_REDUCTION = new_recursive_definition num_RECURSION
 `(!mode r env d a b. source_lazyDeltaReduction mode r env d 0 a b = source_fail SourceInternal SourceCoreWhnfLoopFuel) /\
  (!n mode r env d a b. source_lazyDeltaReduction mode r env d (SUC n) a b =
    source_bind (source_defeqOffset r env d a b) (\off. match off with SOME v -> INR (SourceLazyVerdict v) | NONE ->
      source_bind (if source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0) then source_reduceNat r env d a else INR NONE) (\an.
        match an with SOME a2 -> source_bind (source_call_defeq r env d a2 b) (\v. INR (SourceLazyVerdict v)) | NONE ->
        source_bind (if source_eagerMode mode \/ (source_fvarRange a=0 /\ source_fvarRange b=0) then source_reduceNat r env d b else INR NONE) (\bn.
          match bn with SOME b2 -> source_bind (source_call_defeq r env d a b2) (\v. INR (SourceLazyVerdict v)) | NONE ->
          source_bind (source_lazyDeltaStep mode r env d a b) (\q. match q with
            SourceDeltaCont a' b' -> source_lazyDeltaReduction mode r env d n a' b'
            | SourceDeltaEq -> INR (SourceLazyVerdict T) | SourceDeltaDiff -> INR (SourceLazyVerdict F)
            | SourceDeltaUnknown -> INR (SourceLazyStuck a b))))))`;;
let SOURCE_LAZY_DELTA_PROJ_REDUCTION = new_recursive_definition num_RECURSION
 `(!mode r env d sn i a b. source_lazyDeltaProjReduction mode r env d sn i 0 a b = source_fail SourceInternal SourceCoreWhnfLoopFuel) /\
  (!n mode r env d sn i a b. source_lazyDeltaProjReduction mode r env d sn i (SUC n) a b =
    source_bind (source_lazyDeltaStep mode r env d a b) (\q. match q with
      SourceDeltaCont a' b' -> source_lazyDeltaProjReduction mode r env d sn i n a' b'
      | SourceDeltaEq -> INR T | _ -> source_bind (source_reduceProjCore mode r env d sn i a) (\x.
        match x with SOME x -> source_bind (source_reduceProjCore mode r env d sn i b) (\y.
          match y with SOME y -> source_call_defeq r env d x y | NONE -> source_call_defeq r env d a b)
        | NONE -> source_call_defeq r env d a b)))`;;
let SOURCE_DEFEQ_PROJ_PAIR = new_definition
 `source_defeqProjPair mode r env d a b = match a,b with EProj s1 i1 e1,EProj s2 i2 e2 ->
    if s1=s2 /\ i1=i2 then source_lazyDeltaProjReduction mode r env d s1 i1 source_defeqLoopFuel e1 e2 else INR F | _ -> INR F`;;
let SOURCE_DEFEQ_STUCK = new_definition
 `source_defeqStuck mode r env d a b = match a,b with
    ELit (LitStr s),EApp (EConst c []) x -> if c=stringOfListName /\ source_strLitSupported env then
      source_call_defeq r env d (strLitToConstructor s) b else source_stuckIrrel r env d a b
    | EApp (EConst c []) x,ELit (LitStr s) -> if c=stringOfListName /\ source_strLitSupported env then
      source_call_defeq r env d a (strLitToConstructor s) else source_stuckIrrel r env d a b
    | EFVar i ty,EFVar j ty' -> if i=j then INR T else source_stuckIrrel r env d a b
    | EConst c us,EConst c' vs -> if c=c' then
      source_bind (source_liftFueled SourceUniverseMismatch (uc_equivList us vs))
        (\eq. if eq then INR T else source_stuckIrrel r env d a b) else source_stuckIrrel r env d a b
    | EApp f x,EApp g y -> if LENGTH (getAppArgs a)=LENGTH (getAppArgs b) then
      source_bind (source_call_defeq r env d (getAppFn a) (getAppFn b)) (\eh. if eh then
        source_bind (source_defEqList r env d (getAppArgs a) (getAppArgs b))
          (\es. if es then INR T else source_stuckIrrel r env d a b) else source_stuckIrrel r env d a b)
      else source_stuckIrrel r env d a b
    | ELam A body,_ -> source_bind (source_etaCert mode r env d A body b) (\ok. if ok then INR T else source_stuckIrrel r env d a b)
    | _,ELam A body -> source_bind (source_etaCert mode r env d A body a) (\ok. if ok then INR T else source_stuckIrrel r env d a b)
    | _ -> source_stuckIrrel r env d a b`;;
let SOURCE_DEFEQ_BODY = new_definition
 `source_defeqBody mode r env d a b = if a=b then INR T else
    source_bind (if source_isBoolTrue b /\ (source_eagerMode mode \/ source_fvarRange a=0) then source_boolTrueShortcut r env d a else INR F) (\bt.
      if bt then INR T else source_bind (source_quickDefEq mode r env d a b) (\q. match q with SOME v -> INR v | NONE ->
        source_bind (source_propIrrel r env d a b) (\pi. if pi then INR T else
          source_bind (source_call_whnfcore r T env d a) (\a'. source_bind (source_call_whnfcore r T env d b) (\b'.
            source_bind (source_quickDefEq mode r env d a' b') (\q'. match q' with SOME v -> INR v | NONE ->
              source_bind (source_lazyDeltaReduction mode r env d source_defeqLoopFuel a' b') (\lazy. match lazy with
                SourceLazyVerdict v -> INR v | SourceLazyStuck a1 b1 ->
                  source_bind (source_defeqProjPair mode r env d a1 b1) (\pp. if pp then INR T else
                    if ~source_headIsProj a1 /\ ~source_headIsProj b1 then source_defeqStuck mode r env d a1 b1 else
                    source_bind (source_call_whnfcore r F env d a1) (\a2. source_bind (source_call_whnfcore r F env d b1) (\b2.
                      if a2=a1 /\ b2=b1 then source_defeqStuck mode r env d a1 b1 else source_call_defeq r env d a2 b2))))))))))`;;
let SOURCE_DEFEQ_SYNTACTIC = prove
 (`!mode r env d a. source_defeqBody mode r env d a a = INR T`, REWRITE_TAC[SOURCE_DEFEQ_BODY]);;
let SOURCE_DELTA_ZERO_ERROR = prove
 (`!mode r env d a b. source_lazyDeltaReduction mode r env d 0 a b = source_fail SourceInternal SourceCoreWhnfLoopFuel`,
  REWRITE_TAC[SOURCE_LAZY_DELTA_REDUCTION]);;
let SOURCE_DELTA_ZERO_NO_VERDICT = prove
 (`!mode r env d a b v. ~(source_lazyDeltaReduction mode r env d 0 a b = INR (SourceLazyVerdict v))`,
  REWRITE_TAC[SOURCE_LAZY_DELTA_REDUCTION; SOURCE_FAIL; distinctness "sum"]);;
let SOURCE_NO_SAME_REGULAR_ABBREVS = prove
 (`~source_sameRegular HintAbbrev HintAbbrev`, REWRITE_TAC[SOURCE_SAME_REGULAR]);;
let SOURCE_OFFSETS_LITERAL_PAIRS = prove
 (`!r env d m n. ~(m=0 /\ n=0) ==> source_defeqOffset r env d (ELit (LitNat m)) (ELit (LitNat n)) = INR NONE`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_isLit (ELit (LitNat m)) /\ source_isLit (ELit (LitNat n))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_IS_LIT] THEN MESON_TAC[];
    ASM_SIMP_TAC[SOURCE_DEFEQ_OFFSET; SOURCE_IS_NAT_ZERO; injectivity "kexpr"; injectivity "kliteral"; distinctness "kexpr"]]);;
let source_defeq_body_theorems = [
 "SOURCE_HAS_FVAR_CLAUSES",SOURCE_HAS_FVAR_CLAUSES;
 "SOURCE_DEFEQ_SYNTACTIC",SOURCE_DEFEQ_SYNTACTIC;
 "SOURCE_DELTA_ZERO_ERROR",SOURCE_DELTA_ZERO_ERROR;
 "SOURCE_DELTA_ZERO_NO_VERDICT",SOURCE_DELTA_ZERO_NO_VERDICT;
 "SOURCE_NO_SAME_REGULAR_ABBREVS",SOURCE_NO_SAME_REGULAR_ABBREVS;
 "SOURCE_OFFSETS_LITERAL_PAIRS",SOURCE_OFFSETS_LITERAL_PAIRS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE DEFEQ BODY VERIFIED] %s\n%!" name) source_defeq_body_theorems;;
