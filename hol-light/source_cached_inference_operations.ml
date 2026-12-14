(* The logical views of CoreC's actual inference helpers. instListRevM
   is not persistent-memoized upstream: its value is instantiateList at
   the reversed accumulator (Verify/Cached/OpsC.instantiateRev_spec).
   This file does not model the independent pointer/DAG implementation. *)
open Con_leche;;
open Source_inference;;
open Source_syntax;;
open Source_list_inst;;
open Source_abstract_range;;
open Source_cached_calls;;
let SOURCE_CACHED_INST_REV = new_definition
 `source_cachedInstRev e accumulated d=
   source_cachedPure(source_instantiateList(REVERSE accumulated)e d)`;;
let SOURCE_CACHED_ABSTRACT_RANGE = new_definition
 `source_cachedAbstractRange e d k=source_cachedPure(source_abstractRange d k 0 e)`;;
let SOURCE_CACHED_INST_ONE = new_definition
 `source_cachedInstOne e value d=source_cachedPure(source_inst1 value d e)`;;
let SOURCE_CACHED_ABSTRACT_ONE = new_definition
 `source_cachedAbstractOne e d=source_cachedPure(source_abstract1 d 0 e)`;;
let SOURCE_CACHED_DEFEQ_ARG = new_definition
 `source_cachedDefeqArg r depth a ta ty=
   if source_isEagerReduce a then source_cachedCallEager r depth ta ty
   else source_cachedCallDefeq r depth ta ty`;;
let SOURCE_CACHED_ENSURE_SORT = new_definition
 `source_cachedEnsureSort r depth e=
   source_cachedBind(source_cachedCallWhnf r depth e)(\w.
    match w with ESort u -> source_cachedPure u
    | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceFormerSort))`;;
let SOURCE_CACHED_REQUIRE = new_definition
 `source_cachedRequire condition kind site=
   if condition then source_cachedPure T else source_cachedThrow(MK_source_error kind site)`;;
let SOURCE_CACHED_PEEL_FUEL = new_definition
 `source_cachedPeelFuel=16777216`;;
let SOURCE_CACHED_INST_REV_RUN = prove
 (`!e accumulated d st value next.
   source_cachedInstRev e accumulated d st=INR(value,next) <=>
   value=source_instantiateList(REVERSE accumulated)e d /\ next=st`,
  REWRITE_TAC[SOURCE_CACHED_INST_REV;SOURCE_CACHED_PURE_RUN]);;
let SOURCE_CACHED_ABSTRACT_RANGE_RUN = prove
 (`!e d k st value next. source_cachedAbstractRange e d k st=INR(value,next) <=>
   value=source_abstractRange d k 0 e /\ next=st`,
  REWRITE_TAC[SOURCE_CACHED_ABSTRACT_RANGE;SOURCE_CACHED_PURE_RUN]);;
let SOURCE_CACHED_REQUIRE_RUN = prove
 (`!condition kind site st value next.
   source_cachedRequire condition kind site st=INR(value,next) <=>
   condition /\ value=T /\ next=st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_REQUIRE] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_CACHED_THROW;distinctness "sum"]);;
let SOURCE_CACHED_ENSURE_SORT_RUN = prove
 (`!r depth e st u next. source_cachedEnsureSort r depth e st=INR(u,next) <=>
   source_cachedCallWhnf r depth e st=INR(ESort u,next)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_ENSURE_SORT;SOURCE_CACHED_BIND_RUN] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `middle:kexpr` (X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THEN
    STRUCT_CASES_THEN SUBST_ALL_TAC (ISPEC `middle:kexpr` (cases "kexpr")) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_THROW;SOURCE_CACHED_PURE_RUN;distinctness "sum"]) THEN
    ASM_MESON_TAC[];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`ESort u`;`next:source_cached_state`] THEN
    ASM_REWRITE_TAC[SOURCE_CACHED_PURE_RUN]]);;
let source_cached_inference_operations_theorems=[
 "SOURCE_CACHED_INST_REV_RUN",SOURCE_CACHED_INST_REV_RUN;
 "SOURCE_CACHED_ABSTRACT_RANGE_RUN",SOURCE_CACHED_ABSTRACT_RANGE_RUN;
 "SOURCE_CACHED_REQUIRE_RUN",SOURCE_CACHED_REQUIRE_RUN;
 "SOURCE_CACHED_ENSURE_SORT_RUN",SOURCE_CACHED_ENSURE_SORT_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED INFERENCE OPERATIONS VERIFIED] %s\n%!" name)source_cached_inference_operations_theorems;;
