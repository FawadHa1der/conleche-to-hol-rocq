(* Exact nested positivity records from Positivity.lean. *)
open Con_leche;;
open Source_block_shape;;
let source_nest_key_INDUCT,source_nest_key_RECURSION = define_type
 "source_nest_key = SourceNestKey kname (klevel list) (kexpr list)";;
let SOURCE_KEYNAME = new_recursive_definition source_nest_key_RECURSION
 `!x0 x1 x2. source_keyName(SourceNestKey x0 x1 x2)=x0`;;
let SOURCE_KEYLEVELS = new_recursive_definition source_nest_key_RECURSION
 `!x0 x1 x2. source_keyLevels(SourceNestKey x0 x1 x2)=x1`;;
let SOURCE_KEYARGS = new_recursive_definition source_nest_key_RECURSION
 `!x0 x1 x2. source_keyArgs(SourceNestKey x0 x1 x2)=x2`;;
let source_nest_hole_INDUCT,source_nest_hole_RECURSION = define_type
 "source_nest_hole = SourceNestHole source_nest_key num";;
let SOURCE_HOLEKEY = new_recursive_definition source_nest_hole_RECURSION
 `!x0 x1. source_holeKey(SourceNestHole x0 x1)=x0`;;
let SOURCE_HOLEBASE = new_recursive_definition source_nest_hole_RECURSION
 `!x0 x1. source_holeBase(SourceNestHole x0 x1)=x1`;;
let source_nest_kind_INDUCT,source_nest_kind_RECURSION = define_type
 "source_nest_kind = SourceOrdinary | SourceRecursive num | SourceReflexive num | SourceInProgress | SourceNested bool";;
let SOURCE_KIND_ORDINARY = new_recursive_definition source_nest_kind_RECURSION
 `(source_kindOrdinary SourceOrdinary <=> T) /\ (!i. source_kindOrdinary(SourceRecursive i) <=> F) /\
  (!i. source_kindOrdinary(SourceReflexive i) <=> F) /\ (source_kindOrdinary SourceInProgress <=> F) /\
  (!b. source_kindOrdinary(SourceNested b) <=> F)`;;
let SOURCE_KIND_FLAT = new_recursive_definition source_nest_kind_RECURSION
 `(source_kindFlat SourceOrdinary <=> T) /\ (!i. source_kindFlat(SourceRecursive i) <=> T) /\
  (!i. source_kindFlat(SourceReflexive i) <=> T) /\ (source_kindFlat SourceInProgress <=> F) /\
  (!b. source_kindFlat(SourceNested b) <=> F)`;;
let SOURCE_NEST_KINDS_FLAT = new_definition `source_nestKindsFlat=ALL(ALL(ALL source_kindFlat))`;;
let source_nest_ctor_nf_INDUCT,source_nest_ctor_nf_RECURSION = define_type
 "source_nest_ctor_nf = SourceNestCtorNf kname (klevel list) (kexpr list) kexpr";;
let SOURCE_NFCTOR = new_recursive_definition source_nest_ctor_nf_RECURSION
 `!x0 x1 x2 x3. source_nfCtor(SourceNestCtorNf x0 x1 x2 x3)=x0`;;
let SOURCE_NFLEVELS = new_recursive_definition source_nest_ctor_nf_RECURSION
 `!x0 x1 x2 x3. source_nfLevels(SourceNestCtorNf x0 x1 x2 x3)=x1`;;
let SOURCE_NFARGS = new_recursive_definition source_nest_ctor_nf_RECURSION
 `!x0 x1 x2 x3. source_nfArgs(SourceNestCtorNf x0 x1 x2 x3)=x2`;;
let SOURCE_NFTYPE = new_recursive_definition source_nest_ctor_nf_RECURSION
 `!x0 x1 x2 x3. source_nfType(SourceNestCtorNf x0 x1 x2 x3)=x3`;;
let source_nest_ctx_INDUCT,source_nest_ctx_RECURSION = define_type
 "source_nest_ctx = SourceNestCtx (kname list) (kname list) num (num list) (kexpr list) klevel (kname->constant_info option)";;
let SOURCE_CTXNAMES = new_recursive_definition source_nest_ctx_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6. source_ctxNames(SourceNestCtx x0 x1 x2 x3 x4 x5 x6)=x0`;;
let SOURCE_CTXLPS = new_recursive_definition source_nest_ctx_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6. source_ctxLps(SourceNestCtx x0 x1 x2 x3 x4 x5 x6)=x1`;;
let SOURCE_CTXNUMPARAMS = new_recursive_definition source_nest_ctx_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6. source_ctxNumParams(SourceNestCtx x0 x1 x2 x3 x4 x5 x6)=x2`;;
let SOURCE_CTXNUMINDICES = new_recursive_definition source_nest_ctx_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6. source_ctxNumIndices(SourceNestCtx x0 x1 x2 x3 x4 x5 x6)=x3`;;
let SOURCE_CTXPARAMS = new_recursive_definition source_nest_ctx_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6. source_ctxParams(SourceNestCtx x0 x1 x2 x3 x4 x5 x6)=x4`;;
let SOURCE_CTXSORT = new_recursive_definition source_nest_ctx_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6. source_ctxSort(SourceNestCtx x0 x1 x2 x3 x4 x5 x6)=x5`;;
let SOURCE_CTXFIND = new_recursive_definition source_nest_ctx_RECURSION
 `!x0 x1 x2 x3 x4 x5 x6. source_ctxFind(SourceNestCtx x0 x1 x2 x3 x4 x5 x6)=x6`;;
let source_nest_state_INDUCT,source_nest_state_RECURSION = define_type
 "source_nest_state = SourceNestState (source_nest_key list) (source_nest_key list) (source_nest_ctor_nf list)";;
let SOURCE_STATEKEYS = new_recursive_definition source_nest_state_RECURSION
 `!x0 x1 x2. source_stateKeys(SourceNestState x0 x1 x2)=x0`;;
let SOURCE_STATEACTIVE = new_recursive_definition source_nest_state_RECURSION
 `!x0 x1 x2. source_stateActive(SourceNestState x0 x1 x2)=x1`;;
let SOURCE_STATECTORNFS = new_recursive_definition source_nest_state_RECURSION
 `!x0 x1 x2. source_stateCtorNfs(SourceNestState x0 x1 x2)=x2`;;
let source_nested_positivity_INDUCT,source_nested_positivity_RECURSION = define_type
 "source_nested_positivity = SourceNestedPositivity (source_nest_key list) (((source_nest_kind list)list)list) ((kexpr list)list) (source_nest_ctor_nf list)";;
let SOURCE_POSITIVEKEYS = new_recursive_definition source_nested_positivity_RECURSION
 `!x0 x1 x2 x3. source_positiveKeys(SourceNestedPositivity x0 x1 x2 x3)=x0`;;
let SOURCE_POSITIVEKINDS = new_recursive_definition source_nested_positivity_RECURSION
 `!x0 x1 x2 x3. source_positiveKinds(SourceNestedPositivity x0 x1 x2 x3)=x1`;;
let SOURCE_POSITIVENORMALS = new_recursive_definition source_nested_positivity_RECURSION
 `!x0 x1 x2 x3. source_positiveNormals(SourceNestedPositivity x0 x1 x2 x3)=x2`;;
let SOURCE_POSITIVECTORNFS = new_recursive_definition source_nested_positivity_RECURSION
 `!x0 x1 x2 x3. source_positiveCtorNfs(SourceNestedPositivity x0 x1 x2 x3)=x3`;;
let SOURCE_NEST_EMPTY_STATE = new_definition `source_emptyNestState=SourceNestState [] [] []`;;
let SOURCE_NEST_KEY_EQ = new_definition
 `source_nestKeyEq a b <=> source_keyName a=source_keyName b /\
   source_keyLevels a=source_keyLevels b /\ source_keyArgs a=source_keyArgs b`;;
let SOURCE_HI_AT = new_definition
 `source_hiAt ctx nf=source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)+nf`;;
let SOURCE_NEST_KEY_EQ_EXACT = prove
 (`!a b. source_nestKeyEq a b <=> a=b`,
  MATCH_MP_TAC source_nest_key_INDUCT THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `b:source_nest_key`(cases "source_nest_key")) THEN
  REWRITE_TAC[SOURCE_NEST_KEY_EQ;SOURCE_KEYNAME;SOURCE_KEYLEVELS;SOURCE_KEYARGS;injectivity "source_nest_key"]);;
let SOURCE_KIND_ORDINARY_EXACT = prove
 (`!k. source_kindOrdinary k <=> k=SourceOrdinary`,
  MATCH_MP_TAC source_nest_kind_INDUCT THEN REWRITE_TAC[SOURCE_KIND_ORDINARY;distinctness "source_nest_kind"]);;
let SOURCE_KIND_FLAT_EXACT = prove
 (`!k. source_kindFlat k <=> k=SourceOrdinary \/ (?i. k=SourceRecursive i) \/ (?i. k=SourceReflexive i)`,
  MATCH_MP_TAC source_nest_kind_INDUCT THEN REWRITE_TAC[SOURCE_KIND_FLAT;distinctness "source_nest_kind";injectivity "source_nest_kind"] THEN MESON_TAC[]);;
let SOURCE_NEST_STATE_REBUILD = prove
 (`!st. SourceNestState(source_stateKeys st)(source_stateActive st)(source_stateCtorNfs st)=st`,
  MATCH_MP_TAC source_nest_state_INDUCT THEN REWRITE_TAC[SOURCE_STATEKEYS;SOURCE_STATEACTIVE;SOURCE_STATECTORNFS]);;
let SOURCE_NEST_CONTEXT_REBUILD = prove
 (`!ctx. SourceNestCtx(source_ctxNames ctx)(source_ctxLps ctx)(source_ctxNumParams ctx)(source_ctxNumIndices ctx)
    (source_ctxParams ctx)(source_ctxSort ctx)(source_ctxFind ctx)=ctx`,
  MATCH_MP_TAC source_nest_ctx_INDUCT THEN REWRITE_TAC[SOURCE_CTXNAMES;SOURCE_CTXLPS;SOURCE_CTXNUMPARAMS;
    SOURCE_CTXNUMINDICES;SOURCE_CTXPARAMS;SOURCE_CTXSORT;SOURCE_CTXFIND]);;
let source_nest_records_theorems = [
 "SOURCE_NEST_KEY_EQ_EXACT",SOURCE_NEST_KEY_EQ_EXACT;
 "SOURCE_KIND_ORDINARY_EXACT",SOURCE_KIND_ORDINARY_EXACT;
 "SOURCE_KIND_FLAT_EXACT",SOURCE_KIND_FLAT_EXACT;
 "SOURCE_NEST_STATE_REBUILD",SOURCE_NEST_STATE_REBUILD;
 "SOURCE_NEST_CONTEXT_REBUILD",SOURCE_NEST_CONTEXT_REBUILD];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NEST RECORDS VERIFIED] %s\n%!" name)source_nest_records_theorems;;
