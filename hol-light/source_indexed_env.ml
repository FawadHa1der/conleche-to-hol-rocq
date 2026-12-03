(* Functional-map semantics of Kernel.FEnv. Map inserts are extensional;
   array positions and frozen thunk results are explicit finite lists.
   Hash-map storage and runtime thunk publication need separate refinement. *)
open Con_leche;;
open Source_block_shape;;
open Source_nest_syntax;;
open Source_table_records;;
open Source_block_constructors;;
let source_frozen_base_INDUCT,source_frozen_base_RECURSION = define_type
 "source_frozen_base = SourceFrozenBase (kname->(num#num#num)option) ((constant_info list#source_proj_table list)list) num";;
let SOURCE_FROZEN_BASE_FIND = new_recursive_definition source_frozen_base_RECURSION
 `!ix slots below n. source_frozenBaseFind(SourceFrozenBase ix slots below)n=
   match ix n with NONE -> NONE | SOME(c,k,j) ->
    if c<below /\ k<LENGTH slots then
      if j<LENGTH(FST(EL k slots)) then SOME(EL j(FST(EL k slots))) else NONE
    else NONE`;;
let SOURCE_TABLE_LAST = new_recursive_definition list_RECURSION
 `(!n. source_tableLast n[]=NONE) /\
  (!tbl rest n. source_tableLast n(CONS tbl rest)=
    match source_tableLast n rest with SOME hit -> SOME hit | NONE ->
     if source_tableStruct tbl=n then SOME tbl else NONE)`;;
let SOURCE_FROZEN_BASE_TABLE = new_recursive_definition source_frozen_base_RECURSION
 `!ix slots below n. source_frozenBaseTable(SourceFrozenBase ix slots below)n=
   match ix n with NONE -> NONE | SOME(c,k,j) ->
    if c<below /\ k<LENGTH slots then source_tableLast n(SND(EL k slots)) else NONE`;;
let SOURCE_FROZEN_BASE_EMPTY = new_definition
 `source_frozenBaseEmpty=SourceFrozenBase(\n:kname. NONE)[]0`;;
let source_indexed_env_INDUCT,source_indexed_env_RECURSION = define_type
 "source_indexed_env = SourceIndexedEnv source_full_env (kname->(num#constant_info)option) num source_frozen_base (constant_info list) (kname->source_proj_table option)";;
let SOURCE_INDEXED_ENV = new_recursive_definition source_indexed_env_RECURSION
 `!env ix vis base ovl tbls. source_indexedEnv(SourceIndexedEnv env ix vis base ovl tbls)=env`;;
let SOURCE_INDEXED_MAP = new_recursive_definition source_indexed_env_RECURSION
 `!env ix vis base ovl tbls. source_indexedMap(SourceIndexedEnv env ix vis base ovl tbls)=ix`;;
let SOURCE_INDEXED_VISIBLE = new_recursive_definition source_indexed_env_RECURSION
 `!env ix vis base ovl tbls. source_indexedVisible(SourceIndexedEnv env ix vis base ovl tbls)=vis`;;
let SOURCE_INDEXED_BASE = new_recursive_definition source_indexed_env_RECURSION
 `!env ix vis base ovl tbls. source_indexedBase(SourceIndexedEnv env ix vis base ovl tbls)=base`;;
let SOURCE_INDEXED_OVERLAY = new_recursive_definition source_indexed_env_RECURSION
 `!env ix vis base ovl tbls. source_indexedOverlay(SourceIndexedEnv env ix vis base ovl tbls)=ovl`;;
let SOURCE_INDEXED_TABLES = new_recursive_definition source_indexed_env_RECURSION
 `!env ix vis base ovl tbls. source_indexedTables(SourceIndexedEnv env ix vis base ovl tbls)=tbls`;;
let SOURCE_INDEX_BUILD = new_recursive_definition list_RECURSION
 `(!n. source_indexBuild [] n=NONE) /\
  (!ci cs n. source_indexBuild(CONS ci cs)n=
    if ci_name ci=n then SOME(LENGTH cs,ci) else source_indexBuild cs n)`;;
let SOURCE_INDEX_TABLE_BUILD = new_recursive_definition list_RECURSION
 `(!n. source_indexTableBuild [] n=NONE) /\
  (!tbl ts n. source_indexTableBuild(CONS tbl ts)n=
    if source_tableStruct tbl=n then SOME tbl else source_indexTableBuild ts n)`;;
let SOURCE_INDEXED_MAKE = new_definition
 `source_indexedMake env=SourceIndexedEnv env(source_indexBuild(source_fullConsts env))
   (LENGTH(source_fullConsts env))source_frozenBaseEmpty[](source_indexTableBuild(source_fullTables env))`;;
let SOURCE_INDEX_READ = new_definition
 `source_indexRead (ix:kname->(num#constant_info)option) bound n=
   match ix n with NONE -> NONE | SOME(c,ci) -> if c<bound then SOME ci else NONE`;;
let SOURCE_INDEXED_FIND = new_definition
 `source_indexedFind fe n=
   match find_const(source_indexedOverlay fe)n with SOME ci -> SOME ci | NONE ->
    match source_indexedMap fe n with
     NONE -> source_frozenBaseFind(source_indexedBase fe)n
     | SOME(c,ci) ->
       if c<source_indexedVisible fe+LENGTH(source_indexedOverlay fe) then SOME ci else NONE`;;
let SOURCE_INDEXED_RESTRICT = new_definition
 `source_indexedRestrict fe k=SourceIndexedEnv(source_indexedEnv fe)(source_indexedMap fe)k
   (source_indexedBase fe)(source_indexedOverlay fe)(source_indexedTables fe)`;;
let SOURCE_INDEXED_PUSH = new_definition
 `source_indexedPush fe ci=SourceIndexedEnv(source_fullAddConst ci(source_indexedEnv fe))
   (\n. if ci_name ci=n then SOME(source_indexedVisible fe,ci) else source_indexedMap fe n)
   (source_indexedVisible fe+1)(source_indexedBase fe)(source_indexedOverlay fe)(source_indexedTables fe)`;;
let SOURCE_INDEXED_PUSH_ALL = new_recursive_definition list_RECURSION
 `(!fe. source_indexedPushAll [] fe=fe) /\
  (!ci cs fe. source_indexedPushAll(CONS ci cs)fe=source_indexedPushAll cs(source_indexedPush fe ci))`;;
let SOURCE_INDEXED_PUSH_TABLE = new_definition
 `source_indexedPushTable fe tbl=SourceIndexedEnv(source_fullAddTable tbl(source_indexedEnv fe))
   (source_indexedMap fe)(source_indexedVisible fe)(source_indexedBase fe)(source_indexedOverlay fe)
   (\n. if source_tableStruct tbl=n then SOME tbl else source_indexedTables fe n)`;;
let SOURCE_INDEXED_PUSH_TABLES = new_recursive_definition list_RECURSION
 `(!fe. source_indexedPushTables [] fe=fe) /\
  (!tbl ts fe. source_indexedPushTables(CONS tbl ts)fe=source_indexedPushTables ts(source_indexedPushTable fe tbl))`;;
let SOURCE_INDEXED_OVERLAY_WITH = new_definition
 `source_indexedOverlayWith fe added=SourceIndexedEnv
   (SourceFullEnv(APPEND added(source_fullConsts(source_indexedEnv fe)))(source_fullTables(source_indexedEnv fe)))
   (source_indexedMap fe)(source_indexedVisible fe)(source_indexedBase fe)
   (APPEND added(source_indexedOverlay fe))(source_indexedTables fe)`;;
let SOURCE_INDEXED_RAW_TABLE = new_definition
 `source_indexedRawTable fe n=
   match source_indexedTables fe n with SOME tbl -> SOME tbl | NONE -> source_frozenBaseTable(source_indexedBase fe)n`;;
let SOURCE_INDEXED_FIND_TABLE = new_definition
 `source_indexedFindTable fe n=if source_indexedFind fe n=NONE then NONE else source_indexedRawTable fe n`;;
let SOURCE_INDEXED_FIND_PROJ = new_definition
 `source_indexedFindProj fe n i=source_optionBind(source_indexedFindTable fe n)(\tbl.
   if i<source_tableNumFields tbl then SOME(source_tableEntry tbl i) else NONE)`;;
let SOURCE_INDEXED_EMPTY_BASE = prove
 (`(!n. source_frozenBaseFind source_frozenBaseEmpty n=NONE) /\
   (!n. source_frozenBaseTable source_frozenBaseEmpty n=NONE)`,
  REWRITE_TAC[SOURCE_FROZEN_BASE_EMPTY;SOURCE_FROZEN_BASE_FIND;SOURCE_FROZEN_BASE_TABLE]);;
let SOURCE_INDEXED_MAKE_ENV = prove
 (`!env. source_indexedEnv(source_indexedMake env)=env /\
   source_indexedVisible(source_indexedMake env)=LENGTH(source_fullConsts env)`,
  REWRITE_TAC[SOURCE_INDEXED_MAKE;SOURCE_INDEXED_ENV;SOURCE_INDEXED_VISIBLE]);;
let SOURCE_INDEXED_PUSH_MAKE = prove
 (`!env ci. source_indexedPush(source_indexedMake env)ci=source_indexedMake(source_fullAddConst ci env)`,
  REWRITE_TAC[SOURCE_INDEXED_PUSH;SOURCE_INDEXED_MAKE;SOURCE_INDEXED_ENV;SOURCE_INDEXED_MAP;
    SOURCE_INDEXED_VISIBLE;SOURCE_INDEXED_BASE;SOURCE_INDEXED_OVERLAY;SOURCE_INDEXED_TABLES;
    SOURCE_FULL_ADD_CONST;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;SOURCE_INDEX_BUILD;LENGTH;ADD1;injectivity "source_indexed_env";FUN_EQ_THM]);;
let SOURCE_INDEXED_PUSH_TABLE_MAKE = prove
 (`!env tbl. source_indexedPushTable(source_indexedMake env)tbl=source_indexedMake(source_fullAddTable tbl env)`,
  REWRITE_TAC[SOURCE_INDEXED_PUSH_TABLE;SOURCE_INDEXED_MAKE;SOURCE_INDEXED_ENV;SOURCE_INDEXED_MAP;
    SOURCE_INDEXED_VISIBLE;SOURCE_INDEXED_BASE;SOURCE_INDEXED_OVERLAY;SOURCE_INDEXED_TABLES;
    SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;SOURCE_INDEX_TABLE_BUILD;injectivity "source_indexed_env";FUN_EQ_THM]);;
let SOURCE_INDEXED_RESTRICT_ENV = prove
 (`!fe k. source_indexedEnv(source_indexedRestrict fe k)=source_indexedEnv fe /\
   source_indexedVisible(source_indexedRestrict fe k)=k /\
   source_indexedBase(source_indexedRestrict fe k)=source_indexedBase fe`,
  REWRITE_TAC[SOURCE_INDEXED_RESTRICT;SOURCE_INDEXED_ENV;SOURCE_INDEXED_VISIBLE;SOURCE_INDEXED_BASE]);;
let SOURCE_INDEXED_HIDDEN_HIT = prove
 (`!env ix vis base n c ci tbls.
   ix n=SOME(c,ci) /\ vis<=c ==>
   source_indexedFind(SourceIndexedEnv env ix vis base [] tbls)n=NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_FIND;SOURCE_INDEXED_MAP;SOURCE_INDEXED_BASE;SOURCE_INDEXED_VISIBLE;
    SOURCE_INDEXED_OVERLAY;find_const;LENGTH;ADD_CLAUSES] THEN ASM_SIMP_TAC[ARITH_RULE `vis<=c ==> ~(c<vis)`]);;
let SOURCE_INDEXED_OVERLAY_HIT = prove
 (`!fe n ci. find_const(source_indexedOverlay fe)n=SOME ci ==> source_indexedFind fe n=SOME ci`,
  SIMP_TAC[SOURCE_INDEXED_FIND]);;
let SOURCE_INDEXED_TABLE_HIDDEN = prove
 (`!fe n. source_indexedFind fe n=NONE ==> source_indexedFindTable fe n=NONE`,
  SIMP_TAC[SOURCE_INDEXED_FIND_TABLE]);;
let source_indexed_env_theorems=[
 "SOURCE_INDEXED_EMPTY_BASE",SOURCE_INDEXED_EMPTY_BASE;
 "SOURCE_INDEXED_MAKE_ENV",SOURCE_INDEXED_MAKE_ENV;
 "SOURCE_INDEXED_PUSH_MAKE",SOURCE_INDEXED_PUSH_MAKE;
 "SOURCE_INDEXED_PUSH_TABLE_MAKE",SOURCE_INDEXED_PUSH_TABLE_MAKE;
 "SOURCE_INDEXED_RESTRICT_ENV",SOURCE_INDEXED_RESTRICT_ENV;
 "SOURCE_INDEXED_HIDDEN_HIT",SOURCE_INDEXED_HIDDEN_HIT;
 "SOURCE_INDEXED_OVERLAY_HIT",SOURCE_INDEXED_OVERLAY_HIT;
 "SOURCE_INDEXED_TABLE_HIDDEN",SOURCE_INDEXED_TABLE_HIDDEN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED ENV VERIFIED] %s\n%!" name)source_indexed_env_theorems;;
