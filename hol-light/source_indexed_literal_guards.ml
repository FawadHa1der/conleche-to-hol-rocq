(* FEnv's indexed literal-support checks, including the diagnostic branch
   used when an installation guard rejects unresolved syntax. *)
open Con_leche;;
open Source_indexed_env;;
open Source_literals;;
open Source_declaration_checks;;
let SOURCE_INDEXED_NAT_SUPPORTED = new_definition
 `source_indexedNatSupported fe <=> source_optGuard source_natIndInfo(source_indexedFind fe natName) /\
   source_optGuard source_natZeroInfo(source_indexedFind fe natZeroName) /\
   source_optGuard source_natSuccInfo(source_indexedFind fe natSuccName)`;;
let SOURCE_INDEXED_STR_SUPPORTED = new_definition
 `source_indexedStrSupported fe <=> source_indexedNatSupported fe /\
   source_optGuard(source_monoConstType(ESort(LSucc LZero)))(source_indexedFind fe source_stringName) /\
   source_optGuard(source_monoConstType source_stringOfListType)(source_indexedFind fe stringOfListName) /\
   source_optGuard(source_oneLevelType source_listType)(source_indexedFind fe listName) /\
   source_optGuard(source_oneLevelType source_listNilType)(source_indexedFind fe listNilName) /\
   source_optGuard(source_oneLevelType source_listConsType)(source_indexedFind fe listConsName) /\
   source_optGuard(source_monoConstType(ESort(LSucc LZero)))(source_indexedFind fe charName) /\
   source_optGuard(source_monoConstType source_charOfNatType)(source_indexedFind fe charOfNatName)`;;
let SOURCE_INDEXED_UNRESOLVED_KIND = new_definition
 `source_indexedUnresolvedKind fe e =
   if (~source_indexedStrSupported fe /\ source_hasStrLit e) \/ source_mentionsConst source_sorryAxName e
   then SourceUnsupported else SourceInvalid`;;
let SOURCE_INDEXED_NAT_SUPPORTED_EQ = prove
 (`!fe env. (!name. source_indexedFind fe name=Env_find env name) ==>
   (source_indexedNatSupported fe <=> source_natLitSupported env)`,
  SIMP_TAC[SOURCE_INDEXED_NAT_SUPPORTED;SOURCE_NAT_SUPPORTED]);;
let SOURCE_INDEXED_STR_SUPPORTED_EQ = prove
 (`!fe env. (!name. source_indexedFind fe name=Env_find env name) ==>
   (source_indexedStrSupported fe <=> source_strLitSupported env)`,
  SIMP_TAC[SOURCE_INDEXED_STR_SUPPORTED;SOURCE_STR_SUPPORTED;SOURCE_INDEXED_NAT_SUPPORTED_EQ]);;
let SOURCE_INDEXED_UNRESOLVED_KIND_EQ = prove
 (`!fe env e. (!name. source_indexedFind fe name=Env_find env name) ==>
   source_indexedUnresolvedKind fe e=source_unresolvedKind env e`,
  SIMP_TAC[SOURCE_INDEXED_UNRESOLVED_KIND;SOURCE_UNRESOLVED_KIND;SOURCE_INDEXED_STR_SUPPORTED_EQ]);;
let source_indexed_literal_guards_theorems=[
 "SOURCE_INDEXED_NAT_SUPPORTED_EQ",SOURCE_INDEXED_NAT_SUPPORTED_EQ;
 "SOURCE_INDEXED_STR_SUPPORTED_EQ",SOURCE_INDEXED_STR_SUPPORTED_EQ;
 "SOURCE_INDEXED_UNRESOLVED_KIND_EQ",SOURCE_INDEXED_UNRESOLVED_KIND_EQ];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED LITERAL GUARDS VERIFIED] %s\n%!" name)source_indexed_literal_guards_theorems;;
