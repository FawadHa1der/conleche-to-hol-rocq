(* Proof-producing evaluation of the exact pinned 253-line prelude. *)
open Con_leche;;
open Scan;;
open Export_c;;
open Compute_runtime;;
open Scan_tests;;
open Source_prelude_bytes;;
open Source_byte_pipeline;;
let SOURCE_PRELUDE_SIZE = new_definition
 `source_preludeSize r=match r with INL(err:full_failure) -> NONE | INR(ds:kdeclaration list) -> SOME(LENGTH ds)`;;
let ()=Compute.add_thms
 [full_bind;full_mapM;full_lookup;full_name;full_level;full_expr;full_fields;full_get;full_nat;full_string;full_list;full_num;full_str;full_array;full_nums;full_bool;full_nameOf;full_levelOf;full_exprOf;full_cvOf;full_ruleOf;full_piLen;full_piResult;full_piSortLen;full_lastCtor;full_orderType;full_orderCtors;full_validateIndices;full_kExpected;full_validateRec;full_nodup;full_flat;full_validateInd;full_indBlockOf;full_hint;full_declOf;full_fresh;full_applyLine;full_parseLines;full_parseChunks;table_get;table_bound;is_some;st_names;st_levels;st_exprs;st_decls;STATED_INIT;concatBytes;splitLines;splitLines_go;CIInd;defaultIndCaps;LEVEL_ISEQUIV;LEVEL_SIMPLIFY;LEVEL_COMBINING;MAP;MAP_APPEND;SOURCE_BUILTIN_PRELUDE_CHUNKS;SOURCE_BUILTIN_PRELUDE_LINES;joinLines;allNoNewline;noNewline;SOURCE_BUILTIN_PRELUDE_E;SOURCE_PRELUDE_SIZE;
 injectivity "kname";distinctness "kname";injectivity "klevel";distinctness "klevel";
 injectivity "kexpr";distinctness "kexpr";injectivity "sum";distinctness "sum"] SCAN_COMPSET;;
let ()=Printf.printf "[SOURCE PRELUDE] certifying exact byte/line representation\n%!";;
let SOURCE_CONCAT_NEWLINE_CHUNKS = prove
 (`!ls. concatBytes(MAP(\l:num list. APPEND l [10])ls)=joinLines ls []`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[MAP;concatBytes;joinLines;GSYM APPEND_ASSOC;APPEND]);;
let SOURCE_PRELUDE_JOIN = prove
 (`concatBytes source_builtinPreludeChunks=joinLines source_builtinPreludeLines []`,
  REWRITE_TAC[SOURCE_BUILTIN_PRELUDE_CHUNKS;SOURCE_CONCAT_NEWLINE_CHUNKS]);;
let SOURCE_PRELUDE_LINE_BOUNDARIES = prove
 (`allNoNewline source_builtinPreludeLines`,SCAN_COMPUTE_TAC);;
let SOURCE_PRELUDE_SPLIT = prove
 (`splitLines(concatBytes source_builtinPreludeChunks)=APPEND source_builtinPreludeLines [[]]`,
  REWRITE_TAC[SOURCE_PRELUDE_JOIN] THEN
  MP_TAC(SPECL[`source_builtinPreludeLines`;`[]:num list`]SPLITLINES_JOINLINES) THEN
  REWRITE_TAC[SOURCE_PRELUDE_LINE_BOUNDARIES;splitLines;splitLines_go]);;
let SOURCE_PRELUDE_FROM_RECORDS = prove
 (`!st. full_parseLines(APPEND source_builtinPreludeLines[[]])StateD_init=INR st ==>
   source_builtinPreludeE=INR(st_decls st)`,
  REWRITE_TAC[SOURCE_BUILTIN_PRELUDE_E;full_parseChunks;SOURCE_PRELUDE_SPLIT] THEN
  SIMP_TAC[full_bind]);;
let SOURCE_PRELUDE_LENGTH_FROM_RECORDS = prove
 (`!st n. full_parseLines(APPEND source_builtinPreludeLines[[]])StateD_init=INR st /\
   LENGTH(st_decls st)=n ==> source_preludeSize source_builtinPreludeE=SOME n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_PRELUDE_FROM_RECORDS;SOURCE_PRELUDE_SIZE]);;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PRELUDE LINES VERIFIED] %s\n%!" name)
 ["SOURCE_CONCAT_NEWLINE_CHUNKS",SOURCE_CONCAT_NEWLINE_CHUNKS;
  "SOURCE_PRELUDE_JOIN",SOURCE_PRELUDE_JOIN;
  "SOURCE_PRELUDE_LINE_BOUNDARIES",SOURCE_PRELUDE_LINE_BOUNDARIES;
  "SOURCE_PRELUDE_SPLIT",SOURCE_PRELUDE_SPLIT;
  "SOURCE_PRELUDE_FROM_RECORDS",SOURCE_PRELUDE_FROM_RECORDS;
  "SOURCE_PRELUDE_LENGTH_FROM_RECORDS",SOURCE_PRELUDE_LENGTH_FROM_RECORDS];;
(* This reference contains only theorems already constructed by the live HOL
   kernel. It is never serialized or restored from an external proof cache. *)
let source_prelude_progress = ref
 (([]:term list),`StateD_init`,REWRITE_CONV[full_parseLines] `full_parseLines [] StateD_init`);;
