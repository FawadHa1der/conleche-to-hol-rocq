(* Exact pinned bytes reconstruct eleven declarations. Semantic acceptance
   of the general inductive declarations is a separate theorem obligation. *)
open Con_leche;;
open Export_c;;
open Source_byte_pipeline;;
open Source_prelude_lines;;
open Source_prelude_checked_records;;
let SOURCE_PRELUDE_CHECKED_VALUE = REWRITE_RULE[st_decls]
 (MATCH_MP SOURCE_PRELUDE_FROM_RECORDS SOURCE_PRELUDE_CHECKED_RECORDS);;
let SOURCE_PRELUDE_CHECKED_SIZE = prove
 (`source_preludeSize source_builtinPreludeE=SOME 11`,
  REWRITE_TAC[SOURCE_PRELUDE_CHECKED_VALUE;SOURCE_PRELUDE_SIZE;LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;
let SOURCE_PRELUDE_CHECKED_PARSED = prove
 (`?pre. source_builtinPreludeE=INR pre /\ LENGTH pre=11`,
  MP_TAC SOURCE_PRELUDE_CHECKED_SIZE THEN
  STRUCT_CASES_TAC(ISPEC `source_builtinPreludeE`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_PRELUDE_SIZE;distinctness "option";injectivity "option";injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PRELUDE CHECKED VERIFIED] %s\n%!" name)
 ["SOURCE_PRELUDE_CHECKED_VALUE",SOURCE_PRELUDE_CHECKED_VALUE;
  "SOURCE_PRELUDE_CHECKED_SIZE",SOURCE_PRELUDE_CHECKED_SIZE;
  "SOURCE_PRELUDE_CHECKED_PARSED",SOURCE_PRELUDE_CHECKED_PARSED];;
