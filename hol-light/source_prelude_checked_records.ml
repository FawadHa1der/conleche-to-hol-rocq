(* Compose the retained kernel-checked transitions over the exact pinned
   byte lines. Both source input and successful result are checked here. *)
open Con_leche;;
open Export_c;;
open Source_prelude_lines;;
open Source_prelude_eager;;
let SOURCE_PRELUDE_CHECKED_RECORDS =
 let lines=dest_list(rhs(concl SOURCE_BUILTIN_PRELUDE_LINES)) @ [`[]:num list`] in
 let prefix,st,th= !source_prelude_eager_progress in
 if List.length prefix<>List.length lines then failwith "Pinned prelude replay is incomplete";
 let h,args=strip_comb(rhs(concl th)) in
 if not(is_const h && fst(dest_const h)="INR" && List.length args=1 && aconv(hd args)st)
 then failwith "Pinned prelude replay has no composed successful result";
 let expanded=AP_THM(AP_TERM `full_parseLines`
   (REWRITE_CONV[SOURCE_BUILTIN_PRELUDE_LINES;APPEND] `APPEND source_builtinPreludeLines [[]]`)) `StateD_init` in
 let result=TRANS expanded th in
 if hyp result<>[] then failwith "Open hypotheses in pinned prelude records";
 result;;
let ()=Printf.printf "[SOURCE PRELUDE CHECKED RECORDS VERIFIED] SOURCE_PRELUDE_CHECKED_RECORDS\n%!";;
