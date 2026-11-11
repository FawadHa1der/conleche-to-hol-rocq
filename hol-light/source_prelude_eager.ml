(* Persistent replay with exact right-side-only composition, retained step
   proofs, and a per-record pause flag. Uses ordinary eager data conversion. *)
open Con_leche;;
open Scan;;
open Export_c;;
open Compute_runtime;;
open Scan_tests;;
open Source_prelude_bytes;;
open Source_byte_pipeline;;
open Source_prelude_lines;;
let ()=Compute.set_skip SCAN_COMPSET `INR:state_d->full_failure+state_d` None;
 Compute.set_skip SCAN_COMPSET `MK_state_d` None;
 Compute.set_skip SCAN_COMPSET `CONS:num->num list->num list` None;;
let source_prelude_eager_steps = ref ([]:thm list);;
let source_prelude_eager_progress = ref
 (([]:term list),`StateD_init`,REWRITE_CONV[full_parseLines] `full_parseLines [] StateD_init`);;
let source_prelude_eager_advance target =
 let lines=dest_list(rhs(concl SOURCE_BUILTIN_PRELUDE_LINES)) @ [`[]:num list`] in
 let input xs=mk_list(xs,`:num list`) in
 let parse xs st=mk_comb(mk_comb(`full_parseLines`,input xs),st) in
 let eval=REPEATC(CHANGED_CONV(Compute.CBV_CONV SCAN_COMPSET THENC
   REWRITE_CONV[injectivity "list";distinctness "list";injectivity "option";distinctness "option";
    injectivity "scan_result";distinctness "scan_result";injectivity "scan_value";distinctness "scan_value";
    injectivity "sum";distinctness "sum"] THENC NUM_REDUCE_CONV)) in
 let count=min target(List.length lines) in
 let rec loop()=
  let prefix,st,acc= !source_prelude_eager_progress in
  if List.length prefix<count && not(Sys.file_exists "/tmp/conleche-prelude.pause") then (
   let line=List.nth lines(List.length prefix) in
   let started=Sys.time() in
   let step=eval(parse [line] st) in
   let h,args=strip_comb(rhs(concl step)) in
   if not(is_const h && fst(dest_const h)="INR" && List.length args=1) then
     (print_thm step;failwith "Pinned prelude record did not reconstruct");
   source_prelude_eager_steps:=step:: !source_prelude_eager_steps;
   let next=hd args in
   let append=SPECL[input prefix;input[line];`StateD_init`] FULL_PARSELINES_APPEND in
   let joined=CONV_RULE(LAND_CONV(REWRITE_CONV[APPEND]))
     (CONV_RULE(RAND_CONV(REWRITE_CONV[acc;full_bind;step]))append) in
   if not(aconv(rhs(concl joined))(rhs(concl step))) then failwith "Prelude composition result mismatch";
   if not(aconv(lhs(concl joined))(parse(prefix@[line])`StateD_init`)) then failwith "Prelude composition input mismatch";
   source_prelude_eager_progress:=(prefix@[line],next,joined);
   Printf.printf "[SOURCE PRELUDE EAGER RECORD] %d/%d %.3fs\n%!" (List.length prefix+1)(List.length lines)(Sys.time()-.started);
   Gc.compact();
   loop()) in loop();;

let ()=Gc.compact(); source_prelude_eager_advance 10;;
