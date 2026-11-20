(* Both actual caller forms construct the record invariant. No provenance
   premise is left for the completed walk or accepted-pass endpoint. *)
open Con_leche;;
open Source_nf_caller;;
open Source_ctor_entry_records;;
let SOURCE_NF_TRACE_ROOT_RULES = prove
 (`!r env ctx css rootHoles.
   ALL(source_ctorRecordRule(source_nfTraced r env ctx css rootHoles)ctx r env []
    (source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)rootHoles)css`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `cs:(constant_val#num)list` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_CTOR_RECORD_RULE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NF_TRACED_CREATED THEN
  MAP_EVERY EXISTS_TAC[`fuel:num`;`source_ctxNames ctx`;`rootHoles:kexpr list`;`nf:num`;
    `crest:kexpr`;`ty:kexpr`;`u:klevel`;`st:source_nest_state`;`ks:source_nest_kind list`;`st':source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NF_CALLER_ROOT THEN
  REWRITE_TAC[SOURCE_FLAT_MEMBER] THEN EXISTS_TAC `cs:(constant_val#num)list` THEN ASM_REWRITE_TAC[]);;
let SOURCE_NF_TRACE_NESTED_RULE = prove
 (`!r env ctx css rootHoles.
   source_nestedRecordRule(source_nfTraced r env ctx css rootHoles)ctx r env`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_RECORD_RULE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_CTOR_RECORD_RULE] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_NF_TRACED_CREATED THEN
  MAP_EVERY EXISTS_TAC[`fuel:num`;`MAP FST(grp:(kname#kexpr)list)`;
    `source_mapIdx(\i p:kname#kexpr. EFVar(source_hiAt ctx(LENGTH(prog:source_nest_hole list))+i)(SND p))grp`;
    `nf:num`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;`st:source_nest_state`;`ks:source_nest_kind list`;`st':source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NF_CALLER_GROUP THEN
  MAP_EVERY EXISTS_TAC[`n:kname`;`cty:kexpr`;`np:num`;`cs:(constant_val#num)list`] THEN ASM_REWRITE_TAC[]);;
let source_nf_trace_rules_theorems=[
 "SOURCE_NF_TRACE_ROOT_RULES",SOURCE_NF_TRACE_ROOT_RULES;
 "SOURCE_NF_TRACE_NESTED_RULE",SOURCE_NF_TRACE_NESTED_RULE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF TRACE RULES VERIFIED] %s\n%!" name)source_nf_trace_rules_theorems;;
