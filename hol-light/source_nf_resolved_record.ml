(* Historical name support is attached to each actual appended normalized
   constructor record, including the restoration images and annotations. *)
open Con_leche;;
open Source_record_property;;
open Source_resolution_positivity;;
open Source_resolution_crest;;
open Source_nest_images_resolution;;
open Source_declaration_checks;;
open Source_nest_records;;
open Source_nest_fields;;
open Source_nest_frames;;
open Source_hoist_adequacy;;
let SOURCE_NF_RESOLVED = new_definition
 `source_nfResolved env e <=> source_constsResolve env(source_nfType e)`;;
let SOURCE_STACK_RESOLVED = new_definition
 `source_stackResolved env prog <=>
  ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
   ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))prog`;;
let SOURCE_EXECUTED_NF_RESOLVED = prove
 (`!support ctx r env fuel prog hi us ds cv nf crest st ks nds body st'.
   source_resolutionCalls support env r /\ source_constsResolve support crest /\
   (!i h. source_nestHoleImg ctx prog i=SOME h ==> source_constsResolve support h) /\
   source_nestFields(source_nestPos r env ctx fuel)prog hi nf 0 crest st=INR(ks,(nds,(body,st'))) ==>
   source_nfResolved support(source_nestCtorNf ctx prog hi us ds cv nds body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`nf:num`;`support:kenv`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
   `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_RESOLVES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  REWRITE_TAC[SOURCE_NF_RESOLVED;SOURCE_NEST_CTOR_NF;SOURCE_NFTYPE] THEN
  MATCH_MP_TAC SOURCE_REPLACE_FVARS_RESOLVES THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_RESOLVES THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_STACK_RESOLVED_WALK = prove
 (`!env ctx prog ds. source_stackResolved env prog ==>
   source_stackResolved env(source_nestWalkStack ctx prog ds)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_WALK_STACK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_STACK_RESOLVED;ALL]);;
let SOURCE_STACK_RESOLVED_GROUP = prove
 (`!env prog us ds hi grp.
   source_stackResolved env prog /\ ALL(source_resolved env)(MAP FST grp) /\
   ALL(source_constsResolve env)ds ==>
   source_stackResolved env(APPEND(REVERSE(MAP(\p:kname#kexpr.
    SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog)`,
  REWRITE_TAC[SOURCE_STACK_RESOLVED;ALL_APPEND;SOURCE_ALL_REVERSE;ALL_MAP;o_DEF;
   SOURCE_HOLEKEY;SOURCE_KEYNAME;SOURCE_KEYARGS] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;
let source_nf_resolved_record_theorems=[
 "SOURCE_EXECUTED_NF_RESOLVED",SOURCE_EXECUTED_NF_RESOLVED;
 "SOURCE_STACK_RESOLVED_WALK",SOURCE_STACK_RESOLVED_WALK;
 "SOURCE_STACK_RESOLVED_GROUP",SOURCE_STACK_RESOLVED_GROUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF RESOLVED RECORD VERIFIED] %s\n%!" name)source_nf_resolved_record_theorems;;
