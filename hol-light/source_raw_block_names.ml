(* Actual accepted former, constructor and recursor runs preserve name
   uniqueness. Table installation leaves constants unchanged, including
   recursive single-constructor blocks and erased Prop tables. *)
open Con_leche;;
open Source_raw_name_folds;;
open Source_generated_rec_fresh;;
open Source_former_positions;;
open Source_former_fold;;
open Source_block_formers;;
open Source_block_metadata;;
open Source_block_shape;;
open Source_ctor_installer_fresh;;
open Source_ctor_checked_signatures;;
open Source_accepted_operator_bounds;;
open Source_ctor_model_fold;;
open Source_eta_names_block;;
open Source_block_pass_records;;
open Source_block_tail;;
open Source_block_iota_scopes;;
open Source_table_records;;
let SOURCE_RAW_NAMES_ACCEPTED_FORMERS = prove
 (`!r env p isRec out cvs p1. source_rawNamesUnique env /\
   source_nameNodup(source_memberNames p) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   source_rawNamesUnique out`,
  MESON_TAC[SOURCE_ACCEPTED_FORMERS_FRESH;SOURCE_BLOCK_INDS_RUN;SOURCE_RAW_NAMES_FORMERS]);;
let SOURCE_RAW_NAMES_ACCEPTED_CTORS = prove
 (`!r env p isRec out cvs p1 cr css sorts. source_rawNamesUnique env /\
   source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) ==>
   source_rawNamesUnique(source_consBlockCtors(source_bs_nP p1)css out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RAW_NAMES_BLOCK_CTORS THEN
  ASM_REWRITE_TAC[GSYM SOURCE_BLOCK_ALL_CTORS] THEN
  ASM_MESON_TAC[SOURCE_RAW_NAMES_ACCEPTED_FORMERS;SOURCE_ACCEPTED_CTOR_LIST_FRESH]);;
let SOURCE_RAW_NAMES_PASS_CTORS = prove
 (`!r fe p isRec q. source_rawNamesUnique(source_flattenEnv fe) /\
   source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_checkBlockPass r fe p isRec=INR q ==>
   source_rawNamesUnique(source_consBlockCtors(source_bs_nP(source_passShape q))
     (source_passCtors q)(source_flattenEnv(source_passEnv q)))`,
  MESON_TAC[SOURCE_BLOCK_PASS_CTOR_RUN;SOURCE_RAW_NAMES_ACCEPTED_CTORS]);;
let SOURCE_RAW_NAMES_GENERATED_RECS = prove
 (`!r env p nested params tbl rd ms cvs block out find i.
   source_rawNamesUnique env /\
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   source_rawNamesUnique(source_consBlockRecsT find p i out env)`,
  MESON_TAC[SOURCE_GEN_REC_ROWS_FRESH;SOURCE_RAW_NAMES_RECS]);;
let SOURCE_RAW_NAMES_TABLES = prove
 (`!entries p fe out. source_rawNamesUnique(source_flattenEnv fe) /\
   source_checkBlockTables p entries fe=INR out ==>
   source_rawNamesUnique(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_RAW_NAMES_UNIQUE;SOURCE_FLATTEN_ENV;env_consts] THEN
  MESON_TAC[SOURCE_BLOCK_TABLES_CONSTANTS]);;
let SOURCE_RAW_NAMES_BLOCK_TAIL = prove
 (`!r block q out.
   source_rawNamesUnique(source_consBlockCtors(source_bs_nP(source_passShape q))
     (source_passCtors q)(source_flattenEnv(source_passEnv q))) /\
   source_checkBlockTail r block q=INR out ==>
   source_rawNamesUnique(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN
  STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args th=let f,xs=strip_comb(fst(dest_eq(concl th))) in
    if fst(dest_const f)="source_checkBlockTables" then xs else failwith "table run" in
   let ts=args(List.find(fun th->can args th)(List.map snd asl)) in
   MATCH_MP_TAC(SPECL[List.nth ts 1;List.nth ts 0;List.nth ts 2;`out:source_full_env`]
     SOURCE_RAW_NAMES_TABLES)goal) THEN
  ASM_REWRITE_TAC[SOURCE_RAW_NAMES_UNIQUE;SOURCE_FLATTEN_ENV;SOURCE_FULL_SET_CONSTS;
    SOURCE_FULL_CONSTS;env_consts] THEN
  ASM_MESON_TAC[SOURCE_RAW_NAMES_GENERATED_RECS;SOURCE_RAW_NAMES_UNIQUE]);;
let SOURCE_RAW_NAMES_BLOCK = prove
 (`!r fe block p out. source_rawNamesUnique(source_flattenEnv fe) /\
   source_checkBlock r fe block p=INR out ==>
   source_rawNamesUnique(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN
  MESON_TAC[SOURCE_RAW_NAMES_PASS_CTORS;SOURCE_RAW_NAMES_BLOCK_TAIL]);;
let source_raw_block_names_theorems=[
 "SOURCE_RAW_NAMES_ACCEPTED_FORMERS",SOURCE_RAW_NAMES_ACCEPTED_FORMERS;
 "SOURCE_RAW_NAMES_ACCEPTED_CTORS",SOURCE_RAW_NAMES_ACCEPTED_CTORS;
 "SOURCE_RAW_NAMES_PASS_CTORS",SOURCE_RAW_NAMES_PASS_CTORS;
 "SOURCE_RAW_NAMES_GENERATED_RECS",SOURCE_RAW_NAMES_GENERATED_RECS;
 "SOURCE_RAW_NAMES_TABLES",SOURCE_RAW_NAMES_TABLES;
 "SOURCE_RAW_NAMES_BLOCK_TAIL",SOURCE_RAW_NAMES_BLOCK_TAIL;
 "SOURCE_RAW_NAMES_BLOCK",SOURCE_RAW_NAMES_BLOCK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RAW BLOCK NAMES VERIFIED] %s\n%!" name)source_raw_block_names_theorems;;
