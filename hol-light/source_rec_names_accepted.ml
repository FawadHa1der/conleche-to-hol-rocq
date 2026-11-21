(* The executable recursor pin and validation loops establish uniqueness
   of the exact final store, even when the generic rule loop truncates. *)
open Con_leche;;
open Source_resolution_rec_names;;
open Source_rec_value_lookup;;
let SOURCE_ZIPPED_NAMES_SUBSET = prove
 (`!xs:A list. !ys:B list f:A->kname n.
   MEM n(MAP(\q. f(FST q))(source_zip xs ys)) ==> MEM n(MAP f xs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL [REWRITE_TAC[SOURCE_ZIP;MAP;MEM];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_ZIP;MAP;MEM;FST] THEN ASM_MESON_TAC[]);;
let SOURCE_ZIPPED_NAMES_NODUP = prove
 (`!xs:A list. !ys:B list f:A->kname.
   source_nameNodup(MAP f xs) ==> source_nameNodup(MAP(\q. f(FST q))(source_zip xs ys))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL [REWRITE_TAC[SOURCE_ZIP;MAP;SOURCE_NAME_NODUP];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_ZIP;MAP;SOURCE_NAME_NODUP;FST] THEN ASM_MESON_TAC[SOURCE_ZIPPED_NAMES_SUBSET]);;
let SOURCE_CLASS_REC_TYPES_NAMES = prove
 (`!rcs r env g k cvs cs gens. source_classRecTysOk r env g k rcs cvs cs=INR gens ==>
   MAP cv_name gens=MAP(\rc. cv_name(source_rs_cvR rc))rcs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;injectivity "sum"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MAP];
    STRUCT_CASES_TAC(ISPEC `cvs:constant_val list`(cases "list")) THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
    REWRITE_TAC[SOURCE_CLASS_REC_TYS_OK;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
    REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[MAP] THEN
    ASM_MESON_TAC[SOURCE_CLASS_REC_TY_GENERATED]]);;
let SOURCE_CLASS_RECS_RULES_NODUP = prove
 (`!cvs cs r envT envR g recOf rows. source_nameNodup(MAP cv_name cvs) /\
   source_classRecsRulesOk r envT envR g recOf cvs cs=INR rows ==>
   source_nameNodup(MAP(\q. cv_name(FST q))rows)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cvs:constant_val list`;`cs:num list`;`r:source_calls`;`envT:kenv`;`envR:kenv`;
    `g:source_class_gen`;`recOf:num->kname option`;`rows:(constant_val#source_target_major#kexpr list)list`]SOURCE_RECS_RULES_NAMES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SOURCE_ZIPPED_NAMES_NODUP THEN ASM_REWRITE_TAC[]);;
let SOURCE_GEN_REC_NAMES_NODUP = prove
 (`!r env p nested params tbl rd ms cvs block rows.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR rows ==>
   source_nameNodup(MAP(\q. cv_name(FST q))rows)`,
  REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let args th=let lhs,rhs=dest_eq(concl th) in let f,xs=strip_comb lhs in
    if fst(dest_const f)="source_classRecsRulesOk" then xs,rand rhs else failwith "rule run" in
   let xs,out=args(List.find(fun th->can args th)(List.map snd asl)) in
   MATCH_MP_TAC(SPECL[List.nth xs 5;List.nth xs 6;List.nth xs 0;List.nth xs 1;List.nth xs 2;
    List.nth xs 3;List.nth xs 4;out]SOURCE_CLASS_RECS_RULES_NODUP)goal) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CLASS_REC_TYPES_NAMES;SOURCE_TARGET_REC_PINS_STATIC]);;
let source_rec_names_accepted_theorems=[
 "SOURCE_ZIPPED_NAMES_SUBSET",SOURCE_ZIPPED_NAMES_SUBSET;
 "SOURCE_ZIPPED_NAMES_NODUP",SOURCE_ZIPPED_NAMES_NODUP;
 "SOURCE_CLASS_REC_TYPES_NAMES",SOURCE_CLASS_REC_TYPES_NAMES;
 "SOURCE_CLASS_RECS_RULES_NODUP",SOURCE_CLASS_RECS_RULES_NODUP;
 "SOURCE_GEN_REC_NAMES_NODUP",SOURCE_GEN_REC_NAMES_NODUP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REC NAMES ACCEPTED VERIFIED] %s\n%!" name)source_rec_names_accepted_theorems;;
