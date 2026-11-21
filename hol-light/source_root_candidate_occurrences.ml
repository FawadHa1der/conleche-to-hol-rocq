(* The root hole guard uses the actual installed former arity. Its closed
   positions are exactly the indexed candidate coordinates. *)
open Con_leche;;
open Source_recorded_lfp_signature;;
open Source_checked_former;;
open Source_recursive_stack_occurrences;;
open Source_recursive_candidate_relation;;
open Source_canonical_context;;
let SOURCE_ACCEPTED_ROOT_ARITY = prove
 (`!r env p isRec out cvs p1 ctx hs m n.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption(source_ctxNames ctx)m=SOME n ==>
   source_nestArity ctx n=source_ctxNumParams ctx+LENGTH(source_contextIndices ctx m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
   `cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`m:num`;`n:kname`]
   SOURCE_ACCEPTED_STORED_POSITION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?ms. source_checkBlockTele r env(source_ctxNumParams ctx)ms=INR(cv,source_formerSort cv)`
   (X_CHOOSE_THEN `ms:source_member_shape` ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_CHECKED_FORMER_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`source_ctxNumParams ctx`;`ms:source_member_shape`;
   `cv:constant_val`;`source_formerSort cv`]SOURCE_STORED_FORMER_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find out` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CONTEXT_LAYOUT];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find out(cv_name cv)=SOME(CIIndAll cv(source_blockCapsAt p1 m isRec))` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_NEST_ARITY;SOURCE_CONTEXT_INDICES] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM(ASSUME `source_mkPis(source_formerParameters(source_ctxNumParams ctx)cv)
    (source_mkPis(source_formerIndices(source_ctxNumParams ctx)cv)(ESort(source_formerSort cv)))=cv_type cv`)] THEN
  REWRITE_TAC[GSYM SOURCE_MK_PIS_APPEND;SOURCE_PI_BINDERS_MK_SORT;FST;LENGTH_APPEND] THEN ASM_REWRITE_TAC[]);;
let SOURCE_ROOT_OCCURRENCE_NTH = prove
 (`!ctx i n. source_closedOccurrence ctx [](source_hiAt ctx 0)i n <=>
   ?name. source_nthOption(REVERSE(source_ctxNames ctx))i=SOME name /\
    n+LENGTH(source_ctxParams ctx)=source_nestArity ctx name`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`[]:source_nest_hole list`;`i:num`;`n:num`]SOURCE_CLOSED_OCCURRENCE_STACK) THEN
  REWRITE_TAC[LENGTH;APPEND;SOURCE_ROOT_HOLES;MAP_REVERSE;SOURCE_NTH_OPTION_MAP;
   SOURCE_OPTION_MAP_SOME;SOURCE_HOLEKEY;SOURCE_KEYARGS;SOURCE_KEYNAME] THEN
  MESON_TAC[SOURCE_HOLEKEY;SOURCE_KEYARGS;SOURCE_KEYNAME]);;
let SOURCE_ROOT_CANDIDATE_OCCURRENCE = prove
 (`!ctx ids. LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx /\
   (!m name. source_nthOption(source_ctxNames ctx)m=SOME name ==>
    source_nestArity ctx name=source_ctxNumParams ctx+LENGTH(ids m)) ==>
   source_closedOccurrence ctx [](source_hiAt ctx 0)=source_memberOccurrence(LENGTH(source_ctxNames ctx))ids`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC[`i:num`;`n:num`] THEN REWRITE_TAC[SOURCE_ROOT_OCCURRENCE_NTH;SOURCE_MEMBER_OCCURRENCE] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `name:kname` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `i<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;LENGTH_REVERSE];ALL_TAC] THEN
    SUBGOAL_THEN `source_nthOption(source_ctxNames ctx)(LENGTH(source_ctxNames ctx)-1-i)=SOME name` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SOURCE_REVERSE_NTH];ALL_TAC] THEN
    EXISTS_TAC `LENGTH(source_ctxNames ctx)-1-i` THEN
    ASM_SIMP_TAC[SOURCE_LAST_INDEX_BOUND;SOURCE_HOLE_REVERSE_INDEX] THEN
    ASM_MESON_TAC[ADD_SYM;EQ_ADD_RCANCEL];
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `EL m(source_ctxNames ctx)` THEN
    SUBGOAL_THEN `source_nthOption(source_ctxNames ctx)m=SOME(EL m(source_ctxNames ctx))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SOURCE_NTH_OPTION];ALL_TAC] THEN
    SUBGOAL_THEN `source_nthOption(REVERSE(source_ctxNames ctx))(LENGTH(source_ctxNames ctx)-1-m)=
      SOME(EL m(source_ctxNames ctx))` ASSUME_TAC THENL
     [MP_TAC(ISPECL[`source_ctxNames ctx`;`LENGTH(source_ctxNames ctx)-1-m`]SOURCE_REVERSE_NTH) THEN
      ASM_SIMP_TAC[SOURCE_LAST_INDEX_BOUND;SOURCE_HOLE_REVERSE_INDEX];ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ADD_SYM]]);;
let SOURCE_ACCEPTED_CANDIDATE_OCCURRENCE = prove
 (`!r env p isRec out cvs p1 ctx hs.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_closedOccurrence ctx [](source_hiAt ctx 0)=
    source_memberOccurrence(LENGTH(source_ctxNames ctx))(source_contextIndices ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ROOT_CANDIDATE_OCCURRENCE THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];
    ASM_MESON_TAC[SOURCE_ACCEPTED_ROOT_ARITY]]);;
let source_root_candidate_occurrences_theorems=[
 "SOURCE_ACCEPTED_ROOT_ARITY",SOURCE_ACCEPTED_ROOT_ARITY;
 "SOURCE_ROOT_OCCURRENCE_NTH",SOURCE_ROOT_OCCURRENCE_NTH;
 "SOURCE_ROOT_CANDIDATE_OCCURRENCE",SOURCE_ROOT_CANDIDATE_OCCURRENCE;
 "SOURCE_ACCEPTED_CANDIDATE_OCCURRENCE",SOURCE_ACCEPTED_CANDIDATE_OCCURRENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ROOT CANDIDATE OCCURRENCES VERIFIED] %s\n%!" name)source_root_candidate_occurrences_theorems;;
