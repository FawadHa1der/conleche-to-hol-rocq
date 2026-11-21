(* Actual fresh member installation selects the newly recorded datum.
   Earlier stored records cannot own a name absent from their environment. *)
open Con_leche;;
open Source_stored_datum_choice;;
open Source_recorded_lfp_data;;
open Source_former_positions;;
open Source_ctor_accepted_calls;;
let SOURCE_STORED_RECORD_FRESH_NAME = prove
 (`!S env cval blocks n D.
   source_lfpFormerRecords S env cval blocks /\ Env_find env n=NONE /\ MEM D blocks ==>
   ~MEM n(source_lfpNames D)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_lfpFormerRecord S D env cval` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORDS];ALL_TAC] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`n:kname`]SOURCE_LFP_MEMBER_SELECTED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_lfpFormerRecord S D env cval` THEN
  REWRITE_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_VALUES] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`source_lfpMember D n`;`n:kname`]) THEN
  ASM_REWRITE_TAC[distinctness "option"]);;
let SOURCE_STORED_DATUM_FRESH_APPEND = prove
 (`!S env cval blocks D n.
   source_lfpFormerRecords S env cval blocks /\ Env_find env n=NONE /\ MEM n(source_lfpNames D) ==>
   source_storedDatum(APPEND blocks[D])n=D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(source_storedDatum(APPEND blocks[D])n)(APPEND blocks[D]) /\
    MEM n(source_lfpNames(source_storedDatum(APPEND blocks[D])n))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_STORED_DATUM] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `D:source_lfp_datum` THEN ASM_REWRITE_TAC[MEM_APPEND;MEM];ALL_TAC] THEN
  SUBGOAL_THEN `~MEM(source_storedDatum(APPEND blocks[D])n)blocks` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_RECORD_FRESH_NAME];ALL_TAC] THEN
  ASM_MESON_TAC[MEM_APPEND;MEM]);;
let SOURCE_ACCEPTED_CURRENT_DATUM = prove
 (`!S cval env blocks r p isRec out cvs p1 ctx hs iws outs n.
   source_lfpFormerRecords S env cval blocks /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   MEM n(source_ctxNames ctx) ==>
   source_storedDatum(APPEND blocks[source_recordedLfpData S cval env ctx iws p1 outs])n=
    source_recordedLfpData S cval env ctx iws p1 outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_STORED_DATUM_FRESH_APPEND THEN
  MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`] THEN
  ASM_REWRITE_TAC[SOURCE_RECORDED_LFP_DATA;SOURCE_LFP_NAMES] THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1 /\ MAP cv_name cvs=source_memberNames p1`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXNAMES;SOURCE_BLOCK_INDS_NAMES];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`]SOURCE_ACCEPTED_FORMERS_FRESH) THEN
  ASM_REWRITE_TAC[SOURCE_FORMERS_FRESH] THEN ASM_MESON_TAC[ALL_MEM;MEM_MAP]);;
let source_stored_current_datum_theorems=[
 "SOURCE_STORED_RECORD_FRESH_NAME",SOURCE_STORED_RECORD_FRESH_NAME;
 "SOURCE_STORED_DATUM_FRESH_APPEND",SOURCE_STORED_DATUM_FRESH_APPEND;
 "SOURCE_ACCEPTED_CURRENT_DATUM",SOURCE_ACCEPTED_CURRENT_DATUM];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CURRENT DATUM VERIFIED] %s\n%!" name)source_stored_current_datum_theorems;;
