(* The actual positivity field loop preserves each successive source frame.
   Its ordinary-output theorem and these bounds jointly discharge the raw
   no-hole telescope conditions consumed by the constructed carrier. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_io_app;;
open Source_semantic_services;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_fields;;
open Source_nest_walk;;
open Source_hole_telescope;;
open Source_ordinary_fields;;
open Source_positivity_frames;;
let SOURCE_RAW_FIELD_FRAMES = new_recursive_definition list_RECURSION
 `(!d. source_rawFieldFrames d [] <=> T) /\
  (!A fs d. source_rawFieldFrames d(CONS A fs) <=> source_frame d A /\ source_rawFieldFrames(SUC d)fs)`;;
let SOURCE_NEST_FIELDS_FRAMES = prove
 (`!n ctx r env fuel prog base j cur st ks nds body st'. source_whnfFrames r env /\ source_frame(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   source_rawFieldFrames(base+j)nds /\ source_frame(base+j+n)body`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ;ADD_CLAUSES] THEN MESON_TAC[SOURCE_RAW_FIELD_FRAMES];
    ALL_TAC] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))` STRIP_ASSUME_TAC))))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_FRAME_PI_PARTS](ASSUME `source_frame(base+j)(EForall a0 a1)`)) THEN
  SUBGOAL_THEN `source_frame(SUC(base+j))(source_inst1(EFVar(base+j)a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(base+j)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
      `base+j`;`0`;`a0:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]
       SOURCE_NEST_POS_FRAME) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames(SUC(base+j))(FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))) /\
    source_frame(SUC(base+j+n))(FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))))` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
      `prog:source_nest_hole list`;`base:num`;`SUC j`;`source_inst1(EFVar(base+j)a0)0 a1`;
      `SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
      `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
      `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
      `FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
      `SND(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
    ASM_REWRITE_TAC[PAIR;ADD_CLAUSES] THEN ASM_MESON_TAC[PAIR];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_RAW_FIELD_FRAMES;ADD_CLAUSES;FST;SND]);;
let SOURCE_FIELD_FRAMES_NO_HOLES = prove
 (`!fs d names lo hi. source_rawFieldFrames d fs /\ ALL(\e. ~source_nestOcc names lo hi e)fs ==>
   source_rawNoHoleFields names lo hi d fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;SOURCE_RAW_NO_HOLE_FIELDS;ALL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange h<=d /\ source_bvarBound h=0` STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_FRAME](ASSUME `source_frame d h`)) THEN MESON_TAC[SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_CHECKED_ORDINARY_FIELDS_CLOSED = prove
 (`!n ctx r env fuel prog base j cur st ks nds body st'. source_whnfFrames r env /\ source_frame(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   ALL source_kindOrdinary ks /\ source_hiAt ctx(LENGTH prog)<=base+j ==>
   source_teleNoHoles(source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))
    (source_readFields(base+j)nds)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_READ_FIELDS_NO_HOLES THEN
  EXISTS_TAC `source_ctxNames ctx` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FIELD_FRAMES_NO_HOLES THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;`prog:source_nest_hole list`;
      `base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;
      `body:kexpr`;`st':source_nest_state`] SOURCE_NEST_FIELDS_FRAMES) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;`prog:source_nest_hole list`;
      `base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;
      `body:kexpr`;`st':source_nest_state`] SOURCE_NEST_FIELDS_ORDINARY_NO_OCC) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_SOUND_ORDINARY_FIELDS_CLOSED = prove
 (`!S cval env phi r n ctx fuel prog base j cur st ks nds body st'.
   source_callsSound S cval env phi r /\ source_frame(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   ALL source_kindOrdinary ks /\ source_hiAt ctx(LENGTH prog)<=base+j ==>
   source_teleNoHoles(source_closedHoles(base+j)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog)))
    (source_readFields(base+j)nds)`,
  MESON_TAC[SOURCE_CALLS_WHNF_FRAMES;SOURCE_CHECKED_ORDINARY_FIELDS_CLOSED]);;
let source_field_frames_theorems = [
 "SOURCE_NEST_FIELDS_FRAMES",SOURCE_NEST_FIELDS_FRAMES;
 "SOURCE_FIELD_FRAMES_NO_HOLES",SOURCE_FIELD_FRAMES_NO_HOLES;
 "SOURCE_CHECKED_ORDINARY_FIELDS_CLOSED",SOURCE_CHECKED_ORDINARY_FIELDS_CLOSED;
 "SOURCE_SOUND_ORDINARY_FIELDS_CLOSED",SOURCE_SOUND_ORDINARY_FIELDS_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FIELD FRAMES VERIFIED] %s\n%!" name)source_field_frames_theorems;;
