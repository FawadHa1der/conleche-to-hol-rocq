(* The actual normalized field run fixes the stored telescope exactly. *)
open Con_leche;;
open Source_field_frames;;
open Source_constructor_reading_parts;;
let SOURCE_EXECUTED_FIELD_READING = prove
 (`!n ctx r env fuel prog d cur st ks nds body st'.
   source_whnfFrames r env /\ source_frame d cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog d n 0 cur st=INR(ks,(nds,(body,st'))) ==>
   LENGTH nds=n /\ source_rawFieldFrames d nds /\ source_frame(d+n)body /\
   source_readCtorFields d n(source_closeTelescope nds d body)=source_readFields d nds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames d nds /\ source_frame(d+n)body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
    `prog:source_nest_hole list`;`d:num`;`0`;`cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
    `nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`d:num`;`n:num`;`source_closeTelescope nds d body`;
    `source_readFields d nds`;`source_readAt(d+n)body`]SOURCE_READ_CTOR_EXACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH] THEN
    MP_TAC(SPECL[`nds:kexpr list`;`d:num`;`body:kexpr`]SOURCE_READ_CLOSE_TELESCOPE) THEN
    ASM_REWRITE_TAC[];MESON_TAC[]]);;
let source_executed_field_reading_theorems=["SOURCE_EXECUTED_FIELD_READING",SOURCE_EXECUTED_FIELD_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE EXECUTED FIELD READING VERIFIED] %s\n%!" name)source_executed_field_reading_theorems;;
