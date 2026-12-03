(* Product and sequential telescope rules keep the original source
   annotations throughout the directed positivity induction. *)
open Con_leche;;
open Source_positivity_monotone_variables;;
open Source_positivity_monotone_context;;
open Source_positivity_derivation_reading;;
open Source_nested_variable_types;;
open Source_hole_frames;;
open Source_hole_closing;;
open Source_positivity_monotone_steps;;
open Source_positivity_monotone_field_cases;;
open Source_field_frames;;
let SOURCE_POS_VARIABLE_PRODUCT_CASE = prove
 (`!S cval env phi r ctx prog d e A B rel.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_frame d e /\
   source_posMonoContext S ctx prog d rel /\ source_nestedVariableTypes S cval env phi rel d e /\
   source_call_whnf r env d e=INR(EForall A B) /\
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))A /\
   (!rel'. source_frame(SUC d)(source_inst1(EFVar d A)0 B) /\
    source_posMonoContext S ctx prog(SUC d)rel' /\
    source_nestedVariableTypes S cval env phi rel'(SUC d)(source_inst1(EFVar d A)0 B) ==>
    source_monoOn S cval env phi rel'(source_readAt(SUC d)(source_inst1(EFVar d A)0 B))) ==>
   source_monoOn S cval env phi rel(source_readAt d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d e(EForall A B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d(EForall A B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedVariableTypes S cval env phi rel d(EForall A B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_VARIABLE_REDUCTION];ALL_TAC] THEN
  SUBGOAL_THEN `source_constOn S cval env phi rel(source_readAt d A)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_CONSTANT_OFF_HOLES THEN
    MAP_EVERY EXISTS_TAC[`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME;SOURCE_WSCOPED_RANGE;SOURCE_POS_MONO_CONTEXT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_MONOTONE_REDUCTION THEN EXISTS_TAC `EForall A B` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_NESTED_VARIABLE_TYPED];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_TYPED_PRODUCT_MONO THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_VARIABLE_TYPED];ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS];
    MATCH_MP_TAC SOURCE_POS_MONO_CONTEXT_UNDER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_POS_VARIABLE_OPEN_MONO THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_CONST_ON_MONO THEN ASM_REWRITE_TAC[]]);;
let SOURCE_POS_VARIABLE_TELE_STEP = prove
 (`!S cval env phi r ctx prog base j A B kind nd ts nds rel.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posDeriv r env ctx(SourcePosField prog(base+j)0 A kind nd)ts /\
   source_frame(base+j)(EForall A B) /\ source_posMonoContext S ctx prog(base+j)rel /\
   source_nestedVariableTypes S cval env phi rel(base+j)(EForall A B) /\
   source_monoOn S cval env phi rel(source_readAt(base+j)A) /\
   (!rel'. source_frame(base+SUC j)(source_inst1(EFVar(base+j)A)0 B) /\
    source_posMonoContext S ctx prog(base+SUC j)rel' /\
    source_nestedVariableTypes S cval env phi rel'(base+SUC j)(source_inst1(EFVar(base+j)A)0 B) ==>
    source_teleMono S cval env phi rel'(source_readFields(base+SUC j)nds)) ==>
   source_teleMono S cval env phi rel(source_readFields(base+j)(CONS nd nds))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nestedTypedOn S cval env phi rel(base+j)A` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_VARIABLE_DOMAIN;SOURCE_NESTED_VARIABLE_TYPED];ALL_TAC] THEN
  SUBGOAL_THEN `source_monoOn S cval env phi rel(source_readAt(base+j)nd)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
     `prog:source_nest_hole list`;`base+j`;`0`;`A:kexpr`;`kind:source_nest_kind`;`nd:kexpr`;`ts:source_pos_tree list`;
     `rel:(num->V)->(num->V)->bool`]SOURCE_POS_TYPED_NORMAL_MONO) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_TELE_MONO] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `source_underRel S cval env phi rel(source_readAt(base+j)nd)`) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS];
    MATCH_MP_TAC SOURCE_POS_MONO_CONTEXT_UNDER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_POS_VARIABLE_OPEN_NORMAL_MONO THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `kind:source_nest_kind`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[]]);;
let source_positivity_variable_steps_theorems=[
 "SOURCE_POS_VARIABLE_PRODUCT_CASE",SOURCE_POS_VARIABLE_PRODUCT_CASE;
 "SOURCE_POS_VARIABLE_TELE_STEP",SOURCE_POS_VARIABLE_TELE_STEP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY VARIABLE STEPS VERIFIED] %s\n%!" name)source_positivity_variable_steps_theorems;;
