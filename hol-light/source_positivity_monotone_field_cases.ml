(* The actual ordinary, active-hole and product PosDeriv rules preserve
   membership along directed hole assignments. The product uses its raw
   annotated recursive premise, not a newly chosen field annotation. *)
open Con_leche;;
open Source_positivity_monotone_steps;;
open Source_positivity_monotone_context;;
open Source_occurrence_monotone;;
open Source_nested_telescope_context;;
open Source_nested_typed_reduction;;
open Source_semantic_services;;
open Source_type_context;;
open Source_hole_frames;;
open Source_hole_closing;;
let SOURCE_POS_MONOTONE_ORDINARY_CASE = prove
 (`!S cval env phi r ctx prog d e w rel.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_frame d e /\
   source_posMonoContext S ctx prog d rel /\ source_nestedTypedOn S cval env phi rel d e /\
   source_call_whnf r env d e=INR w /\
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w ==>
   source_monoOn S cval env phi rel(source_readAt d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d e w` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_MONOTONE_REDUCTION THEN EXISTS_TAC `w:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CONST_ON_MONO THEN MATCH_MP_TAC SOURCE_READ_CONSTANT_OFF_HOLES THEN
  MAP_EVERY EXISTS_TAC[`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_RED_CLAIM;SOURCE_FRAME;SOURCE_WSCOPED_RANGE;SOURCE_POS_MONO_CONTEXT]);;
let SOURCE_POS_MONOTONE_HOLE_CASE = prove
 (`!S cval env phi r ctx prog d e w i ty h rel.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_frame d e /\
   source_posMonoContext S ctx prog d rel /\ source_nestedTypedOn S cval env phi rel d e /\
   source_call_whnf r env d e=INR w /\ getAppFn w=EFVar i ty /\ source_nestHoleAt ctx prog i=SOME h /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))a)(getAppArgs w) /\
   LENGTH(getAppArgs w)+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)) ==>
   source_monoOn S cval env phi rel(source_readAt d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d e w` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_MONOTONE_REDUCTION THEN EXISTS_TAC `w:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FRAMED_HOLE_MONO THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`i:num`;`ty:kexpr`;`h:source_nest_hole`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_RED_CLAIM;SOURCE_POS_MONO_CONTEXT]);;
let SOURCE_POS_MONOTONE_PRODUCT_CASE = prove
 (`!S cval env phi r ctx prog d e A B rel.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_frame d e /\
   source_posMonoContext S ctx prog d rel /\ source_nestedTypedOn S cval env phi rel d e /\
   source_call_whnf r env d e=INR(EForall A B) /\
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))A /\
   (!rel'. source_posMonoContext S ctx prog(SUC d)rel' /\
    source_nestedTypedOn S cval env phi rel'(SUC d)(source_inst1(EFVar d A)0 B) ==>
    source_monoOn S cval env phi rel'(source_readAt(SUC d)(source_inst1(EFVar d A)0 B))) ==>
   source_monoOn S cval env phi rel(source_readAt d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_redClaim S cval env phi d e(EForall A B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SOUND];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d(EForall A B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedTypedOn S cval env phi rel d(EForall A B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NESTED_TYPED_REDUCTION];ALL_TAC] THEN
  SUBGOAL_THEN `source_constOn S cval env phi rel(source_readAt d A)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_READ_CONSTANT_OFF_HOLES THEN
    MAP_EVERY EXISTS_TAC[`source_ctxNames ctx`;`source_ctxNumParams ctx`;`source_hiAt ctx(LENGTH(prog:source_nest_hole list))`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME;SOURCE_WSCOPED_RANGE;SOURCE_POS_MONO_CONTEXT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_MONOTONE_REDUCTION THEN EXISTS_TAC `EForall A B` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_POS_TYPED_PRODUCT_MONO THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_MONO_CONTEXT_UNDER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_POS_TYPED_OPEN_MONO THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_CONST_ON_MONO THEN ASM_REWRITE_TAC[]]);;
let source_positivity_monotone_field_cases_theorems=[
 "SOURCE_POS_MONOTONE_ORDINARY_CASE",SOURCE_POS_MONOTONE_ORDINARY_CASE;
 "SOURCE_POS_MONOTONE_HOLE_CASE",SOURCE_POS_MONOTONE_HOLE_CASE;
 "SOURCE_POS_MONOTONE_PRODUCT_CASE",SOURCE_POS_MONOTONE_PRODUCT_CASE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY MONOTONE FIELD CASES VERIFIED] %s\n%!" name)source_positivity_monotone_field_cases_theorems;;
