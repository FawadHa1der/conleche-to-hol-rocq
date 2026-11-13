(* Preserve exact row positions while moving checked field bounds to the
   bounded operator representation. These are abbreviations of the existing
   normalized carrier inputs, not replacement domain definitions. *)
open Con_leche;;
open Source_accepted_field_bounds;;
let SOURCE_RECORDED_FIELDS = new_definition
 `source_recordedFields ctx p outs=source_boundedCtorFields(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))
   (\m. source_ms_ctors(source_blockMemberAt p m))(\m. source_getDefault outs m[])`;;
let SOURCE_RECORDED_RESULTS = new_definition
 `source_recordedResults ctx p outs=source_boundedCtorResults(source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))
   (\m. source_ms_ctors(source_blockMemberAt p m))(\m. source_getDefault outs m[])`;;
let SOURCE_CTOR_FIELDS_ALL = prove
 (`!cs outs P d. ALL2(\c q. P(source_readCtorFields d(SND c)(SND q)))cs outs ==> ALL P(source_ctorFields d cs outs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `outs:(source_nest_kind list#kexpr)list`(cases "list")) THEN
  REWRITE_TAC[ALL2;SOURCE_CTOR_FIELDS;SOURCE_CTOR_READINGS;SOURCE_ZIP;MAP;ALL;FST;SND] THEN
  ASM_MESON_TAC[SOURCE_CTOR_FIELDS;SOURCE_CTOR_READINGS]);;
let SOURCE_CTOR_RELATION_AT = prove
 (`!p. !outs:((source_nest_kind list#kexpr)list)list. !P m. ALL2(ALL2 P)(MAP source_ms_ctors(source_bs_members p))outs /\ m<LENGTH(source_memberNames p) ==>
   ALL2 P(source_ms_ctors(source_blockMemberAt p m))(source_getDefault outs m[])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL[`MAP source_ms_ctors(source_bs_members p)`;`outs:((source_nest_kind list#kexpr)list)list`;
    `ALL2(P:constant_val#num->source_nest_kind list#kexpr->bool)`;`m:num`]SOURCE_ALL2_AT) THEN
  ASM_SIMP_TAC[LENGTH_MAP;EL_MAP;SOURCE_BLOCK_MEMBER_AT;SOURCE_GET_DEFAULT] THEN MESON_TAC[]);;
let SOURCE_RECORDED_FIELDS_ALL = prove
 (`!ctx p outs P m. source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   ALL2(ALL2(\c q. P(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))(MAP source_ms_ctors(source_bs_members p))outs ==>
   ALL P(source_recordedFields ctx p outs m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_BOUNDED_CTOR_FIELDS;EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`)] THEN
  MATCH_MP_TAC SOURCE_CTOR_FIELDS_ALL THEN
  SUBGOAL_THEN `source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)=source_hiAt ctx 0` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_RECORDED_FIELD_AT = prove
 (`!ctx p outs P m j fs. source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   ALL2(ALL2(\c q. P(source_readCtorFields(source_hiAt ctx 0)(SND c)(SND q))))(MAP source_ms_ctors(source_bs_members p))outs /\
   source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==> P fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(P:kexpr list->bool)(source_recordedFields ctx p outs m)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECORDED_FIELDS_ALL THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[ALL_MEM;SOURCE_NTH_OPTION_RUN;MEM_EL]]);;
let SOURCE_RECORDED_CARRIER_FRAME_EXACT = prove
 (`!S cval env phi ctx rho values iws p outs.
   source_recordedCarrierFrame S cval env phi ctx rho values iws p outs=
   source_acceptedFrame S cval env phi ctx rho values(iws phi)
    (source_acceptedCarrier S cval env phi ctx rho values(iws phi)(source_recordedFields ctx p outs)(source_recordedResults ctx p outs))`,
  REWRITE_TAC[SOURCE_RECORDED_CARRIER_FRAME;SOURCE_RECORDED_FIELDS;SOURCE_RECORDED_RESULTS]);;
let source_recorded_operator_bounds_theorems=[
 "SOURCE_CTOR_FIELDS_ALL",SOURCE_CTOR_FIELDS_ALL;
 "SOURCE_CTOR_RELATION_AT",SOURCE_CTOR_RELATION_AT;
 "SOURCE_RECORDED_FIELDS_ALL",SOURCE_RECORDED_FIELDS_ALL;
 "SOURCE_RECORDED_FIELD_AT",SOURCE_RECORDED_FIELD_AT;
 "SOURCE_RECORDED_CARRIER_FRAME_EXACT",SOURCE_RECORDED_CARRIER_FRAME_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECORDED OPERATOR BOUNDS VERIFIED] %s\n%!" name)source_recorded_operator_bounds_theorems;;
