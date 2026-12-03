(* Successful root lookup fixes the stored member, source coordinate and
   exact instantiated annotation key in the constructed unique table. *)
open Con_leche;;
open Source_stored_group_coverage;;
open Source_positivity_hole_cases;;
open Source_recursive_occurrence_slots;;
open Source_nest_context;;
open Source_nest_records;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_canonical_context;;
let SOURCE_POS_ROOT_SELECTED_METADATA = prove
 (`!D ctx slot h m name.
   source_lfpTableShape D /\ source_lfpNames D=source_ctxNames ctx /\
   source_nestHoleAt ctx[]slot=SOME h /\ name=source_keyName(source_holeKey h) /\ m=source_lfpMember D name ==>
   slot=source_ctxNumParams ctx+m /\ source_nthOption(source_ctxNames ctx)m=SOME name /\
   MEM name(source_lfpNames D) /\
   h=SourceNestHole(SourceNestKey name(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx))(source_ctxNumParams ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNumParams ctx<=slot` ASSUME_TAC THENL
   [MP_TAC(ASSUME `source_nestHoleAt ctx[]slot=SOME h`) THEN REWRITE_TAC[SOURCE_NEST_HOLE_AT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"];ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[SOURCE_NEST_HOLE_AT;REVERSE;APPEND_NIL;SOURCE_ROOT_HOLES;
    SOURCE_NTH_OPTION_MAP;SOURCE_OPTION_MAP_SOME;ASSUME `source_ctxNumParams ctx<=slot`]
   (ASSUME `source_nestHoleAt ctx[]slot=SOME h`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:kname` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(name:kname)=n` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `name=source_keyName(source_holeKey h)`;
     ASSUME `h=SourceNestHole(SourceNestKey n(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx))(source_ctxNumParams ctx)`;
     SOURCE_HOLEKEY;SOURCE_KEYNAME];ALL_TAC] THEN
  SUBGOAL_THEN `m=slot-source_ctxNumParams ctx` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `m=source_lfpMember D name`;ASSUME `(name:kname)=n`] THEN
    MATCH_MP_TAC SOURCE_LFP_MEMBER_AT THEN REWRITE_TAC[ASSUME `source_lfpNames D=source_ctxNames ctx`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ASSUME `m=slot-source_ctxNumParams ctx`] THEN MP_TAC(ASSUME `source_ctxNumParams ctx<=slot`) THEN
    MESON_TAC[SUB_ADD;ADD_SYM];
    REWRITE_TAC[ASSUME `m=slot-source_ctxNumParams ctx`;ASSUME `(name:kname)=n`] THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ASSUME `source_lfpNames D=source_ctxNames ctx`;ASSUME `(name:kname)=n`] THEN
    MP_TAC(ASSUME `source_nthOption(source_ctxNames ctx)(slot-source_ctxNumParams ctx)=SOME n`) THEN
    REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[MEM_EL];
    REWRITE_TAC[ASSUME `(name:kname)=n`] THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_positivity_root_selected_metadata_theorems=["SOURCE_POS_ROOT_SELECTED_METADATA",SOURCE_POS_ROOT_SELECTED_METADATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ROOT SELECTED METADATA VERIFIED] %s\n%!" name)source_positivity_root_selected_metadata_theorems;;
