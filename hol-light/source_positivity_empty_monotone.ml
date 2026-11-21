(* A derivation with no nested-container nodes is monotone directly from
   its actual ordinary, own-hole, ancestor-hole and product rules. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_node_frames;;
open Source_positivity_monotone_field_cases;;
open Source_positivity_monotone_steps;;
open Source_positivity_monotone_context;;
open Source_nested_telescope_context;;
open Source_field_frames;;
let SOURCE_POS_EMPTY_MONO_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!S cval env phi ctx prog dep kb e kind nf ts.
   source_posEmptyMonoJ S cval env phi ctx(SourcePosField prog dep kb e kind nf)(ts:source_pos_tree list) <=> ts=[] ==>
    !rel. source_frame dep e /\ source_posMonoContext S ctx prog dep rel /\
     source_nestedTypedOn S cval env phi rel dep e ==> source_monoOn S cval env phi rel(source_readAt dep e)) /\
  (!S cval env phi ctx prog base n j cur ks nds body ts.
   source_posEmptyMonoJ S cval env phi ctx(SourcePosTele prog base n j cur ks nds body)ts <=> ts=[] ==>
    !rel. source_frame(base+j)cur /\ source_posMonoContext S ctx prog(base+j)rel /\
     source_nestedTypedOn S cval env phi rel(base+j)cur ==> source_teleMono S cval env phi rel(source_readFields(base+j)nds)) /\
  (!S cval env phi ctx prog hi us ds names holes cs ts.
   source_posEmptyMonoJ S cval env phi ctx(SourcePosCtors prog hi us ds names holes cs)ts <=> T) /\
  (!S cval env phi ctx prog us ds grp ts.
   source_posEmptyMonoJ S cval env phi ctx(SourcePosFrame prog us ds grp)ts <=> T)`;;
let SOURCE_POS_DERIV_EMPTY_MONO = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==>
   !S cval phi. SetTheory S /\ source_callsSound S cval env phi r ==> source_posEmptyMonoJ S cval env phi ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_STRONG_INDUCT THEN
  REWRITE_TAC[SOURCE_POS_EMPTY_MONO_J;distinctness "list";CONJUNCT1 SOURCE_READ_FIELDS;CONJUNCT1 SOURCE_TELE_MONO] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_POS_MONOTONE_ORDINARY_CASE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`w:kexpr`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN X_GEN_TAC `rel:(num->V)->(num->V)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_POS_MONOTONE_PRODUCT_CASE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`a:kexpr`;`b:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `rel':(num->V)->(num->V)->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_MESON_TAC[SOURCE_CALLS_SOUND;SOURCE_RED_CLAIM;SOURCE_FRAME_PI_PARTS];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_POS_MONOTONE_HOLE_CASE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`w:kexpr`;`i:num`;`ty:kexpr`;`h:source_nest_hole`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN X_GEN_TAC `rel:(num->V)->(num->V)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ts:source_pos_tree list=[] /\ ts':source_pos_tree list=[]` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[APPEND_EQ_NIL];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_POS_MONOTONE_TELE_STEP THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`a:kexpr`;`b:kexpr`;
     `k:source_nest_kind`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th->if free_in `nds:kexpr list`(concl th) then failwith "tail induction" else
       MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`]th)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_NESTED_TYPED_DOMAIN];
      X_GEN_TAC `rel':(num->V)->(num->V)->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]]]);;
let SOURCE_POS_EMPTY_FIELD_MONO = prove
 (`!S cval env phi r ctx prog d kb e kind nf rel.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posDeriv r env ctx(SourcePosField prog d kb e kind nf)[] /\
   source_frame d e /\ source_posMonoContext S ctx prog d rel /\ source_nestedTypedOn S cval env phi rel d e ==>
   source_monoOn S cval env phi rel(source_readAt d e)`,
  MESON_TAC[SOURCE_POS_DERIV_EMPTY_MONO;SOURCE_POS_EMPTY_MONO_J]);;
let SOURCE_POS_EMPTY_TELE_MONO = prove
 (`!S cval env phi r ctx prog base n j cur ks nds body rel.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)[] /\
   source_frame(base+j)cur /\ source_posMonoContext S ctx prog(base+j)rel /\
   source_nestedTypedOn S cval env phi rel(base+j)cur ==>
   source_teleMono S cval env phi rel(source_readFields(base+j)nds)`,
  MESON_TAC[SOURCE_POS_DERIV_EMPTY_MONO;SOURCE_POS_EMPTY_MONO_J]);;
let source_positivity_empty_monotone_theorems=[
 "SOURCE_POS_DERIV_EMPTY_MONO",SOURCE_POS_DERIV_EMPTY_MONO;
 "SOURCE_POS_EMPTY_FIELD_MONO",SOURCE_POS_EMPTY_FIELD_MONO;
 "SOURCE_POS_EMPTY_TELE_MONO",SOURCE_POS_EMPTY_TELE_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY EMPTY MONOTONE VERIFIED] %s\n%!" name)source_positivity_empty_monotone_theorems;;
