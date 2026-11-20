(* The actual sequential field loop assembles the recursive walk's field
   induction results. Both the cache predicate and the annotated raw tail
   are transported at every executed normalized binder. *)
open Con_leche;;
open Source_nest_fields;;
open Source_nested_telescope_context;;
open Source_nested_field_leaves;;
open Source_nested_telescope_steps;;
open Source_recursive_occurrence_slots;;
let SOURCE_NEST_FIELDS_STEP_RUN = prove
 (`!n rec prog base j cur st ks nds body st'.
   source_nestFields rec prog base(SUC n)j cur st=INR(ks,(nds,(body,st'))) ==>
   ?A B q ks' nds'. cur=EForall A B /\ rec prog(base+j)0 A st=INR q /\
    source_nestFields rec prog base n(SUC j)(source_inst1(EFVar(base+j)A)0 B)(SND(SND q))=INR(ks',(nds',(body,st'))) /\
    ks=CONS(FST q)ks' /\ nds=CONS(FST(SND q))nds'`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_NEST_FIELDS_ACCESS_STEPS = prove
 (`!n S cval env phi r ctx fuel prog w P base j cur st ks nds body st' rel.
   SetTheory S /\ source_callsSound S cval env phi r /\ P st /\
   source_nestedRelationFrame S ctx w prog(base+j)rel /\ source_nestedTypedOn S cval env phi rel(base+j)cur /\
   (!d rel' e before q. P before /\ source_nestedRelationFrame S ctx w prog d rel' /\
    source_nestedTypedOn S cval env phi rel' d e /\ source_nestPos r env ctx fuel prog d 0 e before=INR q ==>
    P(SND(SND q)) /\ source_nestedFieldConclusion S cval env phi ctx w prog d(FST(SND q))
     (source_closedOccurrence ctx prog d)rel') /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   P st' /\ source_nestedTelescopeSteps S cval env phi ctx w prog(base+j)nds(source_closedOccurrence ctx prog(base+j))rel`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN STRIP_TAC THEN
    ASM_MESON_TAC[SOURCE_NESTED_TELESCOPE_STEPS];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "tail_induction") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`source_nestPos r env ctx fuel`;`prog:source_nest_hole list`;`base:num`;`j:num`;
   `cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]
   SOURCE_NEST_FIELDS_STEP_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`
   (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`
    (X_CHOOSE_THEN `ks':source_nest_kind list`(X_CHOOSE_THEN `nds':kexpr list` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `source_nestedTypedOn S cval env phi rel(base+j)A` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NESTED_TYPED_DOMAIN THEN EXISTS_TAC `B:kexpr` THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `P(SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))) /\
   source_nestedFieldConclusion S cval env phi ctx w prog(base+j)(FST(SND q))(source_closedOccurrence ctx prog(base+j))rel`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedRelationFrame S ctx w prog(SUC(base+j))
    (source_underBoth S cval env phi rel(source_readAt(base+j)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))))`
    ASSUME_TAC THENL [MATCH_MP_TAC SOURCE_NESTED_RELATION_UNDER THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedTypedOn S cval env phi
    (source_underBoth S cval env phi rel(source_readAt(base+j)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))))
    (SUC(base+j))(source_inst1(EFVar(base+j)A)0 B)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NESTED_TYPED_OPEN_NORMAL THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`st:source_nest_state`] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  USE_THEN "tail_induction"(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`w:num`;`P:source_nest_state->bool`;
   `base:num`;`SUC j`;`source_inst1(EFVar(base+j)A)0 B`;`SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
   `ks':source_nest_kind list`;`nds':kexpr list`;`body:kexpr`;`st':source_nest_state`;
   `source_underBoth S cval env phi rel(source_readAt(base+j)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state)))))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[ADD_CLAUSES]) THEN ASM_REWRITE_TAC[SOURCE_NESTED_TELESCOPE_STEPS] THEN
  UNDISCH_TAC `source_nestedFieldConclusion S cval env phi ctx w prog(base+j)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))(source_closedOccurrence ctx prog(base+j))rel` THEN
  REWRITE_TAC[SOURCE_NESTED_FIELD_CONCLUSION] THEN
  DISCH_THEN(CONJUNCTS_THEN2(K ALL_TAC)(X_CHOOSE_THEN `bound:(num->V)->V` STRIP_ASSUME_TAC)) THEN

  EXISTS_TAC `bound:(num->V)->V` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_closedOccurrence ctx prog(SUC(base+j))=source_shiftOcc(source_closedOccurrence ctx prog(base+j))`
    (fun th->ASM_REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC SOURCE_CLOSED_OCCURRENCE_SHIFT THEN ASM_MESON_TAC[SOURCE_NESTED_RELATION_FRAME]);;
let source_nested_telescope_walk_theorems=[
 "SOURCE_NEST_FIELDS_STEP_RUN",SOURCE_NEST_FIELDS_STEP_RUN;
 "SOURCE_NEST_FIELDS_ACCESS_STEPS",SOURCE_NEST_FIELDS_ACCESS_STEPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED TELESCOPE WALK VERIFIED] %s\n%!" name)source_nested_telescope_walk_theorems;;
