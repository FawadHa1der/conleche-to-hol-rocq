(* The actual constructor loop retains every node frame and identifies
   each recorded normalized constructor with all derivations of its input. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_instantiated_tele;;
open Source_positivity_recorded_state;;
open Source_positivity_recorded_frames;;
open Source_positivity_recorded_ctor_rows;;
open Source_positivity_ctor_transition;;
let SOURCE_POS_INST_CTORS_RUN = prove
 (`!cs r env ctx P rec prog hi us ds names holes st out.
   P st /\
   (!before after. P before /\ source_stateKeys before=source_stateKeys after /\
     (!nf. MEM nf(source_stateCtorNfs before) ==> MEM nf(source_stateCtorNfs after)) ==> P after) /\
   (!crest d e before q. P before /\ rec crest prog d 0 e before=INR q ==>
     P(SND(SND q)) /\ ?ts. source_posInstDeriv r env ctx(SourcePosField prog d 0 e(FST q)(FST(SND q)))ts /\
      source_posNodesIn r env ctx before(SND(SND q))ts) /\
   source_nestCtors ctx r env rec prog hi us ds names holes cs st=INR out ==>
   P(SND out) /\ ?ts. source_posInstDeriv r env ctx(SourcePosCtors prog hi us ds names holes cs)ts /\
    source_posNodesIn r env ctx st(SND out)ts /\
    source_posCtorRecords r env ctx(source_stateCtorNfs(SND out))prog hi us ds names holes cs`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CTORS;injectivity "sum"] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SND];
     EXISTS_TAC `[]:source_pos_tree list` THEN REWRITE_TAC[SOURCE_POS_CTOR_RECORDS_NIL] THEN
     CONJ_TAC THENL [MATCH_ACCEPT_TAC(List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)6);
      MATCH_MP_TAC SOURCE_POS_NODES_IN_NIL THEN ASM_MESON_TAC[SND]]];ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ctor_induction") THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
   `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
   `FST(h:constant_val#num)`;`SND(h:constant_val#num)`;`t:(constant_val#num)list`;`st:source_nest_state`;
   `out:(source_nest_kind list#kexpr)list#source_nest_state`]SOURCE_POS_CTOR_TRANSITION) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `ty:kexpr`
   (X_CHOOSE_THEN `sv:klevel`(X_CHOOSE_THEN `q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`
    (X_CHOOSE_THEN `rest:(source_nest_kind list#kexpr)list#source_nest_state` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL[`SND(h:constant_val#num)`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `P:source_nest_state->bool`;
   `(rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state)))crest`;
   `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;
   `FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;`FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
   `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
   `SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]SOURCE_POS_INST_TELE_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[];
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC))] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SOURCE_POS_INST_DERIV_FORGET) THEN
  ABBREV_TAC `next=SourceNestState(source_stateKeys(SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))))
    (source_stateActive(SND(SND(SND q))))(APPEND(source_stateCtorNfs(SND(SND(SND q))))
     [source_nestCtorNf ctx prog hi us ds(FST(h:constant_val#num))(FST(SND q))(FST(SND(SND q)))])` THEN
  SUBGOAL_THEN `source_stateKeys next=source_stateKeys(SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))) /\
    (!nf. MEM nf(source_stateCtorNfs(SND(SND(SND q)))) ==> MEM nf(source_stateCtorNfs next))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN REWRITE_TAC[SOURCE_STATEKEYS;SOURCE_STATECTORNFS;MEM_APPEND] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `(P:source_nest_state->bool)next` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_posNodesIn r env ctx st next ts` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_NODES_IN_GROW THEN EXISTS_TAC `SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))` THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC
     `[source_nestCtorNf ctx prog hi us ds(FST(h:constant_val#num))(FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))(FST(SND(SND q)))]` THEN
    EXPAND_TAC "next" THEN REWRITE_TAC[SOURCE_STATECTORNFS];ALL_TAC] THEN
  REMOVE_THEN "ctor_induction"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`P:source_nest_state->bool`;
   `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
   `next:source_nest_state`;`rest:(source_nest_kind list#kexpr)list#source_nest_state`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ts':source_pos_tree list` STRIP_ASSUME_TAC))] THEN
  ASM_REWRITE_TAC[SND] THEN EXISTS_TAC `APPEND(ts:source_pos_tree list)ts'` THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)[GSYM(ISPEC `h:constant_val#num`PAIR)] THEN
    MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_INST_DERIV_RULES)7) THEN
    MAP_EVERY EXISTS_TAC[`crest:kexpr`;`ty:kexpr`;`sv:klevel`;
     `FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
     `FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
     `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_POS_NODES_IN_TRANS THEN EXISTS_TAC `next:source_nest_state` THEN ASM_REWRITE_TAC[SND];
    MATCH_MP_TAC SOURCE_POS_CTOR_RECORDS_CONS THEN MAP_EVERY EXISTS_TAC
     [`crest:kexpr`;`FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
      `FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
      `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;`ts:source_pos_tree list`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`next:source_nest_state`;
     `SND(rest:(source_nest_kind list#kexpr)list#source_nest_state)`;`ts':source_pos_tree list`]SOURCE_POS_NODES_IN_MEM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "next" THEN
    REWRITE_TAC[SOURCE_STATECTORNFS;MEM_APPEND;MEM]]);;
let source_positivity_instantiated_ctors_theorems=["SOURCE_POS_INST_CTORS_RUN",SOURCE_POS_INST_CTORS_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED CTORS VERIFIED] %s\n%!" name)source_positivity_instantiated_ctors_theorems;;
