(* The actual constructor loop builds a forest and preserves the cache
   invariant; appending normalized records cannot alter the cached keys. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_tele_derivation;;
open Source_positivity_ctor_transition;;
let SOURCE_POS_CTORS_RUN_DERIVATION = prove
 (`!cs r env ctx P rec prog hi us ds names holes st out.
   P st /\
   (!before after. P before /\ source_stateKeys before=source_stateKeys after ==> P after) /\
   (!crest d e before q. P before /\ rec crest prog d 0 e before=INR q ==>
     P(SND(SND q)) /\ ?ts. source_posDeriv r env ctx(SourcePosField prog d 0 e(FST q)(FST(SND q)))ts) /\
   source_nestCtors ctx r env rec prog hi us ds names holes cs st=INR out ==>
   P(SND out) /\ ?ts. source_posDeriv r env ctx(SourcePosCtors prog hi us ds names holes cs)ts`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CTORS;injectivity "sum"] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SND];
     EXISTS_TAC `[]:source_pos_tree list` THEN MATCH_ACCEPT_TAC(List.nth(CONJUNCTS SOURCE_POS_DERIV_RULES)6)];ALL_TAC] THEN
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
   `SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]SOURCE_POS_TELE_RUN_DERIVATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[];
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `ts:source_pos_tree list`))] THEN
  ABBREV_TAC `next=SourceNestState(source_stateKeys(SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))))
    (source_stateActive(SND(SND(SND q))))(APPEND(source_stateCtorNfs(SND(SND(SND q))))
     [source_nestCtorNf ctx prog hi us ds(FST(h:constant_val#num))(FST(SND q))(FST(SND(SND q)))])` THEN
  SUBGOAL_THEN `(P:source_nest_state->bool)next` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_stateKeys next=source_stateKeys(SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))))`
      ASSUME_TAC THENL [EXPAND_TAC "next" THEN REWRITE_TAC[SOURCE_STATEKEYS];ASM_MESON_TAC[]];ALL_TAC] THEN
  USE_THEN "ctor_induction"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`P:source_nest_state->bool`;
   `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
   `next:source_nest_state`;`rest:(source_nest_kind list#kexpr)list#source_nest_state`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `ts':source_pos_tree list`))] THEN
  ASM_REWRITE_TAC[SND] THEN EXISTS_TAC `APPEND(ts:source_pos_tree list)ts'` THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)[GSYM(ISPEC `h:constant_val#num`PAIR)] THEN
  MATCH_MP_TAC(List.nth(CONJUNCTS SOURCE_POS_DERIV_RULES)7) THEN
  MAP_EVERY EXISTS_TAC[`crest:kexpr`;`ty:kexpr`;`sv:klevel`;
   `FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
   `FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
   `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`] THEN ASM_REWRITE_TAC[]);;
let source_positivity_ctor_derivation_theorems=["SOURCE_POS_CTORS_RUN_DERIVATION",SOURCE_POS_CTORS_RUN_DERIVATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CTOR DERIVATION VERIFIED] %s\n%!" name)source_positivity_ctor_derivation_theorems;;
