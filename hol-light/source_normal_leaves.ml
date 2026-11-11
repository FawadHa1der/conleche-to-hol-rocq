(* Normalizing and reclosing the actual constructor field loop retains only
   annotation leaves of the original telescope. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_claims;;
open Source_semantic_services;;
open Source_nest_records;;
open Source_nest_fields;;
open Source_nest_walk;;
open Source_type_reduction;;
open Source_positivity_red;;
let SOURCE_PI_DOMAIN_LEAVES = prove
 (`!A A' B. source_leavesSub A' A ==> source_leavesSub(EForall A' B)(EForall A B)`,
  REWRITE_TAC[SOURCE_LEAVES_SUB;SOURCE_FVARLEAVES;MEM_APPEND] THEN MESON_TAC[]);;
let SOURCE_NORMAL_CLOSED_LEAVES = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st'.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_frame(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   source_frame(base+j)(source_closeTelescope nds(base+j)body) /\
   source_leavesSub(source_closeTelescope nds(base+j)body)cur`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `nds:kexpr list=[]` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_CLOSE_TELESCOPE] THEN ASM_MESON_TAC[SOURCE_LEAVES_SUB];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `nds=CONS(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))
    (FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_FRAME_PI_PARTS](ASSUME `source_frame(base+j)(EForall a0 a1)`)) THEN
  SUBGOAL_THEN `source_frame(SUC(base+j))(source_inst1(EFVar(base+j)a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(base+j)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state)))) /\
    source_leavesSub(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))a0` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`fuel:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base+j`;`0`;`a0:kexpr`;
      `st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`] SOURCE_NEST_POS_RED) THEN
    ASM_REWRITE_TAC[SOURCE_RED_CLAIM] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(SUC(base+j))
    (source_closeTelescope(FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))(SUC(base+j))body) /\
    source_leavesSub
    (source_closeTelescope(FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))(SUC(base+j))body)
    (source_inst1(EFVar(base+j)a0)0 a1)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`SUC j`;
      `source_inst1(EFVar(base+j)a0)0 a1`;`SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
      `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
      `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
      `FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
      `SND(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
    ASM_REWRITE_TAC[PAIR;ADD_CLAUSES] THEN ASM_MESON_TAC[PAIR];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLOSE_TELESCOPE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INFERRED_PI THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_LEAVES_SUB_TRANS THEN
  EXISTS_TAC `EForall a0(source_abstract1(base+j)0
    (source_closeTelescope(FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))(SUC(base+j))body))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_PI_DOMAIN_LEAVES THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_REABSTRACT_PI_LEAVES THEN ASM_MESON_TAC[SOURCE_FRAME]]);;
let source_normal_leaves_theorems = [
 "SOURCE_PI_DOMAIN_LEAVES",SOURCE_PI_DOMAIN_LEAVES;
 "SOURCE_NORMAL_CLOSED_LEAVES",SOURCE_NORMAL_CLOSED_LEAVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL LEAVES VERIFIED] %s\n%!" name)source_normal_leaves_theorems;;
