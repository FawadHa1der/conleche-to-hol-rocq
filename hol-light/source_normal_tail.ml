(* A fitting normalized constructor spine retains an actual satisfying
   annotated context for the constructor result. *)
open Con_leche;;
open Source_syntax;;
open Source_semantic_services;;
open Source_nest_records;;
open Source_nest_fields;;
open Source_nest_walk;;
open Source_hole_telescope;;
open Source_hole_spines;;
open Source_type_context;;
open Source_normal_telescope;;
let SOURCE_NORMAL_TELESCOPE_TAIL = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   !xs. source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs ==>
    source_framedTypeAt S cval env phi(source_consValues xs rho)(base+j+n)body`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `xs:V list=[]` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[SOURCE_READ_FIELDS;SOURCE_SPINE_FIT];
      ASM_MESON_TAC[SOURCE_CONS_VALUES;ADD_CLAUSES]];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `nds=CONS(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))
    (FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(base+j)a0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_DOMAIN THEN EXISTS_TAC `a1:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base+j`;`a0:kexpr`;`st:source_nest_state`;
    `q:source_nest_kind#(kexpr#source_nest_state)`;`rho:num->V`] SOURCE_FRAMED_NEST_READING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `xs:V list` THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_CONS_VALUES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi(vpush a0' rho)(SUC(base+j))(source_inst1(EFVar(base+j)a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`SUC j`;
    `source_inst1(EFVar(base+j)a0)0 a1`;`SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
    `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
    `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
    `FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
    `SND(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;`vpush a0' rho`]) THEN
  ASM_REWRITE_TAC[PAIR;ADD_CLAUSES] THEN ASM_MESON_TAC[PAIR]);;
let source_normal_tail_theorems = ["SOURCE_NORMAL_TELESCOPE_TAIL",SOURCE_NORMAL_TELESCOPE_TAIL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL TAIL VERIFIED] %s\n%!" name)source_normal_tail_theorems;;
