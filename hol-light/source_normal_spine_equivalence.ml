(* The actual normalizing field walk and the original source telescope
   admit exactly the same dependent argument lists. Normalized carrier
   domains remain unchanged; each continuation opens with its original type. *)
open Con_leche;;
open Source_normal_telescope;;
open Source_hole_spines;;
let SOURCE_NORMAL_SPINE_EQUIVALENCE = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' fvs tail rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_openPisAtFvars n cur(base+j)=SOME(fvs,tail) ==>
   !xs. source_spineFit S cval env phi rho(source_readFields(base+j)nds)xs <=>
     source_spineFit S cval env phi rho(source_readFields(base+j)(MAP source_fvarTypeD fvs))xs`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_OPEN_PIS_FVARS;injectivity "sum";injectivity "option";PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ;
    SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))` STRIP_ASSUME_TAC)))
    (X_CHOOSE_THEN `opened:kexpr list#kexpr` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `nds=CONS(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))
    (FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))) /\
    fvs=CONS(EFVar(base+j)a0)(FST(opened:kexpr list#kexpr))` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(base+j)a0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_DOMAIN THEN EXISTS_TAC `a1:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base+j`;`a0:kexpr`;`st:source_nest_state`;
    `q:source_nest_kind#(kexpr#source_nest_state)`;`rho:num->V`]SOURCE_FRAMED_NEST_READING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `xs:V list` THEN STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS] THEN
  ASM_CASES_TAC `st_mem S a0'(interp S cval env
    (source_readAt(base+j)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state)))))phi rho)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi(vpush a0' rho)(SUC(base+j))
    (source_inst1(EFVar(base+j)a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`SUC j`;
    `source_inst1(EFVar(base+j)a0)0 a1`;`SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
    `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
    `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
    `FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
    `SND(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
    `FST(opened:kexpr list#kexpr)`;`SND(opened:kexpr list#kexpr)`;`vpush a0' rho`]) THEN
  ASM_REWRITE_TAC[PAIR;ADD_CLAUSES] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[PAIR];DISCH_THEN(MP_TAC o SPEC `a1':V list`) THEN REWRITE_TAC[]]);;
let source_normal_spine_equivalence_theorems=[
 "SOURCE_NORMAL_SPINE_EQUIVALENCE",SOURCE_NORMAL_SPINE_EQUIVALENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL SPINE EQUIVALENCE VERIFIED] %s\n%!" name)source_normal_spine_equivalence_theorems;;
