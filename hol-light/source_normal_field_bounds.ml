(* The exact field normalizer preserves a bound on the original opened
   dependent domains. Continuations are opened using the original annotation. *)
open Con_leche;;
open Source_nonrecursive_prior_fields;;
let SOURCE_NORMAL_FIELDS_BOUNDS = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' rho fvs rawbody w.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_openPisAtFvars n cur(base+j)=SOME(fvs,rawbody) /\
   source_fieldBounds S cval env phi rho w(source_readFields(base+j)(MAP source_fvarTypeD fvs)) /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   source_fieldBounds S cval env phi rho w(source_readFields(base+j)nds)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN
    MESON_TAC[SOURCE_READ_FIELDS;SOURCE_FIELD_BOUNDS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))` STRIP_ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `nds=CONS(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))
    (FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_openPisAtFvars(SUC n)(EForall a0 a1)(base+j)=SOME(fvs,rawbody)` THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `rawq:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `fvs=CONS(EFVar(base+j)a0)(FST(rawq:kexpr list#kexpr))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_fieldBounds S cval env phi rho w
    (source_readFields(base+j)(MAP source_fvarTypeD(CONS(EFVar(base+j)a0)(FST(rawq:kexpr list#kexpr)))))` THEN
  REWRITE_TAC[MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_FIELD_BOUNDS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(base+j)a0` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_DOMAIN THEN EXISTS_TAC `a1:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho(base+j)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state)))) /\
    interp S cval env(source_readAt(base+j)a0)phi rho=
    interp S cval env(source_readAt(base+j)(FST(SND(q:source_nest_kind#(kexpr#source_nest_state)))))phi rho`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_RED THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL[`fuel:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `r:source_calls`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base+j`;`0`;`a0:kexpr`;
      `st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`] SOURCE_NEST_POS_RED) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_FIELD_BOUNDS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi(vpush x rho)(SUC(base+j))(source_inst1(EFVar(base+j)a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`SUC j`;
    `source_inst1(EFVar(base+j)a0)0 a1`;`SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
    `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
    `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
    `FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
    `SND(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;`vpush x rho`;`FST(rawq:kexpr list#kexpr)`;`SND(rawq:kexpr list#kexpr)`;`w:num`]) THEN
  ASM_REWRITE_TAC[PAIR;ADD_CLAUSES] THEN ASM_MESON_TAC[PAIR]);;
let source_normal_field_bounds_theorems=["SOURCE_NORMAL_FIELDS_BOUNDS",SOURCE_NORMAL_FIELDS_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL FIELD BOUNDS VERIFIED] %s\n%!" name)source_normal_field_bounds_theorems;;
