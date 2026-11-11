(* The actual positivity walk preserves the whole dependent constructor
   telescope. A fitting normalized field is transported to the original
   domain before its annotated continuation is opened. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_semantic_services;;
open Source_nest_records;;
open Source_nest_fields;;
open Source_nest_walk;;
open Source_hole_telescope;;
open Source_hole_values;;
open Source_positivity_red;;
open Source_type_context;;
let SOURCE_FRAMED_PI_READING = prove
 (`!d A B. source_frame d(EForall A B) ==>
   source_readAt d(EForall A B)=
    EForall(source_readAt d A)(source_readAt(SUC d)(source_inst1(EFVar d A)0 B))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_PI_PARTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt(SUC d)(source_inst1(EFVar d A)0 B)=source_closeN d 1 B`
    SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN
    MATCH_MP_TAC(REWRITE_RULE[GSYM ONE](ISPECL[`B:kexpr`;`d:num`;`A:kexpr`;`0`] SOURCE_CLOSE_OPEN_BINDER)) THEN
    ASM_MESON_TAC[SOURCE_WSCOPED_RANGE];
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;ONE]]);;
let SOURCE_FRAMED_NEST_READING = prove
 (`!S cval env phi r ctx fuel prog d e st q rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho d e /\
   source_nestPos r env ctx fuel prog d 0 e st=INR q ==>
   source_framedTypeAt S cval env phi rho d(FST(SND q)) /\
   interp S cval env(source_readAt d e)phi rho=interp S cval env(source_readAt d(FST(SND q)))phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_RED THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NEST_POS_RED THEN ASM_MESON_TAC[]);;
let SOURCE_NORMAL_TELESCOPE_READING = prove
 (`!n S cval env phi r ctx fuel prog base j cur st ks nds body st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_framedTypeAt S cval env phi rho(base+j)cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   interp S cval env(source_readAt(base+j)cur)phi rho=
    source_piFields S cval env phi rho(source_readFields(base+j)nds)
      (\s. interp S cval env(source_readAt(base+j+n)body)phi s)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `nds:kexpr list=[]` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_PI_FIELDS;ADD_CLAUSES];ALL_TAC] THEN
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
  SUBGOAL_THEN `source_readAt(base+j)(EForall a0 a1)=
    EForall(source_readAt(base+j)a0)(source_readAt(SUC(base+j))(source_inst1(EFVar(base+j)a0)0 a1))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_PI_READING THEN ASM_MESON_TAC[SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_PI_FIELDS;interp] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi(vpush x rho)(SUC(base+j))(source_inst1(EFVar(base+j)a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`ctx:source_nest_ctx`;`fuel:num`;`prog:source_nest_hole list`;`base:num`;`SUC j`;
    `source_inst1(EFVar(base+j)a0)0 a1`;`SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
    `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
    `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
    `FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
    `SND(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;`vpush x rho`]) THEN
  ASM_REWRITE_TAC[PAIR;ADD_CLAUSES] THEN ASM_MESON_TAC[PAIR]);;
let source_normal_telescope_theorems = [
 "SOURCE_FRAMED_PI_READING",SOURCE_FRAMED_PI_READING;
 "SOURCE_FRAMED_NEST_READING",SOURCE_FRAMED_NEST_READING;
 "SOURCE_NORMAL_TELESCOPE_READING",SOURCE_NORMAL_TELESCOPE_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE NORMAL TELESCOPE VERIFIED] %s\n%!" name)source_normal_telescope_theorems;;
