(* Actual opened constructor fields inherit their annotated source contexts
   from the fitted telescope. Recorded sort zero then forces the selected
   witness to be the proof point, including non-Prop universes at zero. *)
open Con_leche;;
open Source_list_inst;;
open Source_block_telescope;;
open Source_block_shape;;
open Source_hole_telescope;;
open Source_hole_spines;;
open Source_type_context;;
open Source_opened_framed_type;;
open Source_projection_recorded_points;;
let SOURCE_PROJECTION_OPENED_FIELD_FRAME = prove
 (`!n S cval env phi rho e d fvs body xs j fv.
   source_framedTypeAt S cval env phi rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs /\
   j<n /\ source_nthOption fvs j=SOME fv ==>
   source_framedTypeAt S cval env phi(source_consValues(source_take j xs)rho)
     (d+j)(source_fvarTypeD fv) /\
   st_mem S(EL j xs)(interp S cval env(source_readAt(d+j)(source_fvarTypeD fv))phi
     (source_consValues(source_take j xs)rho))`,
  INDUCT_TAC THENL [REWRITE_TAC[LT];ALL_TAC] THEN
  FIRST_X_ASSUM(fun ih -> REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC)STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `fvs=CONS(EFVar d a0)(FST(q:kexpr list#kexpr))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `xr:V list` SUBST_ALL_TAC))
    (ISPEC `xs:V list`(cases "list")) THENL
   [ASM_MESON_TAC[MAP;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_NIL];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_SPINE_FIT_CONS]) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)(SPEC `j:num` num_CASES) THENL
   [SUBGOAL_THEN `fv=EFVar d a0` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[SOURCE_NTH_OPTION;LENGTH;LT_0;EL;HD;injectivity "option"];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_TAKE_ZERO;SOURCE_CONS_VALUES;SOURCE_FVAR_TYPE;ADD_CLAUSES;EL;HD] THEN
    MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_DOMAIN THEN EXISTS_TAC `a1:kexpr` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`vpush x rho`;
    `source_inst1(EFVar d a0)0 a1`;`SUC d`;`FST(q:kexpr list#kexpr)`;
    `SND(q:kexpr list#kexpr)`;`xr:V list`;`k:num`;`fv:kexpr`]ih) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_FRAMED_TYPE_AT_OPEN THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[PAIR];
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[LT_SUC];
      UNDISCH_TAC `source_nthOption(CONS(EFVar d a0)(FST(q:kexpr list#kexpr)))(SUC k)=SOME fv` THEN
      REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT_SUC;EL;TL]];
    REWRITE_TAC[SOURCE_TAKE;NOT_SUC;SUC_SUB1;SOURCE_CONS_VALUES;EL;TL;ADD_CLAUSES]]));;
let SOURCE_PROJECTION_OPENED_FIELD_POINT = prove
 (`!S cval env phi r n prop large s d e fvs body idxs sorts rho xs j fv.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs /\
   source_checkStructFieldSortsI r env prop large s d fvs idxs n=INR sorts /\
   j<n /\ source_nthOption fvs j=SOME fv /\ Level_eval phi(EL j sorts)=0 ==>
   EL j xs=st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`e:kexpr`;`d:num`;`fvs:kexpr list`;`body:kexpr`;`xs:V list`;`j:num`;`fv:kexpr`]
    SOURCE_PROJECTION_OPENED_FIELD_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `Gamma:kexpr list` STRIP_ASSUME_TAC)ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `n:num`;`prop:bool`;`large:bool`;`s:klevel`;`d:num`;`fvs:kexpr list`;`idxs:kexpr list`;`sorts:klevel list`;
    `j:num`;`fv:kexpr`;`Gamma:kexpr list`;`source_consValues(source_take j(xs:V list))(rho:num->V)`;
    `EL j(xs:V list)`]SOURCE_RECORDED_FIELD_POINT) THEN ASM_REWRITE_TAC[]);;
let SOURCE_PROJECTION_OPENED_NONPROP_POINT = prove
 (`!S cval env phi r n large s d e fvs body idxs sorts rho xs j fv.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_framedTypeAt S cval env phi rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_spineFit S cval env phi rho(source_readFields d(MAP source_fvarTypeD fvs))xs /\
   source_checkStructFieldSortsI r env F large s d fvs idxs n=INR sorts /\
   j<n /\ source_nthOption fvs j=SOME fv /\ Level_eval phi s=0 ==>
   EL j xs=st_pt S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `rho:num->V`;`e:kexpr`;`d:num`;`fvs:kexpr list`;`body:kexpr`;`xs:V list`;`j:num`;`fv:kexpr`]
    SOURCE_PROJECTION_OPENED_FIELD_FRAME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FRAMED_TYPE_AT] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `Gamma:kexpr list` STRIP_ASSUME_TAC)ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `n:num`;`large:bool`;`s:klevel`;`d:num`;`fvs:kexpr list`;`idxs:kexpr list`;`sorts:klevel list`;
    `j:num`;`fv:kexpr`;`Gamma:kexpr list`;`source_consValues(source_take j(xs:V list))(rho:num->V)`;
    `EL j(xs:V list)`]SOURCE_NONPROP_RECORDED_FIELD_POINT) THEN ASM_REWRITE_TAC[]);;
let source_projection_opened_field_theorems=[
 "SOURCE_PROJECTION_OPENED_FIELD_FRAME",SOURCE_PROJECTION_OPENED_FIELD_FRAME;
 "SOURCE_PROJECTION_OPENED_FIELD_POINT",SOURCE_PROJECTION_OPENED_FIELD_POINT;
 "SOURCE_PROJECTION_OPENED_NONPROP_POINT",SOURCE_PROJECTION_OPENED_NONPROP_POINT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION OPENED FIELD VERIFIED] %s\n%!" name)source_projection_opened_field_theorems;;
