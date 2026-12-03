(* Source checked field sorts and the actual projection guard recover the
   exact selected/used fields even when the installed carrier is erased. *)
open Con_leche;;
open Source_ctor_sums;;
open Source_ctor_fields_exact;;
open Source_stored_injection_law;;
open Source_projection_erased_fields;;
let SOURCE_INJECTION_FIELD_OR_POINT = prove
 (`!S w tag xs i. SetTheory S /\ i<LENGTH(xs:V list) /\
   (~(w=0) \/ EL i xs=st_pt S) ==>
   st_field S(SUC i)(source_injection S w tag xs)=EL i xs`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN ASM_CASES_TAC `w=0` THENL
   [ASM_REWRITE_TAC[SOURCE_INJECTION;ST_FIELD_PROJ] THEN
    ASM_SIMP_TAC[ST_PROJ_PT] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_INJECTION_FIELD THEN ASM_REWRITE_TAC[]]);;
let SOURCE_LFP_PROJECTION_FIELD_OR_POINT = prove
 (`!S D phi m tag xs i. SetTheory S /\ source_lfpInjectionLaw S D /\ i<LENGTH(xs:V list) /\
   (~(source_lfpLevel D phi=0) \/ EL i xs=st_pt S) ==>
   st_field S(SUC i)(source_lfpInjection D phi m tag xs)=EL i xs`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_lfpInjection D phi m tag xs=source_injection S(source_lfpLevel D phi)tag xs`
    SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_LFP_INJECTION_LAW];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_INJECTION_FIELD_OR_POINT THEN ASM_REWRITE_TAC[]);;
let projection_fields_debug name : tactic = fun goal -> print_endline name; print_goal goal; ALL_TAC goal;;
let SOURCE_LFP_PROJECTION_CHECKED_FIELDS = prove
 (`!S D cval env phi r entry us m n prop large s d e fvs body idxs sorts rho xs cty i.
   SetTheory S /\ source_lfpInjectionLaw S D /\ LENGTH(xs:V list)=n /\
   source_callsSound S cval env(Level_substFn phi(source_pe_levelparams entry)us)r /\
   source_framedTypeAt S cval env(Level_substFn phi(source_pe_levelparams entry)us)rho d e /\
   source_openPisAtFvars n e d=SOME(fvs,body) /\
   source_spineFit S cval env(Level_substFn phi(source_pe_levelparams entry)us)rho
     (source_readFields d(MAP source_fvarTypeD fvs))xs /\
   source_checkStructFieldSortsI r env prop large s d fvs idxs n=INR sorts /\
   i<n /\ source_pe_fieldsort entry=source_getDefault(source_structProjGuards cty d n sorts)i LZero /\
   source_pe_structsort entry=s /\ (prop <=> uc_equiv s LZero=SOME T) /\
   source_lfpLevel D(Level_substFn phi(source_pe_levelparams entry)us)=
     Level_eval(Level_substFn phi(source_pe_levelparams entry)us)s /\
   source_entryFireOk entry us ==>
   st_field S(SUC i)(source_lfpInjection D(Level_substFn phi(source_pe_levelparams entry)us)m 0 xs)=EL i xs /\
   (!j. j<i /\ source_structUsedLater cty d j ==>
     st_field S(SUC j)(source_lfpInjection D(Level_substFn phi(source_pe_levelparams entry)us)m 0 xs)=EL j xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j<n /\ (j=i \/ j<i /\ source_structUsedLater cty d j) ==>
    ~(source_lfpLevel D(Level_substFn phi(source_pe_levelparams entry)us)=0) \/ EL j(xs:V list)=st_pt S`
    ASSUME_TAC THENL
   [ASM_CASES_TAC `source_lfpLevel D(Level_substFn phi(source_pe_levelparams entry)us)=0` THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `prop:bool` THENL
     [SUBGOAL_THEN `source_checkStructFieldSortsI r env T large s d fvs idxs n=INR sorts` ASSUME_TAC THENL
       [ACCEPT_TAC(REWRITE_RULE[EQT_INTRO(ASSUME `prop:bool`)](ASSUME
         `source_checkStructFieldSortsI r env prop large s d fvs idxs n=INR sorts`));ALL_TAC] THEN
      SUBGOAL_THEN `uc_equiv s LZero=SOME T` ASSUME_TAC THENL
       [ACCEPT_TAC(EQ_MP(ASSUME `prop <=> uc_equiv s LZero=SOME T`)(ASSUME `prop:bool`));ALL_TAC] THEN
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
        `entry:proj_entry`;`us:klevel list`;`n:num`;`large:bool`;`s:klevel`;`d:num`;`e:kexpr`;
        `fvs:kexpr list`;`body:kexpr`;`idxs:kexpr list`;`sorts:klevel list`;`rho:num->V`;`xs:V list`;
        `cty:kexpr`;`i:num`]SOURCE_PROP_PROJECTION_OPENED_POINTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
        `Level_substFn phi(source_pe_levelparams entry)us`;`r:source_calls`;`n:num`;`large:bool`;
        `s:klevel`;`d:num`;`e:kexpr`;`fvs:kexpr list`;`body:kexpr`;`idxs:kexpr list`;
        `sorts:klevel list`;`rho:num->V`;`xs:V list`]SOURCE_NONPROP_PROJECTION_OPENED_POINTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];MESON_TAC[]]];ALL_TAC] THEN
  SUBGOAL_THEN `!j. j<n /\ (j=i \/ j<i /\ source_structUsedLater cty d j) ==>
    st_field S(SUC j)(source_lfpInjection D(Level_substFn phi(source_pe_levelparams entry)us)m 0 xs)=EL j xs`
    ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPEC `j:num` (ASSUME
      `!j. j<n /\ (j=i \/ j<i /\ source_structUsedLater cty d j) ==>
       ~(source_lfpLevel D(Level_substFn phi(source_pe_levelparams entry)us)=0) \/ EL j(xs:V list)=st_pt S`)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
    MATCH_MP_TAC SOURCE_LFP_PROJECTION_FIELD_OR_POINT THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `i:num` (ASSUME
      `!j. j<n /\ (j=i \/ j<i /\ source_structUsedLater cty d j) ==>
       st_field S(SUC j)(source_lfpInjection D(Level_substFn phi(source_pe_levelparams entry)us)m 0 xs)=EL j xs`)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(SPEC `j:num` (ASSUME
      `!j. j<n /\ (j=i \/ j<i /\ source_structUsedLater cty d j) ==>
       st_field S(SUC j)(source_lfpInjection D(Level_substFn phi(source_pe_levelparams entry)us)m 0 xs)=EL j xs`)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LT_TRANS];REWRITE_TAC[]]] THEN
  projection_fields_debug "FIELDS_FINAL_RESIDUAL" THEN ASM_MESON_TAC[]);;
let source_projection_injection_fields_theorems=[
 "SOURCE_INJECTION_FIELD_OR_POINT",SOURCE_INJECTION_FIELD_OR_POINT;
 "SOURCE_LFP_PROJECTION_FIELD_OR_POINT",SOURCE_LFP_PROJECTION_FIELD_OR_POINT;
 "SOURCE_LFP_PROJECTION_CHECKED_FIELDS",SOURCE_LFP_PROJECTION_CHECKED_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION INJECTION FIELDS VERIFIED] %s\n%!" name)source_projection_injection_fields_theorems;;
