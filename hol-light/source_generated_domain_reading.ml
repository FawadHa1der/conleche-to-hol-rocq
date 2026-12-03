(* The generator's actual fresh field variables can open a different
   recorded telescope. Their annotations do not affect its closed domains. *)
open Con_leche;;
open Source_open_field_reading_bounds;;
open Source_class_generate;;
let SOURCE_BOUNDED_PI_FRESH_READING = prove
 (`!d A B ty. source_fvarRange(EForall A B)<=d /\ source_bvarBound(EForall A B)=0 ==>
   source_readAt d(EForall A B)=
    EForall(source_readAt d A)(source_readAt(SUC d)(source_inst1(EFVar d ty)0 B))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO] THEN
  STRIP_TAC THEN SUBGOAL_THEN `source_readAt(SUC d)(source_inst1(EFVar d ty)0 B)=source_closeN d 1 B` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE]
     (SPECL[`B:kexpr`;`d:num`;`ty:kexpr`;`0`]SOURCE_CLOSE_OPEN_BINDER)) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;ONE]]);;
let SOURCE_GENERATED_DOMAINS_READING = prove
 (`!n generated d xs result e ds.
   source_openPisAtFvars n generated d=SOME(xs,result) /\
   source_targetPiDomsWith xs e=SOME ds /\ source_fvarRange e<=d /\ source_bvarBound e=0 ==>
   ?tail. source_readAt d e=source_mkPis(source_readFields d ds)tail`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN STRIP_TAC THEN
    SUBGOAL_THEN `xs:kexpr list=[]` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_targetPiDomsWith [] e=SOME ds` THEN
    ASM_REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;injectivity "option"] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[SOURCE_READ_FIELDS;SOURCE_MK_PIS] THEN MESON_TAC[];
    POP_ASSUM(LABEL_TAC "domains_IH")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_fvarRange e<=d` THEN
  UNDISCH_TAC `source_bvarBound e=0` THEN
  UNDISCH_TAC `source_targetPiDomsWith xs e=SOME ds` THEN
  STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:kexpr list` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE;SOURCE_BVARBOUND;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ds=CONS(a0:kexpr)rest` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_inst1(EFVar d A)0 a1)<=SUC d /\
    source_bvarBound(source_inst1(EFVar d A)0 a1)=0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RANGE_INSTANTIATE_BOUND THEN REWRITE_TAC[SOURCE_FVARRANGE;LE_REFL] THEN ASM_REWRITE_TAC[LE];
      MP_TAC(SPECL[`a1:kexpr`;`EFVar d A`;`0`]SOURCE_BOUND_INSTANTIATE) THEN
      REWRITE_TAC[SOURCE_BVARBOUND] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM ONE];REWRITE_TAC[LE]]];ALL_TAC] THEN
  REMOVE_THEN "domains_IH"(MP_TAC o SPECL[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`;`result:kexpr`;
    `source_inst1(EFVar d A)0 a1`;`rest:kexpr list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tail:kexpr` ASSUME_TAC) THEN EXISTS_TAC `tail:kexpr` THEN
  MP_TAC(SPECL[`d:num`;`a0:kexpr`;`a1:kexpr`;`A:kexpr`]SOURCE_BOUNDED_PI_FRESH_READING) THEN
  ASM_REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO;
    SOURCE_READ_FIELDS;SOURCE_MK_PIS]);;
let SOURCE_GENERATED_DOMAINS_CTOR_FIELDS = prove
 (`!n generated d xs result e ds.
   source_openPisAtFvars n generated d=SOME(xs,result) /\
   source_targetPiDomsWith xs e=SOME ds /\ source_fvarRange e<=d /\ source_bvarBound e=0 ==>
   source_readCtorFields d n e=source_readFields d ds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;`generated:kexpr`;`d:num`;`xs:kexpr list`;`result:kexpr`;`e:kexpr`;`ds:kexpr list`]
    SOURCE_GENERATED_DOMAINS_READING) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tail:kexpr` ASSUME_TAC) THEN
  MP_TAC(SPECL[`d:num`;`n:num`;`e:kexpr`;`source_readFields d ds`;`tail:kexpr`]SOURCE_READ_CTOR_EXACT) THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_TARGET_PI_DOMS_LENGTH;SOURCE_OPEN_PIS_LENGTH];MESON_TAC[]]);;
let source_generated_domain_reading_theorems=[
 "SOURCE_BOUNDED_PI_FRESH_READING",SOURCE_BOUNDED_PI_FRESH_READING;
 "SOURCE_GENERATED_DOMAINS_READING",SOURCE_GENERATED_DOMAINS_READING;
 "SOURCE_GENERATED_DOMAINS_CTOR_FIELDS",SOURCE_GENERATED_DOMAINS_CTOR_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED DOMAIN READING VERIFIED] %s\n%!" name)source_generated_domain_reading_theorems;;
