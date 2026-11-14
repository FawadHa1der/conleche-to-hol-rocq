(* Reopening original field annotations preserves their closed readings
   using only source variable bounds; annotations need not be canonical. *)
open Con_leche;;
open Source_open_fields;;
open Source_crest_field_reading;;
let SOURCE_BOUNDED_PI_READING = prove
 (`!d A B. source_fvarRange(EForall A B)<=d /\ source_bvarBound(EForall A B)=0 ==>
   source_readAt d(EForall A B)=
    EForall(source_readAt d A)(source_readAt(SUC d)(source_inst1(EFVar d A)0 B))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO] THEN
  STRIP_TAC THEN SUBGOAL_THEN `source_readAt(SUC d)(source_inst1(EFVar d A)0 B)=source_closeN d 1 B` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC(REWRITE_RULE[GSYM ONE]
     (SPECL[`B:kexpr`;`d:num`;`A:kexpr`;`0`]SOURCE_CLOSE_OPEN_BINDER)) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;ONE]]);;
let SOURCE_OPEN_FIELDS_READING_BOUNDS = prove
 (`!n e d fvs body. source_fvarRange e<=d /\ source_bvarBound e=0 /\ source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_readAt d e=source_mkPis(source_readFields d(MAP source_fvarTypeD fvs))(source_readAt(d+n)body)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `fvs:kexpr list=[]` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_REWRITE_TAC[MAP;SOURCE_READ_FIELDS;SOURCE_MK_PIS;ADD_CLAUSES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `fvs=CONS(EFVar d a0)(FST(q:kexpr list#kexpr))` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `source_fvarRange(EForall a0 a1)<=d` THEN
  REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE] THEN STRIP_TAC THEN
  UNDISCH_TAC `source_bvarBound(EForall a0 a1)=0` THEN
  REWRITE_TAC[SOURCE_BVARBOUND;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_fvarRange(source_inst1(EFVar d a0)0 a1)<=SUC d /\
    source_bvarBound(source_inst1(EFVar d a0)0 a1)=0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RANGE_INSTANTIATE_BOUND THEN REWRITE_TAC[SOURCE_FVARRANGE;LE_REFL] THEN
      ASM_REWRITE_TAC[LE];
      MP_TAC(SPECL[`a1:kexpr`;`EFVar d a0`;`0`]SOURCE_BOUND_INSTANTIATE) THEN
      REWRITE_TAC[SOURCE_BVARBOUND] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[GSYM ONE];REWRITE_TAC[LE]]];ALL_TAC] THEN
  MP_TAC(SPECL[`d:num`;`a0:kexpr`;`a1:kexpr`]SOURCE_BOUNDED_PI_READING) THEN
  ASM_REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_BVARBOUND;UC_MAX_LE;LEVEL_MAX_ZERO;SOURCE_PRE_ZERO] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MAP;SOURCE_FVAR_TYPE;SOURCE_READ_FIELDS;SOURCE_MK_PIS] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1(EFVar d a0)0 a1`;`SUC d`;`FST(q:kexpr list#kexpr)`;`SND(q:kexpr list#kexpr)`]) THEN
  ASM_REWRITE_TAC[PAIR;ADD_CLAUSES] THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_OPENED_CTOR_FIELDS_BOUNDS = prove
 (`!n e d fvs body. source_fvarRange e<=d /\ source_bvarBound e=0 /\ source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_readCtorFields d n e=source_readFields d(MAP source_fvarTypeD fvs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`d:num`;`n:num`;`e:kexpr`;`source_readFields d(MAP source_fvarTypeD fvs)`;`source_readAt(d+n)body`]
    SOURCE_READ_CTOR_EXACT) THEN
  ASM_SIMP_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_OPEN_FIELDS_READING_BOUNDS] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];MESON_TAC[]]);;
let source_open_field_reading_bounds_theorems=[
 "SOURCE_BOUNDED_PI_READING",SOURCE_BOUNDED_PI_READING;
 "SOURCE_OPEN_FIELDS_READING_BOUNDS",SOURCE_OPEN_FIELDS_READING_BOUNDS;
 "SOURCE_OPENED_CTOR_FIELDS_BOUNDS",SOURCE_OPENED_CTOR_FIELDS_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE OPEN FIELD READING BOUNDS VERIFIED] %s\n%!" name)source_open_field_reading_bounds_theorems;;
