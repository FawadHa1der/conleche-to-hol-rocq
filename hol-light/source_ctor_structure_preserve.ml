(* Constructor insertion preserves every existing projection law and the
   unitlike former laws. New eta-capable heads require reconstruction. *)
open Con_leche;;
open Source_ctor_model_fold;;
open Source_former_projection_install;;
let SOURCE_CTORS_PROJECTION_LAWS = prove
 (`!cs env S cval w i np.
   source_formersFresh env(MAP FST cs) /\ source_projectionNames env /\
   source_projectionTypes S cval env /\ source_projectionFields S cval env ==>
   source_projectionNames(source_consSumCtors np cs env) /\
   source_projectionTypes S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env) /\
   source_projectionFields S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CICtor(FST(h:constant_val#num))np(SND h))(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name(FST(h:constant_val#num)))((w:num->constant_val->(kname->num)->V)i(FST h))cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name(FST(h:constant_val#num)))=NONE /\ source_formersFresh next(MAP FST(t:(constant_val#num)list))`
    STRIP_ASSUME_TAC THENL [EXPAND_TAC "next" THEN ASM_MESON_TAC[SOURCE_CTORS_FRESH_STEP];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionNames next /\ source_projectionTypes S nextval next /\ source_projectionFields S nextval next`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL[`env:kenv`;`CICtor(FST(h:constant_val#num))np(SND h)`]SOURCE_PROJECTION_NAMES_FRESH);
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CICtor(FST(h:constant_val#num))np(SND h)`;
        `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]SOURCE_PROJECTION_TYPES_FRESH);
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CICtor(FST(h:constant_val#num))np(SND h)`;
        `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]SOURCE_PROJECTION_FIELDS_FRESH)] THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`next:kenv`;`S:st_ops`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`np:num`]) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS]);;
let SOURCE_CTORS_UNIT_TYPES = prove
 (`!cs S env cval w i np. source_unitTypes S cval env ==>
   source_unitTypes S(source_formerReadings(MAP FST cs)i w cval)(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MAP;SOURCE_CONS_SUM_CTORS;SOURCE_FORMER_READINGS] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CICtor(FST(h:constant_val#num))np(SND h)`;
    `(w:num->constant_val->(kname->num)->V)i(FST(h:constant_val#num))`]SOURCE_UNIT_TYPES_NONIND) THEN
  ASM_REWRITE_TAC[ci_name;toConstantVal;distinctness "constant_info"]);;
let SOURCE_CTORS_PROJECTION_SCOPE = prove
 (`!cs np env. source_projectionScoped(source_consSumCtors np cs env) <=> source_projectionScoped env`,
  REWRITE_TAC[SOURCE_PROJECTION_SCOPED;ENV_FINDPROJ;SOURCE_CONS_SUM_CTORS_TABLES]);;
let source_ctor_structure_preserve_theorems=[
 "SOURCE_CTORS_PROJECTION_LAWS",SOURCE_CTORS_PROJECTION_LAWS;
 "SOURCE_CTORS_UNIT_TYPES",SOURCE_CTORS_UNIT_TYPES;
 "SOURCE_CTORS_PROJECTION_SCOPE",SOURCE_CTORS_PROJECTION_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR STRUCTURE PRESERVE VERIFIED] %s\n%!" name)source_ctor_structure_preserve_theorems;;
