(* Canonical member replacement preserves every raw telescope domain,
   including domains under arbitrary preceding field values. *)
open Con_leche;;
open Source_field_reading_equality;;
open Source_closed_field_telescope;;
open Source_prefix_reading;;
open Source_member_holes;;
let SOURCE_CANONICAL_FIELDS_READING = prove
 (`!fs names us np S cval env phi rho d xs.
   (!c m. source_findIndex c names=SOME m ==>
     spine_apps S(interp S cval env(EConst c us)phi rho)
      (list_of_seq(\i. rho(d-1-i))np)=rho(d-1-(np+m))) ==>
   source_fieldsEqual S cval env phi(source_consValues xs rho)
    (source_closedFields d(LENGTH xs)(MAP(source_replaceApps(source_nestCanonSub names us np)0 np)fs))
    (source_closedFields d(LENGTH xs)fs)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP;SOURCE_CLOSED_FIELDS;SOURCE_FIELDS_EQUAL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MAP;SOURCE_CLOSED_FIELDS;SOURCE_FIELDS_EQUAL_CONS;SOURCE_CLOSED_FIELDS_LENGTH;LENGTH_MAP] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`np:num`;`h:kexpr`;`S:st_ops`;
     `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`d:num`]
     SOURCE_CANONICAL_APPS_READING) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `xs:V list`);ALL_TAC] THEN
  X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`names:kname list`;`us:klevel list`;`np:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`d:num`;`APPEND(xs:V list)[x]`]) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES;SOURCE_CONS_VALUES_APPEND;SOURCE_CONS_VALUES]);;
let SOURCE_CANONICAL_FIELDS_SPINE = prove
 (`!fs names us np S cval env phi rho d.
   (!c m. source_findIndex c names=SOME m ==>
     spine_apps S(interp S cval env(EConst c us)phi rho)
      (list_of_seq(\i. rho(d-1-i))np)=rho(d-1-(np+m))) ==>
   !xs. source_spineFit S cval env phi rho
      (source_closedFields d 0(MAP(source_replaceApps(source_nestCanonSub names us np)0 np)fs))xs <=>
    source_spineFit S cval env phi rho(source_closedFields d 0 fs)xs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`fs:kexpr list`;`names:kname list`;`us:klevel list`;`np:num`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`d:num`;`[]:V list`]
   SOURCE_CANONICAL_FIELDS_READING) THEN ASM_REWRITE_TAC[LENGTH;SOURCE_CONS_VALUES] THEN
  MESON_TAC[SOURCE_FIELDS_EQUAL_SPINE]);;
let source_canonical_field_reading_theorems=[
 "SOURCE_CANONICAL_FIELDS_READING",SOURCE_CANONICAL_FIELDS_READING;
 "SOURCE_CANONICAL_FIELDS_SPINE",SOURCE_CANONICAL_FIELDS_SPINE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CANONICAL FIELD READING VERIFIED] %s\n%!" name)source_canonical_field_reading_theorems;;
