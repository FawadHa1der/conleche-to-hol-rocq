(* Exact class tags with a declared root valuation and ambient
   interpretation of all outside seed levels and runtime expressions. *)
open Con_leche;;
open Source_checked_class_tag;;
open Source_positivity_admissible_values;;
open Source_positivity_ambient_values;;
open Source_positivity_selected_datum;;
let SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG = new_definition
 `source_posAmbientCheckedClassTag S cval env phi rootPhi ctx blocks current rows initial dt target
   count data levels classParams member r compareEnv p tys majors b m idx y u <=>
  source_checkedClassTag S count data levels classParams member r compareEnv p tys ctx(source_posAncestor rows b)
   (if b=0 then MAP LParam(source_ctxLps ctx) else source_keyLevels(source_posKey(source_posIndexedNode rows b)))
   (if b=0 then source_ctxParams ctx else source_keyArgs(source_posKey(source_posIndexedNode rows b)))majors
   (source_posDatum blocks current rows b)(source_posAmbientLevels blocks current rows phi rootPhi b)
   (source_posTrueFrame S cval env phi ctx rows initial dt target b)m idx y u`;;
let SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_ROOT = prove
 (`!S cval env phi rootPhi ctx blocks current rows initial dt target count data levels classParams member r compareEnv p tys majors m idx y u.
   source_posAmbientCheckedClassTag S cval env phi rootPhi ctx blocks current rows initial dt target
    count data levels classParams member r compareEnv p tys majors 0 m idx y u <=>
   source_checkedClassTag S count data levels classParams member r compareEnv p tys ctx[]
    (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)majors current rootPhi initial m idx y u`,
  REWRITE_TAC[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG;SOURCE_POS_ANCESTOR;SOURCE_POS_DATUM;SOURCE_POS_AMBIENT_LEVELS;SOURCE_POS_TRUE_FRAME]);;
let SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_DECODE = prove
 (`!S cval env phi rootPhi ctx blocks current rows initial dt target count data levels classParams member
   r compareEnv p tys majors b m n cv caps idx j xs u.
   let D=source_posDatum blocks current rows b in
   let psi=source_posAmbientLevels blocks current rows phi rootPhi b in
   let frame=source_posTrueFrame S cval env phi ctx rows initial dt target b in
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\
   source_lfpFormerEntry D env m n cv caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_lfpParamSat S D psi frame /\
   source_posAmbientCheckedClassTag S cval env phi rootPhi ctx blocks current rows initial dt target
    count data levels classParams member r compareEnv p tys majors b m idx(source_lfpInjection D psi m j xs)u /\
   st_mem S idx(source_lfpIndexSpace S D psi frame m) /\
   source_lfpFit S D psi frame(source_lfpCarrier S D psi frame)m idx j xs ==>
   st_mem S u(source_fittedClassUnion S count data levels classParams member) /\
   source_classDecoded S count data levels classParams member u(source_graphCallerTag S u,(j,xs))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF;SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`count:num`;`data:num->source_lfp_datum`;
    `levels:num->kname->num`;`classParams:num->num->V`;`member:num->num`;`r:source_calls`;`compareEnv:kenv`;
    `p:source_block_shape`;`tys:kexpr list`;`ctx:source_nest_ctx`;`source_posAncestor rows b`;
    `if b=0 then MAP LParam(source_ctxLps ctx) else source_keyLevels(source_posKey(source_posIndexedNode rows b))`;
    `if b=0 then source_ctxParams ctx else source_keyArgs(source_posKey(source_posIndexedNode rows b))`;
    `majors:num->source_target_major`;`source_posDatum blocks current rows b`;`source_posAmbientLevels blocks current rows phi rootPhi b`;
    `source_posTrueFrame S cval env phi ctx rows initial dt target b`;`m:num`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;
    `idx:V`;`j:num`;`xs:V list`;`u:V`]SOURCE_CHECKED_CLASS_TAG_DECODE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]);;
let source_positivity_ambient_graph_relation_theorems=[
 "SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_ROOT",SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_ROOT;
 "SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_DECODE",SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_DECODE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY AMBIENT GRAPH RELATION VERIFIED] %s\n%!" name)source_positivity_ambient_graph_relation_theorems;;
