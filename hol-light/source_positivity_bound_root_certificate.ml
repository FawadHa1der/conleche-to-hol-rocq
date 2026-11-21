(* Root records retain the very forests whose constructor derivations
   establish all canonical node bindings. *)
open Con_leche;;
open Source_positivity_root_bindings;;
open Source_positivity_bound_certificate;;
open Source_positivity_instantiated_root_certificate;;
let SOURCE_POS_BOUND_ROOT_CERTIFICATE = prove
 (`!S cval phi r env ctx holes css tbl.
   source_callsSound S cval env phi r /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\ LENGTH holes=LENGTH(source_ctxNames ctx) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   ALL(ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0))css /\
   source_posInstRootRecords r env ctx holes css tbl ==>
   ?forests. ALL2(\cs ts. source_posInstDeriv r env ctx
    (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests /\
    source_posBoundCertifiedForest r env ctx tbl(APPEND(source_ctxParams ctx)holes)(source_flat forests)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `css:((constant_val#num)list)list`;`tbl:source_nest_ctor_nf list`]SOURCE_POS_INST_ROOT_CERTIFICATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `forests:(source_pos_tree list)list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `forests:(source_pos_tree list)list` THEN ASM_REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST] THEN
  MATCH_MP_TAC SOURCE_POS_ROOT_FOREST_BINDINGS THEN MAP_EVERY EXISTS_TAC
   [`css:((constant_val#num)list)list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`] THEN
  ASM_REWRITE_TAC[]);;
let source_positivity_bound_root_certificate_theorems=[
 "SOURCE_POS_BOUND_ROOT_CERTIFICATE",SOURCE_POS_BOUND_ROOT_CERTIFICATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY BOUND ROOT CERTIFICATE VERIFIED] %s\n%!" name)source_positivity_bound_root_certificate_theorems;;
