(* Constructor collection recovers prior signature support from the actual
   lookup entries, including all members of the grown mutual group. *)
open Con_leche;;
open Source_container_ctor_origins;;
open Source_group_former_lookup;;
open Source_resolution_stored;;
let SOURCE_NEST_GROUP_CTOR_RESOLVED = prove
 (`!prior env ctx names np cs cv nf. source_storedResolved prior env /\ source_ctxFind ctx=Env_find env /\
   source_nestGroupCtors ctx np names=INR cs /\ MEM(cv,nf)cs ==> source_constsResolve prior(cv_type cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`names:kname list`;`ctx:source_nest_ctx`;`np:num`;`cs:(constant_val#num)list`;`(cv:constant_val,nf:num)`]
    SOURCE_NEST_GROUP_CTOR_ORIGIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `actual:num`(X_CHOOSE_THEN `local:(constant_val#num)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `?former caps. source_ctxFind ctx name=SOME(CIIndAll former caps)`
   (X_CHOOSE_THEN `former:constant_val`(X_CHOOSE_THEN `caps:ind_caps` ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_NEST_CONTAINER_FORMER_LOOKUP];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`name:kname`;`former:constant_val`;`caps:ind_caps`;`actual:num`;
    `local:(constant_val#num)list`;`(cv:constant_val,nf:num)`]SOURCE_NEST_CONTAINER_CTOR_ORIGIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctor:kname`(X_CHOOSE_THEN `entry:constant_val#num#num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_infoResolved prior(CICtor(FST entry)(FST(SND entry))(SND(SND entry)))` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_RESOLVED_LOOKUP THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`ctor:kname`] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal] THEN ASM_MESON_TAC[PAIR_EQ]]);;
let source_nested_prior_constructors_theorems=["SOURCE_NEST_GROUP_CTOR_RESOLVED",SOURCE_NEST_GROUP_CTOR_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED PRIOR CONSTRUCTORS VERIFIED] %s\n%!" name)source_nested_prior_constructors_theorems;;
