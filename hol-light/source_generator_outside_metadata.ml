(* The outside major keeps the exact container lookup and successful raw
   instantiation. Its parameter and index counts follow from constructed
   stored metadata, rather than an assumed generated-signature identity. *)
open Con_leche;;
open Source_generator_outside_arity;;
open Source_stored_container_parameters;;
let SOURCE_TARGET_OUTSIDE_MAJOR_PARTS = prove
 (`!env p ctors pfvs fvs mty n us major.
   getAppFn mty=EConst n us /\ source_findIndex n(source_memberNames p)=NONE /\
   source_targetMajorOf env p ctors pfvs fvs mty=INR major ==>
   ?np cs ni s. source_targetCtorsOf env n=SOME(np,cs) /\
    LENGTH(source_take np(getAppArgs mty))=np /\
    source_targetOutsideInst env n us(source_take np(getAppArgs mty))=INR(ni,s) /\
    major=SourceTargetMajor n us(source_take np(getAppArgs mty))np ni cs NONE [] pfvs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs mty=INR major` THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;
    SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[PAIR]);;
let SOURCE_TARGET_OUTSIDE_STORED_COUNTS = prove
 (`!S D env m n cv caps p ctors pfvs fvs mty us major.
   source_lfpFormerEntry D env m n cv caps /\ source_lfpTableShape D /\
   source_lfpConstructorDomains S D env /\ m<source_lfpMembers D /\
   getAppFn mty=EConst n us /\ source_findIndex n(source_memberNames p)=NONE /\
   source_targetMajorOf env p ctors pfvs fvs mty=INR major ==>
   source_majorInd major=n /\ source_majorLevels major=us /\ source_majorMember major=NONE /\
   source_majorNumParams major=LENGTH(source_lfpParams D) /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\
   source_majorNumIndices major=LENGTH(source_lfpIndices D m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`p:source_block_shape`;`ctors:((constant_val#num)list)list`;
    `pfvs:kexpr list`;`fvs:kexpr list`;`mty:kexpr`;`n:kname`;`us:klevel list`;`major:source_target_major`]
    SOURCE_TARGET_OUTSIDE_MAJOR_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `np:num`(X_CHOOSE_THEN `cs:(constant_val#num)list`
    (X_CHOOSE_THEN `ni:num`(X_CHOOSE_THEN `s:klevel` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `np=LENGTH(source_lfpParams D)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_STORED_CONTAINER_PARAMETERS THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`env:kenv`;`SourceNestCtx [] [] 0 [] [] LZero(Env_find env)`;
      `n:kname`;`cv:constant_val`;`caps:ind_caps`;`m:num`;`cs:(constant_val#num)list`] THEN
    ASM_REWRITE_TAC[SOURCE_CTXFIND;GSYM SOURCE_TARGET_CTORS_OF];ALL_TAC] THEN
  SUBGOAL_THEN `ni=LENGTH(source_lfpIndices D m)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_STORED_OUTSIDE_INDEX_ARITY THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`n:kname`;`cv:constant_val`;`caps:ind_caps`;`us:klevel list`;
      `source_take np(getAppArgs mty)`;`s:klevel`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_MAJORIND;SOURCE_MAJORLEVELS;SOURCE_MAJORMEMBER;
    SOURCE_MAJORNUMPARAMS;SOURCE_MAJORARGS;SOURCE_MAJORNUMINDICES] THEN ASM_MESON_TAC[]);;
let source_generator_outside_metadata_theorems=[
 "SOURCE_TARGET_OUTSIDE_MAJOR_PARTS",SOURCE_TARGET_OUTSIDE_MAJOR_PARTS;
 "SOURCE_TARGET_OUTSIDE_STORED_COUNTS",SOURCE_TARGET_OUTSIDE_STORED_COUNTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATOR OUTSIDE METADATA VERIFIED] %s\n%!" name)source_generator_outside_metadata_theorems;;
