(* Explicit old/new equivalence of the recorded normalized field carrier.
   The raw support premise is separate from typing and will be supplied by
   the source normalizer's syntactic preservation proof. *)
open Con_leche;;
open Source_resolution_reading;;
let SOURCE_RESOLVE_READ_AT = prove
 (`!e env d. source_constsResolve env e ==> source_constsResolve env(source_readAt d e)`,
  REWRITE_TAC[SOURCE_READ_AT] THEN MESON_TAC[SOURCE_RESOLVE_CLOSE]);;
let SOURCE_RESOLVE_READ_FIELDS = prove
 (`!fs env d. ALL(source_constsResolve env)fs ==> ALL(source_constsResolve env)(source_readFields d fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_READ_FIELDS;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_RESOLVE_READ_AT]);;
let SOURCE_RESOLVED_GOOD_FIELDS = prove
 (`!fs S cval env next out phi rho.
   source_retainedNames cval env next out /\ env_tables out=env_tables env /\ ALL(source_constsResolve env)fs ==>
   (source_goodFields S next out phi rho fs <=> source_goodFields S cval env phi rho fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_GOOD_FIELDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_GRADEDTY;SOURCE_RESOLVED_GRADE;SOURCE_RESOLVED_INTERP]);;
let SOURCE_RESOLVED_SPINE_FIT = prove
 (`!fs S cval env next out phi rho xs.
   source_retainedNames cval env next out /\ ALL(source_constsResolve env)fs ==>
   (source_spineFit S next out phi rho fs xs <=> source_spineFit S cval env phi rho fs xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_SPINE_FIT];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  STRUCT_CASES_TAC(ISPEC `xs:V list`(cases "list")) THEN
  ASM_SIMP_TAC[SOURCE_SPINE_FIT_NIL;SOURCE_SPINE_FIT_CONS;SOURCE_RESOLVED_INTERP]);;
let SOURCE_RESOLVED_FIELD_BOUNDS = prove
 (`!fs S cval env next out phi rho w.
   source_retainedNames cval env next out /\ ALL(source_constsResolve env)fs ==>
   (source_fieldBounds S next out phi rho w fs <=> source_fieldBounds S cval env phi rho w fs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_FIELD_BOUNDS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_RESOLVED_INTERP]);;
let SOURCE_RESOLVED_FIELD_TOWER = prove
 (`!fs S cval env next out phi rho w.
   source_retainedNames cval env next out /\ ALL(source_constsResolve env)fs ==>
   source_fieldTower S next out phi rho w fs=source_fieldTower S cval env phi rho w fs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_FIELD_TOWER] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_RESOLVED_INTERP]);;
let SOURCE_FORMERS_RETAINED_NAMES = prove
 (`!cvs env cval w i p isRec. source_formersFresh env cvs ==>
   source_retainedNames cval env(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FORMERS_FRESH;SOURCE_RETAINED_NAMES] THEN STRIP_TAC THEN
  X_GEN_TAC `n:kname` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~MEM(n:kname)(MAP cv_name cvs)` ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_RESOLVED];
    ASM_SIMP_TAC[SOURCE_FORMERS_LOOKUP_OTHER;SOURCE_FORMER_READINGS_OTHER]]);;
let SOURCE_ACCEPTED_FORMERS_RETAINED = prove
 (`!S cval env r p isRec out cvs p1 ctx iws fields results.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   source_retainedNames cval env(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out /\
   env_tables out=env_tables env`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_RETAINED_NAMES] THEN X_GEN_TAC `n:kname` THEN DISCH_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)(ISPEC `Env_find env n`(cases "option")) THENL
     [ASM_MESON_TAC[SOURCE_RESOLVED];
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
       `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;
       `iws:(kname->num)->num->num`;`fields:num->(kexpr list)list`;`results:num->(kexpr list)list`;
       `n:kname`;`ci:constant_info`] SOURCE_ACCEPTED_FORMERS_OLD) THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[SOURCE_BLOCK_INDS_TABLES]]);;
let SOURCE_ACCEPTED_FORMERS_RESOLVED_FIELDS = prove
 (`!S cval env r p isRec out cvs p1 ctx iws fields results fs phi rho w xs.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ ALL(source_constsResolve env)fs ==>
   (source_goodFields S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out phi rho fs <=>
     source_goodFields S cval env phi rho fs) /\
   (source_spineFit S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out phi rho fs xs <=>
     source_spineFit S cval env phi rho fs xs) /\
   source_fieldTower S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out phi rho w fs=
     source_fieldTower S cval env phi rho w fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_retainedNames cval env(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out /\
    env_tables out=env_tables env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_RETAINED];
    ASM_MESON_TAC[SOURCE_RESOLVED_GOOD_FIELDS;SOURCE_RESOLVED_SPINE_FIT;SOURCE_RESOLVED_FIELD_TOWER]]);;
let source_resolution_fields_theorems=[
 "SOURCE_RESOLVE_READ_AT",SOURCE_RESOLVE_READ_AT;
 "SOURCE_RESOLVE_READ_FIELDS",SOURCE_RESOLVE_READ_FIELDS;
 "SOURCE_RESOLVED_GOOD_FIELDS",SOURCE_RESOLVED_GOOD_FIELDS;
 "SOURCE_RESOLVED_SPINE_FIT",SOURCE_RESOLVED_SPINE_FIT;
 "SOURCE_RESOLVED_FIELD_BOUNDS",SOURCE_RESOLVED_FIELD_BOUNDS;
 "SOURCE_RESOLVED_FIELD_TOWER",SOURCE_RESOLVED_FIELD_TOWER;
 "SOURCE_FORMERS_RETAINED_NAMES",SOURCE_FORMERS_RETAINED_NAMES;
 "SOURCE_ACCEPTED_FORMERS_RETAINED",SOURCE_ACCEPTED_FORMERS_RETAINED;
 "SOURCE_ACCEPTED_FORMERS_RESOLVED_FIELDS",SOURCE_ACCEPTED_FORMERS_RESOLVED_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION FIELDS VERIFIED] %s\n%!" name)source_resolution_fields_theorems;;
