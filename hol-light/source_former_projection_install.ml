(* Fresh mutual former installation preserves the existing projection table
   and all semantic laws for the table's already resolved heads. *)
open Con_leche;;
open Source_accepted_former_eta;;
let SOURCE_FORMERS_PROJECTION_LAWS = prove
 (`!cvs env S cval w i p isRec.
   source_formersFresh env cvs /\ source_projectionNames env /\
   source_projectionTypes S cval env /\ source_projectionFields S cval env ==>
   source_projectionNames(source_consBlockInds p isRec cvs i env) /\
   source_projectionTypes S(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env) /\
   source_projectionFields S(source_formerReadings cvs i w cval)(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMER_READINGS] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)` THEN
  ABBREV_TAC `nextval=extend_cval(cv_name h)((w:num->constant_val->(kname->num)->V)i h)cval` THEN
  SUBGOAL_THEN `Env_find env(cv_name h)=NONE /\ source_formersFresh next t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN ASM_MESON_TAC[SOURCE_FORMERS_FRESH_STEP];ALL_TAC] THEN
  SUBGOAL_THEN `source_projectionNames next /\ source_projectionTypes S nextval next /\ source_projectionFields S nextval next` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC["next";"nextval"] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL[`env:kenv`;`CIIndAll h(source_blockCapsAt p i isRec)`]SOURCE_PROJECTION_NAMES_FRESH);
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIIndAll h(source_blockCapsAt p i isRec)`;
        `(w:num->constant_val->(kname->num)->V)i h`]SOURCE_PROJECTION_TYPES_FRESH);
      MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIIndAll h(source_blockCapsAt p i isRec)`;
        `(w:num->constant_val->(kname->num)->V)i h`]SOURCE_PROJECTION_FIELDS_FRESH)] THEN
    ASM_REWRITE_TAC[ci_name;toConstantVal];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`next:kenv`;`S:st_ops`;`nextval:kname->(kname->num)->V`;
    `w:num->constant_val->(kname->num)->V`;`SUC i`;`p:source_block_shape`;`isRec:bool`]) THEN
  ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_FORMER_READINGS]);;
let SOURCE_ACCEPTED_FORMERS_PROJECTION_LAWS = prove
 (`!r env p isRec out cvs p1 S cval ctx iws fields results.
   source_projectionNames env /\ source_projectionTypes S cval env /\ source_projectionFields S cval env /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) ==>
   source_projectionNames out /\
   source_projectionTypes S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out /\
   source_projectionFields S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_formersFresh env cvs /\ out=source_consBlockInds p1 isRec cvs 0 env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_FRESH;SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_ACCEPTED_FORMER_READINGS] THEN MATCH_MP_TAC SOURCE_FORMERS_PROJECTION_LAWS THEN ASM_REWRITE_TAC[]);;
let source_former_projection_install_theorems=[
 "SOURCE_FORMERS_PROJECTION_LAWS",SOURCE_FORMERS_PROJECTION_LAWS;
 "SOURCE_ACCEPTED_FORMERS_PROJECTION_LAWS",SOURCE_ACCEPTED_FORMERS_PROJECTION_LAWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER PROJECTION INSTALL VERIFIED] %s\n%!" name)source_former_projection_install_theorems;;
