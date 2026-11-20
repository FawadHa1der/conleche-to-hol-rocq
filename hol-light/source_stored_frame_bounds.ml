(* Stored canonical support transports every dependent domain bound at
   arbitrary candidate frames, before actual group replacement. *)
open Con_leche;;
open Source_stored_frame_fields;;
open Source_ctor_level_renaming;;
open Source_stored_canonical_transport;;
open Source_stored_ctor_syntax;;
open Source_projection_run;;
open Source_frame_crest_bounds;;
let SOURCE_LFP_CANONICAL_BOUNDS = prove
 (`!S D cv cval env canon phi rho d nf w.
   source_lfpCtorCanonicalSupport D cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon ==>
   (source_fieldBounds S cval env phi rho w(source_readCtorFields d nf canon) <=>
    source_fieldBounds S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)phi rho w(source_readCtorFields d nf canon))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_RESOLVED_FIELD_BOUNDS THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_READ_CTOR_FIELDS_RESOLVES THEN
  ASM_MESON_TAC[SOURCE_LFP_CTOR_CANONICAL_SUPPORT]);;
let SOURCE_LFP_CANONICAL_FRAME_BOUNDS = prove
 (`!S D cv cval env gnames us ds holes canon nf fs body phi d target base w.
   source_lfpCtorRawSyntax cv /\ source_lfpCtorUniform D cv /\ source_lfpCtorCanonicalSupport D cv /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_nameNodup(source_lfpLparams D) /\ LENGTH(source_lfpLparams D)=LENGTH(cv_lparams cv) /\
   LENGTH us=LENGTH(source_lfpLparams D) /\ LENGTH ds=LENGTH(source_lfpParams D) /\
   (!c. MEM c gnames <=> MEM c(source_lfpNames D)) /\ LENGTH gnames<=LENGTH holes /\
   ALL(\h. source_bvarBound h=0)(APPEND ds holes) /\
   source_nestCanonCrest(source_lfpNames D)(MAP LParam(source_lfpLparams D))(LENGTH(source_lfpParams D))
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=SOME canon /\
   source_stripPis nf canon=SOME(fs,body) ==>
   ?crest. source_nestCrest gnames us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    (source_fieldBounds S cval env phi target w(source_readCtorFields d nf crest) <=>
     source_fieldBounds S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)
      (Level_substFn phi(source_lfpLparams D)us)
      (source_keyImageFrame S cval env phi d target
       (APPEND ds(source_reorderedHoles(source_lfpNames D)gnames holes))base)
      w(source_readCtorFields(LENGTH ds+source_lfpMembers D)nf canon))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_closedWithParams(cv_lparams cv)(cv_type cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_CTOR_RAW_SYNTAX];ALL_TAC] THEN
  SUBGOAL_THEN `source_instantiateLevels(source_lfpLparams D)us
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv))=
    source_instantiateLevels(cv_lparams cv)us(cv_type cv)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_LEVEL_REINSTANTIATE THEN ASM_MESON_TAC[SOURCE_CLOSED_WITH_PARAMS];ALL_TAC] THEN
  MP_TAC(SPECL[`source_lfpNames D`;`gnames:kname list`;`source_lfpLparams D`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
    `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_lfpLparams D))(cv_type cv)`;
    `canon:kexpr`;`nf:num`;`fs:kexpr list`;`body:kexpr`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;
    `phi:kname->num`;`d:num`;`target:num->V`;`base:num->V`;`w:num`]SOURCE_FRAME_CREST_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_RENAMED_CTOR_CLOSED THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[SOURCE_LFP_CTOR_UNIFORM]];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `crest:kexpr` THEN ASM_REWRITE_TAC[SOURCE_LFP_MEMBERS] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cv:constant_val`;`cval:kname->(kname->num)->V`;`env:kenv`;`canon:kexpr`;
    `Level_substFn phi(source_lfpLparams D)us`;
    `source_keyImageFrame S cval env phi d target(APPEND ds(source_reorderedHoles(source_lfpNames D)gnames holes))base`;
    `LENGTH(ds:kexpr list)+LENGTH(source_lfpNames D)`;`nf:num`;`w:num`]
    SOURCE_LFP_CANONICAL_BOUNDS) THEN ASM_REWRITE_TAC[]);;
let source_stored_frame_bounds_theorems=[
 "SOURCE_LFP_CANONICAL_BOUNDS",SOURCE_LFP_CANONICAL_BOUNDS;
 "SOURCE_LFP_CANONICAL_FRAME_BOUNDS",SOURCE_LFP_CANONICAL_FRAME_BOUNDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED FRAME BOUNDS VERIFIED] %s\n%!" name)source_stored_frame_bounds_theorems;;
