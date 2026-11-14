(* The executed constructor walk connects each retained normal field to
   the declared crest's corresponding domain at every fitting prefix. *)
open Con_leche;;
open Source_normal_field_equality;;
open Source_ctor_reading;;
open Source_crest_checked;;
open Source_telescope_read;;
let SOURCE_CONTEXTUAL_CTOR_FIELD_EQUALITY = prove
 (`!S cval phi ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
    INR(CONS(ks,closed)outs,st') ==>
   ?crest. source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    (!fvs tail. source_openPisAtFvars nf crest hi=SOME(fvs,tail) ==>
      source_fieldsEqual S cval env phi rho(source_readCtorFields hi nf closed)
       (source_readFields hi(MAP source_fvarTypeD fvs)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
   `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;
   `us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;
   `st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;`outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]
   SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
   (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho hi crest` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;`ctx:source_nest_ctx`;
     `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;
     `ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;
     `(CONS(ks:source_nest_kind list,closed:kexpr)(outs:(source_nest_kind list#kexpr)list),st':source_nest_state)`;
     `crest:kexpr`;`rho:num->V`]SOURCE_ACCEPTED_CREST_TYPE) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=nf` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames hi nds /\ source_frame(hi+nf)body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`nf:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`(fuel:kexpr->num)crest`;
     `prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
     `nds:kexpr list`;`body:kexpr`;`next:source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[SOURCE_CALLS_WHNF_FRAMES;SOURCE_FRAMED_TYPE_AT_GRADE];ALL_TAC] THEN
  SUBGOAL_THEN `source_readCtorFields hi nf closed=source_readFields hi nds` ASSUME_TAC THENL
   [SUBGOAL_THEN `source_readAt hi closed=source_mkPis(source_readFields hi nds)(source_readAt(hi+nf)body)` ASSUME_TAC THENL
     [MP_TAC(SPECL[`nds:kexpr list`;`hi:num`;`body:kexpr`]SOURCE_READ_CLOSE_TELESCOPE) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      MP_TAC(SPECL[`hi:num`;`nf:num`;`closed:kexpr`;`source_readFields hi nds`;`source_readAt(hi+nf)body`]
       SOURCE_READ_CTOR_EXACT) THEN ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH] THEN MESON_TAC[]];ALL_TAC] THEN
  EXISTS_TAC `crest:kexpr` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`fvs:kexpr list`;`tail:kexpr`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`nf:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`(fuel:kexpr->num)crest`;`prog:source_nest_hole list`;`hi:num`;`0`;`crest:kexpr`;`st:source_nest_state`;
   `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`next:source_nest_state`;`fvs:kexpr list`;`tail:kexpr`;`rho:num->V`]
   SOURCE_NORMAL_FIELD_EQUALITY) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[]);;
let source_ctor_field_equality_theorems=[
 "SOURCE_CONTEXTUAL_CTOR_FIELD_EQUALITY",SOURCE_CONTEXTUAL_CTOR_FIELD_EQUALITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR FIELD EQUALITY VERIFIED] %s\n%!" name)source_ctor_field_equality_theorems;;
