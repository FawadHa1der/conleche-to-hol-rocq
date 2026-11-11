(* The exact stored constructor output is connected to its accepted crest
   and every fitting normalized field assignment. The annotated crest
   context is explicit until the parameter/hole model is constructed. *)
open Con_leche;;
open Source_syntax;;
open Source_semantic_services;;
open Source_nest_records;;
open Source_nest_fields;;
open Source_nest_walk;;
open Source_hole_telescope;;
open Source_hole_spines;;
open Source_ctor_output;;
open Source_type_context;;
open Source_normal_fields;;
open Source_normal_tail;;
open Source_normal_closed;;
let SOURCE_ACCEPTED_CTOR_READING = prove
 (`!S cval phi ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st' rho.
   SetTheory S /\ source_callsSound S cval env phi r /\
   (!crest. source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
     source_framedTypeAt S cval env phi rho hi crest) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') ==>
   ?crest nds body next.
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_nestFields(source_nestPos r env ctx(fuel crest))prog hi nf 0 crest st=INR(ks,(nds,(body,next))) /\
    LENGTH nds=nf /\ closed=source_closeTelescope nds hi body /\ source_frame hi closed /\
    source_gradedTy S cval env phi rho(source_readAt hi closed) /\
    interp S cval env(source_readAt hi crest)phi rho=interp S cval env(source_readAt hi closed)phi rho /\
    source_goodFields S cval env phi rho(source_readFields hi nds) /\
    (!xs. source_spineFit S cval env phi rho(source_readFields hi nds)xs ==>
      source_framedTypeAt S cval env phi(source_consValues xs rho)(hi+nf)body)`,
  let normal_args = [`nf:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`ctx:source_nest_ctx`;`(fuel:kexpr->num)crest`;`prog:source_nest_hole list`;`hi:num`;`0`;
    `crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;
    `next:source_nest_state`;`rho:num->V`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;
    `us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;
    `cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`] SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_framedTypeAt S cval env phi rho hi crest` ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL normal_args SOURCE_NORMAL_CLOSED_SOUND) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
  MP_TAC(SPECL normal_args SOURCE_NORMAL_FIELDS_GOOD) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(SPECL normal_args SOURCE_NORMAL_TELESCOPE_TAIL) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC[`crest:kexpr`;`nds:kexpr list`;`body:kexpr`;`next:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_ctor_reading_theorems = ["SOURCE_ACCEPTED_CTOR_READING",SOURCE_ACCEPTED_CTOR_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR READING VERIFIED] %s\n%!" name)source_ctor_reading_theorems;;
