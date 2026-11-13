(* The return checks belong to the same deterministic field-walk result
   used by the semantic constructor reading. *)
open Con_leche;;
open Source_ctor_output;;
let SOURCE_NEST_CTOR_BODY_GUARDS = prove
 (`!ctx r env rec prog hi us ds names holes cv nf cs st ks closed outs st' crest nds body next.
   source_nestCtors ctx r env rec prog hi us ds names holes(CONS(cv,nf)cs)st=INR(CONS(ks,closed)outs,st') /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
   source_nestFields(rec crest)prog hi nf 0 crest st=INR(ks,(nds,(body,next))) ==>
   source_nestResHead body /\
   ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi a)(getAppArgs body)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
    `rec:kexpr->source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `prog:source_nest_hole list`;`hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;
    `cv:constant_val`;`nf:num`;`cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
    `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cr:kexpr`(X_CHOOSE_THEN `fields:kexpr list`(X_CHOOSE_THEN `ret:kexpr`
    (X_CHOOSE_THEN `state:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(cr:kexpr)=crest` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `(ret:kexpr)=body` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ASM_REWRITE_TAC[]]);;
let source_ctor_body_guards_theorems=["SOURCE_NEST_CTOR_BODY_GUARDS",SOURCE_NEST_CTOR_BODY_GUARDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR BODY GUARDS VERIFIED] %s\n%!" name)source_ctor_body_guards_theorems;;
