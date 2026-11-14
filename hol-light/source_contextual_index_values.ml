(* The actual stored result indices agree value by value with the original
   constructor return after dropping its matched canonical parameters. *)
open Con_leche;;
open Source_normal_index_values;;
open Source_crest_index_values;;
let SOURCE_CONTEXTUAL_RETURN_VALUES = prove
 (`!ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st' canonical fs result c m S cval phi rho xs.
   source_whnfFrames r env /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
    INR(CONS(ks,closed)outs,st') /\
   source_instPisWith(source_nestPhs(LENGTH ds))(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME canonical /\
   source_stripPis nf canonical=SOME(fs,result) /\ source_returnPrefix(LENGTH ds)result=SOME(c,us) /\
   source_findIndex c names=SOME m /\ LENGTH(xs:V list)=nf /\
   (!name i. source_findIndex name names=SOME i ==>
    spine_apps S(interp S cval env(EConst name us)phi rho)
     (list_of_seq(\j. rho(hi-1-j))(LENGTH ds))=rho(hi-1-(LENGTH ds+i))) ==>
   MAP(\a. interp S cval env a phi(source_consValues xs rho))(source_readCtorResults hi nf closed)=
   MAP(\a. interp S cval env(source_closeN hi nf a)phi(source_consValues xs rho))
     (source_drop(LENGTH ds)(getAppArgs result))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;
   `hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;
   `cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
   `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_NEST_CTOR_RESULT_PRESERVED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_readCtorResults hi nf closed=source_readCtorResults hi nf crest` SUBST1_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
   `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`;`canonical:kexpr`;`nf:num`;`fs:kexpr list`;
   `result:kexpr`;`hi:num`;`c:kname`;`m:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `rho:num->V`;`xs:V list`]SOURCE_CREST_RETURN_VALUES) THEN ASM_REWRITE_TAC[]);;
let source_contextual_index_values_theorems=[
 "SOURCE_CONTEXTUAL_RETURN_VALUES",SOURCE_CONTEXTUAL_RETURN_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTEXTUAL INDEX VALUES VERIFIED] %s\n%!" name)source_contextual_index_values_theorems;;
