(* Executed normalization and canonicalization preserve the original raw
   result-index values; the temporary member-hole stack is removed explicitly. *)
open Con_leche;;
open Source_normal_index_values;;
open Source_crest_raw_indices;;
let SOURCE_CONTEXTUAL_RAW_INDEX_VALUES = prove
 (`!ctx r env fuel prog hi us ds names holes cv nf cs st ks closed outs st'
     canonical cfs result ps raw fs body name rawUs m extra xs S cval phi rho.
   source_whnfFrames r env /\ LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ LENGTH extra=LENGTH holes /\
   source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0 /\ source_boundVariables(APPEND ds holes) /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes(CONS(cv,nf)cs)st=
     INR(CONS(ks,closed)outs,st') /\
   source_instPisWith(source_nestPhs(LENGTH ds))(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME canonical /\
   source_stripPis nf canonical=SOME(cfs,result) /\ source_returnPrefix(LENGTH ds)result=SOME(name,us) /\
   source_findIndex name names=SOME m /\
   source_stripPis(LENGTH ds)(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME(ps,raw) /\
   source_stripPis nf raw=SOME(fs,body) /\ getAppFn body=EConst name rawUs /\ LENGTH(xs:V list)=nf /\
   (!c i. source_findIndex c names=SOME i ==>
    spine_apps S(interp S cval env(EConst c us)phi(source_consValues extra rho))
     (list_of_seq(\j. source_consValues extra rho(hi-1-j))(LENGTH ds))=
       source_consValues extra rho(hi-1-(LENGTH ds+i))) ==>
   MAP(\a. interp S cval env a phi(source_consValues xs(source_consValues extra rho)))(source_readCtorResults hi nf closed)=
   MAP(\a. interp S cval env a phi(source_consValues xs rho))(source_drop(LENGTH ds)(getAppArgs body))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:kexpr->num`;`prog:source_nest_hole list`;
   `hi:num`;`us:klevel list`;`ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`cv:constant_val`;`nf:num`;
   `cs:(constant_val#num)list`;`st:source_nest_state`;`ks:source_nest_kind list`;`closed:kexpr`;
   `outs:(source_nest_kind list#kexpr)list`;`st':source_nest_state`]SOURCE_NEST_CTOR_RESULT_PRESERVED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `crest:kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_readCtorResults hi nf closed=source_readCtorResults hi nf crest` SUBST1_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
   `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`;`canonical:kexpr`;`nf:num`;`cfs:kexpr list`;
   `result:kexpr`;`ps:kexpr list`;`raw:kexpr`;`fs:kexpr list`;`body:kexpr`;`name:kname`;`rawUs:klevel list`;`m:num`;
   `hi:num`;`extra:V list`;`xs:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
    SOURCE_CREST_RAW_INDEX_VALUES) THEN
  ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND;LENGTH_APPEND]);;
let source_contextual_raw_indices_theorems=[
 "SOURCE_CONTEXTUAL_RAW_INDEX_VALUES",SOURCE_CONTEXTUAL_RAW_INDEX_VALUES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTEXTUAL RAW INDICES VERIFIED] %s\n%!" name)source_contextual_raw_indices_theorems;;
