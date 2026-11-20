(* Construct the actual generated IH arguments in order, using only the already fitted IH prefix. *)
open Con_leche;;
open Source_generated_ih_spine;;
open Source_sequential_read_spine;;
let SOURCE_SEQUENTIAL_GENERATED_IH_SPINE = prove
 (`!g rd c j x fvs rest ws ihs S cval env phi tup rho prefix fields graph.
   source_callCtor g rd c j=x /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
     (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   (!l. l<LENGTH(source_ihRows x) /\
    source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
     (source_take l(source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)ihs))
     (source_take l(MAP(source_callHypothesis S cval env phi tup rho prefix fields graph)
       (MAP(source_callRow g rd x fvs ws)(source_ihRows x)))) ==> source_callRowReady g x fvs ws l /\
    st_mem S(source_callHypothesis S cval env phi tup rho prefix fields graph
      (source_callRow g rd x fvs ws(EL l(source_ihRows x))))
     (source_callDomain S cval env phi
      (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
       (source_motVar g(FST(SND(EL l(source_ihRows x))))))phi(source_consValues(APPEND prefix fields)rho))
      (source_callRow g rd x fvs ws(EL l(source_ihRows x)))(source_consValues(APPEND prefix fields)rho))) ==>
   source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
    (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)ihs)
    (source_generatedIHValues S cval env phi tup rho prefix fields graph g rd c j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callData g rd c j=MAP(source_callRow g rd x fvs ws)(source_ihRows x)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CALL_DATA_ROWS THEN EXISTS_TAC `rest:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ihs:kexpr list)=LENGTH(source_ihRows x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPTION_MAPM_LENGTH;LENGTH_LIST_OF_SEQ];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_GENERATED_IH_VALUES] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_READ_SPINE_FROM_FITTING_PREFIXES THEN ASM_REWRITE_TAC[LENGTH_MAP] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ihType g x(LENGTH(source_genPrefix g))fvs ws l=SOME(EL l ihs)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(source_ihRows x))`;
      `source_ihType g x(LENGTH(source_genPrefix g))fvs ws`;`ihs:kexpr list`;`l:num`]SOURCE_OPTION_MAPM_EL) THEN
    ASM_SIMP_TAC[LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_take l(MAP(source_callHypothesis S cval env phi tup rho prefix fields graph)
    (MAP(source_callRow g rd x fvs ws)(source_ihRows x))))=l` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_TAKE_LENGTH_EQ THEN ASM_REWRITE_TAC[LENGTH_MAP] THEN ASM_MESON_TAC[LT_IMP_LE];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;`l:num`;
    `EL l(ihs:kexpr list)`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_consValues(APPEND(prefix:V list)fields)rho`;
    `source_take l(MAP(source_callHypothesis S cval env phi tup rho prefix fields graph)
      (MAP(source_callRow g rd x fvs ws)(source_ihRows x)))`]SOURCE_CALL_READY_READING) THEN
  ASM_REWRITE_TAC[ADD_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SOURCE_GET_DEFAULT;EL_MAP;LENGTH_MAP]);;
let source_sequential_ih_spine_theorems=["SOURCE_SEQUENTIAL_GENERATED_IH_SPINE",SOURCE_SEQUENTIAL_GENERATED_IH_SPINE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEQUENTIAL IH SPINE VERIFIED] %s\n%!" name)source_sequential_ih_spine_theorems;;
