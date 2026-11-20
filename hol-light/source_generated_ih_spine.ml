(* The generated IH telescope, its actual call rows, and the argument list
   constructed from those rows share the same positions and readings. *)
open Con_leche;;
open Source_call_ih_reading;;
open Source_generated_call_values;;
open Source_read_spine_entries;;
let SOURCE_CALL_ROW_READY = new_definition
 `source_callRowReady g x fvs ws l <=>
  let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
  (?vs idx. source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,idx)) /\
  source_fvarRange(source_getDefault ws(FST q)(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
  source_bvarBound(source_getDefault ws(FST q)(EBVar 0))=0 /\
  source_fvarRange(source_getDefault fvs(FST q)(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
  source_bvarBound(source_getDefault fvs(FST q)(EBVar 0))=0 /\
  source_fvarRange(source_motVar g(FST(SND q)))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
  source_bvarBound(source_motVar g(FST(SND q)))=0`;;
let SOURCE_CALL_READY_READING = prove
 (`!g rd x fvs ws l ty S cval env phi rho prior.
   source_callRowReady g x fvs ws l /\
   source_ihType g x(LENGTH(source_genPrefix g))fvs ws l=SOME ty /\ LENGTH prior=l ==>
   interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+l)ty)phi(source_consValues prior rho)=
   source_callDomain S cval env phi
    (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
      (source_motVar g(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))))phi rho)
    (source_callRow g rd x fvs ws(source_getDefault(source_ihRows x)l(0,(0,0))))rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CALL_ROW_READY;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;`l:num`;
    `source_getDefault(source_ihRows x)l(0,(0,0))`;`vs:kexpr list`;`idx:kexpr list`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`]SOURCE_CALL_IH_ROW_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ty':kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ty':kexpr=ty` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_GENERATED_IH_VALUES = new_definition
 `source_generatedIHValues S cval env phi tup rho prefix fields graph g rd c j=
  MAP(source_callHypothesis S cval env phi tup rho prefix fields graph)(source_callData g rd c j)`;;
let SOURCE_GENERATED_IH_SPINE = prove
 (`!g rd c j x fvs rest ws ihs S cval env phi tup rho prefix fields graph.
   source_callCtor g rd c j=x /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
     (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   (!l. l<LENGTH(source_ihRows x) ==> source_callRowReady g x fvs ws l /\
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
  MATCH_MP_TAC SOURCE_READ_SPINE_FROM_ENTRIES THEN ASM_REWRITE_TAC[LENGTH_MAP] THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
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
let source_generated_ih_spine_theorems=[
 "SOURCE_CALL_READY_READING",SOURCE_CALL_READY_READING;
 "SOURCE_GENERATED_IH_SPINE",SOURCE_GENERATED_IH_SPINE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED IH SPINE VERIFIED] %s\n%!" name)source_generated_ih_spine_theorems;;
