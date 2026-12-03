(* A checked minor signature resolves the exact recursive call readings.
   This derives domain/index/major support after annotation erasure, with
   no assumption that its higher-order recursive domain is inhabited. *)
open Con_leche;;
open Source_reading_name_support;;
open Source_recursive_minor_apply;;
open Source_call_base_type;;
let SOURCE_MINOR_CALL_READING_SUPPORT = prove
 (`!g c x ty fvs res ws ihs l vs indices env rd.
   let row=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let d=LENGTH(source_genPrefix g)+source_ctorNumFields x in
   let call=source_callRow g rd x fvs ws row in
   source_minorTy g c x(LENGTH(source_genPrefix g))=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   source_constsResolve env(source_readAt 0 ty) /\ l<LENGTH(source_ihRows x) /\
   source_callRowReady g x fvs ws l /\
   source_ihParts g(FST(SND row))(SND(SND row))(source_getDefault ws(FST row)(EBVar 0))d=SOME(vs,indices) ==>
   ALL(source_constsResolve env)(FST(SND call)) /\
   ALL(source_constsResolve env)(FST(SND(SND call))) /\ source_constsResolve env(SND(SND(SND call)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ihs:kexpr list)=LENGTH(source_ihRows x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPTION_MAPM_LENGTH;LENGTH_LIST_OF_SEQ];ALL_TAC] THEN
  SUBGOAL_THEN `source_ihType g x(LENGTH(source_genPrefix g))fvs ws l=SOME(EL l ihs)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`list_of_seq(\i:num. i)(LENGTH(source_ihRows x))`;
      `source_ihType g x(LENGTH(source_genPrefix g))fvs ws`;`ihs:kexpr list`;`l:num`]SOURCE_OPTION_MAPM_EL) THEN
    ASM_SIMP_TAC[LENGTH_LIST_OF_SEQ;EL_LIST_OF_SEQ];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve env(source_readAt 0(EL l ihs))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`x:source_class_ctor`;`LENGTH(source_genPrefix g)`;
      `ty:kexpr`;`fvs:kexpr list`;`res:kexpr`;`ws:kexpr list`;`ihs:kexpr list`]SOURCE_MINOR_TYPE_PARTS_EXACT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "minor_shape") THEN
    SUBGOAL_THEN `ALL(\e. source_constsResolve env(source_readAt 0 e))ihs` MP_TAC THENL
     [UNDISCH_TAC `source_constsResolve env(source_readAt 0 ty)` THEN
      USE_THEN "minor_shape"(fun th->REWRITE_TAC[th;SOURCE_RESOLVE_READING_TELESCOPE;ALL_APPEND]) THEN MESON_TAC[];
      REWRITE_TAC[GSYM ALL_EL] THEN DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;`l:num`;`EL l(ihs:kexpr list)`]
    SOURCE_READY_IH_BASE_TYPE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_CALL_IH_TYPE;SOURCE_OPTION_BIND] THEN ASM_REWRITE_TAC[SOURCE_OPTION_BIND;FST;SND;injectivity "option"] THEN
  DISCH_THEN(LABEL_TAC "ih_shape") THEN
  SUBGOAL_THEN `ALL(\e. source_constsResolve env(source_readAt 0 e))(MAP source_fvarTypeD vs) /\
    ALL(\e. source_constsResolve env(source_readAt 0 e))indices /\
    source_constsResolve env(source_readAt 0(mkAppN(source_getDefault fvs
      (FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))vs))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_constsResolve env(source_readAt 0(EL l ihs))` THEN
    USE_THEN "ih_shape"(fun th->REWRITE_TAC[GSYM th;SOURCE_RESOLVE_READING_TELESCOPE;
      SOURCE_RESOLVE_READING_APPS;ALL_APPEND;ALL]) THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;
    `source_getDefault(source_ihRows x)l(0,(0,0))`;`vs:kexpr list`;`indices:kexpr list`]SOURCE_CALL_ROW_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[FST;SND;SOURCE_RESOLVE_READ_FIELDS_EXACT;ALL_MAP;o_DEF] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL[`e:kexpr`;`env:kenv`;`LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH(vs:kexpr list)`;`0`;`0`;`0`]
      SOURCE_RESOLVE_READING_DEPTH) THEN REWRITE_TAC[GSYM SOURCE_READ_AT] THEN ASM_MESON_TAC[ALL_MEM];
    REWRITE_TAC[SOURCE_READ_AT] THEN ASM_MESON_TAC[SOURCE_RESOLVE_READING_DEPTH;SOURCE_READ_AT]]);;
let source_minor_call_support_theorems=["SOURCE_MINOR_CALL_READING_SUPPORT",SOURCE_MINOR_CALL_READING_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MINOR CALL SUPPORT VERIFIED] %s\n%!" name)source_minor_call_support_theorems;;
