(* The actual recorded call row inherits the sequentially derived full
   recursor fit, with its precise readback coordinates and index arity. *)
open Con_leche;;
open Source_sequential_recursor_fit;;
open Source_generated_call_data;;
let SOURCE_SEQUENTIAL_ROW_RECURSOR_FIT = prove
 (`!g c x ty fvs res ws ihs S cval env phi rho prefix fields prior l vs indices args s ifvs major rd.
   let q=source_getDefault(source_ihRows x)l(0,(0,0)) in
   let t=FST(SND q) in
   let d=LENGTH(source_genPrefix g)+source_ctorNumFields x in
   let base=source_consValues prefix rho in
   let target=source_consValues args(source_consValues fields base) in
   let iv=MAP(\a. interp S cval env(source_readAt(d+LENGTH vs)a)phi target)indices in
   let v=interp S cval env(source_readAt(d+LENGTH vs)(mkAppN(source_getDefault fvs(FST q)(EBVar 0))vs))phi target in
   SetTheory S /\ EnvModel_pred S env cval /\ source_generationReady g /\
   source_goodFields S cval env phi rho(source_readFields 0(source_genPrefix g)) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_minorTy g c x(LENGTH(source_genPrefix g))=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs)) /\
   source_fvarRange(source_ordinaryConclusion g c x fvs res)<=d+LENGTH ihs /\
   source_bvarBound(source_ordinaryConclusion g c x fvs res)=0 /\
   GradedDenoted S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi base /\
   source_spineFit S cval env phi base(source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields /\
   l<LENGTH(source_ihRows x) /\ source_callRowReady g x fvs ws l /\
   source_spineFit S cval env phi(source_consValues fields base)(source_take l(source_readFields d ihs))prior /\
   source_ihParts g t(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))d=SOME(vs,indices) /\
   source_spineFit S cval env phi(source_consValues fields base)(source_readFields d(MAP source_fvarTypeD vs))args /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])t=SOME s /\
   source_genMajor g t(LENGTH(source_genPrefix g))=SOME(ifvs,major) /\
   LENGTH indices=source_majorNumIndices(source_getDefault(source_genClasses g)t source_defaultMajor) ==>
   LENGTH(FST(SND(SND(source_callRow g rd x fvs ws q))))=LENGTH(ifvs:kexpr list) /\
   source_spineFit S cval env phi rho(source_recursorFields g ifvs major)
    (APPEND prefix(APPEND
     (MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))
       (FST(SND(SND(source_callRow g rd x fvs ws q)))))
     [interp S cval env(SND(SND(SND(source_callRow g rd x fvs ws q))))phi
       (source_callValuation rho prefix fields args)]))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_SEQUENTIAL_RECURSOR_CALL_FIT)))
    SOURCE_SEQUENTIAL_RECURSOR_CALL_FIT) THEN
  ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`x:source_class_ctor`;`fvs:kexpr list`;`ws:kexpr list`;
    `source_getDefault(source_ihRows x)l(0,(0,0))`;`vs:kexpr list`;`indices:kexpr list`]SOURCE_CALL_ROW_PARTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FST;SND;LENGTH_MAP;GSYM MAP_o;o_DEF;SOURCE_CALL_VALUATION;SOURCE_CONS_VALUES_APPEND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ADD_ASSOC]) THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))`;
    `LENGTH(source_genPrefix g)`;`ifvs:kexpr list`;`major:kexpr`]SOURCE_GEN_MAJOR_INDICES) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_sequential_row_fit_theorems=["SOURCE_SEQUENTIAL_ROW_RECURSOR_FIT",SOURCE_SEQUENTIAL_ROW_RECURSOR_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEQUENTIAL ROW FIT VERIFIED] %s\n%!" name)source_sequential_row_fit_theorems;;
