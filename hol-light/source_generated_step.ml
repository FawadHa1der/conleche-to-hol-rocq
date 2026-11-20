(* The generated graph step applies the actual selected minor to the
   constructor fields and the actual generated recursive hypotheses. *)
open Con_leche;;
open Source_generated_minor_values;;
open Source_recursive_minor_apply;;
open Source_generated_graph_spine;;
let SOURCE_GENERATED_STEP = new_definition
 `source_generatedStep S cval env phi tup rho g rd prefix e graph=
  spine_apps S(source_generatedMinorValue S g rd prefix(FST e)(FST(SND e)))
   (APPEND(SND(SND e))(source_generatedIHValues S cval env phi tup rho prefix(SND(SND e))graph g rd(FST e)(FST(SND e))))`;;
let SOURCE_GENERATED_STEP_APPLY = prove
 (`!g rd c j x ty fvs res ws ihs S cval env phi tup rho prefix fields graph.
   SetTheory S /\ source_callCtor g rd c j=x /\
   source_minorTy g(source_callClass rd c)x(LENGTH(source_genPrefix g))=SOME ty /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,res) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws /\
   source_optionMapM(source_ihType g x(LENGTH(source_genPrefix g))fvs ws)
    (list_of_seq(\i. i)(LENGTH(source_ihRows x)))=SOME ihs /\
   source_rawFieldFrames(LENGTH(source_genPrefix g))(MAP source_eraseFVarTys(APPEND(MAP source_fvarTypeD fvs)ihs)) /\
   source_fvarRange(source_ordinaryConclusion g(source_callClass rd c)x fvs res)<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_ordinaryConclusion g(source_callClass rd c)x fvs res)=0 /\
   st_mem S(source_generatedMinorValue S g rd prefix c j)
    (interp S cval env(source_readAt(LENGTH(source_genPrefix g))ty)phi(source_consValues prefix rho)) /\
   source_spineFit S cval env phi(source_consValues prefix rho)
    (source_readFields(LENGTH(source_genPrefix g))(MAP source_fvarTypeD fvs))fields /\
   source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
    (source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)ihs)
    (source_generatedIHValues S cval env phi tup rho prefix fields graph g rd c j) ==>
   st_mem S(source_generatedStep S cval env phi tup rho g rd prefix(c,(j,fields))graph)
    (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
     (source_ordinaryConclusion g(source_callClass rd c)x fvs res))phi(source_consValues(APPEND prefix fields)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_callClass rd c`;`x:source_class_ctor`;`ty:kexpr`;`fvs:kexpr list`;`res:kexpr`;
    `ws:kexpr list`;`ihs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `source_consValues(prefix:V list)rho`;`source_generatedMinorValue S g rd prefix c j`;`fields:V list`;
    `source_generatedIHValues S cval env phi tup rho prefix fields graph g rd c j`]SOURCE_RECURSIVE_MINOR_APPLY) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CONS_VALUES_APPEND]) THEN
  ASM_REWRITE_TAC[SOURCE_GENERATED_STEP;FST;SND;SOURCE_CONS_VALUES_APPEND]);;
let source_generated_step_theorems=["SOURCE_GENERATED_STEP_APPLY",SOURCE_GENERATED_STEP_APPLY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED STEP VERIFIED] %s\n%!" name)source_generated_step_theorems;;
