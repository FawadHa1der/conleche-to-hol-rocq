(* GenRecAssembly.genIhdAV and genCallT, with the source's actual fallback
   values. Callees are recursor positions, not positivity-node numbers. *)
open Con_leche;;
open Source_generated_ih;;
open Source_union_rec;;
open Source_hole_spines;;
let SOURCE_CALL_CLASS = new_definition
 `source_callClass rd c=source_getDefault(source_readClasses rd)c 0`;;
let SOURCE_CALL_CTOR = new_definition
 `source_callCtor g rd c j=source_getDefault
   (source_getDefault(source_genCtors g)(source_callClass rd c)[])j
   (SourceClassCtor(MK_constant_val NAnon [](EBVar 0))0 [](EBVar 0)(EBVar 0))`;;
let SOURCE_CALL_RECURSOR = new_definition
 `source_callRecursor rd t=match source_find(\r. source_getDefault(source_readClasses rd)r 0=t)
   (list_of_seq(\i. i)(LENGTH(source_readClasses rd))) with SOME r -> r | NONE -> 0`;;
let SOURCE_CALL_ROW = new_definition
 `source_callRow g rd x fvs ws q=
   let d=LENGTH(source_genPrefix g)+source_ctorNumFields x in
   let parts=match source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))d with
     SOME parts -> parts | NONE -> ([],[]) in
   (source_callRecursor rd(FST(SND q)),
    source_readFields d(MAP source_fvarTypeD(FST parts)),
    MAP(source_readAt(d+LENGTH(FST parts)))(SND parts),
    source_readAt(d+LENGTH(FST parts))(mkAppN(source_getDefault fvs(FST q)(EBVar 0))(FST parts)))`;;
let SOURCE_CALL_DATA = new_definition
 `source_callData g rd c j=
   let x=source_callCtor g rd c j in
   let fvs=match source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g)) with
     SOME(fvs,rest) -> fvs | NONE -> [] in
   let ws=match source_targetPiDomsWith fvs(source_ctorWalked x) with SOME ws -> ws | NONE -> [] in
   MAP(source_callRow g rd x fvs ws)(source_ihRows x)`;;
let SOURCE_CALL_VALUATION = new_definition
 `source_callValuation rho prefix fields args=source_consValues args(source_consValues(APPEND prefix fields)rho)`;;
let SOURCE_CALL_TARGET = new_definition
 `source_callTarget S cval env phi tup rho q prefix fields args=
   c_unionTagged(st_core S)(FST q)
    (tup(FST q)(MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))(FST(SND(SND q)))))
    (interp S cval env(SND(SND(SND q)))phi(source_callValuation rho prefix fields args))`;;
let SOURCE_GENERATED_CALL = new_definition
 `source_generatedCall S cval env phi tup rho ihd prefix c j fields target <=>
   ?q args. MEM q(ihd c j) /\
    source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)(FST(SND q))args /\
    target=source_callTarget S cval env phi tup rho q prefix fields args`;;
let SOURCE_CALL_DATA_ROWS = prove
 (`!g rd c j x fvs rest ws.
   source_callCtor g rd c j=x /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws ==>
   source_callData g rd c j=MAP(source_callRow g rd x fvs ws)(source_ihRows x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CALL_DATA;LET_DEF;LET_END_DEF]);;
let SOURCE_GENERATED_CALL_ROWS = prove
 (`!S cval env phi tup rho g rd c j x fvs rest ws prefix fields target.
   source_callCtor g rd c j=x /\
   source_openPisAtFvars(source_ctorNumFields x)(source_ctorDeclared x)(LENGTH(source_genPrefix g))=SOME(fvs,rest) /\
   source_targetPiDomsWith fvs(source_ctorWalked x)=SOME ws ==>
   (source_generatedCall S cval env phi tup rho(source_callData g rd)prefix c j fields target <=>
    ?q args. MEM q(source_ihRows x) /\
     source_spineFit S cval env phi(source_consValues(APPEND prefix fields)rho)
      (FST(SND(source_callRow g rd x fvs ws q)))args /\
     target=source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws q)prefix fields args)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callData g rd c j=MAP(source_callRow g rd x fvs ws)(source_ihRows x)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CALL_DATA_ROWS THEN EXISTS_TAC `rest:kexpr` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_GENERATED_CALL;MEM_MAP] THEN MESON_TAC[]);;
let SOURCE_CALL_ROW_PARTS = prove
 (`!g rd x fvs ws q vs idx.
   source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,idx) ==>
   source_callRow g rd x fvs ws q=
    (source_callRecursor rd(FST(SND q)),
     source_readFields(LENGTH(source_genPrefix g)+source_ctorNumFields x)(MAP source_fvarTypeD vs),
     MAP(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH vs))idx,
     source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+LENGTH vs)
      (mkAppN(source_getDefault fvs(FST q)(EBVar 0))vs))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_CALL_ROW;LET_DEF;LET_END_DEF;FST;SND;ADD_ASSOC]);;
let source_generated_call_data_theorems=[
 "SOURCE_CALL_DATA_ROWS",SOURCE_CALL_DATA_ROWS;
 "SOURCE_GENERATED_CALL_ROWS",SOURCE_GENERATED_CALL_ROWS;
 "SOURCE_CALL_ROW_PARTS",SOURCE_CALL_ROW_PARTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED CALL DATA VERIFIED] %s\n%!" name)source_generated_call_data_theorems;;
