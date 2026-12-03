(* The particular normalized positivity record executes K.53 at the
   generated opening and keeps the exact selected restored field. *)
open Con_leche;;
open Source_generated_k53_execution;;
open Source_generated_normalized_domains;;
open Source_field_open_images;;
let SOURCE_GENERATED_NORMALIZED_K53 = prove
 (`!r env p tys mc ty0 a xs tail generatedTy b ys result nds f hi body ds i k tele leaf field nd.
   source_openPisAtFvars(LENGTH(nds:kexpr list))ty0 a=SOME(xs,tail) /\
   source_openPisAtFvars(LENGTH(nds:kexpr list))generatedTy b=SOME(ys,result) /\
   source_fvarRange ty0<=a /\ source_fvarRange(source_replaceFVars f(source_closeTelescope nds hi body))<=a /\
   LENGTH(source_majorOpeners mc)<=a /\
   source_stripPis k(source_fvarTypeD(source_getDefault xs i(EBVar 0)))=SOME(tele,leaf) /\
   source_classLeafAt mc leaf /\
   source_targetPiDomsWith xs(source_replaceFVars f(source_closeTelescope nds hi body))=SOME ds /\
   source_nthOption ds i=SOME field /\ source_targetK53 r env p tys mc tele leaf field=INR T /\
   source_rawFieldFrames hi nds /\ source_frame(hi+LENGTH(nds:kexpr list))body /\
   (!j h. f j=SOME h ==> source_bvarBound h=0) /\ source_nthOption nds i=SOME nd ==>
   ?ws teleR leafR es fieldR.
    source_targetPiDomsWith ys ty0=SOME ws /\
    source_stripPis k(source_getDefault ws i(EBVar 0))=SOME(teleR,leafR) /\
    source_classLeafAt mc leafR /\
    source_targetPiDomsWith ys(source_replaceFVars f(source_closeTelescope nds hi body))=SOME es /\
    source_nthOption es i=SOME fieldR /\
    source_targetK53 r env p tys mc teleR leafR fieldR=INR T /\
    source_eraseFVarTys fieldR=source_eraseFVarTys(source_replaceFVars(source_fieldOpenImages f hi b)nd)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`mc:source_target_major`;
   `LENGTH(nds:kexpr list)`;`ty0:kexpr`;`a:num`;`xs:kexpr list`;`tail:kexpr`;`generatedTy:kexpr`;`b:num`;
   `ys:kexpr list`;`result:kexpr`;`source_replaceFVars f(source_closeTelescope nds hi body)`;
   `ds:kexpr list`;`i:num`;`k:num`;`tele:kexpr list`;`leaf:kexpr`;`field:kexpr`]SOURCE_GENERATED_K53_EXECUTION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ws:kexpr list`(X_CHOOSE_THEN `teleR:kexpr list`(X_CHOOSE_THEN `leafR:kexpr`
   (X_CHOOSE_THEN `es:kexpr list`(X_CHOOSE_THEN `fieldR:kexpr` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL[`nds:kexpr list`;`f:num->kexpr option`;`hi:num`;`b:num`;`body:kexpr`;`generatedTy:kexpr`;
   `ys:kexpr list`;`result:kexpr`;`es:kexpr list`;`i:num`;`nd:kexpr`;`fieldR:kexpr`]SOURCE_GENERATED_NORMALIZED_FIELD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ws:kexpr list`;`teleR:kexpr list`;`leafR:kexpr`;`es:kexpr list`;`fieldR:kexpr`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_generated_normalized_k53_theorems=["SOURCE_GENERATED_NORMALIZED_K53",SOURCE_GENERATED_NORMALIZED_K53];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATED NORMALIZED K53 VERIFIED] %s\n%!" name)source_generated_normalized_k53_theorems;;
