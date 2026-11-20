(* The actual IH binder type equals the call type generated before prior
   IH binders, using the executed row readiness and depth independence. *)
open Con_leche;;
open Source_generated_ih_spine;;
let SOURCE_READY_IH_BASE_TYPE = prove
 (`!g x fvs ws l ty. source_callRowReady g x fvs ws l /\
   source_ihType g x(LENGTH(source_genPrefix g))fvs ws l=SOME ty ==>
   source_callIHType g(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))
    (SND(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))
    (source_getDefault ws(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))
    (source_getDefault fvs(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME ty`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CALL_ROW_READY;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  ABBREV_TAC `baseTy=source_closeTelescope(MAP source_fvarTypeD vs)(LENGTH(source_genPrefix g)+source_ctorNumFields x)
    (mkAppN(source_motVar g(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0))))))
     (APPEND idx[mkAppN(source_getDefault fvs(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))vs]))` THEN
  SUBGOAL_THEN `source_callIHType g(FST(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))
    (SND(SND(source_getDefault(source_ihRows x)l(0,(0,0)))))
    (source_getDefault ws(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))
    (source_getDefault fvs(FST(source_getDefault(source_ihRows x)l(0,(0,0))))(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME baseTy` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CALL_IH_TYPE;SOURCE_OPTION_BIND;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_ihType g x(LENGTH(source_genPrefix g))fvs ws l=SOME baseTy` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_IH_TYPE_BASE THEN EXISTS_TAC `source_getDefault(source_ihRows x)l(0,(0,0))` THEN
    ASM_REWRITE_TAC[];ASM_MESON_TAC[injectivity "option"]]);;
let source_call_base_type_theorems=["SOURCE_READY_IH_BASE_TYPE",SOURCE_READY_IH_BASE_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CALL BASE TYPE VERIFIED] %s\n%!" name)source_call_base_type_theorems;;
