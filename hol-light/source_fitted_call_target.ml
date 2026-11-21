(* The executed generated call keeps its recursor tag even at fallback
   rows. A derived parameter fit therefore places it in the fitted domain. *)
open Con_leche;;
open Source_fitted_class_union;;
open Source_generated_call_callee;;
let SOURCE_CALL_ROW_TAG = prove
 (`!g rd x fvs ws q. FST(source_callRow g rd x fvs ws q)=source_callRecursor rd(FST(SND q))`,
  REWRITE_TAC[SOURCE_CALL_ROW;LET_DEF;LET_END_DEF;FST]);;
let SOURCE_FITTED_CALL_TARGET = prove
 (`!S count data levels params member cval env phi tup rho q prefix fields args.
   SetTheory S /\ FST(q:num#kexpr list#kexpr list#kexpr)<count /\
   source_lfpParamSat S(data(FST q))(levels(FST q))(params(FST q)) /\
   st_mem S(source_callTarget S cval env phi tup rho q prefix fields args)
    (source_classUnion S count data levels params member) ==>
   st_mem S(source_callTarget S cval env phi tup rho q prefix fields args)
    (source_fittedClassUnion S count data levels params member)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CALL_TARGET] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_FITTED_CLASS_UNION_TAG]);;
let SOURCE_FITTED_GENERATED_CALL_ROW = prove
 (`!S data levels params member cval env phi tup rho g rd x fvs ws q prefix fields args.
   SetTheory S /\ MEM(FST(SND(q:num#num#num)))(source_readClasses rd) /\
   source_lfpParamSat S(data(source_callRecursor rd(FST(SND q))))
    (levels(source_callRecursor rd(FST(SND q))))(params(source_callRecursor rd(FST(SND q)))) /\
   st_mem S(source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws q)prefix fields args)
    (source_classUnion S(LENGTH(source_readClasses rd))data levels params member) ==>
   st_mem S(source_callTarget S cval env phi tup rho(source_callRow g rd x fvs ws q)prefix fields args)
    (source_fittedClassUnion S(LENGTH(source_readClasses rd))data levels params member)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_FITTED_CALL_TARGET THEN ASM_REWRITE_TAC[SOURCE_CALL_ROW_TAG] THEN
  ASM_MESON_TAC[SOURCE_CALL_RECURSOR_CLASS]);;
let source_fitted_call_target_theorems=[
 "SOURCE_CALL_ROW_TAG",SOURCE_CALL_ROW_TAG;
 "SOURCE_FITTED_CALL_TARGET",SOURCE_FITTED_CALL_TARGET;
 "SOURCE_FITTED_GENERATED_CALL_ROW",SOURCE_FITTED_GENERATED_CALL_ROW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED CALL TARGET VERIFIED] %s\n%!" name)source_fitted_call_target_theorems;;
