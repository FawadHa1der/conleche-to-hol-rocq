(* Every accepted fitted graph input has a subsingleton output when the
   actual source eliminator is Prop, independently of its decodings. *)
open Con_leche;;
open Source_accepted_graph_bound;;
let SOURCE_ACCEPTED_PROP_BOUND_UNIQUE = prove
 (`!S priorval priorBlocks cval env blocks mode fe p isRec q tys g np phi rho prefix u.
   SetTheory S /\ env=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_lfpReadingState S(source_flattenEnv fe)priorval priorBlocks /\ source_lfpShapeCoverage priorBlocks /\
   source_checkBlockPass(source_core mode)fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_classesNfs(source_core mode)env(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   source_resultMapM(source_classFormerTy env(source_passFormers q))(source_genClasses g)=INR(source_genFormerTys g) /\
   source_lfpSupportedState S env cval blocks /\ source_lfpShapeCoverage blocks /\ source_lfpPositiveIndexCoverage blocks /\
   source_generationReady g /\ source_genSlots g=source_readSlots(source_passReading q) /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   st_mem S u(source_fittedClassUnion S(LENGTH(source_readClasses(source_passReading q)))
    (source_storedClassData blocks g(source_passReading q))(source_storedClassLevels blocks g(source_passReading q)phi)
    (source_storedClassParams S cval env phi rho prefix g(source_passReading q))(source_storedClassMember blocks g(source_passReading q))) /\ Level_eval phi(source_genElim g)=0 ==>
   !v v'. st_mem S v(source_generatedBound S(source_storedClassData blocks g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))g(source_passReading q)prefix u) /\ st_mem S v'(source_generatedBound S(source_storedClassData blocks g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))g(source_passReading q)prefix u) ==> v=v'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_ACCEPTED_GENERATED_BOUND)))SOURCE_ACCEPTED_GENERATED_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_REWRITE_TAC[st_typeU] THEN DISCH_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_generatedBound S(source_storedClassData blocks g(source_passReading q))
    (source_storedClassMember blocks g(source_passReading q))g(source_passReading q)prefix u`]ST_MEM_UNIV_ZERO) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_accepted_prop_bound_theorems=["SOURCE_ACCEPTED_PROP_BOUND_UNIQUE",SOURCE_ACCEPTED_PROP_BOUND_UNIQUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACCEPTED PROP BOUND VERIFIED] %s\n%!" name)source_accepted_prop_bound_theorems;;
