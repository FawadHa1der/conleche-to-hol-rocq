(* The entire fitted graph domain is covered by the concrete finite
   occurrence relation obtained from the executed class-building loops.
   The selected-class metadata premises concern actual stored records,
   not a presumed graph induction or predecessor classification. *)
open Con_leche;;
open Source_block_ambient_class_occurrence;;
open Source_fitted_class_tagged_cases;;
let SOURCE_BLOCK_AMBIENT_GRAPH_RELATION_COVER = prove
 (`!r normalEnv env genEnv stored p cvs ctx holes ctors rd classes tbl tys generated base front roots rows
   S cval phi rootPhi rho prefix blocks current g initial initialBase tagged.
   source_envScoped stored /\ ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs(Env_find stored)=INR(ctx,holes) /\
   source_checkBlockClasses r env p(source_ctxParams ctx)ctors=INR(rd,classes) /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\
   roots=APPEND front(MAP(\seed. source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))(source_classSeeds ctx holes classes)) /\
   source_posBoundCertifiedForest r normalEnv ctx tbl base roots /\
   (!seed. MEM seed(source_classSeeds ctx holes classes) ==>
    source_posKey(source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))=FST seed) /\
   rows=source_posAnnotateForest roots 1 0 /\
   (!c. c<LENGTH(source_readClasses rd) ==>
    MEM(source_storedClassMajor g rd c)generated /\
    (~(source_majorMember(source_storedClassMajor g rd c)=NONE) ==>
     source_storedClassData(APPEND blocks[current])g rd c=current) /\
    LENGTH(source_majorArgs(source_storedClassMajor g rd c))=
     LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g rd c))) /\
   source_lfpLparams current=source_blockLps p /\ LENGTH(source_lfpParams current)=source_bs_nP p /\
   rootPhi=Level_substFn phi(source_blockLps p)(MAP LParam(source_blockLps p)) /\
   initial=source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi
     (source_consValues prefix rho))(source_ctxParams ctx))initialBase /\
   SetTheory S /\ st_mem S tagged(source_fittedClassUnion S(LENGTH(source_readClasses rd))
    (source_storedClassData(APPEND blocks[current])g rd)(source_storedClassLevels(APPEND blocks[current])g rd phi)
    (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)) ==>
   ?b m idx y. b<1+LENGTH(source_posForest roots) /\
    source_posAmbientCheckedClassTag S cval env phi rootPhi ctx blocks current rows initial(LENGTH(source_genPrefix g))(source_consValues prefix rho)
     (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
     (source_storedClassLevels(APPEND blocks[current])g rd phi)
     (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)
     r genEnv p tys(source_storedClassMajor g rd)b m idx y tagged`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`LENGTH(source_readClasses rd)`;`source_storedClassData(APPEND blocks[current])g rd`;
   `source_storedClassLevels(APPEND blocks[current])g rd phi`;`source_storedClassParams S cval env phi rho prefix g rd`;
   `source_storedClassMember(APPEND blocks[current])g rd`;`tagged:V`]SOURCE_FITTED_CLASS_TAGGED_CASES) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `c:num`(X_CHOOSE_THEN `idx:V`(X_CHOOSE_THEN `y:V` STRIP_ASSUME_TAC)))] THEN
  MP_TAC(SPEC `c:num`(ASSUME `!c. c<LENGTH(source_readClasses rd) ==>
    MEM(source_storedClassMajor g rd c)generated /\
    (~(source_majorMember(source_storedClassMajor g rd c)=NONE) ==>
     source_storedClassData(APPEND blocks[current])g rd c=current) /\
    LENGTH(source_majorArgs(source_storedClassMajor g rd c))=
     LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g rd c))`)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`genEnv:kenv`;`stored:kenv`;`p:source_block_shape`;
   `cvs:constant_val list`;`ctx:source_nest_ctx`;`holes:kexpr list`;`ctors:((constant_val#num)list)list`;
   `rd:source_class_read`;`classes:source_target_major list`;`tbl:source_nest_ctor_nf list`;`tys:kexpr list`;
   `generated:source_target_major list`;`source_storedClassMajor g rd c`;`base:kexpr list`;`front:source_pos_tree list`;
   `roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `phi:kname->num`;`rootPhi:kname->num`;`rho:num->V`;`prefix:V list`;`blocks:source_lfp_datum list`;
   `current:source_lfp_datum`;`g:source_class_gen`;`initial:num->V`;`initialBase:num->V`;`c:num`;`idx:V`;`y:V`]
   SOURCE_BLOCK_AMBIENT_CLASS_OCCURRENCE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;
   DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC[`b:num`;`source_storedClassMember(APPEND blocks[current])g rd c`;`idx:V`;`y:V`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
   REWRITE_TAC[ASSUME `tagged=c_unionTagged(st_core S)c idx y`] THEN FIRST_ASSUM ACCEPT_TAC]);;
let source_block_ambient_graph_relation_cover_theorems=["SOURCE_BLOCK_AMBIENT_GRAPH_RELATION_COVER",SOURCE_BLOCK_AMBIENT_GRAPH_RELATION_COVER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK AMBIENT GRAPH RELATION COVER VERIFIED] %s\n%!" name)source_block_ambient_graph_relation_cover_theorems;;
