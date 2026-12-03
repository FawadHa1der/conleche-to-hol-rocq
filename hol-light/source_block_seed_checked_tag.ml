(* Every generated outside class has an actual checked seed occurrence.
   The occurrence supplies its true semantic frame and the separately
   executed key comparison, while retaining the generated class tag. *)
open Con_leche;;
open Source_block_seed_occurrence_match;;
open Source_seed_occurrence_compatible;;
open Source_checked_class_tag;;
open Source_block_seed_parameter_shape;;
open Source_generated_outside_seed_bounds;;
open Source_block_parameter_frames;;
open Source_block_bindings;;
open Source_value_scope;;
open Source_constants;;
open Source_positivity_bound_certificate;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_owner_domain;;
open Source_positivity_node_frames;;
let SOURCE_BLOCK_SEED_CHECKED_TAG = prove
 (`!r normalEnv env genEnv stored p cvs ctx holes ctors rd classes tbl tys generated major base front roots rows S cval phi rho prefix blocks current g initial c idx y.
   source_envScoped stored /\ ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs(Env_find stored)=INR(ctx,holes) /\
   source_checkBlockClasses r env p(source_ctxParams ctx)ctors=INR(rd,classes) /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\ MEM major generated /\ source_majorMember major=NONE /\
   roots=APPEND front(MAP(\seed. source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))(source_classSeeds ctx holes classes)) /\
   source_posBoundCertifiedForest r normalEnv ctx tbl base roots /\
   (!seed. MEM seed(source_classSeeds ctx holes classes) ==>
    source_posKey(source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))=FST seed) /\
   rows=source_posAnnotateForest roots 1 0 /\
   major=source_storedClassMajor g rd c /\ c<LENGTH(source_readClasses rd) /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g rd c)) ==>
   ?child. 0<child /\ child<1+LENGTH(source_posForest roots) /\ source_posParent rows child=0 /\
    source_checkedClassTag S(LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
     (source_storedClassLevels(APPEND blocks[current])g rd phi)
     (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)
     r genEnv p tys ctx(source_posAnc(source_posIndexedNode rows child))
     (source_keyLevels(source_posKey(source_posIndexedNode rows child)))(source_keyArgs(source_posKey(source_posIndexedNode rows child)))
     (source_storedClassMajor g rd)(source_posDatum blocks current rows child)(source_posLevels blocks current rows phi child)
     (source_posTrueFrame S cval env phi ctx rows initial(LENGTH(source_genPrefix g))(source_consValues prefix rho)child)
     (source_storedClassMember(APPEND blocks[current])g rd c)idx y(c_unionTagged(st_core S)c idx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`genEnv:kenv`;`stored:kenv`;`p:source_block_shape`;
    `cvs:constant_val list`;`ctx:source_nest_ctx`;`holes:kexpr list`;`ctors:((constant_val#num)list)list`;
    `rd:source_class_read`;`classes:source_target_major list`;`tbl:source_nest_ctor_nf list`;`tys:kexpr list`;
    `generated:source_target_major list`;`major:source_target_major`;`base:kexpr list`;`front:source_pos_tree list`;
    `roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`]SOURCE_BLOCK_SEED_OCCURRENCE_MATCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   DISCH_THEN(X_CHOOSE_THEN `child:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `MEM(source_posIndexedNode rows child)(source_posForest roots)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`roots:source_pos_tree list`;`child:num`]SOURCE_POS_INDEXED_NODE_MEMBER) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC[ONE;LE_SUC_LT] THEN FIRST_ASSUM ACCEPT_TAC;FIRST_ASSUM ACCEPT_TAC];
     DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[GSYM(ASSUME `rows=source_posAnnotateForest roots 1 0`)])];ALL_TAC] THEN
  SUBGOAL_THEN `source_posNodeFrame r normalEnv ctx(source_posIndexedNode rows child)` ASSUME_TAC THENL
   [MP_TAC(SPEC `source_posIndexedNode rows child`(REWRITE_RULE[GSYM ALL_MEM]
     (CONJUNCT1(CONJUNCT2(REWRITE_RULE[SOURCE_POS_CERTIFIED_FOREST]
      (CONJUNCT1(REWRITE_RULE[SOURCE_POS_INST_CERTIFIED_FOREST]
       (CONJUNCT1(REWRITE_RULE[SOURCE_POS_BOUND_CERTIFIED_FOREST]
        (ASSUME `source_posBoundCertifiedForest r normalEnv ctx tbl base roots`)))))))))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_fvarRange e<=source_hiAt ctx 0 /\ source_bvarBound e=0)
    (source_keyArgs(source_posKey(source_posIndexedNode rows child)))` ASSUME_TAC THENL
   [MP_TAC(List.nth(CONJUNCTS(REWRITE_RULE[SOURCE_POS_NODE_FRAME]
     (ASSUME `source_posNodeFrame r normalEnv ctx(source_posIndexedNode rows child)`)))3) THEN
    REWRITE_TAC[ASSUME `source_posAnc(source_posIndexedNode rows child)=[]`;LENGTH;GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(APPEND(source_ctxParams ctx)holes)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_NEST_BINDINGS THEN
    MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`cvs:constant_val list`;`Env_find stored`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[ALL_MEM;SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS;toConstantVal];ALL_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`Env_find stored`;`ctx:source_nest_ctx`;`holes:kexpr list`]
    SOURCE_BLOCK_SEED_PARAMETER_SHAPE) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`Env_find stored`;`ctx:source_nest_ctx`;`holes:kexpr list`]
    SOURCE_BLOCK_NEST_PARAMETER_BOUNDS) THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0)(source_ctxParams ctx)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_ctxParams ctx)`) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`genEnv:kenv`;`p:source_block_shape`;`source_ctxParams ctx`;
    `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`classes:source_target_major list`;`tys:kexpr list`;
    `tbl:source_nest_ctor_nf list`;`generated:source_target_major list`;`major:source_target_major`]
    SOURCE_GENERATED_OUTSIDE_SEED_BOUNDS) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)(source_majorArgs major)` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ALL(\e. source_bvarBound e=0 /\ source_fvarRange e<=source_bs_nP p)(source_majorArgs major)`) THEN
    REWRITE_TAC[GSYM ALL_MEM;ASSUME `source_ctxNumParams ctx=source_bs_nP p`] THEN MESON_TAC[];ALL_TAC] THEN
  EXISTS_TAC `child:num` THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[SOURCE_CHECKED_CLASS_TAG] THEN EXISTS_TAC `c:num` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
     `prefix:V list`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;`g:source_class_gen`;`rd:source_class_read`;
     `ctx:source_nest_ctx`;`holes:kexpr list`;`rows:(source_pos_tree#num#num)list`;`initial:num->V`;`child:num`;`c:num`]
     SOURCE_SEED_OCCURRENCE_COMPATIBLE) THEN REWRITE_TAC[LET_DEF;LET_END_DEF;
      GSYM(ASSUME `major=source_storedClassMajor g rd c`)] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME `major=source_storedClassMajor g rd c`)] THEN FIRST_ASSUM ACCEPT_TAC;REFL_TAC]]);;
let source_block_seed_checked_tag_theorems=["SOURCE_BLOCK_SEED_CHECKED_TAG",SOURCE_BLOCK_SEED_CHECKED_TAG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK SEED CHECKED TAG VERIFIED] %s\n%!" name)source_block_seed_checked_tag_theorems;;
