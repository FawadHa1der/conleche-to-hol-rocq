(* Both outcomes of the actual generated class tag select an occurrence:
   own classes select root zero and outside classes select their certified
   seed. The relation retains the executed comparison in both cases. *)
open Con_leche;;
open Source_block_ambient_root_checked_tag;;
open Source_block_seed_checked_tag;;
open Source_positivity_ambient_graph_relation;;
open Source_positivity_ambient_values;;
open Source_positivity_admissible_values;;
let SOURCE_BLOCK_AMBIENT_CLASS_OCCURRENCE = prove
 (`!r normalEnv env genEnv stored p cvs ctx holes ctors rd classes tbl tys generated major base front roots rows
   S cval phi rootPhi rho prefix blocks current g initial initialBase c idx y.
   source_envScoped stored /\ ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs(Env_find stored)=INR(ctx,holes) /\
   source_checkBlockClasses r env p(source_ctxParams ctx)ctors=INR(rd,classes) /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\ MEM major generated /\
   roots=APPEND front(MAP(\seed. source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))(source_classSeeds ctx holes classes)) /\
   source_posBoundCertifiedForest r normalEnv ctx tbl base roots /\
   (!seed. MEM seed(source_classSeeds ctx holes classes) ==>
    source_posKey(source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))=FST seed) /\
   rows=source_posAnnotateForest roots 1 0 /\
   major=source_storedClassMajor g rd c /\ c<LENGTH(source_readClasses rd) /\
   (~(source_majorMember major=NONE) ==> source_storedClassData(APPEND blocks[current])g rd c=current) /\
   source_lfpLparams current=source_blockLps p /\ LENGTH(source_lfpParams current)=source_bs_nP p /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams(source_storedClassData(APPEND blocks[current])g rd c)) /\
   rootPhi=Level_substFn phi(source_blockLps p)(MAP LParam(source_blockLps p)) /\
   initial=source_consValues(MAP(\a. interp S cval env(source_readAt(LENGTH(source_genPrefix g))a)phi
     (source_consValues prefix rho))(source_ctxParams ctx))initialBase ==>
   ?b. b<1+LENGTH(source_posForest roots) /\
    source_posAmbientCheckedClassTag S cval env phi rootPhi ctx blocks current rows initial(LENGTH(source_genPrefix g))(source_consValues prefix rho)
     (LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
     (source_storedClassLevels(APPEND blocks[current])g rd phi)
     (source_storedClassParams S cval env phi rho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)
     r genEnv p tys(source_storedClassMajor g rd)b(source_storedClassMember(APPEND blocks[current])g rd c)idx y
     (c_unionTagged(st_core S)c idx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_majorMember major=NONE` THENL
   [MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`env:kenv`;`genEnv:kenv`;`stored:kenv`;`p:source_block_shape`;
     `cvs:constant_val list`;`ctx:source_nest_ctx`;`holes:kexpr list`;`ctors:((constant_val#num)list)list`;
     `rd:source_class_read`;`classes:source_target_major list`;`tbl:source_nest_ctor_nf list`;`tys:kexpr list`;
     `generated:source_target_major list`;`major:source_target_major`;`base:kexpr list`;`front:source_pos_tree list`;
     `roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `phi:kname->num`;`rho:num->V`;`prefix:V list`;`blocks:source_lfp_datum list`;`current:source_lfp_datum`;
     `g:source_class_gen`;`initial:num->V`;`c:num`;`idx:V`;`y:V`]SOURCE_BLOCK_SEED_CHECKED_TAG) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `~(b=0)` ASSUME_TAC THENL [ASM_MESON_TAC[LT_NZ];ALL_TAC] THEN
    EXISTS_TAC `b:num` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
     SIMP_TAC[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG;SOURCE_POS_AMBIENT_LEVELS_NONROOT;SOURCE_POS_ANCESTOR;ASSUME `~(b=0)`] THEN FIRST_ASSUM ACCEPT_TAC];
    EXISTS_TAC `0` THEN CONJ_TAC THENL [REWRITE_TAC[ONE;ADD_CLAUSES;LT_0];ALL_TAC] THEN
    REWRITE_TAC[SOURCE_POS_AMBIENT_CHECKED_CLASS_TAG_ROOT] THEN
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`genEnv:kenv`;`p:source_block_shape`;`cvs:constant_val list`;
     `Env_find stored`;`ctx:source_nest_ctx`;`holes:kexpr list`;`ctors:((constant_val#num)list)list`;
     `rd:source_class_read`;`classes:source_target_major list`;`tys:kexpr list`;`tbl:source_nest_ctor_nf list`;
     `generated:source_target_major list`;`major:source_target_major`;`S:st_ops`;`cval:kname->(kname->num)->V`;
     `phi:kname->num`;`rootPhi:kname->num`;`rho:num->V`;`prefix:V list`;
     `blocks:source_lfp_datum list`;`current:source_lfp_datum`;`g:source_class_gen`;`c:num`;
     `initial:num->V`;`initialBase:num->V`;`idx:V`;`y:V`;`env:kenv`]SOURCE_BLOCK_AMBIENT_ROOT_CHECKED_TAG) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC(ASSUME `~(source_majorMember major=NONE) ==> source_storedClassData(APPEND blocks[current])g rd c=current`) THEN
      FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]]);;
let source_block_ambient_class_occurrence_theorems=["SOURCE_BLOCK_AMBIENT_CLASS_OCCURRENCE",SOURCE_BLOCK_AMBIENT_CLASS_OCCURRENCE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK AMBIENT CLASS OCCURRENCE VERIFIED] %s\n%!" name)source_block_ambient_class_occurrence_theorems;;
