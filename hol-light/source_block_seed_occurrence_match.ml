(* Operational coverage of the actual generated outside class by a
   certified indexed seed occurrence and its executed class comparison. *)
open Con_leche;;
open Source_generated_seed_occurrence;;
open Source_block_seed_class_comparison;;
let SOURCE_BLOCK_SEED_OCCURRENCE_MATCH = prove
 (`!r normalEnv env genEnv stored p cvs ctx holes ctors rd classes tbl tys generated major base front roots rows.
   source_envScoped stored /\ ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs(Env_find stored)=INR(ctx,holes) /\
   source_checkBlockClasses r env p(source_ctxParams ctx)ctors=INR(rd,classes) /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\ MEM major generated /\ source_majorMember major=NONE /\
   roots=APPEND front(MAP(\seed. source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))(source_classSeeds ctx holes classes)) /\
   source_posBoundCertifiedForest r normalEnv ctx tbl base roots /\
   (!seed. MEM seed(source_classSeeds ctx holes classes) ==>
    source_posKey(source_posBoundSeedNode r normalEnv ctx tbl base(FST seed))=FST seed) /\
   rows=source_posAnnotateForest roots 1 0 ==>
   ?child. 0<child /\ child<1+LENGTH(source_posForest roots) /\
    source_posParent rows child=0 /\ source_posAncestor rows child=[] /\
    source_posAnc(source_posIndexedNode rows child)=[] /\
    source_posKey(source_posIndexedNode rows child)=
      FST(source_nestSeedOf ctx holes(source_majorInd major)(source_majorLevels major)
        (source_majorArgs major)(source_majorNumParams major)) /\
    source_targetClassMatch r genEnv p tys(source_majorOpeners major)(source_majorLevels major)(source_majorArgs major)
     (source_keyLevels(source_posKey(source_posIndexedNode rows child)))
     (MAP(source_replaceFVars(source_nestHoleImg ctx(source_posAnc(source_posIndexedNode rows child))))
       (source_keyArgs(source_posKey(source_posIndexedNode rows child))))=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`normalEnv:kenv`;`genEnv:kenv`;`ctx:source_nest_ctx`;
    `tbl:source_nest_ctor_nf list`;`base:kexpr list`;`holes:kexpr list`;`front:source_pos_tree list`;
    `classes:source_target_major list`;`generated:source_target_major list`;`p:source_block_shape`;`tys:kexpr list`;
    `major:source_target_major`;`roots:source_pos_tree list`;`rows:(source_pos_tree#num#num)list`]
    SOURCE_GENERATED_SEED_OCCURRENCE) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN(X_CHOOSE_THEN `child:num` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `child:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_BLOCK_SEED_CLASS_COMPARISON THEN
  MAP_EVERY EXISTS_TAC[`env:kenv`;`stored:kenv`;`cvs:constant_val list`;`ctors:((constant_val#num)list)list`;
    `rd:source_class_read`;`classes:source_target_major list`;`tbl:source_nest_ctor_nf list`;`generated:source_target_major list`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_block_seed_occurrence_match_theorems=[
 "SOURCE_BLOCK_SEED_OCCURRENCE_MATCH",SOURCE_BLOCK_SEED_OCCURRENCE_MATCH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK SEED OCCURRENCE MATCH VERIFIED] %s\n%!" name)source_block_seed_occurrence_match_theorems;;
