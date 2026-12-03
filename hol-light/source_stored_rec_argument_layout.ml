(* Runtime major/prefix counts match the concrete graph telescope at the
   same accepted recursor row and its actually generated major. *)
open Con_leche;;
open Source_stored_rec_scope;;
open Source_graph_recursor_value;;
let SOURCE_STORED_RECURSOR_ARITY = prove
 (`!r env envR p g incoming rd gens rows recOf i q c fvs major.
   source_generationReady g /\
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming(source_readClasses rd)=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens(source_readClasses rd)=INR rows /\ source_nthOption rows i=SOME q /\
   source_nthOption(source_readClasses rd)i=SOME c /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) ==>
   source_rulePrefixAt p i=LENGTH(source_genPrefix g) /\
   source_majorIdxAt p i=LENGTH(source_genPrefix g)+LENGTH fvs /\
   LENGTH(source_recursorFields g fvs major)=source_majorIdxAt p i+1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`envR:kenv`;`p:source_block_shape`;`g:source_class_gen`;
    `incoming:constant_val list`;`source_readClasses rd`;`gens:constant_val list`;
    `rows:(constant_val#source_target_major#kexpr list)list`;`recOf:num->kname option`;`i:num`;
    `q:constant_val#source_target_major#kexpr list`]SOURCE_STORED_REC_LAYOUT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`gens:constant_val list`;`source_readClasses rd`;`r:source_calls`;`env:kenv`;`envR:kenv`;
    `g:source_class_gen`;`recOf:num->kname option`;`rows:(constant_val#source_target_major#kexpr list)list`;
    `i:num`;`q:constant_val#source_target_major#kexpr list`]SOURCE_CLASS_RECS_RULES_INDEX) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c0:num)=c` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(source_genPrefix g)=source_genNumParams g+LENGTH(source_genSlots g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GENERATION_READY;SOURCE_PREFIX_BINDERS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=source_majorNumIndices(source_getDefault(source_genClasses g)c source_defaultMajor)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_GEN_MAJOR_INDICES];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_RECURSOR_FIELDS;SOURCE_READ_FIELDS_LENGTH;LENGTH_APPEND;LENGTH_MAP;LENGTH;GSYM ONE;ADD_ASSOC;ADD_CLAUSES]);;
let source_stored_rec_argument_layout_theorems=["SOURCE_STORED_RECURSOR_ARITY",SOURCE_STORED_RECURSOR_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED REC ARGUMENT LAYOUT VERIFIED] %s\n%!" name)source_stored_rec_argument_layout_theorems;;
