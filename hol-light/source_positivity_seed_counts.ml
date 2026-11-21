(* The seed walk's parameter count is supplied by the actual checked
   target-major construction; canonicalization and hole replacement map
   arguments without changing their number. *)
open Con_leche;;
open Source_class_targets;;
open Source_major_arity_run;;
open Source_class_seed_frames;;
let SOURCE_CLASS_SEED_COUNTS = prove
 (`!ctx holes ms.
   ALL(\m. LENGTH(source_majorArgs m)=source_majorNumParams m)ms ==>
   ALL(\seed. LENGTH(source_keyArgs(FST seed))=SND seed)(source_classSeeds ctx holes ms)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN
  REWRITE_TAC[SOURCE_CLASS_SEEDS;SOURCE_FILTER_MAP_MEMBER] THEN
  X_GEN_TAC `seed:source_nest_key#num` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:source_target_major` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun th->RULE_ASSUM_TAC(REWRITE_RULE[th;distinctness "option";injectivity "option"]) THEN ASSUME_TAC th) THENL
   [FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`seed:source_nest_key#num` then SUBST_ALL_TAC(SYM th) else failwith "seed output") THEN
    REWRITE_TAC[SOURCE_NEST_SEED_OF;FST;SND;SOURCE_KEYARGS;LENGTH_MAP] THEN ASM_MESON_TAC[ALL_MEM];
    ASM_MESON_TAC[]]);;
let SOURCE_BLOCK_CLASS_SEED_COUNTS = prove
 (`!r env p params ctors rd ms ctx holes.
   source_bs_nP p<=LENGTH params /\ source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(\seed. LENGTH(source_keyArgs(FST seed))=SND seed)(source_classSeeds ctx holes ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CLASS_SEED_COUNTS THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`params:kexpr list`;
    `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`ms:source_target_major list`]
    SOURCE_BLOCK_CLASSES_ARITY_RUN) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM;SOURCE_MAJOR_ARITY_RUN] THEN MESON_TAC[]);;
let source_positivity_seed_counts_theorems=[
 "SOURCE_CLASS_SEED_COUNTS",SOURCE_CLASS_SEED_COUNTS;
 "SOURCE_BLOCK_CLASS_SEED_COUNTS",SOURCE_BLOCK_CLASS_SEED_COUNTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SEED COUNTS VERIFIED] %s\n%!" name)source_positivity_seed_counts_theorems;;
