(* The outside-major validator requires an occurring parameter before
   classSeeds runs. Thus its seed queries really have positive arity. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_lambda;;
open Source_declaration_checks;;
open Source_block_telescope;;
open Source_class_records;;
open Source_nest_root;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_class_targets;;
open Source_target_major;;
open Source_class_seed_frames;;
let SOURCE_EX_POSITIVE_LENGTH = prove
 (`!xs:A list. !P. EX P xs ==> 0<LENGTH xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[EX;LENGTH;LT_NZ;NOT_SUC]);;
let SOURCE_CLASS_POSITIVE_CONTAINER = new_definition
 `source_classPositiveContainer env m <=> source_majorMember m=NONE ==>
   source_targetCtorsOf env(source_majorInd m)=SOME(source_majorNumParams m,source_majorCtors m) /\
   0<source_majorNumParams m /\ LENGTH(source_majorArgs m)=source_majorNumParams m`;;
let SOURCE_TARGET_MAJOR_POSITIVE_CONTAINER = prove
 (`!env p ctors pfvs fvs ty m.
   source_targetMajorOf env p ctors pfvs fvs ty=INR m ==> source_classPositiveContainer env m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `source_targetMajorOf env p ctors pfvs fvs ty=INR m` THEN
  REWRITE_TAC[SOURCE_TARGET_MAJOR_OF;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn ty`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_FAIL;distinctness "sum"] THEN
  (fun g->let t=find_term(fun t->try fst(dest_const(fst(strip_comb t)))="source_findIndex" with Failure _->false)(snd g) in
   STRUCT_CASES_TAC(ISPEC t(cases "option"))g) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;LET_DEF;LET_END_DEF;injectivity "sum"] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`m:source_target_major` then SUBST_ALL_TAC(SYM th) else failwith "major output") THEN
  REWRITE_TAC[SOURCE_CLASS_POSITIVE_CONTAINER;SOURCE_MAJORMEMBER;SOURCE_MAJORIND;
   SOURCE_MAJORNUMPARAMS;SOURCE_MAJORCTORS;SOURCE_MAJORARGS;distinctness "option"] THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[SOURCE_EX_POSITIVE_LENGTH]);;
let SOURCE_CLASS_MAJORS_POSITIVE_CONTAINERS = prove
 (`!keys r env p ctors pfvs ms. source_classMajors r env p ctors pfvs keys=INR ms ==>
   ALL(source_classPositiveContainer env)ms`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLASS_MAJORS;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[ALL] THEN
  ASM_MESON_TAC[SOURCE_TARGET_MAJOR_POSITIVE_CONTAINER]);;
let SOURCE_BLOCK_CLASSES_POSITIVE_CONTAINERS = prove
 (`!r env p params ctors rd ms. source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(source_classPositiveContainer env)ms`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_CLASSES_RUN] THEN MESON_TAC[SOURCE_CLASS_MAJORS_POSITIVE_CONTAINERS]);;
let SOURCE_CLASS_SEEDS_POSITIVE = prove
 (`!ctx holes ms env. ALL(source_classPositiveContainer env)ms ==>
   ALL(\seed. 0<SND seed /\ LENGTH(source_keyArgs(FST seed))=SND seed /\
    ?cs. source_targetCtorsOf env(source_keyName(FST seed))=SOME(SND seed,cs))
    (source_classSeeds ctx holes ms)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN
  REWRITE_TAC[SOURCE_CLASS_SEEDS;SOURCE_FILTER_MAP_MEMBER] THEN
  X_GEN_TAC `seed:source_nest_key#num` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:source_target_major` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun th->RULE_ASSUM_TAC(REWRITE_RULE[th;distinctness "option";injectivity "option"]) THEN ASSUME_TAC th) THENL
   [FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`seed:source_nest_key#num` then SUBST_ALL_TAC(SYM th) else failwith "seed output") THEN
    SUBGOAL_THEN `source_classPositiveContainer env m` ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
    UNDISCH_TAC `source_classPositiveContainer env m` THEN
    ASM_REWRITE_TAC[SOURCE_CLASS_POSITIVE_CONTAINER;SOURCE_NEST_SEED_OF;FST;SND;
     SOURCE_KEYARGS;SOURCE_KEYNAME;LENGTH_MAP] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;
let SOURCE_BLOCK_CLASS_SEEDS_POSITIVE = prove
 (`!r env p params ctors rd ms ctx holes.
   source_checkBlockClasses r env p params ctors=INR(rd,ms) ==>
   ALL(\seed. 0<SND seed /\ LENGTH(source_keyArgs(FST seed))=SND seed /\
    ?cs. source_targetCtorsOf env(source_keyName(FST seed))=SOME(SND seed,cs))
    (source_classSeeds ctx holes ms)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_CLASS_SEEDS_POSITIVE THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASSES_POSITIVE_CONTAINERS THEN
  MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`params:kexpr list`;
   `ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN ASM_REWRITE_TAC[]);;
let source_class_seed_positive_theorems=[
 "SOURCE_EX_POSITIVE_LENGTH",SOURCE_EX_POSITIVE_LENGTH;
 "SOURCE_TARGET_MAJOR_POSITIVE_CONTAINER",SOURCE_TARGET_MAJOR_POSITIVE_CONTAINER;
 "SOURCE_CLASS_MAJORS_POSITIVE_CONTAINERS",SOURCE_CLASS_MAJORS_POSITIVE_CONTAINERS;
 "SOURCE_BLOCK_CLASSES_POSITIVE_CONTAINERS",SOURCE_BLOCK_CLASSES_POSITIVE_CONTAINERS;
 "SOURCE_CLASS_SEEDS_POSITIVE",SOURCE_CLASS_SEEDS_POSITIVE;
 "SOURCE_BLOCK_CLASS_SEEDS_POSITIVE",SOURCE_BLOCK_CLASS_SEEDS_POSITIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CLASS SEED POSITIVE VERIFIED] %s\n%!" name)source_class_seed_positive_theorems;;
