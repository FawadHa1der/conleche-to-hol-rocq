(* The executed positive outside major retains its exact constructor list. *)
open Con_leche;;
open Source_pass_positive_container;;
open Source_class_seed_positive;;
let SOURCE_PASS_OUTSIDE_POSITIVE_CTORS_RETAINED = prove
 (`!S cval blocks r fe p isRec q major np.
   source_lfpContainerReadingState S(source_flattenEnv fe)cval blocks /\ source_lfpShapeCoverage blocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
   source_classPositiveContainer(source_flattenEnv(source_passEnv q))major /\ source_majorMember major=NONE ==>
   ?actual. source_targetCtorsOf(source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_majorInd major)=SOME(actual,source_majorCtors major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`blocks:source_lfp_datum list`;
    `r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `major:source_target_major`;`np:num`]SOURCE_PASS_OUTSIDE_POSITIVE_CONTAINER_EQUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `source_majorNumParams major` THEN
  UNDISCH_TAC `source_classPositiveContainer(source_flattenEnv(source_passEnv q))major` THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_POSITIVE_CONTAINER] THEN MESON_TAC[]);;
let source_pass_positive_ctor_retained_theorems=[
 "SOURCE_PASS_OUTSIDE_POSITIVE_CTORS_RETAINED",SOURCE_PASS_OUTSIDE_POSITIVE_CTORS_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PASS POSITIVE CTOR RETAINED VERIFIED] %s\n%!" name)source_pass_positive_ctor_retained_theorems;;
