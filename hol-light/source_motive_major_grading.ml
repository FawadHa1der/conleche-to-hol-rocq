(* The fitted actual generated indices expose the graded major domain of
   the selected motive. No independently assumed major grading is needed. *)
open Con_leche;;
open Source_motive_argument_fit;;
open Source_recursor_major_grading;;
let SOURCE_GRADED_MOTIVE_MAJOR = prove
 (`!g c d fvs major ty S cval env phi base indices.
   source_genMajor g c d=SOME(fvs,major) /\ source_motiveTy g c d=SOME ty /\
   source_rawFieldFrames d(MAP source_eraseFVarTys(MAP source_fvarTypeD fvs)) /\
   source_fvarRange major<=d+LENGTH fvs /\ source_bvarBound major=0 /\
   source_gradedTy S cval env phi base(source_readAt d ty) /\
   source_spineFit S cval env phi base(source_readFields d(MAP source_fvarTypeD fvs))indices ==>
   source_gradedTy S cval env phi(source_consValues indices base)(source_readAt(d+LENGTH fvs)major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`d:num`;`fvs:kexpr list`;`major:kexpr`;`ty:kexpr`]
    SOURCE_GENERATED_MOTIVE_FIELDS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_goodFields S cval env phi base
    (APPEND(source_readFields d(MAP source_fvarTypeD fvs))[source_readAt(d+LENGTH(fvs:kexpr list))major])` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN EXISTS_TAC `ESort(source_genElim g)` THEN
    ASM_MESON_TAC[SOURCE_GRADEDTY];ALL_TAC] THEN
  MP_TAC(SPECL[`source_readFields d(MAP source_fvarTypeD fvs)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`base:num->V`;`[source_readAt(d+LENGTH(fvs:kexpr list))major]`;`indices:V list`]
    SOURCE_GOOD_FIELDS_FITTING_TAIL) THEN ASM_REWRITE_TAC[SOURCE_GOOD_FIELDS]);;
let source_motive_major_grading_theorems=["SOURCE_GRADED_MOTIVE_MAJOR",SOURCE_GRADED_MOTIVE_MAJOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE MOTIVE MAJOR GRADING VERIFIED] %s\n%!" name)source_motive_major_grading_theorems;;
