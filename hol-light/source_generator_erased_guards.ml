(* The actual generator's elimination guard excludes nested/container
   classes and multiple constructors in the erased, large-elimination case. *)
open Con_leche;;
open Source_rec_stage;;
let SOURCE_NONZERO_GENERATED_ELIM_LARGE = prove
 (`!g p phi. source_genElim g=source_structElimLevel(source_bs_elim p)(source_bs_large p) /\
   ~(Level_eval phi(source_genElim g)=0) ==> source_bs_large p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_bs_large p` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(Level_eval phi(source_genElim g)=0)` THEN
  ASM_REWRITE_TAC[SOURCE_STRUCT_ELIM_LEVEL;LEVEL_EVAL]);;
let SOURCE_GENERATOR_ZERO_SORT_GUARDS = prove
 (`!r env p nested params tbl rd ms cvs block out g phi.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out /\
   source_genElim g=source_structElimLevel(source_bs_elim p)(source_bs_large p) /\
   ~(Level_eval phi(source_genElim g)=0) /\ Level_eval phi(source_bs_resSort p)=0 ==>
   source_blockK p=1 /\ ~nested /\
   (source_numCtorsOf(source_bs_members p)=0 \/ source_numCtorsOf(source_bs_members p)=1) /\
   ALL(\m. ~(source_majorMember m=NONE))ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_bs_large p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NONZERO_GENERATED_ELIM_LARGE];ALL_TAC] THEN
  SUBGOAL_THEN `~source_levelNeverZero(source_bs_resSort p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `source_bs_resSort p`SOURCE_LEVEL_NEVER_ZERO_SOUND) THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC(SPEC `phi:kname->num`(MATCH_MP th(ASSUME `source_levelNeverZero(source_bs_resSort p)`)))) THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_GEN_REC_CHECK_GUARDS)))SOURCE_GEN_REC_CHECK_GUARDS) THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_LARGE_ELIM_ALLOWED;NOT_EXISTS_THM;GSYM ALL_MEM;GSYM EX_MEM] THEN MESON_TAC[]);;
let source_generator_erased_guards_theorems=[
 "SOURCE_NONZERO_GENERATED_ELIM_LARGE",SOURCE_NONZERO_GENERATED_ELIM_LARGE;
 "SOURCE_GENERATOR_ZERO_SORT_GUARDS",SOURCE_GENERATOR_ZERO_SORT_GUARDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE GENERATOR ERASED GUARDS VERIFIED] %s\n%!" name)source_generator_erased_guards_theorems;;
