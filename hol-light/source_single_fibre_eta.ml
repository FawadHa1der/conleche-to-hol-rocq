(* A single-constructor fibre is reconstructed from weakly compared fields.
   Dependent domain typing turns proof-point comparisons into equal values. *)
open Con_leche;;
open Source_spine_weak_equal;;
open Source_ctor_eta_shape;;
open Source_injection_projection;;
let SOURCE_SINGLE_FIBRE_ETA = prove
 (`!S cval env phi w iw rho fs ess idx xs major.
   SetTheory S /\ source_goodFields S cval env phi rho fs /\
   source_spineFit S cval env phi rho fs xs /\
   st_mem S major(source_blockFibre S cval env phi w iw rho[fs]ess idx) /\
   ~(major=st_pt S) /\
   ALL2(source_weakEq S)xs(MAP(\i. st_proj S(SUC i)major)(source_indices(LENGTH fs))) ==>
   source_injection S w 0 xs=major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `st_mem S major(source_blockFibre S cval env phi w iw rho[fs]ess idx)` THEN
  ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE_MEMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `fields:kexpr list`(X_CHOOSE_THEN `ys:V list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `j=0 /\ (fields:kexpr list)=fs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SINGLE_FIELD_INDEX];ALL_TAC] THEN
  SUBGOAL_THEN `~(w=0)` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INJECTION];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ys:V list)=LENGTH(fs:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\i. st_proj S(SUC i)major)(source_indices(LENGTH(fs:kexpr list)))=ys` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `LENGTH(ys:V list)=LENGTH(fs:kexpr list)`);
      ASSUME `major=source_injection S w j ys`;ASSUME `j=0`] THEN
    MATCH_MP_TAC SOURCE_INJECTION_PROJECTIONS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `xs:V list=ys` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GOOD_SPINE_WEAK_EQUAL THEN
    MAP_EVERY EXISTS_TAC[`fs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`] THEN
    ASM_MESON_TAC[];ASM_MESON_TAC[]]);;
let source_single_fibre_eta_theorems=["SOURCE_SINGLE_FIBRE_ETA",SOURCE_SINGLE_FIBRE_ETA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SINGLE FIBRE ETA VERIFIED] %s\n%!" name)source_single_fibre_eta_theorems;;
