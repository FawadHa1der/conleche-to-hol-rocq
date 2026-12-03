(* Singleton-fibre eta fabrication recovers typed projected fields from
   membership itself. No candidate constructor-slot premise is required. *)
open Con_leche;;
open Source_ctor_sums;;
open Source_hole_spines;;
open Source_ctor_eta_shape;;
open Source_ctor_fields_exact;;
let SOURCE_SINGLE_FIBRE_FIELD_BUILDER = prove
 (`!S cval env phi w iw rho fs ess idx major.
   SetTheory S /\
   st_mem S major(source_blockFibre S cval env phi w iw rho[fs]ess idx) /\
   ~(major=st_pt S) ==>
   source_spineFit S cval env phi rho fs
     (MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH fs))) /\
   source_injection S w 0
     (MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH fs)))=major`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `st_mem S major(source_blockFibre S cval env phi w iw rho[fs]ess idx)` THEN
  ASM_SIMP_TAC[SOURCE_BLOCK_FIBRE_MEMBERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `fields:kexpr list`
    (X_CHOOSE_THEN `ys:V list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `j=0 /\ (fields:kexpr list)=fs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SINGLE_FIELD_INDEX];ALL_TAC] THEN
  SUBGOAL_THEN `~(w=0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INJECTION];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(ys:V list)=LENGTH(fs:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPINE_FIT_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `MAP(\i. st_field S(SUC i)major)(source_indices(LENGTH(fs:kexpr list)))=ys` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `LENGTH(ys:V list)=LENGTH(fs:kexpr list)`);
      ASSUME `major=source_injection S w j ys`;ASSUME `j=0`] THEN
    MATCH_MP_TAC SOURCE_INJECTION_FIELDS THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[]);;
let source_single_fibre_builder_theorems=[
 "SOURCE_SINGLE_FIBRE_FIELD_BUILDER",SOURCE_SINGLE_FIBRE_FIELD_BUILDER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SINGLE FIBRE BUILDER VERIFIED] %s\n%!" name)source_single_fibre_builder_theorems;;
