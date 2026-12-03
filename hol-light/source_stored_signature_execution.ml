(* The actual row-selected rule retains the matching checked generated
   signature, including duplicate class rows. *)
open Con_leche;;
open Source_rec_indices;;
let SOURCE_STORED_CHECKED_SIGNATURE = prove
 (`!r env envR p g incoming classes gens out recOf i q c.
   source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)incoming classes=INR gens /\
   source_classRecsRulesOk r env envR g recOf gens classes=INR out /\ source_nthOption out i=SOME q /\
   source_nthOption classes i=SOME c ==>
   ?rc cvi. source_nthOption(source_bs_recs p)i=SOME rc /\ source_nthOption incoming i=SOME cvi /\
    source_classRecTyOk r env g(source_blockK p)rc cvi c=INR(FST q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nthOption gens i=SOME(FST(q:constant_val#source_target_major#kexpr list))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`gens:constant_val list`;`classes:num list`;`r:source_calls`;`env:kenv`;`envR:kenv`;`g:source_class_gen`;
      `recOf:num->kname option`;`out:(constant_val#source_target_major#kexpr list)list`;`i:num`;
      `q:constant_val#source_target_major#kexpr list`]SOURCE_CLASS_RECS_RULES_INDEX) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `?rc cvi c'. source_nthOption(source_bs_recs p)i=SOME rc /\ source_nthOption incoming i=SOME cvi /\
   source_nthOption classes i=SOME c' /\ source_classRecTyOk r env g(source_blockK p)rc cvi c'=INR(FST(q:constant_val#source_target_major#kexpr list))`
   (X_CHOOSE_THEN `rc:source_rec_shape`(X_CHOOSE_THEN `cvi:constant_val`(X_CHOOSE_THEN `c':num` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_CLASS_REC_TYPES_INDEX];ALL_TAC] THEN
  SUBGOAL_THEN `(c':num)=c` SUBST_ALL_TAC THENL [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`rc:source_rec_shape`;`cvi:constant_val`] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_stored_signature_execution_theorems=["SOURCE_STORED_CHECKED_SIGNATURE",SOURCE_STORED_CHECKED_SIGNATURE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED SIGNATURE EXECUTION VERIFIED] %s\n%!" name)source_stored_signature_execution_theorems;;
