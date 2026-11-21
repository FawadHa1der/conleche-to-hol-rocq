(* Positive tuple decoding gives the actual generated motive bound at
   every exactly sized call, independently of value-universe bounds. *)
open Con_leche;;
open Source_positive_generated_bound;;
open Source_generated_call_callee;;
open Source_reading_lift;;
let SOURCE_GENERATED_CALL_POSITIVE_BOUND = prove
 (`!S data levels member g rd cval env phi rho prefix fields args q indices major s.
   SetTheory S /\
   indices=MAP(\e. interp S cval env e phi(source_callValuation rho prefix fields args))(FST(SND(SND q))) /\
   major=interp S cval env(SND(SND(SND q)))phi(source_callValuation rho prefix fields args) /\
   ~(source_lfpIndexLevel(data(FST q))(levels(FST q))(member(FST q))=0) /\
   LENGTH(indices:V list)=LENGTH(source_lfpIndices(data(FST q))(member(FST q))) /\
   source_prefixBinders g=SOME(source_genPrefix g) /\ LENGTH(source_genParams g)=source_genNumParams g /\
   source_motiveSlot(SourceClassRead(source_genSlots g)[])(source_callClass rd(FST q))=SOME s /\
   source_spineFit S cval env phi rho(source_readFields 0(source_genPrefix g))prefix /\
   source_fvarRange(source_motVar g(source_callClass rd(FST q)))<=LENGTH(source_genPrefix g) /\
   source_bvarBound(source_motVar g(source_callClass rd(FST q)))=0 ==>
   source_generatedBound S data member g rd prefix
    (source_callTarget S cval env phi(source_classPoint S data levels member)rho
      (q:num#kexpr list#kexpr list#kexpr)prefix fields args)=
   spine_apps S(interp S cval env(source_readAt(LENGTH(source_genPrefix g)+LENGTH fields)
     (source_motVar g(source_callClass rd(FST q))))phi(source_consValues(APPEND prefix fields)rho))
    (APPEND indices[major])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callTarget S cval env phi(source_classPoint S data levels member)rho
    (q:num#kexpr list#kexpr list#kexpr)prefix fields args=
    c_unionTagged(st_core S)(FST q)(source_classPoint S data levels member(FST q)indices)major` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CALL_TARGET];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`data:num->source_lfp_datum`;`levels:num->kname->num`;`member:num->num`;
    `g:source_class_gen`;`rd:source_class_read`;`prefix:V list`;`FST(q:num#kexpr list#kexpr list#kexpr)`;`indices:V list`;`major:V`]
    SOURCE_GENERATED_BOUND_POSITIVE) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`g:source_class_gen`;`rd:source_class_read`;`FST(q:num#kexpr list#kexpr list#kexpr)`;`s:num`;`S:st_ops`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;`prefix:V list`]SOURCE_GENERATED_MOTIVE_VALUE_READING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL[`LENGTH(source_genPrefix g)`;`source_motVar g(source_callClass rd(FST(q:num#kexpr list#kexpr list#kexpr)))`;
    `fields:V list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_consValues(prefix:V list)rho`]
    SOURCE_BOUNDS_LIFT_READ) THEN ASM_REWRITE_TAC[SOURCE_CONS_VALUES_APPEND] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;
let source_positive_call_bound_theorems=[
 "SOURCE_GENERATED_CALL_POSITIVE_BOUND",SOURCE_GENERATED_CALL_POSITIVE_BOUND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVE CALL BOUND VERIFIED] %s\n%!" name)source_positive_call_bound_theorems;;
