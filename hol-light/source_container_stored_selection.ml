(* Actual filtered container entries select the stored constructor row.
   The lookup equality identifies both the constructor and field count. *)
open Con_leche;;
open Source_container_ctor_origins;;
open Source_stored_lfp_shape;;
open Source_stored_lfp_signature;;
let SOURCE_LFP_CONTAINER_CTOR_SELECTED = prove
 (`!S D env ctx m ind former caps actual cs cv nf.
   source_lfpFormerEntry D env m ind former caps /\
   source_lfpTableShape D /\ source_lfpConstructorDomains S D env /\
   m<source_lfpMembers D /\ source_ctxFind ctx=Env_find env /\
   source_nestContainer ctx ind=SOME(actual,cs) /\ MEM(cv,nf)cs ==>
   ?j fs. source_nthOption(source_lfpCtorNames D m)j=SOME(cv_name cv) /\
    source_nthOption(source_lfpFields D m)j=SOME fs /\
    Env_find env(cv_name cv)=SOME(CICtor cv(LENGTH(source_lfpParams D))nf) /\
    source_lfpCtorDomain S D m j cv nf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxFind ctx ind=SOME(CIIndAll former caps) /\
    caps_ctors caps=source_lfpCtorNames D m` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`ind:kname`;`former:constant_val`;`caps:ind_caps`;
    `actual:num`;`cs:(constant_val#num)list`;`(cv:constant_val,nf:num)`]SOURCE_NEST_CONTAINER_CTOR_ORIGIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `name:kname`(X_CHOOSE_THEN `entry:constant_val#num#num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?j. source_nthOption(source_lfpCtorNames D m)j=SOME name`
    (X_CHOOSE_THEN `j:num` ASSUME_TAC) THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION_RUN] THEN ASM_MESON_TAC[MEM_EXISTS_EL];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`m:num`;`j:num`;`name:kname`]
    SOURCE_LFP_NAMED_CONSTRUCTOR_DOMAIN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `stored:constant_val`(X_CHOOSE_THEN `count:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `stored:constant_val=cv /\ (count:num)=nf` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SOME(CICtor(FST entry)(FST(SND entry))(SND(SND entry)))=SOME(CICtor stored(LENGTH(source_lfpParams D))count)` THEN
    REWRITE_TAC[injectivity "option";injectivity "constant_info"] THEN
    UNDISCH_TAC `(cv:constant_val,nf:num)=(FST(entry:constant_val#num#num),SND(SND entry))` THEN
    REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`j:num`;`fs:kexpr list`] THEN ASM_MESON_TAC[]);;
let source_container_stored_selection_theorems=[
 "SOURCE_LFP_CONTAINER_CTOR_SELECTED",SOURCE_LFP_CONTAINER_CTOR_SELECTED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER STORED SELECTION VERIFIED] %s\n%!" name)source_container_stored_selection_theorems;;
