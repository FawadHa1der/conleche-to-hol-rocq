(* Parameter agreement is extracted from the actual mutual-block loop.
   Each returned former has been validated by that same checker. *)
open Con_leche;;
open Source_block_formers;;
open Source_former_checked;;
open Source_parameter_agreement;;
let SOURCE_PARAMETER_AGREEMENT = new_definition
 `source_parameterAgreement r env np a b <=> ?av atail bv btail.
   source_openPisAtFvars np(cv_type a)0=SOME(av,atail) /\
   source_openPisAtFvars np(cv_type b)0=SOME(bv,btail) /\ LENGTH bv=LENGTH av /\
   source_checkDomsAt r env SourceInvalid 0 bv(MAP source_fvarTypeD av)np=INR T`;;
let SOURCE_CHECK_DOMS_UNIT = prove
 (`!n r env kind off fvs doms out. source_checkDomsAt r env kind off fvs doms n=INR out ==> out=T`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_DOMS_AT;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_BLOCK_AGREE_PARAMETERS = prove
 (`!qs r env np cv0 s0. source_checkBlockAgree r env np cv0 s0 qs=INR T ==>
   ALL(\q. source_parameterAgreement r env np cv0(FST q))qs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_AGREE;ALL;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_PARAMETER_AGREEMENT] THEN ASM_MESON_TAC[PAIR;SOURCE_CHECK_DOMS_UNIT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s0:klevel` THEN ASM_REWRITE_TAC[]]);;
let SOURCE_BLOCK_TELES_MEMBER = prove
 (`!members r env np qs q. source_checkBlockTeles r env np members=INR qs /\ MEM q qs ==>
   ?ms. MEM ms members /\ source_checkBlockTele r env np ms=INR q`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;SOURCE_BIND_SUCCESS;injectivity "sum";MEM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[MEM]);;
let SOURCE_ACCEPTED_FORMER_PARAMETER_FIT = prove
 (`!S cval env phi r np ma a sa mb b sb afs arest bfs brest rho xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockTele r env np ma=INR(a,sa) /\ source_checkBlockTele r env np mb=INR(b,sb) /\
   source_parameterAgreement r env np a b /\
   source_stripPis np(cv_type a)=SOME(afs,arest) /\ source_stripPis np(cv_type b)=SOME(bfs,brest) ==>
   (source_spineFit S cval env phi rho bfs xs <=> source_spineFit S cval env phi rho afs xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PARAMETER_AGREEMENT] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`np:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `SourceInvalid`;`cv_type a`;`cv_type b`;`av:kexpr list`;`atail:kexpr`;`bv:kexpr list`;`btail:kexpr`;
   `afs:kexpr list`;`arest:kexpr`;`bfs:kexpr list`;`brest:kexpr`;`rho:num->V`;`xs:V list`] SOURCE_CLOSED_PARAMETER_AGREEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[SOURCE_BLOCK_FORMER_SCOPE;SOURCE_BLOCK_FORMER_TYPE]);;
let SOURCE_ACCEPTED_BLOCK_PARAMETER_FIT = prove
 (`!S cval env phi r p isRec out cvs p1 first c afs arest bfs brest rho xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ source_nthOption cvs 0=SOME first /\ MEM c cvs /\
   source_stripPis(source_bs_nP p)(cv_type first)=SOME(afs,arest) /\
   source_stripPis(source_bs_nP p)(cv_type c)=SOME(bfs,brest) ==>
   (source_spineFit S cval env phi rho bfs xs <=> source_spineFit S cval env phi rho afs xs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN STRIP_TAC THEN
  UNDISCH_TAC `cvs=CONS(FST(q:constant_val#klevel))(MAP FST(qs:(constant_val#klevel)list))` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `first=FST(q:constant_val#klevel)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_CONS;injectivity "option"];ALL_TAC] THEN
  UNDISCH_TAC `MEM(c:constant_val)(CONS(FST(q:constant_val#klevel))(MAP FST(qs:(constant_val#klevel)list)))` THEN
  REWRITE_TAC[MEM;MEM_MAP] THEN DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `q':constant_val#klevel` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[injectivity "option";PAIR_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `?ms'. MEM ms' rest /\ source_checkBlockTele r env(source_bs_nP p)ms'=INR q'`
   (X_CHOOSE_THEN `ms':source_member_shape` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_TELES_MEMBER];ALL_TAC] THEN
  SUBGOAL_THEN `c=FST(q':constant_val#klevel)` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `source_bs_nP p`;`ms:source_member_shape`;`FST(q:constant_val#klevel)`;`SND(q:constant_val#klevel)`;
   `ms':source_member_shape`;`FST(q':constant_val#klevel)`;`SND(q':constant_val#klevel)`;
   `afs:kexpr list`;`arest:kexpr`;`bfs:kexpr list`;`brest:kexpr`;`rho:num->V`;`xs:V list`]
    SOURCE_ACCEPTED_FORMER_PARAMETER_FIT) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL[`qs:(constant_val#klevel)list`;`r:source_calls`;`env:kenv`;`source_bs_nP p`;
   `FST(q:constant_val#klevel)`;`SND(q:constant_val#klevel)`] SOURCE_BLOCK_AGREE_PARAMETERS) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;
let source_accepted_parameters_theorems = [
 "SOURCE_CHECK_DOMS_UNIT",SOURCE_CHECK_DOMS_UNIT;
 "SOURCE_BLOCK_AGREE_PARAMETERS",SOURCE_BLOCK_AGREE_PARAMETERS;
 "SOURCE_BLOCK_TELES_MEMBER",SOURCE_BLOCK_TELES_MEMBER;
 "SOURCE_ACCEPTED_FORMER_PARAMETER_FIT",SOURCE_ACCEPTED_FORMER_PARAMETER_FIT;
 "SOURCE_ACCEPTED_BLOCK_PARAMETER_FIT",SOURCE_ACCEPTED_BLOCK_PARAMETER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED PARAMETERS VERIFIED] %s\n%!" name)source_accepted_parameters_theorems;;
