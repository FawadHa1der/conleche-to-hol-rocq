(* Preserve complete source row order while reflecting checked constructor
   domain readings into the frozen prior environment. *)
open Con_leche;;
open Source_ctor_domain_rows;;
open Source_ctor_domain_reflection;;
let SOURCE_CTORS_DOMAIN_PRIOR = prove
 (`!cs qs S cval env next out phi hi us ds names holes.
   source_retainedNames cval env next out /\ GradedTransfer S cval env next out /\
   ALL2(\c:constant_val#num. \q:source_nest_kind list#kexpr. source_constsResolve env(SND q))cs qs /\
   (!c crest. MEM c cs /\ source_nestCrest names us ds holes
      (source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))=SOME crest ==>
      source_constsResolve env crest) /\
   ALL2(source_ctorDomainReading S next out phi hi us ds names holes)cs qs ==>
   ALL2(source_ctorDomainReading S cval env phi hi us ds names holes)cs qs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\c:constant_val#num. \q:source_nest_kind list#kexpr.
   source_constsResolve env(SND q) /\ source_ctorDomainReading S next out phi hi us ds names holes c q` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ALL2_CONJOIN THEN ASM_REWRITE_TAC[ETA_AX];
    MAP_EVERY X_GEN_TAC[`c:constant_val#num`;`q:source_nest_kind list#kexpr`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_CTOR_DOMAIN_REFLECTED THEN
    MAP_EVERY EXISTS_TAC[`next:kname->(kname->num)->V`;`out:kenv`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let SOURCE_ROOT_DOMAIN_PRIOR = prove
 (`!css outs S cval env next out phi hi us ds names holes.
   source_retainedNames cval env next out /\ GradedTransfer S cval env next out /\
   ALL2(ALL2(\c:constant_val#num. \q:source_nest_kind list#kexpr. source_constsResolve env(SND q)))css outs /\
   (!cs c crest. MEM cs css /\ MEM c cs /\ source_nestCrest names us ds holes
      (source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))=SOME crest ==>
      source_constsResolve env crest) /\
   ALL2(ALL2(source_ctorDomainReading S next out phi hi us ds names holes))css outs ==>
   ALL2(ALL2(source_ctorDomainReading S cval env phi hi us ds names holes))css outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_ALL2_MONO_MEMBER THEN
  EXISTS_TAC `\cs:(constant_val#num)list. \qs:(source_nest_kind list#kexpr)list.
    ALL2(\c:constant_val#num. \q:source_nest_kind list#kexpr. source_constsResolve env(SND q))cs qs /\
    ALL2(source_ctorDomainReading S next out phi hi us ds names holes)cs qs` THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ALL2_CONJOIN THEN ASM_REWRITE_TAC[ETA_AX];
    MAP_EVERY X_GEN_TAC[`cs:(constant_val#num)list`;`qs:(source_nest_kind list#kexpr)list`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_CTORS_DOMAIN_PRIOR THEN
    MAP_EVERY EXISTS_TAC[`next:kname->(kname->num)->V`;`out:kenv`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let source_ctor_domain_prior_rows_theorems=[
 "SOURCE_CTORS_DOMAIN_PRIOR",SOURCE_CTORS_DOMAIN_PRIOR;
 "SOURCE_ROOT_DOMAIN_PRIOR",SOURCE_ROOT_DOMAIN_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CTOR DOMAIN PRIOR ROWS VERIFIED] %s\n%!" name)source_ctor_domain_prior_rows_theorems;;
