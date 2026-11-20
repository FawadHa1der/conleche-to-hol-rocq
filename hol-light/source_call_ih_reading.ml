(* Each actual source IH binder reads its recorded call domain even below
   the preceding IH values. The type is produced by source_ihType itself. *)
open Con_leche;;
open Source_call_ih_depth;;
let SOURCE_CALL_IH_ROW_READING = prove
 (`!g rd x fvs ws l q vs indices S cval env phi.
   source_getDefault(source_ihRows x)l(0,(0,0))=q /\
   source_ihParts g(FST(SND q))(SND(SND q))(source_getDefault ws(FST q)(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME(vs,indices) /\
   source_fvarRange(source_getDefault ws(FST q)(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_getDefault ws(FST q)(EBVar 0))=0 /\
   source_fvarRange(source_getDefault fvs(FST q)(EBVar 0))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_getDefault fvs(FST q)(EBVar 0))=0 /\
   source_fvarRange(source_motVar g(FST(SND q)))<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\
   source_bvarBound(source_motVar g(FST(SND q)))=0 ==>
   ?ty. source_ihType g x(LENGTH(source_genPrefix g))fvs ws l=SOME ty /\
    source_fvarRange ty<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound ty=0 /\
    !rho prior. LENGTH prior=l ==>
     interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x+l)ty)phi(source_consValues prior rho)=
     source_callDomain S cval env phi
      (interp S cval env(source_readAt(LENGTH(source_genPrefix g)+source_ctorNumFields x)
        (source_motVar g(FST(SND q))))phi rho)(source_callRow g rd x fvs ws q)rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `ty=source_closeTelescope(MAP source_fvarTypeD vs)(LENGTH(source_genPrefix g)+source_ctorNumFields x)
    (mkAppN(source_motVar g(FST(SND(q:num#num#num))))
     (APPEND indices[mkAppN(source_getDefault fvs(FST(q:num#num#num))(EBVar 0))vs]))` THEN
  SUBGOAL_THEN `source_callIHType g(FST(SND(q:num#num#num)))(SND(SND(q:num#num#num)))
    (source_getDefault ws(FST(q:num#num#num))(EBVar 0))(source_getDefault fvs(FST(q:num#num#num))(EBVar 0))
    (LENGTH(source_genPrefix g)+source_ctorNumFields x)=SOME ty` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_CALL_IH_TYPE;SOURCE_OPTION_BIND;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange ty<=LENGTH(source_genPrefix g)+source_ctorNumFields x /\ source_bvarBound ty=0`
   STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CALL_IH_TYPE_BOUNDS THEN
    MAP_EVERY EXISTS_TAC[`g:source_class_gen`;`FST(SND(q:num#num#num))`;`SND(SND(q:num#num#num))`;
      `source_getDefault ws(FST(q:num#num#num))(EBVar 0)`;`source_getDefault fvs(FST(q:num#num#num))(EBVar 0)`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_IH_TYPE_BASE THEN EXISTS_TAC `q:num#num#num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC[`rho:num->V`;`prior:V list`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`LENGTH(source_genPrefix g)+source_ctorNumFields x`;`ty:kexpr`;`prior:V list`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]SOURCE_BOUNDS_LIFT_READ) THEN
  ASM_REWRITE_TAC[ADD_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "ty" THEN
  MATCH_MP_TAC SOURCE_SCOPED_CALL_ROW_DOMAIN THEN ASM_REWRITE_TAC[]);;
let source_call_ih_reading_theorems=[
 "SOURCE_CALL_IH_ROW_READING",SOURCE_CALL_IH_ROW_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CALL IH READING VERIFIED] %s\n%!" name)source_call_ih_reading_theorems;;
