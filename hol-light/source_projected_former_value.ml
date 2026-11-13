(* The actual installed former and its parameter application at the
   projected valuation use exactly the same concrete carrier assignment. *)
open Con_leche;;
open Source_projected_values;;
open Source_former_values;;
let SOURCE_ACCEPTED_PROJECTED_FORMER = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws fields results m cv ks phi rho.
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs m=SOME cv /\ cv_lparams cv=ks ==>
   interp S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out(EConst(cv_name cv)(MAP LParam ks))
    (Level_substFn phi ks(MAP LParam ks))rho=
   source_namedFormer S cval env ctx cv iws fields results m(Level_substFn phi ks(MAP LParam ks))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;
    `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `iws:(kname->num)->num->num`;`fields:num->(kexpr list)list`;`results:num->(kexpr list)list`;`m:num`;`cv:constant_val`]
    SOURCE_ACCEPTED_FORMER_VALUE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out(EConst(cv_name cv)(MAP LParam ks))
    (Level_substFn phi ks(MAP LParam ks))rho=
    source_acceptedFormerReadings S cval env ctx iws fields results cvs(cv_name cv)(Level_substFn phi ks(MAP LParam ks))`
    SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJECTED_CONST_READING THEN
    EXISTS_TAC `CIIndAll cv(source_blockCapsAt p1 m isRec)` THEN ASM_REWRITE_TAC[toConstantVal];ASM_REWRITE_TAC[]]);;
let SOURCE_ACCEPTED_PROJECTED_FORMER_APP = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws fields results m cv ks phi rho values.
   SetTheory S /\ source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ source_nthOption cvs m=SOME cv /\ cv_lparams cv=ks /\
   source_spineFit S cval env(Level_substFn phi ks(MAP LParam ks))(\i. st_empty S)
    (source_formerParameters(source_ctxNumParams ctx)cv)values ==>
   spine_apps S
    (interp S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out(EConst(cv_name cv)(MAP LParam ks))
      (Level_substFn phi ks(MAP LParam ks))rho)values=
   source_acceptedFormerAt S cval env(Level_substFn phi ks(MAP LParam ks))ctx(\i. st_empty S)values
    (iws(Level_substFn phi ks(MAP LParam ks)))fields results m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out(EConst(cv_name cv)(MAP LParam ks))
    (Level_substFn phi ks(MAP LParam ks))rho=
    source_namedFormer S cval env ctx cv iws fields results m(Level_substFn phi ks(MAP LParam ks))` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_ACCEPTED_PROJECTED_FORMER THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`p:source_block_shape`;`isRec:bool`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_NAMED_FORMER;SOURCE_CHECKED_FORMER_VALUE] THEN
  MATCH_MP_TAC SOURCE_CURRIED_FORMER_APP THEN ASM_REWRITE_TAC[]);;
let source_projected_former_value_theorems=[
 "SOURCE_ACCEPTED_PROJECTED_FORMER",SOURCE_ACCEPTED_PROJECTED_FORMER;
 "SOURCE_ACCEPTED_PROJECTED_FORMER_APP",SOURCE_ACCEPTED_PROJECTED_FORMER_APP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTED FORMER VALUE VERIFIED] %s\n%!" name)source_projected_former_value_theorems;;
