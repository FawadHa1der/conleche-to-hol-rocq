(* Canonical stored parameter fields for every successful block member
   accept precisely the first member's semantic parameter arguments. *)
open Con_leche;;
open Source_former_parameters;;
open Source_accepted_parameters;;
let SOURCE_BLOCK_INDS_MEMBER = prove
 (`!r env p isRec out cvs p1 cv. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ MEM cv cvs ==>
   ?ms s. MEM ms(source_bs_members p) /\ source_checkBlockTele r env(source_bs_nP p)ms=INR(cv,s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN STRIP_TAC THEN
  UNDISCH_TAC `MEM(cv:constant_val)cvs` THEN ASM_REWRITE_TAC[MEM;MEM_MAP] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `z:constant_val#klevel` STRIP_ASSUME_TAC)) THENL
   [MAP_EVERY EXISTS_TAC[`ms:source_member_shape`;`SND(q:constant_val#klevel)`] THEN ASM_REWRITE_TAC[MEM;PAIR];
    SUBGOAL_THEN `?ms'. MEM ms' rest /\ source_checkBlockTele r env(source_bs_nP p)ms'=INR z`
     (X_CHOOSE_THEN `ms':source_member_shape` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_BLOCK_TELES_MEMBER];ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC[`ms':source_member_shape`;`SND(z:constant_val#klevel)`] THEN
    ASM_REWRITE_TAC[MEM] THEN ASM_MESON_TAC[PAIR]]);;
let SOURCE_BLOCK_INDS_PARAMETERS_LENGTH = prove
 (`!r env p isRec out cvs p1 cv. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ MEM cv cvs ==>
   LENGTH(source_formerParameters(source_bs_nP p)cv)=source_bs_nP p`,
  MESON_TAC[SOURCE_BLOCK_INDS_MEMBER;SOURCE_STORED_FORMER_TELESCOPE]);;
let SOURCE_ACCEPTED_STORED_PARAMETER_FIT = prove
 (`!S cval env phi r p isRec out cvs p1 first cv rho xs.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) /\ source_nthOption cvs 0=SOME first /\ MEM cv cvs ==>
   (source_spineFit S cval env phi rho(source_formerParameters(source_bs_nP p)cv)xs <=>
    source_spineFit S cval env phi rho(source_formerParameters(source_bs_nP p)first)xs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM(first:constant_val)cvs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL];ALL_TAC] THEN
  SUBGOAL_THEN `?a s. MEM a(source_bs_members p) /\ source_checkBlockTele r env(source_bs_nP p)a=INR(first,s)`
   (X_CHOOSE_THEN `a:source_member_shape`(X_CHOOSE_THEN `s:klevel` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_MEMBER];ALL_TAC] THEN
  SUBGOAL_THEN `?b t. MEM b(source_bs_members p) /\ source_checkBlockTele r env(source_bs_nP p)b=INR(cv,t)`
   (X_CHOOSE_THEN `b:source_member_shape`(X_CHOOSE_THEN `t:klevel` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_MEMBER];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`first:constant_val`;
   `cv:constant_val`;`source_formerParameters(source_bs_nP p)first`;`source_mkPis(source_formerIndices(source_bs_nP p)first)(ESort s)`;
   `source_formerParameters(source_bs_nP p)cv`;`source_mkPis(source_formerIndices(source_bs_nP p)cv)(ESort t)`;
   `rho:num->V`;`xs:V list`] SOURCE_ACCEPTED_BLOCK_PARAMETER_FIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_STORED_FORMER_PARAMETERS]);;
let source_block_parameter_fit_theorems = [
 "SOURCE_BLOCK_INDS_MEMBER",SOURCE_BLOCK_INDS_MEMBER;
 "SOURCE_BLOCK_INDS_PARAMETERS_LENGTH",SOURCE_BLOCK_INDS_PARAMETERS_LENGTH;
 "SOURCE_ACCEPTED_STORED_PARAMETER_FIT",SOURCE_ACCEPTED_STORED_PARAMETER_FIT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK PARAMETER FIT VERIFIED] %s\n%!" name)source_block_parameter_fit_theorems;;
