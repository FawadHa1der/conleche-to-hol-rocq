(* The exact installed member prefix at a checked common parameter
   spine, including prefixes whose remaining index telescope is empty. *)
open Con_leche;;
open Source_fitted_group_reading;;
open Source_stored_group_values;;
let SOURCE_LFP_FITTED_MEMBER_READING = prove
 (`!S D env cval phi us ds hi rho n.
   SetTheory S /\ source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
   source_lfpCtorSyntax D env /\ source_lfpCtorResults D env /\ MEM n(source_lfpNames D) /\
   source_spineFit S(source_lfpFrozenValues D)(source_lfpFrozenEnv D)(Level_substFn phi(source_lfpLparams D)us)
    rho(source_lfpParams D)(MAP(\a. interp S cval env(source_readAt hi a)phi rho)ds) ==>
   interp S cval env(source_readAt hi(mkAppN(EConst n us)ds))phi rho=
   source_lfpHole S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho)
    (source_lfpCarrier S D(Level_substFn phi(source_lfpLparams D)us)(source_groupKeyFrame S cval env phi hi ds rho))
    (source_lfpMember D n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
   `phi:kname->num`;`us:klevel list`;`ds:kexpr list`;`hi:num`;`rho:num->V`;
   `[(n:kname,ESort LZero)]`]SOURCE_LFP_FITTED_GROUP_READING) THEN
  ASM_REWRITE_TAC[MAP;FST;MEM;SOURCE_LFP_GROUP_VALUES;CONS_11] THEN ASM_MESON_TAC[]);;
let source_fitted_member_reading_theorems=[
 "SOURCE_LFP_FITTED_MEMBER_READING",SOURCE_LFP_FITTED_MEMBER_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FITTED MEMBER READING VERIFIED] %s\n%!" name)source_fitted_member_reading_theorems;;
