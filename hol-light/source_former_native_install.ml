(* Mutual former installation neither introduces native definitions nor
   changes stored ones. Existing certified arithmetic readings are retained. *)
open Con_leche;;
open Source_nonrecursive_former_structure;;
let SOURCE_FORMERS_LOOKUP_GROWTH = prove
 (`!cvs env p isRec i. source_formersFresh env cvs ==>
   source_lookupGrowth env(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_LOOKUP_GROWTH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_find env(cv_name h)=NONE /\
    source_formersFresh(MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env))t`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FORMERS_FRESH_STEP];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CONS_BLOCK_INDS] THEN MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_TRANS THEN
  EXISTS_TAC `MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LOOKUP_GROWTH_FRESH THEN ASM_REWRITE_TAC[ci_name;toConstantVal];ASM_MESON_TAC[]]);;
let SOURCE_FORMERS_NATIVE_REFLECT = prove
 (`!cvs env p isRec i c. source_natOpStored(source_consBlockInds p isRec cvs i env)c ==> source_natOpStored env c`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_BLOCK_INDS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONS_BLOCK_INDS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_natOpStored(MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env))c` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)`;
     `p:source_block_shape`;`isRec:bool`;`SUC i`;`c:kname`]) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`env:kenv`;`CIIndAll h(source_blockCapsAt p i isRec)`;`c:kname`]SOURCE_NAT_STORED_NONDEF_REFLECT) THEN
  ASM_REWRITE_TAC[const_value]);;
let SOURCE_ACCEPTED_FORMERS_NATIVE = prove
 (`!S cval env r p isRec out cvs p1 ctx hs iws fields results.
   SetTheory S /\ GradedEnvModel S env cval /\ source_natCertified S cval env /\ source_wfCertified S cval env /\
   (!phi. source_callsSound S cval env phi r) /\
   source_checkBlockInds r env p isRec=INR(out,cvs,p1) /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) ==>
   source_natCertified S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out /\
   source_wfCertified S(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedTransfer S cval env(source_acceptedFormerReadings S cval env ctx iws fields results cvs)out` ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`p:source_block_shape`;`isRec:bool`;
     `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
     `iws:(kname->num)->num->num`;`fields:num->(kexpr list)list`;`results:num->(kexpr list)list`]SOURCE_ACCEPTED_FORMER_MODEL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_formersFresh env cvs /\ out=source_consBlockInds p1 isRec cvs 0 env` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_FRESH;SOURCE_BLOCK_INDS_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_lookupGrowth env out /\ (!c. source_natOpStored out c ==> source_natOpStored env c)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_FORMERS_LOOKUP_GROWTH;SOURCE_FORMERS_NATIVE_REFLECT];ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SOURCE_NAT_CERTIFIED_CONSERVATIVE;MATCH_MP_TAC SOURCE_WF_CERTIFIED_CONSERVATIVE] THEN
  MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_former_native_install_theorems=[
 "SOURCE_FORMERS_LOOKUP_GROWTH",SOURCE_FORMERS_LOOKUP_GROWTH;
 "SOURCE_FORMERS_NATIVE_REFLECT",SOURCE_FORMERS_NATIVE_REFLECT;
 "SOURCE_ACCEPTED_FORMERS_NATIVE",SOURCE_ACCEPTED_FORMERS_NATIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FORMER NATIVE INSTALL VERIFIED] %s\n%!" name)source_former_native_install_theorems;;
