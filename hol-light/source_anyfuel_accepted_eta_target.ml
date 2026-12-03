(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_eta_target;;
open Source_anyfuel_prefix;;
open Source_block_formers;;
open Source_block_telescope;;
open Source_ctor_accepted_calls;;
open Source_ctor_entry_counts;;
open Source_ctor_eta_records;;
open Source_ctor_installed_values;;
open Source_ctor_installer_fresh;;
open Source_field_checked;;
open Source_projected_member_metadata;;

let SOURCE_ANYFUEL_ACCEPTED_ETA_TARGET = prove
 (`!mode anyFuel base p isRec out cvs p1 ctx hs css sorts allouts rootst m former.
   source_checkBlockInds(source_pureKnot mode anyFuel)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_nameNodup(source_memberNames p) /\ source_blockLevelParams p /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors(source_pureKnot mode anyFuel)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_pureKnot mode anyFuel)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_nthOption cvs m=SOME former /\ caps_eta(source_blockCapsAt p1 m isRec) ==>
   ?ctor nf. Env_find(source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out)
     (caps_etaCtor(source_blockCapsAt p1 m isRec))=SOME(CICtor ctor(source_bs_nP p1)nf) /\
     cv_lparams ctor=cv_lparams former`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
    `p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;`css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;
    `allouts:((source_nest_kind list#kexpr)list)list`;`rootst:source_nest_state`;`m:num`;`former:constant_val`]SOURCE_ACCEPTED_ETA_RECORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `nf:num`(X_CHOOSE_THEN `ks:source_nest_kind list`
      (X_CHOOSE_THEN `closed:kexpr` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `source_allCtors p1=source_allCtors p` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_INDS_RUN;SOURCE_BLOCK_SORT_CTORS];ALL_TAC] THEN
  SUBGOAL_THEN `cv_lparams cv=cv_lparams former` ASSUME_TAC THENL
   [SUBGOAL_THEN `cv_lparams cv=source_ctxLps ctx /\ cv_lparams former=source_ctxLps ctx` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SOURCE_ACCEPTED_CTOR_LEVELS THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;
         `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`;`m:num`;`0`;`nf:num`] THEN
        ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS];
        MATCH_MP_TAC SOURCE_ACCEPTED_MEMBER_LEVELS THEN MAP_EVERY EXISTS_TAC[`source_pureKnot mode anyFuel`;`source_flattenEnv base`;`p:source_block_shape`;
         `isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`hs:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN;MEM_EL]];
      ASM_REWRITE_TAC[]];ALL_TAC] THEN

  MAP_EVERY EXISTS_TAC[`cv:constant_val`;`nf:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_CTORS_LOOKUP_MEMBER THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`p1:source_block_shape`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `cv:constant_val`;`m:num`;`0`;`nf:num`;`closed:kexpr`]SOURCE_CTOR_ENTRY_STORED) THEN
  ASM_REWRITE_TAC[]);;
let source_anyfuel_accepted_eta_target_theorems=[
 "SOURCE_ANYFUEL_ACCEPTED_ETA_TARGET",SOURCE_ANYFUEL_ACCEPTED_ETA_TARGET];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_accepted_eta_target_theorems;;
