(* Complete checker state after actual nonrecursive constructor installation.
   Model, native certificates, projections, unit types and eta are derived
   from the accepted source passes and the original normalized carriers. *)
open Con_leche;;
open Source_ctor_capabilities;;
open Source_ctor_old_structure;;
open Source_ctor_eta_state;;
let SOURCE_NONRECURSIVE_CONSTRUCTORS_STATE = prove
 (`!S cval ds pins base p isRec out cvs p1 ctx hs css sorts mode allouts rootst iws first.
   SetTheory S /\ source_builtinState S cval(source_flattenEnv base) /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockInds(source_core mode)(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\ ~source_blockRawRec p1 /\
   source_checkBlockCtors(source_core mode)out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(allouts,rootst) /\
   source_checkAbsCtorSortsAll(source_core mode)out ctx css allouts=INR T /\ source_nthOption cvs 0=SOME first ==>
   source_builtinState S
    (source_recordedCtorReadings S cval(source_flattenEnv base)
     (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts)
    (source_consBlockCtors(source_bs_nP p1)css out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`]SOURCE_NONRECURSIVE_CONSTRUCTORS_MODEL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`]SOURCE_NONRECURSIVE_CONSTRUCTOR_CERTIFICATES) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`]SOURCE_NONRECURSIVE_CONSTRUCTOR_OLD_STRUCTURE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `css=MAP source_ms_ctors(source_bs_members p1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_CTOR_ROWS_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `source_consBlockCtors(source_bs_nP p1)css out=source_consSumCtors(source_bs_nP p1)(source_allCtors p1)out` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_BLOCK_CTORS_FLAT;SOURCE_BLOCK_ALL_CTORS];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`;`ctx:source_nest_ctx`;`hs:kexpr list`;
    `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`allouts:((source_nest_kind list#kexpr)list)list`;
    `rootst:source_nest_state`;`iws:(kname->num)->num->num`;`first:constant_val`;
    `source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws p1 allouts cvs)out ctx iws p1 allouts`;
    `source_consBlockCtors(source_bs_nP p1)css out`]SOURCE_NONRECURSIVE_CONSTRUCTOR_ETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_BUILTIN_STATE;SOURCE_STRUCTURE_LAWS] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let source_ctor_state_theorems=["SOURCE_NONRECURSIVE_CONSTRUCTORS_STATE",SOURCE_NONRECURSIVE_CONSTRUCTORS_STATE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR STATE VERIFIED] %s\n%!" name)source_ctor_state_theorems;;
