(* Actual generated signatures are graded at the fully constructed
   recursive constructor state; no current semantic callback is supplied. *)
open Con_leche;;
open Source_history_state;;
open Source_available_history_state;;
open Source_history_accepted_recursive_installed_state;;
open Source_history_recursive_block_pass_state;;
open Source_history_accepted_recursive_installed_state;;
open Source_generated_types;;
let SOURCE_HISTORY_RECURSIVE_GENERATED_TYPES = prove
 (`!S cval ds pins base p mode q iws block rows blocks.
   SetTheory S /\ source_historyLfpInstalledState S(source_flattenEnv base)cval blocks /\ source_verifiedChecks mode /\
   source_checkFullFold(source_core mode)pins source_fullEmpty ds=INR base /\
   source_checkBlockPass(source_core mode)base p(source_blockRawRec p)=INR q /\
   source_blockLevelParams p /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c. cv_name(FST c))(source_allCtors p)) /\
   source_genRecCheck(source_core mode)
    (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
    (source_passShape q)(source_blockNestedBit(source_passShape q)(source_passKinds q))(source_passParams q)
    (source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR rows ==>
   ?ctx hs outs st.
    source_blockNestCtx(source_passShape q)(source_passFormers q)(Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,hs) /\
    source_nestRoot(source_core mode)(source_flattenEnv(source_passEnv q))ctx hs(source_passCtors q)source_emptyNestState=INR(outs,st) /\
    !phi rho. ALL(\row. source_gradedTy S
     (source_recordedCtorReadings S cval(source_flattenEnv base)
      (source_recordedFormerReadings S cval(source_flattenEnv base)ctx iws(source_passShape q)outs(source_passFormers q))
      (source_flattenEnv(source_passEnv q))ctx iws(source_passShape q)outs)
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))phi rho(cv_type(FST row)))rows`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`ds:kdeclaration list`;`pins:nat_pin_set list`;`base:source_full_env`;
    `p:source_block_shape`;`mode:source_mode`;`q:source_block_pass`;`iws:(kname->num)->num->num`;`blocks:source_lfp_datum list`]SOURCE_HISTORY_RECURSIVE_BLOCK_PASS_STATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `hs:kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list`(X_CHOOSE_THEN `st:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`hs:kexpr list`;`outs:((source_nest_kind list#kexpr)list)list`;`st:source_nest_state`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  (fun ((asl,w)as goal)->
   let run th=let lhs,rhs=dest_eq(concl th) in let f,xs=strip_comb lhs in
    if fst(dest_const f)="source_genRecCheck" then xs,rand rhs else failwith "generation run" in
   let ra,rows=run(List.find(fun th->can run th)(List.map snd asl)) in
   let _,args=strip_comb w in let _,body=dest_abs(hd args) in let _,xs=strip_comb body in
   MATCH_MP_TAC(SPECL((List.filteri(fun i _->i<5)xs)@[hd ra]@(List.filteri(fun i _->i>=2)ra)@[rows])
    SOURCE_GEN_REC_TYPES_GRADED)goal) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_HISTORY_LFP_INSTALLED_STATE;SOURCE_HISTORY_STATE_CORE;SOURCE_AVAILABLE_HISTORY_STATE_CORE]);;
let source_history_recursive_generated_types_theorems=["SOURCE_HISTORY_RECURSIVE_GENERATED_TYPES",SOURCE_HISTORY_RECURSIVE_GENERATED_TYPES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RECURSIVE GENERATED TYPES VERIFIED] %s\n%!" name)source_history_recursive_generated_types_theorems;;
