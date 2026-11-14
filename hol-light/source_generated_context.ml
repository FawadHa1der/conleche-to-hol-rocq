(* Recover the actual generated context and accepted signature/rule checks
   from the recursor stage. Prefix assembly changes no earlier generator input. *)
open Con_leche;;
open Source_rec_stage;;
open Source_prefix_entries;;
let SOURCE_GEN_PREFIX_OBSERVATIONS = prove
 (`!g pre c d x. source_genMajor(source_genWithPrefix g pre)c d=source_genMajor g c d /\
   source_motiveTy(source_genWithPrefix g pre)c d=source_motiveTy g c d /\
   source_minorTy(source_genWithPrefix g pre)c x d=source_minorTy g c x d`,
  REWRITE_TAC[SOURCE_MOTIVE_TY;SOURCE_GEN_MAJOR;SOURCE_MINOR_TY;SOURCE_IH_PARTS;SOURCE_MOT_VAR;SOURCE_SLOT_VAR;SOURCE_GEN_WITH_PREFIX_FIELDS]);;
let SOURCE_PREFIX_BINDERS_REPLACE = prove
 (`!g pre. source_prefixBinders(source_genWithPrefix g pre)=source_prefixBinders g`,
  REWRITE_TAC[SOURCE_PREFIX_BINDERS;SOURCE_GEN_WITH_PREFIX_FIELDS;SOURCE_GEN_PREFIX_OBSERVATIONS]);;
let SOURCE_GEN_REC_ACCEPTED_CONTEXT = prove
 (`!r env p nested params tbl rd ms cvs block out.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ?g stream gens. source_genNumParams g=source_bs_nP p /\ source_genParams g=params /\
    source_genSlots g=source_readSlots rd /\ source_genElim g=source_structElimLevel(source_bs_elim p)(source_bs_large p) /\
    source_prefixBinders g=SOME(source_genPrefix g) /\
    source_classRecTysOk r env g(source_blockK p)(source_bs_recs p)stream(source_readClasses rd)=INR gens /\
    source_classRecsRulesOk r env(source_classFeR p(source_genClasses g)gens(source_readClasses rd)env)
      g(source_classRecOf(source_readClasses rd)gens)gens(source_readClasses rd)=INR out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GEN_REC_CHECK;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN] THEN
  REPEAT STRIP_TAC THEN
  (fun ((asl,w)as goal)->
   let get name th=let lhs,rhs=dest_eq(concl th) in let f,args=strip_comb lhs in
    if fst(dest_const f)=name then args else failwith "generation stage" in
   let find name=get name(List.find(fun th->can(get name)th)(List.map snd asl)) in
   let args=find "source_classRecsRulesOk" and ts=find "source_classRecTysOk" in
   MAP_EVERY EXISTS_TAC[List.nth args 3;List.nth ts 5;List.nth args 5]goal) THEN
  ASM_REWRITE_TAC[SOURCE_GEN_WITH_PREFIX_FIELDS;SOURCE_GENNUMPARAMS;SOURCE_GENPARAMS;SOURCE_GENSLOTS;SOURCE_GENELIM;
    SOURCE_GENPREFIX;SOURCE_GENCLASSES;SOURCE_PREFIX_BINDERS_REPLACE]);;
let SOURCE_GEN_REC_PREFIX_LENGTH = prove
 (`!r env p nested params tbl rd ms cvs block out.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ?g. source_genNumParams g=source_bs_nP p /\ source_genParams g=params /\ source_genSlots g=source_readSlots rd /\
    source_prefixBinders g=SOME(source_genPrefix g) /\
    LENGTH(source_genPrefix g)=LENGTH params+LENGTH(source_readSlots rd)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP SOURCE_GEN_REC_ACCEPTED_CONTEXT
    (ASSUME `source_genRecCheck r env p nested params tbl rd ms cvs block=INR out`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:source_class_gen`(X_CHOOSE_THEN `stream:constant_val list`
    (X_CHOOSE_THEN `gens:constant_val list` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `g:source_class_gen` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`source_genPrefix g`]SOURCE_PREFIX_BINDERS_LENGTH) THEN ASM_REWRITE_TAC[]);;
let source_generated_context_theorems=[
 "SOURCE_GEN_PREFIX_OBSERVATIONS",SOURCE_GEN_PREFIX_OBSERVATIONS;
 "SOURCE_PREFIX_BINDERS_REPLACE",SOURCE_PREFIX_BINDERS_REPLACE;
 "SOURCE_GEN_REC_ACCEPTED_CONTEXT",SOURCE_GEN_REC_ACCEPTED_CONTEXT;
 "SOURCE_GEN_REC_PREFIX_LENGTH",SOURCE_GEN_REC_PREFIX_LENGTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATED CONTEXT VERIFIED] %s\n%!" name)source_generated_context_theorems;;
