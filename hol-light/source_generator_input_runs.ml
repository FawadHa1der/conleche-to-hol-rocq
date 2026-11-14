(* Recover all actual class collection runs and the exact generator whose
   signature and rule checks succeeded. *)
open Con_leche;;
open Source_generated_context;;
let SOURCE_GEN_REC_INPUT_RUNS = prove
 (`!r env p nested params tbl rd ms cvs block out.
   source_genRecCheck r env p nested params tbl rd ms cvs block=INR out ==>
   ?g stream gens.
    source_classesNfs r env p(MAP cv_type cvs)tbl ms=INR(source_genClasses g) /\
    source_classesCtors r env p(MAP cv_type cvs)rd(source_genClasses g)0(source_genClasses g)=INR(source_genCtors g) /\
    source_resultMapM(source_classFormerTy env cvs)(source_genClasses g)=INR(source_genFormerTys g) /\
    source_genNumParams g=source_bs_nP p /\ source_genParams g=params /\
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
    SOURCE_GENPREFIX;SOURCE_GENCLASSES;SOURCE_GENCTORS;SOURCE_GENFORMERTYS;SOURCE_PREFIX_BINDERS_REPLACE]);;
let source_generator_input_runs_theorems=[
 "SOURCE_GEN_REC_INPUT_RUNS",SOURCE_GEN_REC_INPUT_RUNS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GENERATOR INPUT RUNS VERIFIED] %s\n%!" name)source_generator_input_runs_theorems;;
