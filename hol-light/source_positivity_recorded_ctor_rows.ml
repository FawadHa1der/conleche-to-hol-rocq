(* Exact row insertion: output determinism identifies the recorded normal
   form with every derivation of that same raw constructor telescope. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_output_unique;;
open Source_positivity_recorded_frames;;
open Source_positivity_recorded_state;;
let SOURCE_POS_NODES_IN_MEM = prove
 (`!r env ctx st out ts. source_posNodesIn r env ctx st out ts ==>
   !nf. MEM nf(source_stateCtorNfs st) ==> MEM nf(source_stateCtorNfs out)`,
  REWRITE_TAC[SOURCE_POS_NODES_IN] THEN MESON_TAC[MEM_APPEND]);;
let SOURCE_POS_CTOR_RECORDS_NIL = prove
 (`!r env ctx tbl prog hi us ds names holes. source_posCtorRecords r env ctx tbl prog hi us ds names holes[]`,
  REWRITE_TAC[SOURCE_POS_CTOR_RECORDS;MEM]);;
let SOURCE_POS_CTOR_RECORDS_CONS = prove
 (`!r env ctx tbl prog hi us ds names holes x cs crest ks nds body ts.
   source_posCtorRecords r env ctx tbl prog hi us ds names holes cs /\
   source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams(FST x))us(cv_type(FST x)))=SOME crest /\
   source_posDeriv r env ctx(SourcePosTele prog hi(SND x)0 crest ks nds body)ts /\
   MEM(source_nestCtorNf ctx prog hi us ds(FST x)nds body)tbl ==>
   source_posCtorRecords r env ctx tbl prog hi us ds names holes(CONS x cs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_CTOR_RECORDS;MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `FST(x:constant_val#num)=cv /\ SND(x:constant_val#num)=nf` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FST;SND];ALL_TAC] THEN
    SUBGOAL_THEN `crest':kexpr=crest` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
    SUBGOAL_THEN `nds':kexpr list=nds /\ body':kexpr=body` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_POS_TELE_OUTPUTS_UNIQUE];ASM_MESON_TAC[]];
    ASM_MESON_TAC[SOURCE_POS_CTOR_RECORDS]]);;
let source_positivity_recorded_ctor_rows_theorems=[
 "SOURCE_POS_NODES_IN_MEM",SOURCE_POS_NODES_IN_MEM;
 "SOURCE_POS_CTOR_RECORDS_NIL",SOURCE_POS_CTOR_RECORDS_NIL;
 "SOURCE_POS_CTOR_RECORDS_CONS",SOURCE_POS_CTOR_RECORDS_CONS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RECORDED CTOR ROWS VERIFIED] %s\n%!" name)source_positivity_recorded_ctor_rows_theorems;;
