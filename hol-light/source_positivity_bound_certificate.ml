(* A bound certificate retains the executed forest and the exact source
   bindings needed to interpret every recorded key at its ancestor frame. *)
open Con_leche;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_binding_goal;;
open Source_positivity_node_structure;;
open Source_positivity_tree;;
let SOURCE_POS_BOUND_CERTIFIED_FOREST = new_definition
 `source_posBoundCertifiedForest r env ctx tbl base roots <=>
   source_posInstCertifiedForest r env ctx tbl roots /\
   ALL(source_posNodeBindings ctx base)(source_posForest roots)`;;
let SOURCE_POS_BOUND_CERTIFIED_NIL = prove
 (`!r env ctx tbl base. source_posBoundCertifiedForest r env ctx tbl base[]`,
  REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_NIL;SOURCE_POS_NODES;ALL]);;
let SOURCE_POS_BOUND_CERTIFIED_APPEND = prove
 (`!r env ctx tbl base xs ys.
   source_posBoundCertifiedForest r env ctx tbl base(APPEND xs ys) <=>
   source_posBoundCertifiedForest r env ctx tbl base xs /\ source_posBoundCertifiedForest r env ctx tbl base ys`,
  REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_APPEND;
    SOURCE_POS_FOREST_APPEND;ALL_APPEND] THEN MESON_TAC[]);;
let SOURCE_POS_BOUND_CERTIFIED_MAP = prove
 (`!xs:A list. !r env ctx tbl base f. ALL(\x. source_posBoundCertifiedForest r env ctx tbl base[f x])xs ==>
   source_posBoundCertifiedForest r env ctx tbl base(MAP f xs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_POS_BOUND_CERTIFIED_NIL];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN REPEAT GEN_TAC THEN REWRITE_TAC[MAP;ALL] THEN STRIP_TAC THEN
  REMOVE_THEN "IH"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `tbl:source_nest_ctor_nf list`;`base:kexpr list`;`f:A->source_pos_tree`]) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`tbl:source_nest_ctor_nf list`;
   `base:kexpr list`;`[(f:A->source_pos_tree)h]`;`MAP(f:A->source_pos_tree)t`]SOURCE_POS_BOUND_CERTIFIED_APPEND) THEN
  REWRITE_TAC[APPEND] THEN ASM_REWRITE_TAC[]);;
let source_positivity_bound_certificate_theorems=[
 "SOURCE_POS_BOUND_CERTIFIED_NIL",SOURCE_POS_BOUND_CERTIFIED_NIL;
 "SOURCE_POS_BOUND_CERTIFIED_APPEND",SOURCE_POS_BOUND_CERTIFIED_APPEND;
 "SOURCE_POS_BOUND_CERTIFIED_MAP",SOURCE_POS_BOUND_CERTIFIED_MAP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY BOUND CERTIFICATE VERIFIED] %s\n%!" name)source_positivity_bound_certificate_theorems;;
