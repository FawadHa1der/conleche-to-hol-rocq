(* The semantic rule argument split is the source's exact take/drop split. *)
open Con_leche;;
open Source_ctor_field_spine;;
let SOURCE_RULE_TAKE = prove
 (`!n xs:A list. rule_take n xs=source_take n xs`,
  INDUCT_TAC THENL [REWRITE_TAC[rule_take;SOURCE_TAKE_ZERO];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:A list`(cases "list")) THEN
  ASM_REWRITE_TAC[rule_take;SOURCE_TAKE;NOT_SUC;SUC_SUB1]);;
let SOURCE_RULE_DROP = prove
 (`!n xs:A list. rule_drop n xs=source_drop n xs`,
  INDUCT_TAC THEN GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `xs:A list`(cases "list")) THEN
  ASM_REWRITE_TAC[rule_drop;SOURCE_DROP;NOT_SUC;SUC_SUB1]);;
let SOURCE_RULE_SPLIT_COUNTS = prove
 (`!args:A list. !np nf. LENGTH args=np+nf ==>
   LENGTH(rule_take np args)=np /\ LENGTH(rule_drop np args)=nf /\
   APPEND(rule_take np args)(rule_drop np args)=args`,
  REWRITE_TAC[SOURCE_RULE_TAKE;SOURCE_RULE_DROP] THEN MESON_TAC[SOURCE_ARGUMENT_SPLIT_COUNTS]);;
let source_rule_split_theorems=[
 "SOURCE_RULE_TAKE",SOURCE_RULE_TAKE;
 "SOURCE_RULE_DROP",SOURCE_RULE_DROP;
 "SOURCE_RULE_SPLIT_COUNTS",SOURCE_RULE_SPLIT_COUNTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RULE SPLIT VERIFIED] %s\n%!" name)source_rule_split_theorems;;
