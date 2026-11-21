(* The simultaneous binding invariant follows the actual field, telescope,
   constructor and group judgments. Constructor premises are syntactic
   crest bindings, discharged for nested groups from executed lookups. *)
open Con_leche;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_derivation;;
open Source_positivity_tree;;
open Source_positivity_stack_variables;;
let SOURCE_POS_NODE_BINDINGS = new_definition
 `source_posNodeBindings ctx base t <=>
   source_boundVariables(source_posStackVariables ctx(source_posAnc t)base) /\
   ALL(\a. source_frame(source_hiAt ctx(LENGTH(source_posAnc t)))a /\
    source_knownVariables(source_posStackVariables ctx(source_posAnc t)base)a)(source_keyArgs(source_posKey t))`;;
let SOURCE_POS_BINDING_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!ctx base prog dep kb e kind nf ts.
   source_posBindingJ ctx base(SourcePosField prog dep kb e kind nf)ts <=>
    !extra. LENGTH(APPEND(source_posStackVariables ctx prog base)extra)=dep /\
     source_boundVariables(APPEND(source_posStackVariables ctx prog base)extra) /\
     source_frame dep e /\ source_knownVariables(APPEND(source_posStackVariables ctx prog base)extra)e ==>
     ALL(source_posNodeBindings ctx base)(source_posForest ts)) /\
  (!ctx base prog start n j cur ks nds body ts.
   source_posBindingJ ctx base(SourcePosTele prog start n j cur ks nds body)ts <=>
    !extra. LENGTH(APPEND(source_posStackVariables ctx prog base)extra)=start+j /\
     source_boundVariables(APPEND(source_posStackVariables ctx prog base)extra) /\
     source_frame(start+j)cur /\ source_knownVariables(APPEND(source_posStackVariables ctx prog base)extra)cur ==>
     ALL(source_posNodeBindings ctx base)(source_posForest ts)) /\
  (!ctx base prog hi us ds names holes cs ts.
   source_posBindingJ ctx base(SourcePosCtors prog hi us ds names holes cs)ts <=>
    source_boundVariables(source_posStackVariables ctx prog base) /\
    LENGTH(source_posStackVariables ctx prog base)=hi /\
    (!cv nf crest. MEM(cv,nf)cs /\
      source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest ==>
      source_frame hi crest /\ source_knownVariables(source_posStackVariables ctx prog base)crest) ==>
    ALL(source_posNodeBindings ctx base)(source_posForest ts)) /\
  (!ctx base prog us ds grp ts.
   source_posBindingJ ctx base(SourcePosFrame prog us ds grp)ts <=>
    source_boundVariables(source_posStackVariables ctx prog base) /\
    ALL(\a. source_frame(source_hiAt ctx(LENGTH prog))a /\
      source_knownVariables(source_posStackVariables ctx prog base)a)ds ==>
    ALL(source_posNodeBindings ctx base)(source_posForest ts))`;;
let SOURCE_POS_BINDING_EMPTY = prove
 (`!ctx base j. source_posBindingJ ctx base j[]`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `j:source_pos_judgement`(cases "source_pos_judgement")) THEN
  REWRITE_TAC[SOURCE_POS_BINDING_J;SOURCE_POS_NODES;ALL]);;
let source_positivity_binding_goal_theorems=["SOURCE_POS_BINDING_EMPTY",SOURCE_POS_BINDING_EMPTY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY BINDING GOAL VERIFIED] %s\n%!" name)source_positivity_binding_goal_theorems;;
