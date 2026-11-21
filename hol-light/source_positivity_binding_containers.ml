(* A named container retains only the ancestor prefix admitted by its
   executed scope guard. Cached containers use the original root prefix. *)
open Con_leche;;
open Source_positivity_binding_goal;;
open Source_positivity_binding_steps;;
open Source_positivity_stack_variables;;
open Source_positivity_tree;;
let SOURCE_POS_BINDING_NODE = prove
 (`!ctx base prog anc extra w n us np grp ts.
   LENGTH base=source_hiAt ctx 0 /\
   source_boundVariables(APPEND(source_posStackVariables ctx anc base)extra) /\
   source_frame(LENGTH(APPEND(source_posStackVariables ctx anc base)extra))w /\
   source_knownVariables(APPEND(source_posStackVariables ctx anc base)extra)w /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_hiAt ctx(LENGTH anc))
     (source_take np(getAppArgs w)) /\
   source_posBindingJ ctx base(SourcePosFrame anc us(source_take np(getAppArgs w))grp)ts ==>
   ALL(source_posNodeBindings ctx base)
    (source_posForest[SourcePosNode prog anc(SourceNestKey n us(source_take np(getAppArgs w)))grp ts])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_posStackVariables ctx anc base`;`extra:kexpr list`;`w:kexpr`;`np:num`]
    SOURCE_POS_PREFIX_ARGUMENT_BINDINGS) THEN
  ASM_SIMP_TAC[SOURCE_POS_STACK_VARIABLES_LENGTH] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_POS_NODES;APPEND_NIL;ALL;SOURCE_POS_NODE_BINDINGS;
    SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_KEYARGS] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_posBindingJ ctx base(SourcePosFrame anc us(source_take np(getAppArgs w))grp)ts` THEN
  REWRITE_TAC[SOURCE_POS_BINDING_J] THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_BINDING_FRESH = prove
 (`!S cval env phi r ctx base prog dep kb e w n us np grp ts.
   source_callsSound S cval env phi r /\ LENGTH base=source_hiAt ctx 0 /\
   source_call_whnf r env dep e=INR w /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_hiAt ctx(LENGTH prog))
     (source_take np(getAppArgs w)) /\
   source_posBindingJ ctx base(SourcePosFrame prog us(source_take np(getAppArgs w))grp)ts ==>
   source_posBindingJ ctx base(SourcePosField prog dep kb e(SourceNested(~(kb=0)))w)
    [SourcePosNode prog prog(SourceNestKey n us(source_take np(getAppArgs w)))grp ts]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_BINDING_J] THEN
  X_GEN_TAC `extra:kexpr list` THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `APPEND(source_posStackVariables ctx prog base)extra`;`e:kexpr`;`w:kexpr`]SOURCE_POS_WHNF_BINDINGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_POS_BINDING_NODE THEN EXISTS_TAC `extra:kexpr list` THEN ASM_REWRITE_TAC[]);;
let SOURCE_POS_BINDING_CACHED = prove
 (`!S cval env phi r ctx base prog dep kb e w n us np grp ts.
   source_callsSound S cval env phi r /\ LENGTH base=source_hiAt ctx 0 /\
   source_call_whnf r env dep e=INR w /\
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=source_hiAt ctx 0)
     (source_take np(getAppArgs w)) /\
   source_posBindingJ ctx base(SourcePosFrame [] us(source_take np(getAppArgs w))grp)ts ==>
   source_posBindingJ ctx base(SourcePosField prog dep kb e(SourceNested(~(kb=0)))w)
    [SourcePosNode prog [](SourceNestKey n us(source_take np(getAppArgs w)))grp ts]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_BINDING_J] THEN
  X_GEN_TAC `extra:kexpr list` THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
    `APPEND(source_posStackVariables ctx prog base)extra`;`e:kexpr`;`w:kexpr`]SOURCE_POS_WHNF_BINDINGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_POS_BINDING_NODE THEN EXISTS_TAC
   `APPEND(source_mapIdx(\j h. EFVar(source_hiAt ctx 0+j)(source_posHoleType ctx h))(REVERSE prog))(extra:kexpr list)` THEN
  REWRITE_TAC[SOURCE_POS_STACK_VARIABLES_NIL;LENGTH;APPEND_ASSOC] THEN
  REWRITE_TAC[GSYM SOURCE_POS_STACK_VARIABLES] THEN ASM_REWRITE_TAC[]);;
let source_positivity_binding_containers_theorems=[
 "SOURCE_POS_BINDING_NODE",SOURCE_POS_BINDING_NODE;
 "SOURCE_POS_BINDING_FRESH",SOURCE_POS_BINDING_FRESH;
 "SOURCE_POS_BINDING_CACHED",SOURCE_POS_BINDING_CACHED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY BINDING CONTAINERS VERIFIED] %s\n%!" name)source_positivity_binding_containers_theorems;;
