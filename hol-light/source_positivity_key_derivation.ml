(* Both executed key gates return a concrete checked frame: root-cache
   reuse retrieves its retained derivation, while a miss builds a new one. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_cache;;
open Source_positivity_fresh_derivation;;
open Source_nested_container_run;;
let SOURCE_POS_KEY_RUN_DERIVATION = prove
 (`!r env ctx rec prog kb n us ds np cty st out.
   LENGTH ds=np /\ source_keysAll(source_posCachedFrame r env ctx)st /\
   (!prog' d e before q. source_keysAll(source_posCachedFrame r env ctx)before /\
     rec prog' d 0 e before=INR q ==>
     source_keysAll(source_posCachedFrame r env ctx)(SND(SND q)) /\
     ?ts. source_posDeriv r env ctx(SourcePosField prog' d 0 e(FST q)(FST(SND q)))ts) /\
   source_nestContKey ctx r env rec prog kb n us ds np cty st=INR out ==>
   FST out=SourceNested(~(kb=0)) /\ source_keysAll(source_posCachedFrame r env ctx)(SND out) /\
   ?grp ts. MEM n(MAP FST grp) /\ (~source_rootParams ctx ds ==> source_nthOption grp 0=SOME(n,cty)) /\
    source_posDeriv r env ctx(SourcePosFrame(source_nestWalkStack ctx prog ds)us ds grp)ts`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_KEY_RUN] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[FST;SND;SOURCE_NEST_WALK_STACK] THEN
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`n:kname`;`us:klevel list`;`ds:kexpr list`;
     `st:source_nest_state`]SOURCE_POS_CACHE_REUSE) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
     `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
     `prog:source_nest_hole list`;`kb:num`;`n:kname`;`us:klevel list`;`ds:kexpr list`;`np:num`;`cty:kexpr`;
     `st:source_nest_state`;`out:source_nest_kind#source_nest_state`]SOURCE_POS_FRESH_RUN_DERIVATION) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let source_positivity_key_derivation_theorems=["SOURCE_POS_KEY_RUN_DERIVATION",SOURCE_POS_KEY_RUN_DERIVATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY KEY DERIVATION VERIFIED] %s\n%!" name)source_positivity_key_derivation_theorems;;
