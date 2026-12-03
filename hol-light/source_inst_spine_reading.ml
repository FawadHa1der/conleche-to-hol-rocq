(* The runtime descending substitution loop is the same semantic prefix
   substitution already proved for source return expressions. *)
open Con_leche;;
open Source_iota;;
open Source_result_parameter_values;;
let SOURCE_INST_SPINE_SPECIALIZE = prove
 (`!xs e. source_instSpine xs(LENGTH xs-1)e=source_specializeResult xs 0 e`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INST_SPINE;SOURCE_SPECIALIZE_RESULT;LENGTH;SUC_SUB1;ADD_CLAUSES]);;
let SOURCE_INST_SPINE_READING = prove
 (`!xs e d S cval env phi rho.
   source_fvarRange e<=d /\ source_bvarBound e<=LENGTH xs /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)xs ==>
   interp S cval env(source_readAt d(source_instSpine xs(LENGTH xs-1)e))phi rho=
   interp S cval env(source_closeN d(LENGTH xs)e)phi
    (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)xs)rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`xs:kexpr list`;`e:kexpr`;`d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`phi:kname->num`;`rho:num->V`;`[]:V list`]SOURCE_SPECIALIZED_RESULT_VALUE) THEN
  ASM_REWRITE_TAC[LENGTH;ADD_CLAUSES;SOURCE_CONS_VALUES;GSYM SOURCE_INST_SPINE_SPECIALIZE;GSYM SOURCE_READ_AT]);;
let source_inst_spine_reading_theorems=["SOURCE_INST_SPINE_SPECIALIZE",SOURCE_INST_SPINE_SPECIALIZE;
 "SOURCE_INST_SPINE_READING",SOURCE_INST_SPINE_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INST SPINE READING VERIFIED] %s\n%!" name)source_inst_spine_reading_theorems;;
