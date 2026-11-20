(* Class selection compares the actual restored key arguments produced by
   the recorded caller, so later parameter transfer uses that same run. *)
open Con_leche;;
open Source_nf_match_trace;;
open Source_nest_fields;;
let SOURCE_SELECTED_NF_RESTORED_MATCH = prove
 (`!initial r env p tys tbl ms c entry ctx prog hi us ds cv nds body.
   source_classesNfs r env p tys tbl initial=INR ms /\
   MEM entry(source_majorNfs(source_getDefault ms c source_defaultMajor)) /\
   entry=source_nestCtorNf ctx prog hi us ds cv nds body ==>
   source_targetClassMatch r env p tys(source_majorOpeners(source_getDefault ms c source_defaultMajor))
    (source_majorLevels(source_getDefault ms c source_defaultMajor))(source_majorArgs(source_getDefault ms c source_defaultMajor))
    us(MAP(source_replaceFVars(source_nestHoleImg ctx prog))ds)=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`initial:source_target_major list`;`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;
    `tbl:source_nest_ctor_nf list`;`ms:source_target_major list`;`c:num`;`entry:source_nest_ctor_nf`]SOURCE_SELECTED_NF_CLASS_MATCH) THEN
  ASM_REWRITE_TAC[SOURCE_NEST_CTOR_NF;SOURCE_NFLEVELS;SOURCE_NFARGS]);;
let source_nf_restored_match_theorems=["SOURCE_SELECTED_NF_RESTORED_MATCH",SOURCE_SELECTED_NF_RESTORED_MATCH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF RESTORED MATCH VERIFIED] %s\n%!" name)source_nf_restored_match_theorems;;
