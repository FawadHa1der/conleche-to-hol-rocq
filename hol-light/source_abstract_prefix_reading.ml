(* The actual stored nested-rule abstraction is exactly the source
   readback of its bounded free-variable prefix. *)
open Con_leche;;
open Source_nested_pins;;
let SOURCE_ABSTRACT_PREFIX_READING = prove
 (`!k c e. source_fvarRange e<=k ==> source_abstractPrefix k c e=source_closeN k c e`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[LE;SOURCE_ABSTRACT_PREFIX] THEN SIMP_TAC[SOURCE_CLOSE_NO_FVARS];
    DISCH_TAC THEN ASM_SIMP_TAC[SOURCE_ABSTRACT_PREFIX;SOURCE_ABSTRACT_TOP_RANGE;SOURCE_CLOSE_ABSTRACT]]);;
let source_abstract_prefix_reading_theorems=["SOURCE_ABSTRACT_PREFIX_READING",SOURCE_ABSTRACT_PREFIX_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ABSTRACT PREFIX READING VERIFIED] %s\n%!" name)source_abstract_prefix_reading_theorems;;
