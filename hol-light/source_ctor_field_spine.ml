(* Splitting the actual constructor argument spine preserves the exact
   source parameter offset used by a projection table entry. *)
open Con_leche;;
open Source_former_parameters;;
let SOURCE_FIELD_APPEND_INDEX = prove
 (`!xs:A list. !ys i. EL(LENGTH xs+i)(APPEND xs ys)=EL i ys`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EL_APPEND;GSYM NOT_LE;LE_ADD;ADD_SUB2]);;
let SOURCE_ARGUMENT_SPLIT_COUNTS = prove
 (`!args:A list. !np nf. LENGTH args=np+nf ==>
   LENGTH(source_take np args)=np /\ LENGTH(source_drop np args)=nf /\
   APPEND(source_take np args)(source_drop np args)=args`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;LE_ADD;SOURCE_DROP_LENGTH;ADD_SUB2;SOURCE_TAKE_DROP]);;
let SOURCE_ARGUMENT_DROP_INDEX = prove
 (`!args:A list. !np nf i. LENGTH args=np+nf ==> EL i(source_drop np args)=EL(np+i)args`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`source_take np(args:A list)`;`source_drop np(args:A list)`;`i:num`]SOURCE_FIELD_APPEND_INDEX) THEN
  ASM_SIMP_TAC[SOURCE_TAKE_LENGTH_EQ;LE_ADD;SOURCE_TAKE_DROP] THEN MESON_TAC[]);;
let source_ctor_field_spine_theorems=[
 "SOURCE_FIELD_APPEND_INDEX",SOURCE_FIELD_APPEND_INDEX;
 "SOURCE_ARGUMENT_SPLIT_COUNTS",SOURCE_ARGUMENT_SPLIT_COUNTS;
 "SOURCE_ARGUMENT_DROP_INDEX",SOURCE_ARGUMENT_DROP_INDEX];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR FIELD SPINE VERIFIED] %s\n%!" name)source_ctor_field_spine_theorems;;
