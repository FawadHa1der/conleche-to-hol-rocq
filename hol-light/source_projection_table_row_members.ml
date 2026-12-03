(* Membership in the executed table rows supplies actual constructors;
   no row-specific semantic callback is needed by the table fold. *)
open Con_leche;;
open Source_block_shape;;
open Source_ctor_entry_records;;
let SOURCE_ZIP_MEMBER_COMPONENTS = prove
 (`!xs:A list. !ys:B list. !x y.
   MEM(x,y)(source_zip xs ys) ==> MEM x xs /\ MEM y ys`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_ZIP;MEM];ALL_TAC] THEN
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  ASM_REWRITE_TAC[SOURCE_ZIP;MEM;PAIR_EQ] THEN ASM_MESON_TAC[]);;
let SOURCE_TABLE_ROW_CTOR_MEMBER = prove
 (`!members css sortss ms cv nf sorts.
   MEM(ms,[(cv,nf)],[sorts])(source_zip members(source_zip css sortss)) ==>
   MEM(cv:constant_val,nf:num)(source_flat css)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_FLAT_MEMBER] THEN
  EXISTS_TAC `[(cv:constant_val,nf:num)]` THEN REWRITE_TAC[MEM] THEN
  ASM_MESON_TAC[SOURCE_ZIP_MEMBER_COMPONENTS]);;
let source_projection_table_row_members_theorems=[
 "SOURCE_ZIP_MEMBER_COMPONENTS",SOURCE_ZIP_MEMBER_COMPONENTS;
 "SOURCE_TABLE_ROW_CTOR_MEMBER",SOURCE_TABLE_ROW_CTOR_MEMBER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TABLE ROW MEMBERS VERIFIED] %s\n%!" name)source_projection_table_row_members_theorems;;
