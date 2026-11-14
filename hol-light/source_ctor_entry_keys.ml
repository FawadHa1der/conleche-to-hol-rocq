(* Finite recorded entries retain the complete ordered constructor key list.
   This makes the executable first-match assignment select the exact record. *)
open Con_leche;;
let SOURCE_MAP_FLAT = prove
 (`!xss:(A list)list. !f:A->B. MAP f(source_flat xss)=source_flat(MAP(MAP f)xss)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_FLAT;MAP;MAP_APPEND]);;
let SOURCE_MAP_SEQUENCE = prove
 (`!f:A->B. !g n. MAP f(list_of_seq g n)=list_of_seq(\i. f(g i))n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  SIMP_TAC[EL_MAP;EL_LIST_OF_SEQ;LENGTH_LIST_OF_SEQ]);;
let SOURCE_SEQUENCE_MAPPED_EL = prove
 (`!f:A->B. !xs. list_of_seq(\i. f(EL i xs))(LENGTH xs)=MAP f xs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN SIMP_TAC[EL_MAP;EL_LIST_OF_SEQ]);;
let SOURCE_SEQUENCE_MEMBERS = prove
 (`!p f:source_member_shape->A.
   list_of_seq(\m. f(source_blockMemberAt p m))(LENGTH(source_bs_members p))=MAP f(source_bs_members p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LIST_EQ;LENGTH_MAP;LENGTH_LIST_OF_SEQ] THEN
  SIMP_TAC[EL_MAP;EL_LIST_OF_SEQ;SOURCE_BLOCK_MEMBER_AT]);;
let SOURCE_RECORDED_ENTRY_KEYS = prove
 (`!p outs. MAP(\e:constant_val#num#num#num#kexpr. cv_name(FST e))(source_recordedCtorEntries p outs)=
   MAP(\c:constant_val#num. cv_name(FST c))(source_allCtors p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RECORDED_CTOR_ENTRIES;SOURCE_BLOCK_ALL_CTORS;SOURCE_MAP_FLAT;
    SOURCE_MAP_SEQUENCE;LET_DEF;LET_END_DEF;FST;SOURCE_SEQUENCE_MAPPED_EL;SOURCE_SEQUENCE_MEMBERS;GSYM MAP_o;o_DEF]);;
let source_ctor_entry_keys_theorems=[
 "SOURCE_MAP_FLAT",SOURCE_MAP_FLAT;
 "SOURCE_MAP_SEQUENCE",SOURCE_MAP_SEQUENCE;
 "SOURCE_SEQUENCE_MAPPED_EL",SOURCE_SEQUENCE_MAPPED_EL;
 "SOURCE_SEQUENCE_MEMBERS",SOURCE_SEQUENCE_MEMBERS;
 "SOURCE_RECORDED_ENTRY_KEYS",SOURCE_RECORDED_ENTRY_KEYS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR ENTRY KEYS VERIFIED] %s\n%!" name)source_ctor_entry_keys_theorems;;
