(* Exact constructor-table coverage for a derived frame. Every alternative
   derivation is compared at its actual raw telescope; no semantic field
   equality or carrier law is inserted into this record invariant. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_tree;;
open Source_positivity_node_structure;;
let SOURCE_POS_CTOR_RECORDS = new_definition
 `source_posCtorRecords r env ctx tbl prog hi us ds names holes cs <=>
   !cv nf crest ks nds body ts. MEM(cv,nf)cs /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_posDeriv r env ctx(SourcePosTele prog hi nf 0 crest ks nds body)ts ==>
    MEM(source_nestCtorNf ctx prog hi us ds cv nds body)tbl`;;
let SOURCE_POS_FRAME_RECORDS = new_definition
 `source_posFrameRecords r env ctx tbl prog us ds grp <=>
   !cs. source_nestGroupCtors ctx(LENGTH ds)(MAP FST grp)=INR cs ==>
    source_posCtorRecords r env ctx tbl(source_posGroupStack ctx prog us ds grp)
     (source_hiAt ctx(LENGTH prog)+LENGTH grp)us ds(MAP FST grp)
     (source_mapIdx(\i p. EFVar(source_hiAt ctx(LENGTH prog)+i)(SND p))grp)cs`;;
let SOURCE_POS_TREE_RECORDS = new_definition
 `source_posTreeRecords r env ctx tbl ts <=>
   ALL(\t. source_posFrameRecords r env ctx tbl(source_posAnc t)(source_keyLevels(source_posKey t))
    (source_keyArgs(source_posKey t))(source_posGroup t))(source_posForest ts)`;;
let SOURCE_POS_CTOR_RECORDS_MONO = prove
 (`!r env ctx tbl tbl' prog hi us ds names holes cs.
   (!nf. MEM nf tbl ==> MEM nf tbl') /\ source_posCtorRecords r env ctx tbl prog hi us ds names holes cs ==>
   source_posCtorRecords r env ctx tbl' prog hi us ds names holes cs`,
  REWRITE_TAC[SOURCE_POS_CTOR_RECORDS] THEN MESON_TAC[]);;
let SOURCE_POS_FRAME_RECORDS_MONO = prove
 (`!r env ctx tbl tbl' prog us ds grp.
   (!nf. MEM nf tbl ==> MEM nf tbl') /\ source_posFrameRecords r env ctx tbl prog us ds grp ==>
   source_posFrameRecords r env ctx tbl' prog us ds grp`,
  REWRITE_TAC[SOURCE_POS_FRAME_RECORDS] THEN MESON_TAC[SOURCE_POS_CTOR_RECORDS_MONO]);;
let SOURCE_POS_TREE_RECORDS_MONO = prove
 (`!r env ctx tbl tbl' ts.
   (!nf. MEM nf tbl ==> MEM nf tbl') /\ source_posTreeRecords r env ctx tbl ts ==>
   source_posTreeRecords r env ctx tbl' ts`,
  REWRITE_TAC[SOURCE_POS_TREE_RECORDS;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_POS_FRAME_RECORDS_MONO]);;
let SOURCE_POS_TREE_RECORDS_NIL = prove
 (`!r env ctx tbl. source_posTreeRecords r env ctx tbl[]`,
  REWRITE_TAC[SOURCE_POS_TREE_RECORDS;SOURCE_POS_NODES;ALL]);;
let SOURCE_POS_TREE_RECORDS_APPEND = prove
 (`!r env ctx tbl ts ts'. source_posTreeRecords r env ctx tbl(APPEND ts ts') <=>
   source_posTreeRecords r env ctx tbl ts /\ source_posTreeRecords r env ctx tbl ts'`,
  REWRITE_TAC[SOURCE_POS_TREE_RECORDS;SOURCE_POS_FOREST_APPEND;ALL_APPEND]);;
let SOURCE_POS_TREE_RECORDS_NODE = prove
 (`!r env ctx tbl occ anc key grp ts.
   source_posFrameRecords r env ctx tbl anc(source_keyLevels key)(source_keyArgs key)grp /\
   source_posTreeRecords r env ctx tbl ts ==>
   source_posTreeRecords r env ctx tbl[SourcePosNode occ anc key grp ts]`,
  REWRITE_TAC[SOURCE_POS_TREE_RECORDS;SOURCE_POS_NODES;APPEND_NIL;ALL;
   SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP]);;
let source_positivity_recorded_frames_theorems=[
 "SOURCE_POS_CTOR_RECORDS_MONO",SOURCE_POS_CTOR_RECORDS_MONO;
 "SOURCE_POS_FRAME_RECORDS_MONO",SOURCE_POS_FRAME_RECORDS_MONO;
 "SOURCE_POS_TREE_RECORDS_MONO",SOURCE_POS_TREE_RECORDS_MONO;
 "SOURCE_POS_TREE_RECORDS_NIL",SOURCE_POS_TREE_RECORDS_NIL;
 "SOURCE_POS_TREE_RECORDS_APPEND",SOURCE_POS_TREE_RECORDS_APPEND;
 "SOURCE_POS_TREE_RECORDS_NODE",SOURCE_POS_TREE_RECORDS_NODE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY RECORDED FRAMES VERIFIED] %s\n%!" name)source_positivity_recorded_frames_theorems;;
