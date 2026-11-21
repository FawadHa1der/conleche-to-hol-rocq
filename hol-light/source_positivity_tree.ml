(* The concrete instantiations visited by positivity. Occurrence and frame
   stacks remain distinct: root-parameter cache hits replay a root frame. *)
open Con_leche;;
open Source_nest_records;;
open Source_nest_frames;;
let source_pos_tree_INDUCT,source_pos_tree_RECURSION=define_type
 "source_pos_tree = SourcePosNode (source_nest_hole list) (source_nest_hole list) source_nest_key ((kname#kexpr)list) (source_pos_tree list)";;
let SOURCE_POS_OCC = new_recursive_definition source_pos_tree_RECURSION
 `!occ anc key grp kids. source_posOcc(SourcePosNode occ anc key grp kids)=occ`;;
let SOURCE_POS_ANC = new_recursive_definition source_pos_tree_RECURSION
 `!occ anc key grp kids. source_posAnc(SourcePosNode occ anc key grp kids)=anc`;;
let SOURCE_POS_KEY = new_recursive_definition source_pos_tree_RECURSION
 `!occ anc key grp kids. source_posKey(SourcePosNode occ anc key grp kids)=key`;;
let SOURCE_POS_GROUP = new_recursive_definition source_pos_tree_RECURSION
 `!occ anc key grp kids. source_posGroup(SourcePosNode occ anc key grp kids)=grp`;;
let SOURCE_POS_KIDS = new_recursive_definition source_pos_tree_RECURSION
 `!occ anc key grp kids. source_posKids(SourcePosNode occ anc key grp kids)=kids`;;
let SOURCE_POS_HEIGHT = new_recursive_definition source_pos_tree_RECURSION
 `(!occ anc key grp kids. source_posHeight(SourcePosNode occ anc key grp kids)=SUC(source_posForestHeight kids)) /\
  (source_posForestHeight []=0) /\
  (!t ts. source_posForestHeight(CONS t ts)=MAX(source_posHeight t)(source_posForestHeight ts))`;;
let SOURCE_POS_NODES = new_recursive_definition source_pos_tree_RECURSION
 `(!occ anc key grp kids. source_posNodes(SourcePosNode occ anc key grp kids)=
    CONS(SourcePosNode occ anc key grp kids)(source_posForest kids)) /\
  (source_posForest []=[]) /\
  (!t ts. source_posForest(CONS t ts)=APPEND(source_posNodes t)(source_posForest ts))`;;
let SOURCE_POS_GROUP_STACK = new_definition
 `source_posGroupStack ctx prog us ds grp=
   APPEND(REVERSE(MAP(\p. SourceNestHole(SourceNestKey(FST p)us ds)(source_hiAt ctx(LENGTH prog)))grp))prog`;;
let SOURCE_POS_TREE_DATA = prove
 (`!occ anc key grp kids.
   source_posOcc(SourcePosNode occ anc key grp kids)=occ /\
   source_posAnc(SourcePosNode occ anc key grp kids)=anc /\
   source_posKey(SourcePosNode occ anc key grp kids)=key /\
   source_posGroup(SourcePosNode occ anc key grp kids)=grp /\
   source_posKids(SourcePosNode occ anc key grp kids)=kids /\
   source_posHeight(SourcePosNode occ anc key grp kids)=SUC(source_posForestHeight kids) /\
   source_posNodes(SourcePosNode occ anc key grp kids)=CONS(SourcePosNode occ anc key grp kids)(source_posForest kids)`,
  REWRITE_TAC[SOURCE_POS_OCC;SOURCE_POS_ANC;SOURCE_POS_KEY;SOURCE_POS_GROUP;SOURCE_POS_KIDS;
   SOURCE_POS_HEIGHT;SOURCE_POS_NODES]);;
let source_positivity_tree_theorems=["SOURCE_POS_TREE_DATA",SOURCE_POS_TREE_DATA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY TREE VERIFIED] %s\n%!" name)source_positivity_tree_theorems;;
