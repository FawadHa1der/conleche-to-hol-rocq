(* The actual runtime take/drop indices recover the same fitted semantic
   prefix and index list; the generated recursor input split is unique. *)
open Con_leche;;
open Source_graph_recursor_value;;
open Source_rule_split;;
let SOURCE_RULE_INPUT_SLICES = prove
 (`!args:A list. !read:A->B. !prefix indices v rp ni.
   MAP read args=APPEND prefix(APPEND indices[v]) /\ LENGTH prefix=rp /\ LENGTH indices=ni ==>
   MAP read(rule_take rp args)=prefix /\
   MAP read(rule_drop rp(rule_take(rp+ni)args))=indices`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RULE_MAP_TAKE;RULE_MAP_DROP] THEN
  REWRITE_TAC[RULE_MAP_TAKE;SOURCE_RULE_TAKE;SOURCE_RULE_DROP] THEN
  SUBGOAL_THEN `source_take(rp+ni)(MAP(read:A->B)args)=APPEND prefix indices` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `MAP(read:A->B)args=APPEND prefix(APPEND indices[v])`;
      GSYM(ASSUME `LENGTH(prefix:B list)=rp`);GSYM(ASSUME `LENGTH(indices:B list)=ni`);
      GSYM LENGTH_APPEND;APPEND_ASSOC;SOURCE_TAKE_APPEND_PREFIX];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `source_take(rp+ni)(MAP(read:A->B)args)=APPEND prefix indices`;
    ASSUME `MAP(read:A->B)args=APPEND prefix(APPEND indices[v])`;
    GSYM(ASSUME `LENGTH(prefix:B list)=rp`);SOURCE_TAKE_APPEND_PREFIX;SOURCE_DROP_APPEND_PREFIX]);;
let source_runtime_input_slices_theorems=["SOURCE_RULE_INPUT_SLICES",SOURCE_RULE_INPUT_SLICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RUNTIME INPUT SLICES VERIFIED] %s\n%!" name)source_runtime_input_slices_theorems;;
