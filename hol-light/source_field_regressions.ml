(* Pinned Denotes.lean field starts at sfst. EProj uses its successor to
   skip the constructor tag; these equations distinguish the former offset. *)
open Checker_foundation;;
let SOURCE_FIELD_EXACT = prove
 (`!n S p. st_field S n p=st_proj S n p`,
  MATCH_ACCEPT_TAC ST_FIELD_PROJ);;
let SOURCE_FIELD_TAG = prove
 (`!S tag payload. SetTheory S ==> st_field S 0(st_opair S tag payload)=tag`,
  SIMP_TAC[st_field;ST_SFST_OPAIR]);;
let SOURCE_FIELD_FIRST = prove
 (`!S tag x rest. SetTheory S ==>
   st_field S 1(st_opair S tag(st_opair S x rest))=x`,
  SIMP_TAC[num_CONV `1`;st_field;ST_SSND_OPAIR;ST_SFST_OPAIR]);;
let SOURCE_FIELD_SECOND = prove
 (`!S tag x y rest. SetTheory S ==>
   st_field S 2(st_opair S tag(st_opair S x(st_opair S y rest)))=y`,
  SIMP_TAC[num_CONV `2`;num_CONV `1`;st_field;ST_SSND_OPAIR;ST_SFST_OPAIR]);;
let SOURCE_FIELD_FIRST_NOT_TAG = prove
 (`!S tag x rest. SetTheory S /\ ~(x=tag) ==>
   ~(st_field S 1(st_opair S tag(st_opair S x rest))=tag)`,
  SIMP_TAC[SOURCE_FIELD_FIRST]);;
let SOURCE_FIELD_ALL_POINT = prove
 (`!S n. SetTheory S ==> st_field S n(st_pt S)=st_pt S`,
  SIMP_TAC[ST_FIELD_PROJ;ST_PROJ_PT]);;
let source_field_regressions_theorems=[
 "SOURCE_FIELD_EXACT",SOURCE_FIELD_EXACT;
 "SOURCE_FIELD_TAG",SOURCE_FIELD_TAG;
 "SOURCE_FIELD_FIRST",SOURCE_FIELD_FIRST;
 "SOURCE_FIELD_SECOND",SOURCE_FIELD_SECOND;
 "SOURCE_FIELD_FIRST_NOT_TAG",SOURCE_FIELD_FIRST_NOT_TAG;
 "SOURCE_FIELD_ALL_POINT",SOURCE_FIELD_ALL_POINT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FIELD REGRESSIONS VERIFIED] %s\n%!" name)source_field_regressions_theorems;;
